"""Generate kernel-checked ten-point radial population certificates (`Mordell/TenRadial.lean`)."""

from fractions import Fraction as F
import importlib.util
import json
from math import comb
from pathlib import Path

STUDIES = Path(__file__).resolve().parents[2] / "studies"
BASIS_BITS = 28
DUAL_BITS = 16
APPROX_BITS = 30
EPS = F(1, 1 << 20)


def load_module(name, rel):
    spec = importlib.util.spec_from_file_location(name, STUDIES / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def round_dyadic(q: F, bits: int) -> F:
    s = 1 << bits
    return F(round(q * s), s)


def approximate_basis(center):
    n = len(center)
    L = [[F(i == j) for j in range(n)] for i in range(n)]
    D = []
    for i in range(n):
        pivot = center[i][i] - sum(L[i][k] ** 2 * D[k] for k in range(i))
        assert pivot > 0
        D.append(pivot)
        for j in range(i + 1, n):
            L[j][i] = (center[j][i] - sum(L[j][k] * D[k] * L[i][k] for k in range(i))) / pivot
    P = [[F(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in reversed(range(j)):
            P[i][j] = -sum(L[k][i] * P[k][j] for k in range(i + 1, j + 1))
    return [[F(round((1 << BASIS_BITS) * v), 1 << BASIS_BITS) if i < j else F(0) for j, v in enumerate(row)] for i, row in enumerate(P)]


def bernstein6(coeffs, lo, hi):
    n = 6
    q = [sum(coeffs[j] * comb(j, i) * (lo ** (j - i)) * ((hi - lo) ** i) for j in range(i, n + 1))
         for i in range(n + 1)]
    return [sum(q[j] * F(comb(i, j), comb(n, j)) for j in range(i + 1)) for i in range(n + 1)]


def partition_ge(coeffs, interval, floor):
    lo, hi = interval
    if min(bernstein6(coeffs, lo, hi)) >= floor:
        return [lo, hi]
    mid = (lo + hi) / 2
    left = partition_ge(coeffs, (lo, mid), floor)
    right = partition_ge(coeffs, (mid, hi), floor)
    return left + right[1:]


def rat_lit(q: F) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def rat_vec(v) -> str:
    return "![" + ", ".join(rat_lit(x) for x in v) + "]"


def rat_list(v) -> str:
    return "[" + ", ".join(rat_lit(x) for x in v) + "]"


def rat_mat(M, indent="  ") -> str:
    return "![\n" + ",\n".join(indent + rat_vec(row) for row in M) + "]"


def emit_ten_radial():
    vr = load_module("vr_gen", "ten-point-ward-inner-count/verify_radial.py")
    data = json.loads((STUDIES / "ten-point-ward-upper/kernel.json").read_bytes())
    dual_entries = json.loads((STUDIES / "ten-point-ward-population/dual.json").read_bytes())
    hx = lambda t: F(float.fromhex(t))

    Q, means, nodes = vr.radial_data(data)
    basis_Q = approximate_basis(Q)

    # Verify GramCertificate 6 strictly passes for exact Q (radius = 0)
    P = [[basis_Q[i][j] if i < j else (F(1) if i == j else F(0)) for j in range(6)] for i in range(6)]
    R = [[sum(P[k][i] * Q[k][l] * P[l][j] for k in range(6) for l in range(6)) for j in range(6)] for i in range(6)]
    for i in range(6):
        off = sum(abs(R[i][j]) for j in range(6) if j != i)
        assert off < R[i][i], f"Q GramCert row {i} failed: {float(off)} >= {float(R[i][i])}"

    BANDS = [(F(0), F(3, 10)), (F(41, 60), F(71, 50)), (F(149, 100), F(1539, 1000))]
    pop_certs = []
    for entry in dual_entries:
        m = entry["inner_population"]
        a_val = round_dyadic(hx(entry["a"]), DUAL_BITS)
        b_vec = [round_dyadic(2 * hx(x), DUAL_BITS) for x in entry["s0"]]
        poly, pen = vr.polynomial((Q, means, nodes), b_vec, a_val)
        p_approx = [round_dyadic(c, APPROX_BITS) for c in poly]
        for c, ca in zip(poly, p_approx):
            assert abs(c - ca) <= F(1, 1 << APPROX_BITS)
        # Slightly shrink floors by 2*EPS to absorb rounding of b_vec, a_val, and p_approx
        f_in = round_dyadic(hx(entry["b_in"]) + a_val * F(9, 10), DUAL_BITS) - 2 * EPS
        f_out = round_dyadic(hx(entry["b_out"]) + a_val * F(9, 10), DUAL_BITS) - 2 * EPS
        k_in = partition_ge(p_approx, BANDS[0], f_in + EPS) if m > 0 else [BANDS[0][0], BANDS[0][1]]
        k_out1 = partition_ge(p_approx, BANDS[1], f_out + EPS)
        k_out2 = partition_ge(p_approx, BANDS[2], f_out + EPS)
        lower = m * f_in + (10 - m) * f_out - pen
        assert lower > F(27003, 1000000), f"m={m} lower={float(lower)}"
        print(f"pop exclude m={m}: knots=({len(k_in)-1}, {len(k_out1)-1}, {len(k_out2)-1}), lower={float(lower):.6f}")
        pop_certs.append((m, b_vec, a_val, p_approx, f_in, f_out, k_in, k_out1, k_out2))

    # Extract m = 3 exclusion certificate from ten-point-ward-inner-count/verify_radial.py (relaxed profile)
    slack = F(3, 10000)
    lo_cut, hi_cut, row_int, row_slope = vr.row_spec("relaxed", slack)
    p3, pen3 = vr.polynomial((Q, means, nodes), vr.B3, vr.A3)
    p3_approx = [round_dyadic(c, APPROX_BITS) for c in p3]
    for c, ca in zip(p3, p3_approx):
        assert abs(c - ca) <= F(1, 1 << APPROX_BITS)
    in3_floor = vr.ROW_LEVELS["relaxed"][1]  # 29/1000
    out3_floor = F("-0.0122")                # -61/5000
    p3_base_a = vr.shift(p3_approx, -9 * slack)
    p3_row_a = vr.shift(p3_approx, row_int, row_slope)
    k3_in_lo = partition_ge(p3_base_a, (BANDS[0][0], lo_cut), in3_floor + EPS)
    k3_in_hi = partition_ge(p3_row_a, (lo_cut, hi_cut), in3_floor + EPS)
    k3_out1 = partition_ge(p3_base_a, BANDS[1], out3_floor + EPS)
    k3_out2 = partition_ge(p3_base_a, BANDS[2], out3_floor + EPS)
    lower3 = 3 * in3_floor + 7 * out3_floor - pen3
    assert lower3 > 2 * F(1, 1000000), f"m=3 lower={float(lower3)}"
    print(f"inner-count exclude m=3: knots=({len(k3_in_lo)-1}, {len(k3_in_hi)-1}, {len(k3_out1)-1}, {len(k3_out2)-1}), lower={float(lower3):.6f}")

    lines = [
        "import Mordell.Basic",
        "import Mordell.GramCertificate",
        "",
        "/-! Kernel-checked ten-point radial population theorems (`m ∈ {2, 3}` from the radial Gram",
        "    budget alone, and exact `m = 2` inner / `8` outer points with the linear row bound from",
        "    `studies/ten-point-ward-population` and `studies/ten-point-ward-inner-count`).",
        "    Generated by `tools/generate_ten_radial.py`. -/",
        "",
        "open scoped BigOperators Matrix",
        "",
        "namespace Mordell",
        "namespace TenRadial",
        "",
        "/-! ### Exact degree-6 1D Bernstein lower-bound engine -/",
        "",
        "def evalPoly6 (c : Fin 7 → ℝ) (u : ℝ) : ℝ :=",
        "  ∑ k : Fin 7, c k * u ^ k.val",
        "",
        "def bern6 (c : Fin 7 → ℚ) (a b : ℚ) (i : Fin 7) : ℚ :=",
        "  let h := b - a",
        "  let q (j : Fin 7) : ℚ := ∑ k : Fin 7, if j.val ≤ k.val then",
        "    c k * (Nat.choose k.val j.val : ℚ) * a ^ (k.val - j.val) * h ^ j.val else 0",
        "  ∑ j : Fin 7, if j.val ≤ i.val then",
        "    q j * (Nat.choose i.val j.val : ℚ) / (Nat.choose 6 j.val : ℚ) else 0",
        "",
        "private lemma bern6_partition_of_unity (t : ℝ) :",
        "    (∑ i : Fin 7, (Nat.choose 6 i.val : ℝ) * t ^ i.val * (1 - t) ^ (6 - i.val)) = 1 := by",
        "  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]",
        "  norm_num [Nat.choose]",
        "  ring",
        "",
        "private lemma evalPoly6_affine_eq_bern6 (c : Fin 7 → ℚ) (a b : ℚ) (t : ℝ) :",
        "    evalPoly6 (fun k => (c k : ℝ)) ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) =",
        "      ∑ i : Fin 7, (bern6 c a b i : ℝ) * (Nat.choose 6 i.val : ℝ) * t ^ i.val * (1 - t) ^ (6 - i.val) := by",
        "  simp only [evalPoly6, bern6, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,",
        "    Nat.choose, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceSub, ite_true, ite_false, zero_add,",
        "    add_zero, pow_zero, pow_one, mul_one, Rat.cast_add, Rat.cast_sub,",
        "    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_zero]",
        "  ring",
        "",
        "def segGe6 (c : Fin 7 → ℚ) (floor a b : ℚ) : Bool :=",
        "  decide (a < b ∧ ∀ i : Fin 7, floor ≤ bern6 c a b i)",
        "",
        "def coverGe6 (c : Fin 7 → ℚ) (floor : ℚ) (a b : ℚ) : List ℚ → Bool",
        "  | [] => segGe6 c floor a b",
        "  | m :: rest => segGe6 c floor a m && coverGe6 c floor m b rest",
        "",
        "private lemma segGe6_sound {c : Fin 7 → ℚ} {floor a b : ℚ} (h : segGe6 c floor a b = true)",
        "    {x : ℝ} (hlo : (a : ℝ) ≤ x) (hhi : x ≤ (b : ℝ)) :",
        "    (floor : ℝ) ≤ evalPoly6 (fun k => (c k : ℝ)) x := by",
        "  simp only [segGe6, decide_eq_true_eq] at h",
        "  obtain ⟨hab, hb⟩ := h",
        "  have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by",
        "    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab",
        "    linarith",
        "  let t : ℝ := (x - (a : ℝ)) / ((b : ℝ) - (a : ℝ))",
        "  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hba.le",
        "  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)",
        "  have hx : x = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * t := by",
        "    dsimp [t]; field_simp [hba.ne']; ring",
        "  rw [hx, evalPoly6_affine_eq_bern6 c a b t]",
        "  have hsum : (∑ i : Fin 7, (floor : ℝ) * ((Nat.choose 6 i.val : ℝ) * t ^ i.val * (1 - t) ^ (6 - i.val))) ≤",
        "      ∑ i : Fin 7, (bern6 c a b i : ℝ) * (Nat.choose 6 i.val : ℝ) * t ^ i.val * (1 - t) ^ (6 - i.val) := by",
        "    refine Finset.sum_le_sum fun i _ => ?_",
        "    have hbi : (floor : ℝ) ≤ (bern6 c a b i : ℝ) := by exact_mod_cast hb i",
        "    have hw : 0 ≤ (Nat.choose 6 i.val : ℝ) * t ^ i.val * (1 - t) ^ (6 - i.val) := by",
        "      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1",
        "      positivity",
        "    have hmul := mul_le_mul_of_nonneg_right hbi hw",
        "    linarith",
        "  rw [← Finset.mul_sum, bern6_partition_of_unity t, mul_one] at hsum",
        "  exact hsum",
        "",
        "lemma coverGe6_sound {c : Fin 7 → ℚ} {floor : ℚ} :",
        "    ∀ (mids : List ℚ) (a b : ℚ), coverGe6 c floor a b mids = true →",
        "      ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → (floor : ℝ) ≤ evalPoly6 (fun k => (c k : ℝ)) x",
        "  | [], a, b, h, x, hlo, hhi => segGe6_sound h hlo hhi",
        "  | m :: rest, a, b, h, x, hlo, hhi => by",
        "    simp only [coverGe6, Bool.and_eq_true] at h",
        "    rcases le_total x (m : ℝ) with hxm | hmx",
        "    · exact segGe6_sound h.1 hlo hxm",
        "    · exact coverGe6_sound rest m b h.2 x hmx hhi",
        "",
        "private lemma evalPoly6_close {p q : Fin 7 → ℚ} (hclose : ∀ k : Fin 7, |p k - q k| ≤ 1 / 2 ^ 30)",
        "    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :",
        "    evalPoly6 (fun k => (q k : ℝ)) x - 1 / 2 ^ 20 ≤ evalPoly6 (fun k => (p k : ℝ)) x := by",
        "  have hc (k : Fin 7) : |(p k : ℝ) - (q k : ℝ)| ≤ (1 / 2 ^ 30 : ℝ) := by",
        "    have h := (Rat.cast_le (K := ℝ)).mpr (hclose k)",
        "    push_cast at h; exact h",
        "  have hle (k : Fin 7) : (q k : ℝ) - 1 / 2 ^ 30 ≤ (p k : ℝ) := by linarith [(abs_le.mp (hc k)).1]",
        "  have hsum : ∑ k : Fin 7, ((q k : ℝ) - 1 / 2 ^ 30) * x ^ k.val ≤",
        "      ∑ k : Fin 7, (p k : ℝ) * x ^ k.val :=",
        "    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle k) (pow_nonneg hx0 k.val)",
        "  have hgeom : ∑ k : Fin 7, x ^ k.val ≤ 127 := by",
        "    have hpow (k : Fin 7) : x ^ k.val ≤ (2 : ℝ) ^ k.val := pow_le_pow_left₀ hx0 hx2 k.val",
        "    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpow k",
        "    have h2 : (∑ k : Fin 7, (2 : ℝ) ^ k.val) = 127 := by",
        "      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]",
        "      norm_num",
        "    linarith",
        "  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum",
        "  unfold evalPoly6",
        "  linarith",
        "",
        "/-! ### Exact 6×6 ten-point Ward radial Gram block `Q` and features -/",
        "",
        "def radialQ : Fin 6 → Fin 6 → ℚ :=",
        rat_mat(Q, "  "),
        "",
        "def radialQBasis : Fin 6 → Fin 6 → ℚ :=",
        rat_mat(basis_Q, "  "),
        "",
        "def radialQCert : GramCertificate 6 where",
        "  lower := radialQ",
        "  upper := radialQ",
        "  radius := 0",
        "  upperEntries := radialQBasis",
        "",
        "private theorem radialQ_sym : ∀ i j : Fin 6, radialQ i j = radialQ j i := by decide +kernel",
        "private theorem radialQ_widths : radialQCert.widthsOK := by decide +kernel",
        "private theorem radialQ_rows : ∀ i : Fin 6, radialQCert.rowOK i := by decide +kernel",
        "",
        "noncomputable def radialQMat : Matrix (Fin 6) (Fin 6) ℝ := fun i j => (radialQ i j : ℝ)",
        "",
        "theorem radialQMat_posDef : radialQMat.PosDef := by",
        "  apply radialQCert.sound radialQ_widths radialQ_rows",
        "  · ext i j",
        "    simp [radialQMat, radialQ_sym i j]",
        "  · intro i j",
        "    simp [radialQMat, radialQCert]",
        "",
        "def radialMeans : Fin 5 → ℚ := " + rat_vec(means),
        "def radialNodes : Fin 3 → ℚ := " + rat_vec(nodes),
        "",
        "/-- Exact degree-6 radial feature vector `f(u)` matching `ten-point-ward-upper/kernel.json`. -/",
        "noncomputable def radialFeatures (u : ℝ) : Fin 6 → ℝ",
        "  | ⟨0, _⟩ => u - (radialMeans 0 : ℝ)",
        "  | ⟨1, _⟩ => u ^ 2 - (radialMeans 1 : ℝ)",
        "  | ⟨2, _⟩ => u ^ 3 - (radialMeans 2 : ℝ)",
        "  | ⟨3, _⟩ => u ^ 4 - (radialMeans 3 : ℝ)",
        "  | ⟨4, _⟩ => u ^ 5 - (radialMeans 4 : ℝ)",
        "  | ⟨5, _⟩ => 10 * ((u - (radialNodes 0 : ℝ)) * (u - (radialNodes 1 : ℝ)) * (u - (radialNodes 2 : ℝ))) ^ 2",
        "",
        "/-- Total radial Gram energy `sᵀ Q s` where `s = ∑ i, radialFeatures (u i)`. -/",
        "noncomputable def radialGramEnergy (u : Fin 10 → ℝ) : ℝ :=",
        "  let s : Fin 6 → ℝ := fun a => ∑ i : Fin 10, radialFeatures (u i) a",
        "  s ⬝ᵥ (radialQMat *ᵥ s)",
        "",
        "/-- Exact rational coefficients of `bᵀ Q f(u) + a (9/10 - u)` in powers of `u`. -/",
        "def dualPoly (b : Fin 6 → ℚ) (a : ℚ) : Fin 7 → ℚ :=",
        "  let qb (i : Fin 6) : ℚ := ∑ j : Fin 6, radialQ i j * b j",
        "  let r0 := radialNodes 0",
        "  let r1 := radialNodes 1",
        "  let r2 := radialNodes 2",
        "  let e1 := r0 + r1 + r2",
        "  let e2 := r0 * r1 + r0 * r2 + r1 * r2",
        "  let e3 := r0 * r1 * r2",
        "  let c5 := qb 5",
        "  fun k => match k with",
        "  | ⟨0, _⟩ => 10 * c5 * e3 ^ 2 - (∑ j : Fin 5, qb j.castSucc * radialMeans j) + a * (9 / 10)",
        "  | ⟨1, _⟩ => qb 0 - 20 * c5 * e2 * e3 - a",
        "  | ⟨2, _⟩ => qb 1 + 10 * c5 * (e2 ^ 2 + 2 * e1 * e3)",
        "  | ⟨3, _⟩ => qb 2 - 20 * c5 * (e1 * e2 + e3)",
        "  | ⟨4, _⟩ => qb 3 + 10 * c5 * (e1 ^ 2 + 2 * e2)",
        "  | ⟨5, _⟩ => qb 4 - 20 * c5 * e1",
        "  | ⟨6, _⟩ => 10 * c5",
        "",
        "def dualPenalty (b : Fin 6 → ℚ) : ℚ :=",
        "  (∑ i : Fin 6, ∑ j : Fin 6, b i * radialQ i j * b j) / 4",
        "",
        "private lemma evalPoly6_dualPoly_aux (qb : Fin 6 → ℝ) (m : Fin 5 → ℝ) (r0 r1 r2 a u : ℝ) :",
        "    let e1 := r0 + r1 + r2",
        "    let e2 := r0 * r1 + r0 * r2 + r1 * r2",
        "    let e3 := r0 * r1 * r2",
        "    let c5 := qb 5",
        "    (10 * c5 * e3 ^ 2 - (m 0 * qb 0 + m 1 * qb 1 + m 2 * qb 2 + m 3 * qb 3 + m 4 * qb 4) + a * (9 / 10)) +",
        "    (qb 0 - 20 * c5 * e2 * e3 - a) * u +",
        "    (qb 1 + 10 * c5 * (e2 ^ 2 + 2 * e1 * e3)) * u ^ 2 +",
        "    (qb 2 - 20 * c5 * (e1 * e2 + e3)) * u ^ 3 +",
        "    (qb 3 + 10 * c5 * (e1 ^ 2 + 2 * e2)) * u ^ 4 +",
        "    (qb 4 - 20 * c5 * e1) * u ^ 5 +",
        "    (10 * c5) * u ^ 6 =",
        "    qb 0 * (u - m 0) + qb 1 * (u ^ 2 - m 1) + qb 2 * (u ^ 3 - m 2) +",
        "    qb 3 * (u ^ 4 - m 3) + qb 4 * (u ^ 5 - m 4) +",
        "    qb 5 * (10 * ((u - r0) * (u - r1) * (u - r2)) ^ 2) + a * (9 / 10 - u) := by",
        "  dsimp only",
        "  ring",
        "",
        "private lemma evalPoly6_dualPoly (b : Fin 6 → ℚ) (a : ℚ) (u : ℝ) :",
        "    evalPoly6 (fun k => (dualPoly b a k : ℝ)) u =",
        "      (fun i => (b i : ℝ)) ⬝ᵥ (radialQMat *ᵥ radialFeatures u) + (a : ℝ) * (9 / 10 - u) := by",
        "  have hsym (i j : Fin 6) : (radialQ i j : ℝ) = (radialQ j i : ℝ) := by exact_mod_cast radialQ_sym i j",
        "  have hdot : (fun i => (b i : ℝ)) ⬝ᵥ (radialQMat *ᵥ radialFeatures u) =",
        "      ∑ i : Fin 6, (∑ j : Fin 6, (radialQ i j : ℝ) * (b j : ℝ)) * radialFeatures u i := by",
        "    simp only [dotProduct, Matrix.mulVec, radialQMat, Finset.mul_sum, Finset.sum_mul]",
        "    rw [Finset.sum_comm]",
        "    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_",
        "    rw [hsym i j]; ring",
        "  rw [hdot]",
        "  let qbR : Fin 6 → ℝ := fun i => ((∑ j : Fin 6, radialQ i j * b j : ℚ) : ℝ)",
        "  have hqb (i : Fin 6) : (∑ j : Fin 6, (radialQ i j : ℝ) * (b j : ℝ)) = qbR i := by",
        "    simp only [qbR, Rat.cast_sum, Rat.cast_mul]",
        "  simp_rw [hqb]",
        "  have haux := evalPoly6_dualPoly_aux qbR (fun j => (radialMeans j : ℝ))",
        "    (radialNodes 0 : ℝ) (radialNodes 1 : ℝ) (radialNodes 2 : ℝ) (a : ℝ) u",
        "  rw [evalPoly6, Fin.sum_univ_seven, Fin.sum_univ_six]",
        "  have hsum5 : ((∑ j : Fin 5, (∑ k : Fin 6, radialQ j.castSucc k * b k) * radialMeans j : ℚ) : ℝ) =",
        "      (radialMeans 0 : ℝ) * qbR 0 + (radialMeans 1 : ℝ) * qbR 1 + (radialMeans 2 : ℝ) * qbR 2 +",
        "      (radialMeans 3 : ℝ) * qbR 3 + (radialMeans 4 : ℝ) * qbR 4 := by",
        "    rw [Fin.sum_univ_five]",
        "    simp only [qbR, Fin.castSucc_zero, Fin.castSucc_one,",
        "      show (Fin.castSucc (2 : Fin 5) : Fin 6) = 2 from rfl,",
        "      show (Fin.castSucc (3 : Fin 5) : Fin 6) = 3 from rfl,",
        "      show (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 from rfl,",
        "      Rat.cast_add, Rat.cast_mul]",
        "    ring",
        "  simp only [dualPoly, radialFeatures, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,",
        "    mul_one, Fin.isValue, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,",
        "    Rat.cast_ofNat]",
        "  change _ = qbR 0 * _ + qbR 1 * _ + qbR 2 * _ + qbR 3 * _ + qbR 4 * _ + qbR 5 * _ + _",
        "  rw [hsum5]",
        "  simpa only [qbR, mul_comm] using haux",
        "",
        "/-- **Radial Gram Dual Lower Bound**: for every `b : Fin 6 → ℚ`, `a : ℚ`, and mass-9",
        "    vector `u : Fin 10 → ℝ`, the quadratic radial Gram energy dominates the sum of",
        "    `dualPoly b a (u i)` minus `dualPenalty b`. -/",
        "theorem radialGramEnergy_ge_dual (b : Fin 6 → ℚ) (a : ℚ) {u : Fin 10 → ℝ}",
        "    (hmass : ∑ i : Fin 10, u i = 9) :",
        "    (∑ i : Fin 10, evalPoly6 (fun k => (dualPoly b a k : ℝ)) (u i)) - (dualPenalty b : ℝ) ≤",
        "      radialGramEnergy u := by",
        "  let s : Fin 6 → ℝ := fun k => ∑ i : Fin 10, radialFeatures (u i) k",
        "  let bv : Fin 6 → ℝ := fun k => (b k : ℝ)",
        "  let w : Fin 6 → ℝ := s - (1 / 2 : ℝ) • bv",
        "  have hnn : 0 ≤ w ⬝ᵥ (radialQMat *ᵥ w) := radialQMat_posDef.posSemidef.dotProduct_mulVec_nonneg w",
        "  have hsym : ∀ i j : Fin 6, radialQMat j i = radialQMat i j := fun i j => by",
        "    simp [radialQMat, radialQ_sym j i]",
        "  have hquad : w ⬝ᵥ (radialQMat *ᵥ w) =",
        "      s ⬝ᵥ (radialQMat *ᵥ s) - bv ⬝ᵥ (radialQMat *ᵥ s) + (dualPenalty b : ℝ) := by",
        "    have hbQb : (dualPenalty b : ℝ) = (bv ⬝ᵥ (radialQMat *ᵥ bv)) / 4 := by",
        "      simp only [dualPenalty, dotProduct, Matrix.mulVec, radialQMat, bv, Finset.mul_sum,",
        "        Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat]",
        "      congr 1",
        "      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring",
        "    rw [hbQb]",
        "    have hsym_bilin : s ⬝ᵥ (radialQMat *ᵥ bv) = bv ⬝ᵥ (radialQMat *ᵥ s) := by",
        "      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]",
        "      rw [Finset.sum_comm]",
        "      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_",
        "      rw [hsym j i]; ring",
        "    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,",
        "      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_bilin]",
        "    ring",
        "  have hlin : (∑ i : Fin 10, evalPoly6 (fun k => (dualPoly b a k : ℝ)) (u i)) =",
        "      bv ⬝ᵥ (radialQMat *ᵥ s) := by",
        "    simp_rw [evalPoly6_dualPoly b a]",
        "    rw [Finset.sum_add_distrib]",
        "    have hmass0 : ∑ i : Fin 10, (a : ℝ) * (9 / 10 - u i) = 0 := by",
        "      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,",
        "        Fintype.card_fin, nsmul_eq_mul, hmass]",
        "      ring",
        "    rw [hmass0, add_zero]",
        "    simp only [dotProduct, Matrix.mulVec, s, bv, Finset.mul_sum]",
        "    rw [Finset.sum_comm]",
        "    refine Finset.sum_congr rfl fun k _ => ?_",
        "    rw [Finset.sum_comm]",
        "  change _ ≤ s ⬝ᵥ (radialQMat *ᵥ s)",
        "  linarith",
        "",
        "/-! ### Allowed three radial band supersets from `ten-point-ward-radii` -/",
        "",
        "def inTenWardBands (u : ℝ) : Prop :=",
        "  u ∈ Set.Icc (0 : ℝ) (3 / 10) ∨ u ∈ Set.Icc (41 / 60 : ℝ) (71 / 50) ∨",
        "    u ∈ Set.Icc (149 / 100 : ℝ) (1539 / 1000)",
        "",
        "/-- Mass `∑ u_i = 9` on the allowed radial bands immediately excludes inner counts `6..10`. -/",
        "theorem ten_inner_population_le_five {u : Fin 10 → ℝ}",
        "    (hu : ∀ i, inTenWardBands (u i)) (hmass : ∑ i, u i = 9) :",
        "    (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card ≤ 5 := by",
        "  classical",
        "  let k := (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card",
        "  let ind (i : Fin 10) : ℝ := if u i ≤ 3 / 10 then 1 else 0",
        "  have hcnt : ∑ i : Fin 10, ind i = (k : ℝ) := by simp [ind, k]",
        "  have hub : ∑ i : Fin 10, u i ≤ (3 / 10 : ℝ) * (k : ℝ) + (1539 / 1000 : ℝ) * (10 - (k : ℝ)) := by",
        "    have hpt (i : Fin 10) : u i ≤ (3 / 10 : ℝ) * ind i + (1539 / 1000 : ℝ) * (1 - ind i) := by",
        "      rcases hu i with h0 | h1 | h2",
        "      · simp only [ind, if_pos h0.2]; linarith [h0.2]",
        "      · have hn : ¬ u i ≤ 3 / 10 := by linarith [h1.1]",
        "        simp only [ind, if_neg hn]; linarith [h1.2]",
        "      · have hn : ¬ u i ≤ 3 / 10 := by linarith [h2.1]",
        "        simp only [ind, if_neg hn]; linarith [h2.2]",
        "    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i",
        "    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcnt,",
        "      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs",
        "    linarith",
        "  by_contra hgt",
        "  have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 6 ≤ k by omega)",
        "  linarith",
        "",
        "/-! ### Dual polynomial certificates excluding `m ∈ {0, 1, 4, 5}` (`ten-point-ward-population`) -/",
        "",
    ]

    for m, b_vec, a_val, p_approx, f_in, f_out, k_in, k_out1, k_out2 in pop_certs:
        lines.extend([
            f"private def bVec_{m} : Fin 6 → ℚ := {rat_vec(b_vec)}",
            f"private def aVal_{m} : ℚ := {rat_lit(a_val)}",
            f"private def pApprox_{m} : Fin 7 → ℚ := {rat_vec(p_approx)}",
            f"private def fIn_{m} : ℚ := {rat_lit(f_in)}",
            f"private def fOut_{m} : ℚ := {rat_lit(f_out)}",
            f"private theorem pClose_{m} : ∀ k : Fin 7, |dualPoly bVec_{m} aVal_{m} k - pApprox_{m} k| ≤ 1 / 2 ^ 30 := by decide +kernel",
            f"private theorem lower_gt_{m} : (27003 / 1000000 : ℚ) < {m} * fIn_{m} + {10 - m} * fOut_{m} - dualPenalty bVec_{m} := by decide +kernel",
        ])
        if m > 0:
            lines.append(f"private theorem cov_in_{m} : coverGe6 pApprox_{m} (fIn_{m} + 1 / 2 ^ 20) 0 (3 / 10) {rat_list(k_in[1:-1])} = true := by decide +kernel")
        lines.append(f"private theorem cov_out1_{m} : coverGe6 pApprox_{m} (fOut_{m} + 1 / 2 ^ 20) (41 / 60) (71 / 50) {rat_list(k_out1[1:-1])} = true := by decide +kernel")
        lines.append(f"private theorem cov_out2_{m} : coverGe6 pApprox_{m} (fOut_{m} + 1 / 2 ^ 20) (149 / 100) (1539 / 1000) {rat_list(k_out2[1:-1])} = true := by decide +kernel")
        lines.append("")

    lines.extend([
        "private lemma dualPoly_ge_of_approx_cover {b : Fin 6 → ℚ} {a : ℚ} {q : Fin 7 → ℚ}",
        "    {floor lo hi : ℚ} {mids : List ℚ}",
        "    (hclose : ∀ k : Fin 7, |dualPoly b a k - q k| ≤ 1 / 2 ^ 30)",
        "    (hcov : coverGe6 q (floor + 1 / 2 ^ 20) lo hi mids = true)",
        "    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :",
        "    (floor : ℝ) ≤ evalPoly6 (fun k => (dualPoly b a k : ℝ)) x := by",
        "  have h1 := coverGe6_sound mids lo hi hcov x hlo hhi",
        "  have h2 := evalPoly6_close hclose hx0 hx2",
        "  push_cast at h1",
        "  linarith",
        "",
        "private lemma exclude_count_of_dual {u : Fin 10 → ℝ} (m : ℕ)",
        "    (hu : ∀ i, inTenWardBands (u i)) (hmass : ∑ i, u i = 9)",
        "    (hbud : radialGramEnergy u < 27003 / 1000000)",
        "    (b : Fin 6 → ℚ) (a fIn fOut : ℚ)",
        "    (hin : m ≠ 0 → ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 10 → (fIn : ℝ) ≤ evalPoly6 (fun k => (dualPoly b a k : ℝ)) x)",
        "    (ho1 : ∀ x : ℝ, 41 / 60 ≤ x → x ≤ 71 / 50 → (fOut : ℝ) ≤ evalPoly6 (fun k => (dualPoly b a k : ℝ)) x)",
        "    (ho2 : ∀ x : ℝ, 149 / 100 ≤ x → x ≤ 1539 / 1000 → (fOut : ℝ) ≤ evalPoly6 (fun k => (dualPoly b a k : ℝ)) x)",
        "    (hlow : (27003 / 1000000 : ℚ) < (m : ℚ) * fIn + ((10 - m : ℕ) : ℚ) * fOut - dualPenalty b)",
        "    (hm_le : m ≤ 10)",
        "    (hcard : (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card = m) : False := by",
        "  classical",
        "  have hge := radialGramEnergy_ge_dual b a hmass",
        "  let ind (i : Fin 10) : ℝ := if u i ≤ 3 / 10 then 1 else 0",
        "  have hcnt : ∑ i : Fin 10, ind i = (m : ℝ) := by simp [ind, hcard]",
        "  have hpt (i : Fin 10) : (fIn : ℝ) * ind i + (fOut : ℝ) * (1 - ind i) ≤",
        "      evalPoly6 (fun k => (dualPoly b a k : ℝ)) (u i) := by",
        "    rcases hu i with h0 | h1 | h2",
        "    · have hm0 : m ≠ 0 := by",
        "        intro hzero",
        "        have hmem : i ∈ Finset.univ.filter (fun j : Fin 10 => u j ≤ 3 / 10) := by simp [h0.2]",
        "        have hpos : 0 < (Finset.univ.filter (fun j : Fin 10 => u j ≤ 3 / 10)).card := Finset.card_pos.mpr ⟨i, hmem⟩",
        "        omega",
        "      simp only [ind, if_pos h0.2, mul_one, sub_self, mul_zero, add_zero]",
        "      exact hin hm0 (u i) h0.1 h0.2",
        "    · have hn : ¬ u i ≤ 3 / 10 := by linarith [h1.1]",
        "      simp only [ind, if_neg hn, mul_zero, sub_zero, mul_one, zero_add]",
        "      exact ho1 (u i) h1.1 h1.2",
        "    · have hn : ¬ u i ≤ 3 / 10 := by linarith [h2.1]",
        "      simp only [ind, if_neg hn, mul_zero, sub_zero, mul_one, zero_add]",
        "      exact ho2 (u i) h2.1 h2.2",
        "  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i",
        "  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcnt,",
        "    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hsum",
        "  have hlow' : (27003 / 1000000 : ℝ) < (m : ℝ) * (fIn : ℝ) + ((10 - m : ℕ) : ℝ) * (fOut : ℝ) - (dualPenalty b : ℝ) := by",
        "    have h := (Rat.cast_lt (K := ℝ)).mpr hlow",
        "    push_cast at h; exact h",
        "  have hsub : ((10 - m : ℕ) : ℝ) = 10 - (m : ℝ) := by",
        "    rw [Nat.cast_sub hm_le]; norm_num",
        "  rw [hsub] at hlow'",
        "  linarith",
        "",
        "/-- **Ten-Point Ward Population Theorem** (`ten-point-ward-population`): given the allowed",
        "    radial bands and radial Gram energy budget `< 27003/1000000`, every mass-9 configuration",
        "    must have either `2` or `3` points in the inner band `[0, 3/10]`. -/",
        "theorem ten_inner_population_in_two_three {u : Fin 10 → ℝ}",
        "    (hu : ∀ i, inTenWardBands (u i)) (hmass : ∑ i, u i = 9)",
        "    (hbud : radialGramEnergy u < 27003 / 1000000) :",
        "    (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card = 2 ∨",
        "      (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card = 3 := by",
        "  classical",
        "  have hle5 := ten_inner_population_le_five hu hmass",
        "  set k := (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card with hk_def",
        "  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega",
        "  rcases hcases with hk | hk | hk | hk | hk | hk",
        "  · exact (exclude_count_of_dual 0 hu hmass hbud bVec_0 aVal_0 fIn_0 fOut_0",
        "      (fun h => absurd rfl h)",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_0 cov_out1_0 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_0 cov_out2_0 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (by simpa using lower_gt_0) (by decide) hk).elim",
        "  · exact (exclude_count_of_dual 1 hu hmass hbud bVec_1 aVal_1 fIn_1 fOut_1",
        "      (fun _ x h1 h2 => dualPoly_ge_of_approx_cover pClose_1 cov_in_1 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_1 cov_out1_1 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_1 cov_out2_1 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (by simpa using lower_gt_1) (by decide) hk).elim",
        "  · exact Or.inl hk",
        "  · exact Or.inr hk",
        "  · exact (exclude_count_of_dual 4 hu hmass hbud bVec_4 aVal_4 fIn_4 fOut_4",
        "      (fun _ x h1 h2 => dualPoly_ge_of_approx_cover pClose_4 cov_in_4 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_4 cov_out1_4 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_4 cov_out2_4 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (by simpa using lower_gt_4) (by decide) hk).elim",
        "  · exact (exclude_count_of_dual 5 hu hmass hbud bVec_5 aVal_5 fIn_5 fOut_5",
        "      (fun _ x h1 h2 => dualPoly_ge_of_approx_cover pClose_5 cov_in_5 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_5 cov_out1_5 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (fun x h1 h2 => dualPoly_ge_of_approx_cover pClose_5 cov_out2_5 (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith))",
        "      (by simpa using lower_gt_5) (by decide) hk).elim",
        "",
        "/-! ### Exact `m = 3` exclusion certificate (`ten-point-ward-inner-count/verify_radial.py`) -/",
        "",
        f"private def bVec_3 : Fin 6 → ℚ := {rat_vec(vr.B3)}",
        f"private def aVal_3 : ℚ := {rat_lit(vr.A3)}",
        f"private def pApprox_3 : Fin 7 → ℚ := {rat_vec(p3_approx)}",
        "private def shiftPoly6 (c : Fin 7 → ℚ) (intercept slope : ℚ) (k : Fin 7) : ℚ :=",
        "  if k = 0 then c 0 + intercept else if k = 1 then c 1 + slope else c k",
        "",
        "private lemma evalPoly6_shiftPoly6 (c : Fin 7 → ℚ) (intercept slope : ℚ) (u : ℝ) :",
        "    evalPoly6 (fun k => (shiftPoly6 c intercept slope k : ℝ)) u =",
        "      evalPoly6 (fun k => (c k : ℝ)) u + (intercept : ℝ) + (slope : ℝ) * u := by",
        "  simp only [evalPoly6, Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two,",
        "    shiftPoly6, pow_zero, pow_one, mul_one, Rat.cast_add, Fin.isValue,",
        "    ite_true, ite_false, show (1 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 0 by decide,",
        "    show (2 : Fin 7) ≠ 1 by decide, show (3 : Fin 7) ≠ 0 by decide, show (3 : Fin 7) ≠ 1 by decide,",
        "    show (4 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 0 by decide,",
        "    show (5 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 1 by decide]",
        "  ring",
        "",
        "private def p3BaseApprox : Fin 7 → ℚ := shiftPoly6 pApprox_3 (-(27 / 10000)) 0",
        f"private def p3RowApprox : Fin 7 → ℚ := shiftPoly6 pApprox_3 {rat_lit(row_int)} {rat_lit(row_slope)}",
        "private theorem pClose_3 : ∀ k : Fin 7, |dualPoly bVec_3 aVal_3 k - pApprox_3 k| ≤ 1 / 2 ^ 30 := by decide +kernel",
        f"private theorem lower_gt_3 : (2 / 1000000 : ℚ) < 3 * {rat_lit(in3_floor)} + 7 * {rat_lit(out3_floor)} - dualPenalty bVec_3 := by decide +kernel",
        f"private theorem cov_in_lo_3 : coverGe6 p3BaseApprox ({rat_lit(in3_floor)} + 1 / 2 ^ 20) 0 {rat_lit(lo_cut)} {rat_list(k3_in_lo[1:-1])} = true := by decide +kernel",
        f"private theorem cov_in_hi_3 : coverGe6 p3RowApprox ({rat_lit(in3_floor)} + 1 / 2 ^ 20) {rat_lit(lo_cut)} (3 / 10) {rat_list(k3_in_hi[1:-1])} = true := by decide +kernel",
        f"private theorem cov_out1_3 : coverGe6 p3BaseApprox ({rat_lit(out3_floor)} + 1 / 2 ^ 20) (41 / 60) (71 / 50) {rat_list(k3_out1[1:-1])} = true := by decide +kernel",
        f"private theorem cov_out2_3 : coverGe6 p3BaseApprox ({rat_lit(out3_floor)} + 1 / 2 ^ 20) (149 / 100) (1539 / 1000) {rat_list(k3_out2[1:-1])} = true := by decide +kernel",
        "",
        "/-- **Ten-Point Exact Inner Population Theorem** (`ten-point-ward-inner-count`): combining",
        "    the radial Gram energy + row excess budget `≤ 2 × 10⁻⁶`, the global Ward slack floor",
        "    `rowExcess i ≥ -27/10000`, and the linear row floor `-867/50000 + u/10` on `[183/1250, 3/10]`",
        "    forces **exact inner population = 2** (and **outer population = 8**). -/",
        "theorem ten_inner_population_eq_two {u rowExcess : Fin 10 → ℝ}",
        "    (hu : ∀ i, inTenWardBands (u i)) (hmass : ∑ i, u i = 9)",
        "    (hgap : radialGramEnergy u + ∑ i : Fin 10, rowExcess i ≤ 2 / 1000000)",
        "    (hslack : ∀ i : Fin 10, -(27 / 10000 : ℝ) ≤ rowExcess i)",
        "    (hrow : ∀ i : Fin 10, 183 / 1250 ≤ u i → u i ≤ 3 / 10 →",
        "      -(867 / 50000 : ℝ) + (1 / 10 : ℝ) * u i ≤ rowExcess i) :",
        "    (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card = 2 ∧",
        "      (Finset.univ.filter fun i : Fin 10 => 3 / 10 < u i).card = 8 := by",
        "  classical",
        "  have hrow_sum : -(27 / 1000 : ℝ) ≤ ∑ i : Fin 10, rowExcess i := by",
        "    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hslack i",
        "    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs",
        "    linarith",
        "  have hbud : radialGramEnergy u < 27003 / 1000000 := by linarith",
        "  have h23 := ten_inner_population_in_two_three hu hmass hbud",
        "  have hne3 : (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card ≠ 3 := by",
        "    intro hk3",
        "    have hge := radialGramEnergy_ge_dual bVec_3 aVal_3 hmass",
        "    let ind (i : Fin 10) : ℝ := if u i ≤ 3 / 10 then 1 else 0",
        "    have hcnt : ∑ i : Fin 10, ind i = 3 := by simp [ind, hk3]",
        "    have hpt (i : Fin 10) : (29 / 1000 : ℝ) * ind i + (-(61 / 5000 : ℝ)) * (1 - ind i) ≤",
        "        evalPoly6 (fun k => (dualPoly bVec_3 aVal_3 k : ℝ)) (u i) + rowExcess i := by",
        "      rcases hu i with h0 | h1 | h2",
        "      · simp only [ind, if_pos h0.2, mul_one, sub_self, mul_zero, add_zero]",
        "        have hcl := evalPoly6_close pClose_3 h0.1 (by linarith [h0.2])",
        "        rcases le_total (u i) (183 / 1250 : ℝ) with hlo | hhi",
        "        · have hc := coverGe6_sound _ _ _ cov_in_lo_3 (u i) (by push_cast; linarith [h0.1]) (by push_cast; linarith)",
        "          simp only [p3BaseApprox, evalPoly6_shiftPoly6, Rat.cast_add, Rat.cast_neg, Rat.cast_div,",
        "            Rat.cast_pow, Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero] at hc",
        "          linarith [hslack i]",
        "        · have hc := coverGe6_sound _ _ _ cov_in_hi_3 (u i) (by push_cast; linarith) (by push_cast; linarith [h0.2])",
        "          simp only [p3RowApprox, evalPoly6_shiftPoly6, Rat.cast_add, Rat.cast_neg, Rat.cast_div,",
        "            Rat.cast_pow, Rat.cast_ofNat] at hc",
        "          linarith [hrow i hhi h0.2]",
        "      · have hn : ¬ u i ≤ 3 / 10 := by linarith [h1.1]",
        "        simp only [ind, if_neg hn, mul_zero, sub_zero, mul_one, zero_add]",
        "        have hcl := evalPoly6_close pClose_3 (by linarith [h1.1]) (by linarith [h1.2])",
        "        have hc := coverGe6_sound _ _ _ cov_out1_3 (u i) (by push_cast; linarith [h1.1]) (by push_cast; linarith [h1.2])",
        "        simp only [p3BaseApprox, evalPoly6_shiftPoly6, Rat.cast_add, Rat.cast_neg, Rat.cast_div,",
        "          Rat.cast_pow, Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero] at hc",
        "        linarith [hslack i]",
        "      · have hn : ¬ u i ≤ 3 / 10 := by linarith [h2.1]",
        "        simp only [ind, if_neg hn, mul_zero, sub_zero, mul_one, zero_add]",
        "        have hcl := evalPoly6_close pClose_3 (by linarith [h2.1]) (by linarith [h2.2])",
        "        have hc := coverGe6_sound _ _ _ cov_out2_3 (u i) (by push_cast; linarith [h2.1]) (by push_cast; linarith [h2.2])",
        "        simp only [p3BaseApprox, evalPoly6_shiftPoly6, Rat.cast_add, Rat.cast_neg, Rat.cast_div,",
        "          Rat.cast_pow, Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero] at hc",
        "        linarith [hslack i]",
        "    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i",
        "    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcnt,",
        "      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum",
        "    have hlow3 : (2 / 1000000 : ℝ) < 3 * (29 / 1000 : ℝ) + 7 * (-(61 / 5000 : ℝ)) - (dualPenalty bVec_3 : ℝ) := by",
        "      have h := (Rat.cast_lt (K := ℝ)).mpr lower_gt_3",
        "      push_cast at h; linarith",
        "    linarith",
        "  have hk2 : (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card = 2 := by",
        "    rcases h23 with h2 | h3",
        "    · exact h2",
        "    · exact absurd h3 hne3",
        "  refine ⟨hk2, ?_⟩",
        "  have hcomp : (Finset.univ.filter fun i : Fin 10 => u i ≤ 3 / 10).card +",
        "      (Finset.univ.filter fun i : Fin 10 => ¬ u i ≤ 3 / 10).card = 10 := by",
        "    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10))) (p := fun i => u i ≤ 3 / 10)",
        "  have hfilt : (Finset.univ.filter fun i : Fin 10 => 3 / 10 < u i) =",
        "      Finset.univ.filter fun i : Fin 10 => ¬ u i ≤ 3 / 10 := by",
        "    ext i; simp [not_le]",
        "  rw [hfilt]; omega",
        "",
        "end TenRadial",
        "end Mordell",
    ])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    out_path = Path(__file__).resolve().parents[1] / "Mordell/TenRadial.lean"
    out_path.write_text(emit_ten_radial(), encoding="utf-8", newline="\n")
    print("Wrote Mordell/TenRadial.lean")
