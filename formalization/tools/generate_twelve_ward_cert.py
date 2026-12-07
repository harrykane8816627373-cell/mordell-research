"""Generate Mordell/TwelveWardCert.lean certifying all 12 Gram blocks of
studies/twelve-point-ward-upper/kernel.json and the exact 4x4 radial dual
certificate from studies/twelve-point-ward-radii/jacobian_radial_solve.json,
bridging directly to TwelveRadial.twelve_inner_population_of_radial_budget."""

from fractions import Fraction as Q
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WARD_KERNEL = ROOT / "studies" / "twelve-point-ward-upper" / "kernel.json"
RADIAL_SOLVE = ROOT / "studies" / "twelve-point-ward-radii" / "jacobian_radial_solve.json"
OUT = ROOT / "formalization" / "Mordell" / "TwelveWardCert.lean"

ENDPOINT_BITS = 32


def hx(s: str) -> Q:
    return Q.from_float(float.fromhex(s))


def lean_q(q: Q) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"(({q.numerator} : ℚ) / {q.denominator})"


def build_dyadic_gram_cert(mat: list[list[Q]]) -> tuple[int, int, int, list[list[int]], list[list[int]], list[list[int]]]:
    """Build a fast `gramFromDyadic endpointBits basisBits radius lower upper basis`
    enclosing `mat` that passes `GramCertificate.accepted` with minimal bit widths."""
    m = len(mat)
    A = [[float(x) for x in row] for row in mat]
    # Cholesky A = L L^T
    L = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1):
            s = A[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                assert s > 0, f"Not PD at {i}"
                L[i][i] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    # Solve L^T X = diag(L)
    X = [[0.0] * m for _ in range(m)]
    for col in range(m):
        X[col][col] = 1.0
        for row in range(col - 1, -1, -1):
            X[row][col] = -sum(L[k][row] * X[k][col] for k in range(row + 1, col + 1)) / L[row][row]

    ep_scale = 1 << ENDPOINT_BITS
    lo_int = [[0] * m for _ in range(m)]
    hi_int = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            v = mat[i][j] * ep_scale
            lo = math.floor(v)
            hi = math.ceil(v)
            lo_int[i][j] = lo
            hi_int[i][j] = hi
            assert Q(lo, ep_scale) <= mat[i][j] <= Q(hi, ep_scale)

    # Check GramCertificate.rowOK exact condition (radius = 1 / 2^ENDPOINT_BITS) for minimal basisBits in [14..28]
    mid_q = [[Q(lo_int[i][j] + hi_int[i][j], 2 * ep_scale) for j in range(m)] for i in range(m)]
    r_q = Q(1, ep_scale)
    for basis_bits in range(14, 29, 2):
        b_scale = 1 << basis_bits
        P_int = [[0] * m for _ in range(m)]
        P_q = [[Q(0)] * m for _ in range(m)]
        for i in range(m):
            P_int[i][i] = b_scale
            P_q[i][i] = Q(1)
            for j in range(i + 1, m):
                v = round(X[i][j] * b_scale)
                P_int[i][j] = v
                P_q[i][j] = Q(v, b_scale)
        col_sums = [sum(abs(P_q[k][i]) for k in range(m)) for i in range(m)]
        tot_col = sum(col_sums)
        ok = True
        for i in range(m):
            diag_c = Q(0)
            off_c = Q(0)
            for j in range(m):
                c = sum(P_q[a][i] * mid_q[a][b] * P_q[b][j] for a in range(m) for b in range(m))
                if i == j:
                    diag_c = c
                else:
                    off_c += abs(c)
            if not (off_c + r_q * col_sums[i] * tot_col < diag_c):
                ok = False
                break
        if ok:
            return ENDPOINT_BITS, basis_bits, 1, lo_int, hi_int, P_int
    raise RuntimeError("Could not find passing dyadic GramCertificate")


def fmt_int_mat(mat: list[list[int]], indent: str = "  ") -> str:
    return "![\n" + ",\n".join(indent + "![" + ", ".join(str(x) for x in r) + "]" for r in mat) + "]"


def fmt_q_mat(mat: list[list[Q]], indent: str = "  ") -> str:
    return "![\n" + ",\n".join(indent + "![" + ", ".join(lean_q(x) for x in r) + "]" for r in mat) + "]"


def main() -> None:
    wk = json.loads(WARD_KERNEL.read_text(encoding="utf-8"))
    js = json.loads(RADIAL_SOLVE.read_text(encoding="utf-8"))

    blocks = [[[hx(x) for x in row] for row in blk] for blk in wk["Q_blocks"]]
    dims = [len(blk) for blk in blocks]
    assert dims == [5, 5, 5, 4, 5, 5, 4, 5, 5, 4, 5, 5]

    means = [hx(s) for s in wk["radial_moment_centers"]]
    assert len(means) == 4
    assert 4 * means[1] - means[2] == Q(13118335840468817, 4503599627370496)

    y = [Q(int(e["num"]), int(e["den"])) for e in js["output"]["solution"]]
    assert len(y) == 4
    Q0 = blocks[0]
    sub = [row[1:] for row in Q0[1:]]
    c = [Q(-4), Q(1), Q(0), Q(0)]
    assert [sum(a * b for a, b in zip(row, y)) for row in sub] == c
    dual_norm_sq = sum(a * b for a, b in zip(c, y))
    first_err = abs((11 - 12 * means[0]) * sum(a * b for a, b in zip(Q0[0][1:], y)))
    assert 0 < dual_norm_sq < 20
    assert first_err < Q(1, 10000)

    certs = [build_dyadic_gram_cert(blk) for blk in blocks]
    print("Dyadic GramCert basis_bits per block:", [ct[1] for ct in certs])

    # Common integer denominators for Q0 and y so Lean verifies Q_sub * y = c in pure ℤ!
    q0_den = math.lcm(*(x.denominator for row in Q0 for x in row))
    y_den = math.lcm(*(v.denominator for v in y))
    q0_int = [[int(x * q0_den) for x in row] for row in Q0]
    y_int = [int(v * y_den) for v in y]
    for i in range(4):
        assert sum(q0_int[i + 1][j + 1] * y_int[j] for j in range(4)) == int(c[i]) * q0_den * y_den

    lines: list[str] = []
    lines.append("import Mordell.GramCertificate")
    lines.append("import Mordell.TwelveRadial")
    lines.append("")
    lines.append("/-! Kernel-checked certification of all 12 positive-definite Gram blocks in")
    lines.append("    `studies/twelve-point-ward-upper/kernel.json` and the exact 4×4 dual radial")
    lines.append("    solve from `studies/twelve-point-ward-radii/jacobian_radial_solve.json`,")
    lines.append("    closing the bridge from the twelve-point Ward radial Gram energy budget")
    lines.append("    directly to `TwelveRadial.twelve_inner_population_of_radial_budget` (`card = 3`).")
    lines.append("    Generated by `tools/generate_twelve_ward_cert.py`. -/")
    lines.append("")
    lines.append("open scoped BigOperators Matrix")
    lines.append("")
    lines.append("namespace Mordell")
    lines.append("namespace TwelveWardCert")
    lines.append("")
    lines.append("/-- Block dimensions `[5, 5, 5, 4, 5, 5, 4, 5, 5, 4, 5, 5]` of the twelve-point Ward kernel. -/")
    lines.append("def wardDim (k : Fin 12) : ℕ := (![5, 5, 5, 4, 5, 5, 4, 5, 5, 4, 5, 5] : Fin 12 → ℕ) k")
    lines.append("")

    for idx, (blk, (ep_bits, b_bits, rad, lo_int, hi_int, P_int)) in enumerate(zip(blocks, certs)):
        m = len(blk)
        lines.append(f"def wardQRat_{idx} : Fin {m} → Fin {m} → ℚ :=")
        lines.append(fmt_q_mat(blk))
        lines.append("")
        lines.append(f"def wardCert_{idx} : GramCertificate {m} := gramFromDyadic {ep_bits} {b_bits} {rad}")
        lines.append(fmt_int_mat(lo_int))
        lines.append(fmt_int_mat(hi_int))
        lines.append(fmt_int_mat(P_int))
        lines.append("")
        lines.append(f"private theorem wardCert_{idx}_widths : wardCert_{idx}.widthsOK := by decide +kernel")
        lines.append(f"private theorem wardCert_{idx}_rows (i : Fin {m}) : wardCert_{idx}.rowOK i := by")
        lines.append("  fin_cases i <;> decide +kernel")
        lines.append("")
        lines.append(f"private theorem wardQRat_{idx}_sym : ∀ i j, wardQRat_{idx} i j = wardQRat_{idx} j i := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"private theorem wardQRat_{idx}_in_box : ∀ i j,")
        lines.append(f"    wardCert_{idx}.lower i j ≤ wardQRat_{idx} i j ∧ wardQRat_{idx} i j ≤ wardCert_{idx}.upper i j := by")
        lines.append("  decide +kernel")
        lines.append("")

    lines.append("/-- The 12 exact rational Gram matrices of `studies/twelve-point-ward-upper/kernel.json`. -/")
    lines.append("def wardQRat (k : Fin 12) : Fin (wardDim k) → Fin (wardDim k) → ℚ :=")
    lines.append("  match k with")
    for idx in range(12):
        lines.append(f"  | ⟨{idx}, _⟩ => wardQRat_{idx}")
    lines.append("")
    lines.append("/-- Real-valued Gram matrix for harmonic block `k : Fin 12` of the twelve-point Ward kernel. -/")
    lines.append("def wardQMat (k : Fin 12) : Matrix (Fin (wardDim k)) (Fin (wardDim k)) ℝ :=")
    lines.append("  fun i j => (wardQRat k i j : ℝ)")
    lines.append("")
    lines.append("/-- **Twelve-Point Ward Gram Positive Definiteness**: ALL 12 Gram blocks of")
    lines.append("    `studies/twelve-point-ward-upper/kernel.json` are strictly positive definite. -/")
    lines.append("theorem wardQMat_posDef (k : Fin 12) : (wardQMat k).PosDef := by")
    lines.append("  fin_cases k")
    for idx in range(12):
        lines.append(f"  · exact wardCert_{idx}.sound wardCert_{idx}_widths wardCert_{idx}_rows")
        lines.append(f"      (by ext i j; simp [wardQMat, wardQRat, wardQRat_{idx}_sym i j])")
        lines.append(f"      (fun i j => ⟨by simpa [wardQMat, wardQRat] using (Rat.cast_le (K := ℝ)).mpr (wardQRat_{idx}_in_box i j).1,")
        lines.append(f"        by simpa [wardQMat, wardQRat] using (Rat.cast_le (K := ℝ)).mpr (wardQRat_{idx}_in_box i j).2⟩)")
    lines.append("")
    lines.append("/-- Concrete 5×5 radial Gram matrix `Q_0` typed directly over `Fin 5`. -/")
    lines.append("def wardQ0Mat : Matrix (Fin 5) (Fin 5) ℝ := fun i j => (wardQRat_0 i j : ℝ)")
    lines.append("")
    lines.append("theorem wardQ0Mat_posDef : wardQ0Mat.PosDef :=")
    lines.append("  wardCert_0.sound wardCert_0_widths wardCert_0_rows")
    lines.append("    (by ext i j; simp [wardQ0Mat, wardQRat_0_sym i j])")
    lines.append("    (fun i j => ⟨by simpa [wardQ0Mat] using (Rat.cast_le (K := ℝ)).mpr (wardQRat_0_in_box i j).1,")
    lines.append("      by simpa [wardQ0Mat] using (Rat.cast_le (K := ℝ)).mpr (wardQRat_0_in_box i j).2⟩)")
    lines.append("")

    lines.append("/-- The four exact radial moment centers `m_1, m_2, m_3, m_4` from `twelve-point-ward-upper/kernel.json`. -/")
    lines.append("def radialMeanRat : Fin 4 → ℚ :=")
    lines.append("  ![" + ", ".join(lean_q(m) for m in means) + "]")
    lines.append("")
    lines.append("/-- Common integer denominator and scaled integer matrix for `Q_0`. -/")
    lines.append(f"private def q0Den : ℤ := {q0_den}")
    lines.append("private def q0Int : Fin 5 → Fin 5 → ℤ :=")
    lines.append(fmt_int_mat(q0_int))
    lines.append("")
    lines.append("/-- Common integer denominator and scaled integer vector for the 4×4 dual radial solution `y`. -/")
    lines.append(f"private def yDen : ℤ := {y_den}")
    lines.append("private def yInt : Fin 4 → ℤ := ![" + ", ".join(str(v) for v in y_int) + "]")
    lines.append("")
    lines.append("/-- Exact rational solution `y` of the 4×4 radial sub-block `Q_sub *ᵥ y = [-4, 1, 0, 0]`")
    lines.append("    from `studies/twelve-point-ward-radii/jacobian_radial_solve.json`. -/")
    lines.append("def dualSolRat (j : Fin 4) : ℚ := (yInt j : ℚ) / (yDen : ℚ)")
    lines.append("")
    lines.append("/-- Target vector `c = [-4, 1, 0, 0]` selecting `u³ - 4 u²` in the radial basis. -/")
    lines.append("def dualTargetRat : Fin 4 → ℚ := ![-4, 1, 0, 0]")
    lines.append("")
    lines.append("/-- Embedded 5-vector `w = [0, y_0, y_1, y_2, y_3]` in the full 5×5 radial block `Q_0`. -/")
    lines.append("def dualVecRat : Fin 5 → ℚ := Fin.cons 0 dualSolRat")
    lines.append("")
    lines.append("private theorem q0_int_eq (i j : Fin 5) : wardQRat_0 i j = (q0Int i j : ℚ) / (q0Den : ℚ) := by")
    lines.append("  fin_cases i <;> fin_cases j <;> decide +kernel")
    lines.append("")
    lines.append("private theorem dualSol_int_eq (i : Fin 4) :")
    lines.append("    (∑ j : Fin 4, q0Int i.succ j.succ * yInt j) = (![-4, 1, 0, 0] : Fin 4 → ℤ) i * (q0Den * yDen) := by")
    lines.append("  fin_cases i <;> decide +kernel")
    lines.append("")
    lines.append("/-- Exact rational verification that `Q_sub *ᵥ y = [-4, 1, 0, 0]`. -/")
    lines.append("theorem dualSol_eq_target (i : Fin 4) :")
    lines.append("    (∑ j : Fin 4, wardQRat_0 i.succ j.succ * dualSolRat j) = dualTargetRat i := by")
    lines.append("  have hq : (q0Den : ℚ) ≠ 0 := by decide +kernel")
    lines.append("  have hy : (yDen : ℚ) ≠ 0 := by decide +kernel")
    lines.append("  have hint := congrArg (fun z : ℤ => (z : ℚ)) (dualSol_int_eq i)")
    lines.append("  have hcast : (((![-4, 1, 0, 0] : Fin 4 → ℤ) i : ℚ)) = dualTargetRat i := by")
    lines.append("    fin_cases i <;> decide")
    lines.append("  simp only [q0_int_eq, dualSolRat, div_mul_div_comm]")
    lines.append("  simp_rw [div_eq_mul_inv]")
    lines.append("  rw [← Finset.sum_mul, ← div_eq_mul_inv]")
    lines.append("  rw [div_eq_iff (mul_ne_zero hq hy)]")
    lines.append("  simpa [Int.cast_sum, Int.cast_mul, hcast] using hint")
    lines.append("")
    lines.append("private theorem dualNormSq_int_lt : -4 * yInt 0 + yInt 1 < 20 * yDen := by decide +kernel")
    lines.append("")
    lines.append("/-- Exact rational verification of `wᵀ Q_0 w = c · y = -4 y_0 + y_1 < 20`. -/")
    lines.append("theorem dualNormSq_lt_twenty :")
    lines.append("    (∑ i : Fin 5, ∑ j : Fin 5, dualVecRat i * wardQRat_0 i j * dualVecRat j) < 20 := by")
    lines.append("  have hsum : (∑ i : Fin 5, ∑ j : Fin 5, dualVecRat i * wardQRat_0 i j * dualVecRat j) =")
    lines.append("      -4 * dualSolRat 0 + dualSolRat 1 := by")
    lines.append("    rw [Fin.sum_univ_succ]")
    lines.append("    have h0 : dualVecRat 0 = 0 := rfl")
    lines.append("    simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]")
    lines.append("    have hrow (i : Fin 4) : (∑ j : Fin 5, dualVecRat i.succ * wardQRat_0 i.succ j * dualVecRat j) =")
    lines.append("        dualSolRat i * ∑ j : Fin 4, wardQRat_0 i.succ j.succ * dualSolRat j := by")
    lines.append("      rw [Fin.sum_univ_succ, h0, mul_zero, zero_add, Finset.mul_sum]")
    lines.append("      refine Finset.sum_congr rfl fun j _ => ?_")
    lines.append("      simp [dualVecRat, mul_assoc]")
    lines.append("    simp_rw [hrow, dualSol_eq_target, Fin.sum_univ_four]")
    lines.append("    simp [dualTargetRat]; ring")
    lines.append("  rw [hsum]")
    lines.append("  have hypos : (0 : ℚ) < (yDen : ℚ) := by decide +kernel")
    lines.append("  simp only [dualSolRat]")
    lines.append("  rw [show -4 * ((yInt 0 : ℚ) / (yDen : ℚ)) + (yInt 1 : ℚ) / (yDen : ℚ) =")
    lines.append("      ((-4 * yInt 0 + yInt 1 : ℤ) : ℚ) / (yDen : ℚ) by push_cast; ring]")
    lines.append("  rw [div_lt_iff₀ hypos]")
    lines.append("  exact_mod_cast dualNormSq_int_lt")
    lines.append("")
    lines.append("private theorem firstCoordError_int_lt :")
    lines.append("    10000 * |∑ j : Fin 4, q0Int 0 j.succ * yInt j| < 2251799813685248 * (q0Den * yDen) := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("private theorem mass_offset_eq : 11 - 12 * radialMeanRat 0 = 1 / 2251799813685248 := by decide +kernel")
    lines.append("")
    lines.append("/-- Exact rational bound `|(11 - 12 m_1) * ∑_{j=1}^4 Q_0(0, j) y_j| < 1/10000`. -/")
    lines.append("theorem firstCoordError_lt :")
    lines.append("    |(11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j| < 1 / 10000 := by")
    lines.append("  rw [mass_offset_eq]")
    lines.append("  have hsum : (∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j) =")
    lines.append("      ((∑ j : Fin 4, q0Int 0 j.succ * yInt j : ℤ) : ℚ) / ((q0Den * yDen : ℤ) : ℚ) := by")
    lines.append("    simp only [q0_int_eq, dualSolRat, div_mul_div_comm, Int.cast_sum, Int.cast_mul]")
    lines.append("    simp_rw [div_eq_mul_inv]")
    lines.append("    rw [← Finset.sum_mul]")
    lines.append("  rw [hsum]")
    lines.append("  have hden_pos : (0 : ℚ) < ((2251799813685248 * (q0Den * yDen) : ℤ) : ℚ) := by decide +kernel")
    lines.append("  have hqy_pos : (0 : ℚ) < ((q0Den * yDen : ℤ) : ℚ) := by decide +kernel")
    lines.append("  rw [abs_mul, abs_div, abs_div, abs_of_pos hqy_pos]")
    lines.append("  have h1 : (|(1 : ℚ)| / |(2251799813685248 : ℚ)|) = 1 / 2251799813685248 := by norm_num")
    lines.append("  rw [h1]")
    lines.append("  have hprod : (1 / 2251799813685248 : ℚ) * (|((∑ j : Fin 4, q0Int 0 j.succ * yInt j : ℤ) : ℚ)| /")
    lines.append("      ((q0Den * yDen : ℤ) : ℚ)) =")
    lines.append("      |((∑ j : Fin 4, q0Int 0 j.succ * yInt j : ℤ) : ℚ)| / ((2251799813685248 * (q0Den * yDen) : ℤ) : ℚ) := by")
    lines.append("    push_cast; ring")
    lines.append("  rw [hprod, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 10000), one_mul, mul_comm]")
    lines.append("  have hint : (10000 : ℚ) * |((∑ j : Fin 4, q0Int 0 j.succ * yInt j : ℤ) : ℚ)| <")
    lines.append("      ((2251799813685248 * (q0Den * yDen) : ℤ) : ℚ) := by")
    lines.append("    exact_mod_cast firstCoordError_int_lt")
    lines.append("  exact hint")
    lines.append("")
    lines.append("/-- Exact identity matching `4 m_2 - m_3` with the constant of `TwelveRadial.twelveRadialCubic`. -/")
    lines.append("theorem cubic_constant_match :")
    lines.append("    4 * radialMeanRat 1 - radialMeanRat 2 = 13118335840468817 / 4503599627370496 := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("/-- Radial feature sum vector `v : Fin 5 → ℝ` for squared radii `u : Fin 12 → ℝ` and fifth")
    lines.append("    radial penalty coordinate `v4` (representing `10 ∑ q(u_i)²`). -/")
    lines.append("noncomputable def radialFeatureSum (u : Fin 12 → ℝ) (v4 : ℝ) : Fin 5 → ℝ :=")
    lines.append("  ![∑ i : Fin 12, (u i - (radialMeanRat 0 : ℝ)),")
    lines.append("    ∑ i : Fin 12, (u i ^ 2 - (radialMeanRat 1 : ℝ)),")
    lines.append("    ∑ i : Fin 12, (u i ^ 3 - (radialMeanRat 2 : ℝ)),")
    lines.append("    ∑ i : Fin 12, (u i ^ 4 - (radialMeanRat 3 : ℝ)),")
    lines.append("    v4]")
    lines.append("")
    lines.append("/-- Radial Gram energy `(1 / 2) * vᵀ Q_0 v` of the twelve-point Ward kernel. -/")
    lines.append("noncomputable def radialGramEnergy (u : Fin 12 → ℝ) (v4 : ℝ) : ℝ :=")
    lines.append("  (1 / 2 : ℝ) * ∑ a : Fin 5, ∑ b : Fin 5,")
    lines.append("    radialFeatureSum u v4 a * wardQ0Mat a b * radialFeatureSum u v4 b")
    lines.append("")
    lines.append("private lemma posDef_cauchy_schwarz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)")
    lines.append("    (x y : Fin n → ℝ) :")
    lines.append("    (∑ i, ∑ j, x i * A i j * y j) ^ 2 ≤")
    lines.append("      (∑ i, ∑ j, x i * A i j * x j) * (∑ i, ∑ j, y i * A i j * y j) := by")
    lines.append("  have hquad (t : ℝ) : 0 ≤ ∑ i, ∑ j, (x i + t * y i) * A i j * (x j + t * y j) := by")
    lines.append("    have hnn : 0 ≤ star (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) := by")
    lines.append("      by_cases h0 : x + t • y = 0")
    lines.append("      · simp [h0]")
    lines.append("      · exact (hA.dotProduct_mulVec_pos h0).le")
    lines.append("    have heq : star (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) =")
    lines.append("        ∑ i, ∑ j, (x i + t * y i) * A i j * (x j + t * y j) := by")
    lines.append("      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Pi.add_apply,")
    lines.append("        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]")
    lines.append("      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring")
    lines.append("    linarith")
    lines.append("  let a := ∑ i, ∑ j, x i * A i j * x j")
    lines.append("  let b := ∑ i, ∑ j, x i * A i j * y j")
    lines.append("  let c := ∑ i, ∑ j, y i * A i j * y j")
    lines.append("  have hsym (i j : Fin n) : A i j = A j i := by simpa using hA.isHermitian.apply j i")
    lines.append("  have hcross : (∑ i, ∑ j, y i * A i j * x j) = b := by")
    lines.append("    dsimp [b]; rw [Finset.sum_comm]")
    lines.append("    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]; ring")
    lines.append("  have hexp (t : ℝ) : (∑ i, ∑ j, (x i + t * y i) * A i j * (x j + t * y j)) =")
    lines.append("      a + 2 * t * b + t ^ 2 * c := by")
    lines.append("    have hpt (i j : Fin n) : (x i + t * y i) * A i j * (x j + t * y j) =")
    lines.append("        x i * A i j * x j + t * (x i * A i j * y j) + t * (y i * A i j * x j) +")
    lines.append("          t ^ 2 * (y i * A i j * y j) := by ring")
    lines.append("    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]")
    lines.append("    dsimp [a, c]; rw [hcross]; ring")
    lines.append("  have hpoly (t : ℝ) : 0 ≤ a + 2 * t * b + t ^ 2 * c := by rw [← hexp t]; exact hquad t")
    lines.append("  change b ^ 2 ≤ a * c")
    lines.append("  by_cases hc : c = 0")
    lines.append("  · have hb0 : b = 0 := by")
    lines.append("      by_contra hne")
    lines.append("      have h1 := hpoly (-(a + 1) / (2 * b))")
    lines.append("      rw [hc, mul_zero, add_zero] at h1")
    lines.append("      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]")
    lines.append("      linarith")
    lines.append("    rw [hb0, hc]; norm_num")
    lines.append("  · have hc_nn : 0 ≤ c := by")
    lines.append("      have h0 : 0 ≤ star y ⬝ᵥ (A *ᵥ y) := by")
    lines.append("        by_cases hy : y = 0")
    lines.append("        · simp [hy]")
    lines.append("        · exact (hA.dotProduct_mulVec_pos hy).le")
    lines.append("      have heq : star y ⬝ᵥ (A *ᵥ y) = c := by")
    lines.append("        simp only [c, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]")
    lines.append("        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring")
    lines.append("      linarith")
    lines.append("    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc)")
    lines.append("    have hmin := hpoly (-b / c)")
    lines.append("    have hsimp : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by")
    lines.append("      field_simp [hc_pos.ne']; ring")
    lines.append("    rw [hsimp] at hmin")
    lines.append("    have hmul := mul_nonneg hmin hc_pos.le")
    lines.append("    have hcancel : (a - b ^ 2 / c) * c = a * c - b ^ 2 := by field_simp [hc_pos.ne']")
    lines.append("    linarith")
    lines.append("")
    lines.append("/-- **Twelve-Point Ward Radial Budget Bound**: if `∑ u_i = 11` and the 5×5 radial Gram")
    lines.append("    energy satisfies `radialGramEnergy u v4 ≤ 33 / 12500` (the exact Ward slack budget")
    lines.append("    `66 * 1/25000`), then `|∑ i, twelveRadialCubic (u i)| < 41 / 100`. -/")
    lines.append("theorem radial_cubic_lt_of_ward_energy (u : Fin 12 → ℝ) (v4 : ℝ)")
    lines.append("    (hmass : ∑ i : Fin 12, u i = 11)")
    lines.append("    (henergy : radialGramEnergy u v4 ≤ 33 / 12500) :")
    lines.append("    |∑ i : Fin 12, twelveRadialCubic (u i)| < 41 / 100 := by")
    lines.append("  let w : Fin 5 → ℝ := fun i => (dualVecRat i : ℝ)")
    lines.append("  let v : Fin 5 → ℝ := radialFeatureSum u v4")
    lines.append("  have hcs := posDef_cauchy_schwarz wardQ0Mat_posDef w v")
    lines.append("  have hww : (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * w j) < 20 := by")
    lines.append("    have h := (Rat.cast_lt (K := ℝ)).mpr dualNormSq_lt_twenty")
    lines.append("    simpa [w, wardQ0Mat, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat] using h")
    lines.append("  have hvv : (∑ i : Fin 5, ∑ j : Fin 5, v i * wardQ0Mat i j * v j) ≤ 33 / 6250 := by")
    lines.append("    unfold radialGramEnergy at henergy; dsimp only [v]; linarith")
    lines.append("  have hvv_nn : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, v i * wardQ0Mat i j * v j := by")
    lines.append("    have h0 : 0 ≤ star v ⬝ᵥ (wardQ0Mat *ᵥ v) := by")
    lines.append("      by_cases hv : v = 0")
    lines.append("      · simp [hv]")
    lines.append("      · exact (wardQ0Mat_posDef.dotProduct_mulVec_pos hv).le")
    lines.append("    have heq : star v ⬝ᵥ (wardQ0Mat *ᵥ v) = ∑ i : Fin 5, ∑ j : Fin 5, v i * wardQ0Mat i j * v j := by")
    lines.append("      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]")
    lines.append("      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring")
    lines.append("    linarith")
    lines.append("  have hprod_lt : (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j) ^ 2 < 20 * (33 / 6250) := by")
    lines.append("    have hstrict : (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * w j) *")
    lines.append("        (∑ i : Fin 5, ∑ j : Fin 5, v i * wardQ0Mat i j * v j) < 20 * (33 / 6250) := by")
    lines.append("      by_cases hv0 : (∑ i : Fin 5, ∑ j : Fin 5, v i * wardQ0Mat i j * v j) = 0")
    lines.append("      · rw [hv0, mul_zero]; norm_num")
    lines.append("      · have hvpos : 0 < ∑ i : Fin 5, ∑ j : Fin 5, v i * wardQ0Mat i j * v j :=")
    lines.append("          lt_of_le_of_ne hvv_nn (Ne.symm hv0)")
    lines.append("        nlinarith")
    lines.append("    exact lt_of_le_of_lt hcs hstrict")
    lines.append("  have hpair_abs : |∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j| < 409 / 1000 := by")
    lines.append("    have hsq : (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j) ^ 2 < (409 / 1000 : ℝ) ^ 2 := by")
    lines.append("      linarith [hprod_lt, show (20 : ℝ) * (33 / 6250) < (409 / 1000 : ℝ) ^ 2 by norm_num]")
    lines.append("    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩")
    lines.append("  have hv0_eq : v 0 = 11 - 12 * (radialMeanRat 0 : ℝ) := by")
    lines.append("    simp [v, radialFeatureSum, Finset.sum_sub_distrib, hmass]")
    lines.append("  have hcubic_eq : (∑ i : Fin 12, twelveRadialCubic (u i)) = -4 * v 1 + v 2 := by")
    lines.append("    have hc : (13118335840468817 / 4503599627370496 : ℝ) =")
    lines.append("        4 * (radialMeanRat 1 : ℝ) - (radialMeanRat 2 : ℝ) := by")
    lines.append("      have h := congrArg (fun q : ℚ => (q : ℝ)) cubic_constant_match.symm")
    lines.append("      simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h")
    lines.append("    simp only [twelveRadialCubic, hc, v, radialFeatureSum, Matrix.cons_val_zero, Matrix.cons_val_one,")
    lines.append("      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_add_distrib,")
    lines.append("      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,")
    lines.append("      Fintype.card_fin, nsmul_eq_mul]")
    lines.append("    ring")
    lines.append("  have hbilin_eq : (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j) =")
    lines.append("      ((11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j : ℚ) +")
    lines.append("        (∑ i : Fin 12, twelveRadialCubic (u i)) := by")
    lines.append("    have hsplit : (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j) =")
    lines.append("        (∑ i : Fin 4, w i.succ * wardQ0Mat i.succ 0 * v 0) +")
    lines.append("          (∑ j : Fin 4, (∑ i : Fin 4, wardQ0Mat j.succ i.succ * w i.succ) * v j.succ) := by")
    lines.append("      rw [Fin.sum_univ_succ]")
    lines.append("      have hw0 : w 0 = 0 := by simp [w, dualVecRat]")
    lines.append("      simp only [hw0, zero_mul, Finset.sum_const_zero, zero_add]")
    lines.append("      have hrow (i : Fin 4) : (∑ j : Fin 5, w i.succ * wardQ0Mat i.succ j * v j) =")
    lines.append("          w i.succ * wardQ0Mat i.succ 0 * v 0 +")
    lines.append("            ∑ j : Fin 4, w i.succ * wardQ0Mat i.succ j.succ * v j.succ := by")
    lines.append("        rw [Fin.sum_univ_succ]")
    lines.append("      simp_rw [hrow, Finset.sum_add_distrib]")
    lines.append("      congr 1")
    lines.append("      rw [Finset.sum_comm]")
    lines.append("      refine Finset.sum_congr rfl fun j _ => ?_")
    lines.append("      rw [Finset.sum_mul]")
    lines.append("      refine Finset.sum_congr rfl fun i _ => ?_")
    lines.append("      have hsym : wardQ0Mat i.succ j.succ = wardQ0Mat j.succ i.succ := by")
    lines.append("        simp [wardQ0Mat, wardQRat_0_sym i.succ j.succ]")
    lines.append("      rw [hsym]; ring")
    lines.append("    have hterm1 : (∑ i : Fin 4, w i.succ * wardQ0Mat i.succ 0 * v 0) =")
    lines.append("        (((11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j : ℚ) : ℝ) := by")
    lines.append("      rw [hv0_eq, ← Finset.sum_mul, mul_comm]")
    lines.append("      simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_sum]")
    lines.append("      congr 1")
    lines.append("      refine Finset.sum_congr rfl fun j _ => ?_")
    lines.append("      have hsym : wardQRat_0 j.succ 0 = wardQRat_0 0 j.succ := wardQRat_0_sym j.succ 0")
    lines.append("      simp only [w, dualVecRat, wardQ0Mat, Fin.cons_succ, hsym, mul_comm]")
    lines.append("    have hterm2 : (∑ j : Fin 4, (∑ i : Fin 4, wardQ0Mat j.succ i.succ * w i.succ) * v j.succ) =")
    lines.append("        ∑ i : Fin 12, twelveRadialCubic (u i) := by")
    lines.append("      have hinner (j : Fin 4) : (∑ i : Fin 4, wardQ0Mat j.succ i.succ * w i.succ) = (dualTargetRat j : ℝ) := by")
    lines.append("        have h := congrArg (fun q : ℚ => (q : ℝ)) (dualSol_eq_target j)")
    lines.append("        simpa [w, dualVecRat, wardQ0Mat, Rat.cast_sum, Rat.cast_mul] using h")
    lines.append("      simp_rw [hinner]")
    lines.append("      rw [hcubic_eq, Fin.sum_univ_four]")
    lines.append("      simp [dualTargetRat]")
    lines.append("    rw [hsplit, hterm1, hterm2]")
    lines.append("  have herr : |(((11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j : ℚ) : ℝ)| <")
    lines.append("      1 / 10000 := by")
    lines.append("    have h := (Rat.cast_lt (K := ℝ)).mpr firstCoordError_lt")
    lines.append("    simpa [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using h")
    lines.append("  have htri : |∑ i : Fin 12, twelveRadialCubic (u i)| ≤")
    lines.append("      |∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j| +")
    lines.append("        |(((11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j : ℚ) : ℝ)| := by")
    lines.append("    have he : (∑ i : Fin 12, twelveRadialCubic (u i)) =")
    lines.append("        (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j) -")
    lines.append("          (((11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j : ℚ) : ℝ) := by")
    lines.append("      linarith [hbilin_eq]")
    lines.append("    rw [he]")
    lines.append("    simpa [sub_eq_add_neg, abs_neg] using")
    lines.append("      abs_add_le (∑ i : Fin 5, ∑ j : Fin 5, w i * wardQ0Mat i j * v j)")
    lines.append("        (-(((11 - 12 * radialMeanRat 0) * ∑ j : Fin 4, wardQRat_0 0 j.succ * dualSolRat j : ℚ) : ℝ))")
    lines.append("  linarith")
    lines.append("")
    lines.append("/-- **Twelve-Point Exact Radial Population from Ward Energy**: any mass-11 configuration")
    lines.append("    in the two necessary radial bands `[3/25, 6/25] ∪ [47/50, 71/50]` whose 5×5 radial")
    lines.append("    Ward Gram energy is at most `33 / 12500` has **exact inner population 3** (and 9 outer). -/")
    lines.append("theorem twelve_inner_population_of_ward_energy (u : Fin 12 → ℝ) (v4 : ℝ)")
    lines.append("    (hu : ∀ i, u i ∈ Set.Icc (3 / 25) (6 / 25) ∨ u i ∈ Set.Icc (47 / 50) (71 / 50))")
    lines.append("    (hmass : ∑ i : Fin 12, u i = 11)")
    lines.append("    (henergy : radialGramEnergy u v4 ≤ 33 / 12500) :")
    lines.append("    (Finset.univ.filter (fun i => u i ≤ 6 / 25)).card = 3 :=")
    lines.append("  twelve_inner_population_of_radial_budget u hu hmass")
    lines.append("    (radial_cubic_lt_of_ward_energy u v4 hmass henergy)")
    lines.append("")
    lines.append("end TwelveWardCert")
    lines.append("end Mordell")
    lines.append("")

    OUT.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"Wrote {OUT} ({OUT.stat().st_size:,} bytes, {len(lines)} lines).")


if __name__ == "__main__":
    main()
