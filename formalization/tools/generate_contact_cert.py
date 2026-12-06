"""Generate kernel-checked 44x44 contact-correction certificates for Lean (n=12 and n=10)."""

from fractions import Fraction as F
import importlib.util
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

STUDIES = Path(__file__).resolve().parents[2] / "studies"
MAT_BITS = 136
PREC_BITS = 64
SOL_BITS = 136
Q_BITS = 20
Q_NUM = 1
RAD_BITS = 112
RAD_NUM = 1


def load_module(name, rel):
    spec = importlib.util.spec_from_file_location(name, STUDIES / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def float_inverse(Mf):
    n = len(Mf)
    aug = [Mf[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(aug[i][k]))
        aug[k], aug[p] = aug[p], aug[k]
        piv = aug[k][k]
        aug[k] = [v / piv for v in aug[k]]
        for i in range(n):
            if i != k:
                f = aug[i][k]
                aug[i] = [aug[i][j] - f * aug[k][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def build_dyadic_cert(M_balls, b_balls, scale):
    n = len(M_balls)
    M_mid_f = [[F(b.lo + b.hi, 2 * scale) for b in row] for row in M_balls]
    b_mid_f = [F(b.lo + b.hi, 2 * scale) for b in b_balls]
    Pf = float_inverse([[float(v) for v in row] for row in M_mid_f])

    SP = 1 << PREC_BITS
    SM = 1 << MAT_BITS
    SX = 1 << SOL_BITS
    P_int = [[round(v * SP) for v in row] for row in Pf]
    M_int = [[round(v * SM) for v in row] for row in M_mid_f]
    b_int = [round(v * SM) for v in b_mid_f]

    # Verify exact radius 1/SM covers every input interval ball
    for i in range(n):
        for j in range(n):
            lo_err = abs(F(M_balls[i][j].lo, scale) - F(M_int[i][j], SM))
            hi_err = abs(F(M_balls[i][j].hi, scale) - F(M_int[i][j], SM))
            if max(lo_err, hi_err) > F(1, SM):
                raise ArithmeticError(f"M[{i},{j}] exceeds 1/2^{MAT_BITS}")
        lo_err = abs(F(b_balls[i].lo, scale) - F(b_int[i], SM))
        hi_err = abs(F(b_balls[i].hi, scale) - F(b_int[i], SM))
        if max(lo_err, hi_err) > F(1, SM):
            raise ArithmeticError(f"b[{i}] exceeds 1/2^{MAT_BITS}")

    # Refine approximate solution x0 to SOL_BITS via integer Richardson iterations
    x_int = [0] * n
    den = SP * SM
    for _ in range(7):
        res = [SX * b_int[k] - sum(M_int[k][j] * x_int[j] for j in range(n)) for k in range(n)]
        for i in range(n):
            num = sum(P_int[i][k] * res[k] for k in range(n))
            x_int[i] += (num + den // 2) // den if num >= 0 else -((-num + den // 2) // den)

    # Verify both exact integer checks that Lean will check in the kernel
    rhs_contr = Q_NUM * (1 << (PREC_BITS + MAT_BITS - Q_BITS))
    res = [SX * b_int[k] - sum(M_int[k][j] * x_int[j] for j in range(n)) for k in range(n)]
    sol_abs = sum(abs(v) for v in x_int)
    R_rad = SX + sol_abs
    rhs_res = ((1 << Q_BITS) - Q_NUM) * RAD_NUM * (1 << (PREC_BITS + MAT_BITS + SOL_BITS - Q_BITS - RAD_BITS))
    for i in range(n):
        p_abs = sum(abs(P_int[i][k]) for k in range(n))
        c_lhs = sum(
            abs(((SP * SM) if i == j else 0) - sum(P_int[i][k] * M_int[k][j] for k in range(n)))
            for j in range(n)
        ) + n * p_abs
        if c_lhs > rhs_contr:
            raise ArithmeticError(f"contraction row {i} failed: {c_lhs} > {rhs_contr}")
        r_lhs = abs(sum(P_int[i][k] * res[k] for k in range(n))) + R_rad * p_abs
        if r_lhs > rhs_res:
            raise ArithmeticError(f"residual row {i} failed: {r_lhs} > {rhs_res}")
    return M_int, b_int, P_int, x_int


def rat_lit(q: F) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def int_list(v) -> str:
    return "[" + ", ".join(map(str, v)) + "]"


def emit_matrix_defs(prefix: str, M) -> list[str]:
    out = []
    for idx, row in enumerate(M):
        out.append(f"private def {prefix}_{idx} : List ℤ := " + int_list(row))
    out.append(
        f"def {prefix}s : List (List ℤ) := ["
        + ", ".join(f"{prefix}_{idx}" for idx in range(len(M)))
        + "]"
    )
    return out


def transpose(M):
    n = len(M)
    return [[M[i][j] for i in range(n)] for j in range(n)]


def emit_twelve():
    n12 = load_module("n12_contacts_gen", "twelve-point-sharp-contacts/verify_all.py")
    names, rows, matrix, contacts, ratios, nodes, means = n12.build()
    minor = json.loads((STUDIES / "twelve-point-sharp-contacts/minor.json").read_bytes())
    seed = json.loads((STUDIES / "twelve-point-banded-upper/kernel.json").read_bytes())
    params = n12.seed_parameters(seed, names)
    target, _ = n12.right_hand_side(contacts)
    residual = [b - n12.dot(row, params) for row, b in zip(matrix, target)]
    c_rows, c_cols = minor["selected_rows"], minor["selected_columns"]
    M_int, b_int, P_int, x_int = build_dyadic_cert(
        [[matrix[r][c] for c in c_cols] for r in c_rows],
        [residual[r] for r in c_rows],
        n12.SCALE,
    )

    col_to_44 = {col: idx for idx, col in enumerate(c_cols)}
    name_to_idx = {nm: i for i, nm in enumerate(names)}
    vals_seed = dict(zip(names, params))

    # Build seed Gram rational matrices and correction index tables for all 12 blocks
    seed_blocks = []
    corr_blocks = []
    for k in range(12):
        dim = 4 if k in (3, 6, 9) else 5
        s_mat = []
        c_mat = []
        for i in range(dim):
            s_row = []
            c_row = []
            for j in range(dim):
                nm = f"Q{k}_{min(i, j)}{max(i, j)}"
                b = vals_seed[nm]
                if b.lo != b.hi:
                    raise ArithmeticError(f"Non-exact seed {nm}")
                s_row.append(F(b.lo, n12.SCALE))
                c_idx = col_to_44.get(name_to_idx[nm])
                c_row.append(f"some {c_idx}" if c_idx is not None else "none")
            s_mat.append(s_row)
            c_mat.append(c_row)
        seed_blocks.append((dim, s_mat))
        corr_blocks.append((dim, c_mat))

    lines = [
        "import Mordell.IntervalLinear",
        "import Mordell.GramReplay",
        "",
        "/-! Kernel-checked 44×44 contact-correction linear system certificate for the twelve-point",
        "    sharp kernel. Generated by `tools/generate_contact_cert.py`. -/",
        "",
        "open scoped BigOperators Matrix",
        "open Mordell.FastDyadicLinear",
        "",
        "namespace Mordell",
        "namespace TwelveContactCert",
        "",
    ]
    lines.extend(emit_matrix_defs("matRow", M_int))
    lines.append("")
    lines.extend(emit_matrix_defs("matCol", transpose(M_int)))
    lines.append("")
    lines.extend([
        "def rhsMidList : List ℤ :=",
        "  " + int_list(b_int),
        "",
    ])
    lines.extend(emit_matrix_defs("precRow", P_int))
    lines.extend([
        "",
        "def solNumList : List ℤ :=",
        "  " + int_list(x_int),
        "",
        "def matMid (i j : Fin 44) : ℤ := (matRows.getD i.val []).getD j.val 0",
        "def rhsMid (i : Fin 44) : ℤ := rhsMidList.getD i.val 0",
        "def solNum (i : Fin 44) : ℤ := solNumList.getD i.val 0",
        "",
        "def cert : FastDyadicLinearCert 44 where",
        f"  matBits := {MAT_BITS}",
        f"  precBits := {PREC_BITS}",
        f"  solBits := {SOL_BITS}",
        f"  qBits := {Q_BITS}",
        f"  radBits := {RAD_BITS}",
        "  matRad := 1",
        "  rhsRad := 1",
        f"  qNum := {Q_NUM}",
        f"  radNum := {RAD_NUM}",
        "  matRows := matRows",
        "  matCols := matCols",
        "  rhsMid := rhsMidList",
        "  precRows := precRows",
        "  solNum := solNumList",
        "",
        "theorem shape_ok : cert.shapeOK = true := by decide +kernel",
        "",
    ])
    for i in range(44):
        lines.append(f"private theorem contr_row_{i} : cert.contractionRowListOK {i} = true := by decide +kernel")
    lines.append("")
    lines.append("theorem contraction_ok : ∀ i : Fin 44, cert.contractionRowListOK i.val = true := by")
    lines.append("  intro i")
    lines.append("  fin_cases i")
    for i in range(44):
        lines.append(f"  · exact contr_row_{i}")
    lines.append("")
    lines.append("theorem residual_ok : cert.allResidualsOK = true := by decide +kernel")
    lines.append("")

    # Seed Gram matrices and correction indices per block k : Fin 12
    lines.append("def seedGram (k : Fin 12) : Matrix (Fin (twelveGramData k).1) (Fin (twelveGramData k).1) ℚ :=")
    lines.append("  match k with")
    for k, (dim, s_mat) in enumerate(seed_blocks):
        mat_str = "![\n" + ",\n".join("      ![" + ", ".join(rat_lit(q) for q in row) + "]" for row in s_mat) + "]"
        lines.append(f"  | ⟨{k}, _⟩ =>")
        lines.append("    " + mat_str)
    lines.append("")
    lines.append("def corrIndex (k : Fin 12) : Fin (twelveGramData k).1 → Fin (twelveGramData k).1 → Option (Fin 44) :=")
    lines.append("  match k with")
    for k, (dim, c_mat) in enumerate(corr_blocks):
        mat_str = "![\n" + ",\n".join("      ![" + ", ".join(row) + "]" for row in c_mat) + "]"
        lines.append(f"  | ⟨{k}, _⟩ =>")
        lines.append("    " + mat_str)
    lines.append("")
    lines.extend([
        "def corrEntryLower (k : Fin 12) (j l : Fin (twelveGramData k).1) : ℚ :=",
        "  seedGram k j l + match corrIndex k j l with",
        f"  | some c => (solNum c : ℚ) / 2 ^ {SOL_BITS} - ({RAD_NUM} : ℚ) / 2 ^ {RAD_BITS}",
        "  | none => 0",
        "",
        "def corrEntryUpper (k : Fin 12) (j l : Fin (twelveGramData k).1) : ℚ :=",
        "  seedGram k j l + match corrIndex k j l with",
        f"  | some c => (solNum c : ℚ) / 2 ^ {SOL_BITS} + ({RAD_NUM} : ℚ) / 2 ^ {RAD_BITS}",
        "  | none => 0",
        "",
    ])
    for k in range(12):
        lines.append(
            f"private theorem block_sym_{k} : ∀ j l, seedGram {k} j l = seedGram {k} l j ∧ corrIndex {k} j l = corrIndex {k} l j := by decide +kernel"
        )
        lines.append(
            f"private theorem block_box_{k} : ∀ j l, (twelveGramData {k}).2.lower j l ≤ corrEntryLower {k} j l ∧ corrEntryUpper {k} j l ≤ (twelveGramData {k}).2.upper j l := by decide +kernel"
        )
    lines.extend([
        "",
        "theorem corrected_gram_box_ok (k : Fin 12) (j l : Fin (twelveGramData k).1) :",
        "    (twelveGramData k).2.lower j l ≤ corrEntryLower k j l ∧",
        "      corrEntryUpper k j l ≤ (twelveGramData k).2.upper j l := by",
        "  fin_cases k",
    ])
    for k in range(12):
        lines.append(f"  · exact block_box_{k} j l")
    lines.extend([
        "",
        "theorem corrected_gram_sym_ok (k : Fin 12) (j l : Fin (twelveGramData k).1) :",
        "    seedGram k j l = seedGram k l j ∧ corrIndex k j l = corrIndex k l j := by",
        "  fin_cases k",
    ])
    for k in range(12):
        lines.append(f"  · exact block_sym_{k} j l")
    lines.extend([
        "",
        "/-- The real contact-corrected Gram matrix for harmonic block `k` given solution `x`. -/",
        "noncomputable def correctedGram (x : Fin 44 → ℝ) (k : Fin 12) :",
        "    Matrix (Fin (twelveGramData k).1) (Fin (twelveGramData k).1) ℝ :=",
        "  fun j l => (seedGram k j l : ℝ) + match corrIndex k j l with",
        "    | some c => x c",
        "    | none => 0",
        "",
        "/-- **Twelve-Point 44×44 Contact System & Positive Definiteness Theorem**: for EVERY real",
        "    44×44 contact minor `M` and residual `b` enclosed by `cert`, `M` is nonsingular,",
        "    `M *ᵥ x = b` has a unique solution `x`, and ALL 12 contact-corrected Gram matrices",
        "    lie strictly inside `twelveGramData` and are strictly positive definite. -/",
        "theorem contact_system_and_grams_posDef",
        "    {M : Matrix (Fin 44) (Fin 44) ℝ} {b : Fin 44 → ℝ}",
        f"    (hM : ∀ i j, |M i j - (matMid i j : ℝ) / (2 : ℝ) ^ {MAT_BITS}| ≤ 1 / (2 : ℝ) ^ {MAT_BITS})",
        f"    (hb : ∀ i, |b i - (rhsMid i : ℝ) / (2 : ℝ) ^ {MAT_BITS}| ≤ 1 / (2 : ℝ) ^ {MAT_BITS}) :",
        "    IsUnit M.det ∧ ∃! x : Fin 44 → ℝ, M *ᵥ x = b ∧",
        f"      (∀ i, |x i - (solNum i : ℝ) / (2 : ℝ) ^ {SOL_BITS}| ≤ ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS}) ∧",
        "      (∀ k : Fin 12, (correctedGram x k).PosDef) := by",
        "  obtain ⟨hdet, x, ⟨heq, hx⟩, huniq⟩ := cert.sound",
        "    (by decide) (by decide) (by decide) shape_ok contraction_ok residual_ok",
        "    (by simpa [cert, matMid] using hM) (by simpa [cert, rhsMid] using hb)",
        f"  have hx' : ∀ i : Fin 44, |x i - (solNum i : ℝ) / (2 : ℝ) ^ {SOL_BITS}| ≤ ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS} := by",
        "    intro i; simpa [cert, solNum] using hx i",
        "  have hpos (k : Fin 12) : (correctedGram x k).PosDef := by",
        "    apply twelve_gram_box_posDef k",
        "    · ext j l",
        "      obtain ⟨hs, hc⟩ := corrected_gram_sym_ok k j l",
        "      simp [correctedGram, hs, hc]",
        "    · intro j l",
        "      obtain ⟨hlo, hhi⟩ := corrected_gram_box_ok k j l",
        "      have hlo' : ((twelveGramData k).2.lower j l : ℝ) ≤ (corrEntryLower k j l : ℝ) := by exact_mod_cast hlo",
        "      have hhi' : (corrEntryUpper k j l : ℝ) ≤ ((twelveGramData k).2.upper j l : ℝ) := by exact_mod_cast hhi",
        "      cases hc : corrIndex k j l with",
        "      | none =>",
        "        have he1 : (corrEntryLower k j l : ℝ) = (seedGram k j l : ℝ) := by simp [corrEntryLower, hc]",
        "        have he2 : (corrEntryUpper k j l : ℝ) = (seedGram k j l : ℝ) := by simp [corrEntryUpper, hc]",
        "        simp only [correctedGram, hc, add_zero]",
        "        exact ⟨by linarith, by linarith⟩",
        "      | some c =>",
        "        have hxc := abs_le.mp (hx' c)",
        "        have he1 : (corrEntryLower k j l : ℝ) =",
        f"            (seedGram k j l : ℝ) + ((solNum c : ℝ) / (2 : ℝ) ^ {SOL_BITS} - ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS}) := by",
        "          simp [corrEntryLower, hc]",
        "        have he2 : (corrEntryUpper k j l : ℝ) =",
        f"            (seedGram k j l : ℝ) + ((solNum c : ℝ) / (2 : ℝ) ^ {SOL_BITS} + ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS}) := by",
        "          simp [corrEntryUpper, hc]",
        "        simp only [correctedGram, hc]",
        "        exact ⟨by linarith, by linarith⟩",
        "  refine ⟨hdet, x, ⟨heq, hx', hpos⟩, ?_⟩",
        "  intro y ⟨hy_eq, hy_x, _⟩",
        "  exact huniq y ⟨hy_eq, fun i => by simpa [cert, solNum] using hy_x i⟩",
        "",
        "end TwelveContactCert",
        "end Mordell",
    ])
    return "\n".join(lines) + "\n"


def emit_ten():
    n10 = load_module("n10_contacts_gen", "ten-point-sharp-contacts/verify_all.py")
    nodes, xy, _, _, contacts = n10.geometry.candidate()
    n10.classify(contacts, n10.angle_classes())
    seed = n10.read("ten-point-sharp-contacts/seed.json")
    transforms = n10.projections(nodes, xy, seed["harmonic_pivots"])
    equations, target, _ = n10.build(contacts, nodes, transforms)
    params_seed = [n10.exact(n10.F(v)) for v in seed["parameters"]]
    residual = [v - n10.dot(row, params_seed) for row, v in zip(equations, target)]
    c_rows, c_cols = seed["minor_rows"], seed["minor_columns"]
    M_int, b_int, P_int, x_int = build_dyadic_cert(
        [[equations[r][c] for c in c_cols] for r in c_rows],
        [residual[r] for r in c_rows],
        n10.geometry.SCALE,
    )

    col_to_44 = {col: idx for idx, col in enumerate(c_cols)}
    total_params = len(seed["parameters"])
    seed_blocks = []
    corr_blocks = []
    offset = 0
    for k, dim in enumerate([5, 6] * 6 + [6, 6]):
        if k == 12:
            offset = total_params - 42
        idx_map = {}
        for i, j in combinations_with_replacement(range(dim), 2):
            idx_map[(i, j)] = offset
            idx_map[(j, i)] = offset
            offset += 1
        s_mat = [[F(seed["parameters"][idx_map[(i, j)]]) for j in range(dim)] for i in range(dim)]
        c_mat = [
            [f"some {col_to_44[idx_map[(i, j)]]}" if idx_map[(i, j)] in col_to_44 else "none" for j in range(dim)]
            for i in range(dim)
        ]
        seed_blocks.append((dim, s_mat))
        corr_blocks.append((dim, c_mat))

    lines = [
        "import Mordell.IntervalLinear",
        "import Mordell.GramReplay",
        "",
        "/-! Kernel-checked 44×44 contact-correction linear system certificate for the ten-point",
        "    sharp kernel (all 12 harmonic Gram blocks and 2 radial second-variation blocks).",
        "    Generated by `tools/generate_contact_cert.py`. -/",
        "",
        "open scoped BigOperators Matrix",
        "open Mordell.FastDyadicLinear",
        "",
        "namespace Mordell",
        "namespace TenContactCert",
        "",
    ]
    lines.extend(emit_matrix_defs("matRow", M_int))
    lines.append("")
    lines.extend(emit_matrix_defs("matCol", transpose(M_int)))
    lines.append("")
    lines.extend([
        "def rhsMidList : List ℤ :=",
        "  " + int_list(b_int),
        "",
    ])
    lines.extend(emit_matrix_defs("precRow", P_int))
    lines.extend([
        "",
        "def solNumList : List ℤ :=",
        "  " + int_list(x_int),
        "",
        "def matMid (i j : Fin 44) : ℤ := (matRows.getD i.val []).getD j.val 0",
        "def rhsMid (i : Fin 44) : ℤ := rhsMidList.getD i.val 0",
        "def solNum (i : Fin 44) : ℤ := solNumList.getD i.val 0",
        "",
        "def cert : FastDyadicLinearCert 44 where",
        f"  matBits := {MAT_BITS}",
        f"  precBits := {PREC_BITS}",
        f"  solBits := {SOL_BITS}",
        f"  qBits := {Q_BITS}",
        f"  radBits := {RAD_BITS}",
        "  matRad := 1",
        "  rhsRad := 1",
        f"  qNum := {Q_NUM}",
        f"  radNum := {RAD_NUM}",
        "  matRows := matRows",
        "  matCols := matCols",
        "  rhsMid := rhsMidList",
        "  precRows := precRows",
        "  solNum := solNumList",
        "",
        "theorem shape_ok : cert.shapeOK = true := by decide +kernel",
        "",
    ])
    for i in range(44):
        lines.append(f"private theorem contr_row_{i} : cert.contractionRowListOK {i} = true := by decide +kernel")
    lines.append("")
    lines.append("theorem contraction_ok : ∀ i : Fin 44, cert.contractionRowListOK i.val = true := by")
    lines.append("  intro i")
    lines.append("  fin_cases i")
    for i in range(44):
        lines.append(f"  · exact contr_row_{i}")
    lines.append("")
    lines.append("theorem residual_ok : cert.allResidualsOK = true := by decide +kernel")
    lines.append("")

    lines.append("def seedGram (k : Fin 14) : Matrix (Fin (tenGramData k).1) (Fin (tenGramData k).1) ℚ :=")
    lines.append("  match k with")
    for k, (dim, s_mat) in enumerate(seed_blocks):
        mat_str = "![\n" + ",\n".join("      ![" + ", ".join(rat_lit(q) for q in row) + "]" for row in s_mat) + "]"
        lines.append(f"  | ⟨{k}, _⟩ =>")
        lines.append("    " + mat_str)
    lines.append("")
    lines.append("def corrIndex (k : Fin 14) : Fin (tenGramData k).1 → Fin (tenGramData k).1 → Option (Fin 44) :=")
    lines.append("  match k with")
    for k, (dim, c_mat) in enumerate(corr_blocks):
        mat_str = "![\n" + ",\n".join("      ![" + ", ".join(row) + "]" for row in c_mat) + "]"
        lines.append(f"  | ⟨{k}, _⟩ =>")
        lines.append("    " + mat_str)
    lines.append("")
    lines.extend([
        "def corrEntryLower (k : Fin 14) (j l : Fin (tenGramData k).1) : ℚ :=",
        "  seedGram k j l + match corrIndex k j l with",
        f"  | some c => (solNum c : ℚ) / 2 ^ {SOL_BITS} - ({RAD_NUM} : ℚ) / 2 ^ {RAD_BITS}",
        "  | none => 0",
        "",
        "def corrEntryUpper (k : Fin 14) (j l : Fin (tenGramData k).1) : ℚ :=",
        "  seedGram k j l + match corrIndex k j l with",
        f"  | some c => (solNum c : ℚ) / 2 ^ {SOL_BITS} + ({RAD_NUM} : ℚ) / 2 ^ {RAD_BITS}",
        "  | none => 0",
        "",
    ])
    for k in range(14):
        lines.append(
            f"private theorem block_sym_{k} : ∀ j l, seedGram {k} j l = seedGram {k} l j ∧ corrIndex {k} j l = corrIndex {k} l j := by decide +kernel"
        )
        lines.append(
            f"private theorem block_box_{k} : ∀ j l, (tenGramData {k}).2.lower j l ≤ corrEntryLower {k} j l ∧ corrEntryUpper {k} j l ≤ (tenGramData {k}).2.upper j l := by decide +kernel"
        )
    lines.extend([
        "",
        "theorem corrected_gram_box_ok (k : Fin 14) (j l : Fin (tenGramData k).1) :",
        "    (tenGramData k).2.lower j l ≤ corrEntryLower k j l ∧",
        "      corrEntryUpper k j l ≤ (tenGramData k).2.upper j l := by",
        "  fin_cases k",
    ])
    for k in range(14):
        lines.append(f"  · exact block_box_{k} j l")
    lines.extend([
        "",
        "theorem corrected_gram_sym_ok (k : Fin 14) (j l : Fin (tenGramData k).1) :",
        "    seedGram k j l = seedGram k l j ∧ corrIndex k j l = corrIndex k l j := by",
        "  fin_cases k",
    ])
    for k in range(14):
        lines.append(f"  · exact block_sym_{k} j l")
    lines.extend([
        "",
        "/-- The real contact-corrected matrix for block `k` (12 harmonic Gram + 2 variation blocks). -/",
        "noncomputable def correctedGram (x : Fin 44 → ℝ) (k : Fin 14) :",
        "    Matrix (Fin (tenGramData k).1) (Fin (tenGramData k).1) ℝ :=",
        "  fun j l => (seedGram k j l : ℝ) + match corrIndex k j l with",
        "    | some c => x c",
        "    | none => 0",
        "",
        "/-- **Ten-Point 44×44 Contact System & Positive Definiteness Theorem**: for EVERY real",
        "    44×44 contact minor `M` and residual `b` enclosed by `cert`, `M` is nonsingular,",
        "    `M *ᵥ x = b` has a unique solution `x`, and ALL 14 contact-corrected matrices",
        "    (12 harmonic Gram blocks + 2 radial variation blocks) lie strictly inside `tenGramData`",
        "    and are strictly positive definite. -/",
        "theorem contact_system_and_grams_posDef",
        "    {M : Matrix (Fin 44) (Fin 44) ℝ} {b : Fin 44 → ℝ}",
        f"    (hM : ∀ i j, |M i j - (matMid i j : ℝ) / (2 : ℝ) ^ {MAT_BITS}| ≤ 1 / (2 : ℝ) ^ {MAT_BITS})",
        f"    (hb : ∀ i, |b i - (rhsMid i : ℝ) / (2 : ℝ) ^ {MAT_BITS}| ≤ 1 / (2 : ℝ) ^ {MAT_BITS}) :",
        "    IsUnit M.det ∧ ∃! x : Fin 44 → ℝ, M *ᵥ x = b ∧",
        f"      (∀ i, |x i - (solNum i : ℝ) / (2 : ℝ) ^ {SOL_BITS}| ≤ ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS}) ∧",
        "      (∀ k : Fin 14, (correctedGram x k).PosDef) := by",
        "  obtain ⟨hdet, x, ⟨heq, hx⟩, huniq⟩ := cert.sound",
        "    (by decide) (by decide) (by decide) shape_ok contraction_ok residual_ok",
        "    (by simpa [cert, matMid] using hM) (by simpa [cert, rhsMid] using hb)",
        f"  have hx' : ∀ i : Fin 44, |x i - (solNum i : ℝ) / (2 : ℝ) ^ {SOL_BITS}| ≤ ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS} := by",
        "    intro i; simpa [cert, solNum] using hx i",
        "  have hpos (k : Fin 14) : (correctedGram x k).PosDef := by",
        "    apply ten_gram_box_posDef k",
        "    · ext j l",
        "      obtain ⟨hs, hc⟩ := corrected_gram_sym_ok k j l",
        "      simp [correctedGram, hs, hc]",
        "    · intro j l",
        "      obtain ⟨hlo, hhi⟩ := corrected_gram_box_ok k j l",
        "      have hlo' : ((tenGramData k).2.lower j l : ℝ) ≤ (corrEntryLower k j l : ℝ) := by exact_mod_cast hlo",
        "      have hhi' : (corrEntryUpper k j l : ℝ) ≤ ((tenGramData k).2.upper j l : ℝ) := by exact_mod_cast hhi",
        "      cases hc : corrIndex k j l with",
        "      | none =>",
        "        have he1 : (corrEntryLower k j l : ℝ) = (seedGram k j l : ℝ) := by simp [corrEntryLower, hc]",
        "        have he2 : (corrEntryUpper k j l : ℝ) = (seedGram k j l : ℝ) := by simp [corrEntryUpper, hc]",
        "        simp only [correctedGram, hc, add_zero]",
        "        exact ⟨by linarith, by linarith⟩",
        "      | some c =>",
        "        have hxc := abs_le.mp (hx' c)",
        "        have he1 : (corrEntryLower k j l : ℝ) =",
        f"            (seedGram k j l : ℝ) + ((solNum c : ℝ) / (2 : ℝ) ^ {SOL_BITS} - ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS}) := by",
        "          simp [corrEntryLower, hc]",
        "        have he2 : (corrEntryUpper k j l : ℝ) =",
        f"            (seedGram k j l : ℝ) + ((solNum c : ℝ) / (2 : ℝ) ^ {SOL_BITS} + ({RAD_NUM} : ℝ) / (2 : ℝ) ^ {RAD_BITS}) := by",
        "          simp [corrEntryUpper, hc]",
        "        simp only [correctedGram, hc]",
        "        exact ⟨by linarith, by linarith⟩",
        "  refine ⟨hdet, x, ⟨heq, hx', hpos⟩, ?_⟩",
        "  intro y ⟨hy_eq, hy_x, _⟩",
        "  exact huniq y ⟨hy_eq, fun i => by simpa [cert, solNum] using hy_x i⟩",
        "",
        "end TenContactCert",
        "end Mordell",
    ])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    out_dir = Path(__file__).resolve().parents[1] / "Mordell"
    if mode in ("all", "twelve"):
        (out_dir / "TwelveContactCert.lean").write_text(emit_twelve(), encoding="utf-8", newline="\n")
        print("Wrote Mordell/TwelveContactCert.lean")
    if mode in ("all", "ten"):
        (out_dir / "TenContactCert.lean").write_text(emit_ten(), encoding="utf-8", newline="\n")
        print("Wrote Mordell/TenContactCert.lean")
