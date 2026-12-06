"""Generate kernel-checked certificates for all 14 twelve-point local contact boxes."""

from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path

STUDIES = Path(__file__).resolve().parents[2] / "studies"
ENDPOINT_BITS = 64


def load_module(name, rel):
    spec = importlib.util.spec_from_file_location(name, STUDIES / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def dyadic_box_data(block, source_scale):
    scale = 1 << ENDPOINT_BITS
    lower = [[b.lo * scale // source_scale for b in row] for row in block]
    upper = [[-((-b.hi * scale) // source_scale) for b in row] for row in block]
    # Symmetrize outward so lower and upper are symmetric interval enclosures
    n = len(block)
    for i in range(n):
        for j in range(i + 1, n):
            lo = min(lower[i][j], lower[j][i])
            hi = max(upper[i][j], upper[j][i])
            lower[i][j] = lower[j][i] = lo
            upper[i][j] = upper[j][i] = hi
    return lower, upper


def check_ldl2(lo, hi):
    scale = 1 << ENDPOINT_BITS
    L = [[F(v, scale) for v in row] for row in lo]
    U = [[F(v, scale) for v in row] for row in hi]
    assert L[0][0] > 0
    d1 = L[1][1] - max(L[0][1] ** 2, U[0][1] ** 2) / L[0][0]
    assert d1 > 0, f"LDL2 failed: d1={float(d1)}"
    return float(min(L[0][0], d1))


def check_ldl3(lo, hi):
    scale = 1 << ENDPOINT_BITS
    L = [[F(v, scale) for v in row] for row in lo]
    U = [[F(v, scale) for v in row] for row in hi]
    aLo, aHi = L[0][0], U[0][0]
    assert aLo > 0 and aLo <= aHi
    d1 = L[1][1] - max(L[0][1] ** 2, U[0][1] ** 2) / aLo
    assert d1 > 0, f"LDL3 failed at d1={float(d1)}"
    ps = [L[0][1] * L[0][2], L[0][1] * U[0][2], U[0][1] * L[0][2], U[0][1] * U[0][2]]
    bcLo, bcHi = min(ps), max(ps)
    qLo = min(bcLo / aLo, bcLo / aHi)
    qHi = max(bcHi / aLo, bcHi / aHi)
    numLo = L[1][2] - qHi
    numHi = U[1][2] - qLo
    d2 = L[2][2] - max(L[0][2] ** 2, U[0][2] ** 2) / aLo - max(numLo ** 2, numHi ** 2) / d1
    assert d2 > 0, f"LDL3 failed at d2={float(d2)}"
    return float(min(aLo, d1, d2))


def lean_mat(M, indent="      "):
    return "![\n" + ",\n".join(indent + "![" + ", ".join(map(str, row)) + "]" for row in M) + "]"


def rat_lit(q: F) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def emit_twelve_local_boxes():
    kb = load_module("kb_local_gen", "twelve-point-sharp-global/kernel_bridge.py")
    C, contacts, _ = kb.reconstruct()
    records = json.loads((STUDIES / "twelve-point-sharp-global/local_boxes.json").read_bytes())
    sharp = kb.sharp
    Ball, SCALE, ONE, ZERO = kb.Ball, kb.SCALE, kb.ONE, kb.ZERO

    boxes = []
    interior_certs = []
    boundary_cert = None
    boundary_gt_lo = None

    for idx, (record, contact) in enumerate(zip(records, contacts)):
        radius = F(record["radius"])
        polynomial, center = kb.polynomial_cubic_gap(C, contact)
        gradient = [kb.diff(polynomial, i) for i in range(3)]
        hessian = [[kb.diff(gradient[i], j) for j in range(3)] for i in range(3)]
        widths = [radius, radius, 2 * radius if contact["boundary"] else radius]
        windows = list(map(kb.symmetric, widths))
        u, v, t = [a + b for a, b in zip(center, windows)]
        box = tuple((F(x.hi, SCALE) - radius, F(x.lo, SCALE) + radius) for x in center)
        boxes.append(box)
        if contact["boundary"]:
            gt = kb.bound(gradient[2], windows)
            boundary_gt_lo = F(gt.lo * (1 << 32) // SCALE, 1 << 32)
            assert boundary_gt_lo > 0
            face = -sharp.sym.sqrt_ball(u * v, Ball, SCALE)
            matrix = [[kb.bound(hessian[i][j], windows) for j in range(3)] for i in range(3)]
            tangent = [[ONE, ZERO, face / (2 * u)], [ZERO, ONE, face / (2 * v)]]
            mixed = face / (4 * u * v)
            second = [[-face / (4 * u.square()), mixed], [mixed, -face / (4 * v.square())]]
            lower2 = [
                [
                    sum((tangent[i][a] * matrix[a][b] * tangent[j][b] for a in range(3) for b in range(3)), ZERO)
                    + gt * second[i][j]
                    for j in range(2)
                ]
                for i in range(2)
            ]
            lo2, hi2 = dyadic_box_data(lower2, SCALE)
            min_p = check_ldl2(lo2, hi2)
            print(f"box {idx:2d} (boundary 2x2): min LDL pivot = {min_p:.6g}, gt_lo = {float(boundary_gt_lo):.6g}")
            boundary_cert = (lo2, hi2)
        else:
            W = [list(map(sharp.dyadic, row)) for row in record["preconditioner"]]
            J = [[{} for _ in range(3)] for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    for a in range(3):
                        for b in range(3):
                            for key, value in hessian[a][b].items():
                                kb.add(J[i][j], key, value * W[a][i] * W[b][j])
            lower3 = [[kb.bound(J[i][j], windows) for j in range(3)] for i in range(3)]
            lo3, hi3 = dyadic_box_data(lower3, SCALE)
            min_p = check_ldl3(lo3, hi3)
            print(f"box {idx:2d} (interior 3x3): min LDL pivot = {min_p:.6g}")
            interior_certs.append((idx, (lo3, hi3)))

    assert len(interior_certs) == 13 and boundary_cert is not None

    lines = [
        "import Mordell.BoxReplay",
        "import Mordell.LocalContact",
        "",
        "/-! Kernel-checked Hessian positive definiteness and local nonnegativity certificates",
        "    for all 14 local contact boxes (`a..n`) of the twelve-point sharp certificate.",
        "    Boxes `0..11, 13` are 3D interior contact boxes certified via exact interval LDLᵀ",
        "    on their preconditioned 3×3 cubic-gap Hessians; box `12` is the Gram-boundary",
        "    contact box certified via its strictly positive inward derivative `G_t > 0` and",
        "    2×2 tangent Hessian. Generated by `tools/generate_local_boxes.py`. -/",
        "",
        "open scoped BigOperators Matrix",
        "",
        "namespace Mordell",
        "namespace TwelveLocalBoxes",
        "",
        "/-- Exact rational local contact boxes `0..13` (`a..n`) of the twelve-point sharp cover. -/",
        "def localBox (idx : Fin 14) : RationalBox 3 :=",
        "  match idx with",
    ]
    for idx, box in enumerate(boxes):
        lo_str = "![" + ", ".join(rat_lit(a) for a, _ in box) + "]"
        hi_str = "![" + ", ".join(rat_lit(b) for _, b in box) + "]"
        lines.append(f"  | ⟨{idx}, _⟩ => ⟨{lo_str}, {hi_str}⟩")

    lines.extend([
        "",
        "/-- Index map from the 13 interior contact boxes (`Fin 13`) into `Fin 14` (skipping boundary box `12`). -/",
        "def interiorIndex (k : Fin 13) : Fin 14 :=",
        "  if h : k.val < 12 then ⟨k.val, by omega⟩ else ⟨13, by decide⟩",
        "",
        "/-- Certified 3×3 preconditioned cubic-gap Hessian interval LDLᵀ boxes for all 13 interior contacts. -/",
        "def interiorHessianCert : Fin 13 → IntervalLDL3 := ![",
    ])
    cert_entries = []
    for orig_idx, (lo, hi) in interior_certs:
        cert_entries.append(
            f"  -- contact box {orig_idx}\n"
            f"  dyadicLDL3 {ENDPOINT_BITS}\n"
            f"    {lean_mat(lo, '      ')}\n"
            f"    {lean_mat(hi, '      ')}"
        )
    lines.append(",\n".join(cert_entries) + "]")
    lines.append("")
    lo_b, hi_b = boundary_cert
    lines.extend([
        "/-- Certified 2×2 boundary-tangent Hessian interval LDLᵀ box for Gram-boundary contact box `12`. -/",
        "def boundaryHessianCert : IntervalLDL2 :=",
        f"  dyadicLDL2 {ENDPOINT_BITS}",
        f"    {lean_mat(lo_b, '      ')}",
        f"    {lean_mat(hi_b, '      ')}",
        "",
        "/-- Certified strictly positive rational lower bound on `∂_t G` throughout boundary box `12`. -/",
        f"def boundaryInwardLower : ℚ := {rat_lit(boundary_gt_lo)}",
        "",
        "theorem boundaryInwardLower_pos : (0 : ℚ) < boundaryInwardLower := by decide +kernel",
        "",
    ])
    for k in range(13):
        lines.append(f"private theorem interior_ldl_{k} : (interiorHessianCert {k}).ok := by decide +kernel")
    lines.extend([
        "",
        "theorem interior_ldl_ok (k : Fin 13) : (interiorHessianCert k).ok := by",
        "  fin_cases k",
    ])
    for k in range(13):
        lines.append(f"  · exact interior_ldl_{k}")
    lines.extend([
        "",
        "theorem boundary_ldl_ok : boundaryHessianCert.ok := by decide +kernel",
        "",
        "/-- Every real symmetric matrix inside any of the 13 interior preconditioned Hessian boxes is PosDef. -/",
        "theorem interior_hessian_box_posDef (k : Fin 13) {H : Matrix (Fin 3) (Fin 3) ℝ}",
        "    (hs : H.IsHermitian)",
        "    (hb : ∀ i j, ((interiorHessianCert k).lower i j : ℝ) ≤ H i j ∧",
        "      H i j ≤ ((interiorHessianCert k).upper i j : ℝ)) :",
        "    H.PosDef :=",
        "  (interiorHessianCert k).sound (interior_ldl_ok k) hs hb",
        "",
        "/-- Every real symmetric matrix inside the boundary-tangent 2×2 Hessian box `12` is PosDef. -/",
        "theorem boundary_hessian_box_posDef {H : Matrix (Fin 2) (Fin 2) ℝ}",
        "    (hs : H.IsHermitian)",
        "    (hb : ∀ i j, (boundaryHessianCert.lower i j : ℝ) ≤ H i j ∧",
        "      H i j ≤ (boundaryHessianCert.upper i j : ℝ)) :",
        "    H.PosDef :=",
        "  boundaryHessianCert.sound boundary_ldl_ok hs hb",
        "",
        "/-- **Twelve-Point Interior Contact Box Nonnegativity**: combines `interiorHessianCert k`",
        "    directly with `LocalContact.interior_contact_box_nonneg_of_posDef` on any convex box `S`. -/",
        "theorem interior_contact_nonneg (k : Fin 13) {S : Set (Fin 3 → ℝ)} (hS : Convex ℝ S)",
        "    {P : (Fin 3 → ℝ) → ℝ} {grad : (Fin 3 → ℝ) → Fin 3 → ℝ}",
        "    {hess : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}",
        "    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ S) (hval : P x₀ = 0) (hgrad0 : grad x₀ = 0)",
        "    (hderiv1 : ∀ x ∈ S, ∀ d : Fin 3 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x₀ + t • d) ∈ S →",
        "      HasDerivAt (fun s => P (x₀ + s • d)) (d ⬝ᵥ grad (x₀ + t • d)) t)",
        "    (hderiv2 : ∀ x ∈ S, ∀ d : Fin 3 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x₀ + t • d) ∈ S →",
        "      HasDerivAt (fun s => d ⬝ᵥ grad (x₀ + s • d)) (d ⬝ᵥ (hess (x₀ + t • d) *ᵥ d)) t)",
        "    (hsym : ∀ y ∈ S, (hess y).IsHermitian)",
        "    (hbox : ∀ y ∈ S, ∀ i j, ((interiorHessianCert k).lower i j : ℝ) ≤ hess y i j ∧",
        "      hess y i j ≤ ((interiorHessianCert k).upper i j : ℝ)) :",
        "    ∀ x ∈ S, 0 ≤ P x :=",
        "  interior_contact_box_nonneg_of_posDef hS hx₀ hval hgrad0 hderiv1 hderiv2",
        "    (fun y hy => interior_hessian_box_posDef k (hsym y hy) (hbox y hy))",
        "",
        "/-- **Twelve-Point Gram-Boundary Contact Box Nonnegativity (Box 12)**: combines the",
        "    certified 2×2 tangent Hessian `boundaryHessianCert` and strict positive inward derivative",
        "    `boundaryInwardLower > 0` with `LocalContact.boundary_contact_box_nonneg`. -/",
        "theorem boundary_contact_nonneg {S2 : Set (Fin 2 → ℝ)} (hS2 : Convex ℝ S2)",
        "    {P Pt : (Fin 3 → ℝ) → ℝ}",
        "    {gradF : (Fin 2 → ℝ) → Fin 2 → ℝ} {hessF : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}",
        "    {y₀ : Fin 2 → ℝ} (hy₀ : y₀ ∈ S2)",
        "    (hval : P ![y₀ 0, y₀ 1, -Real.sqrt (y₀ 0 * y₀ 1)] = 0) (hgrad0 : gradF y₀ = 0)",
        "    (hderiv1 : ∀ y ∈ S2, ∀ d : Fin 2 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (y₀ + t • d) ∈ S2 →",
        "      HasDerivAt (fun s => P ![(y₀ + s • d) 0, (y₀ + s • d) 1,",
        "        -Real.sqrt ((y₀ + s • d) 0 * (y₀ + s • d) 1)]) (d ⬝ᵥ gradF (y₀ + t • d)) t)",
        "    (hderiv2 : ∀ y ∈ S2, ∀ d : Fin 2 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (y₀ + t • d) ∈ S2 →",
        "      HasDerivAt (fun s => d ⬝ᵥ gradF (y₀ + s • d)) (d ⬝ᵥ (hessF (y₀ + t • d) *ᵥ d)) t)",
        "    (hsym : ∀ y ∈ S2, (hessF y).IsHermitian)",
        "    (hbox : ∀ y ∈ S2, ∀ i j, (boundaryHessianCert.lower i j : ℝ) ≤ hessF y i j ∧",
        "      hessF y i j ≤ (boundaryHessianCert.upper i j : ℝ))",
        "    {u v t : ℝ} (huv : ![u, v] ∈ S2) (hu : 0 ≤ u) (hv : 0 ≤ v) (hgram : t ^ 2 ≤ u * v)",
        "    (hPt_deriv : ∀ τ ∈ Set.Icc (-Real.sqrt (u * v)) t,",
        "      HasDerivAt (fun s => P ![u, v, s]) (Pt ![u, v, τ]) τ)",
        "    (hPt_bound : ∀ τ ∈ Set.Icc (-Real.sqrt (u * v)) t, (boundaryInwardLower : ℝ) ≤ Pt ![u, v, τ]) :",
        "    0 ≤ P ![u, v, t] := by",
        "  have hface : 0 ≤ P ![u, v, -Real.sqrt (u * v)] := by",
        "    have h2 := interior_contact_box_nonneg_of_posDef",
        "      (P := fun y : Fin 2 → ℝ => P ![y 0, y 1, -Real.sqrt (y 0 * y 1)])",
        "      hS2 hy₀ hval hgrad0 hderiv1 hderiv2",
        "      (fun y hy => boundary_hessian_box_posDef (hsym y hy) (hbox y hy))",
        "      ![u, v] huv",
        "    simpa using h2",
        "  have hpos_inward : (0 : ℝ) < (boundaryInwardLower : ℝ) := by exact_mod_cast boundaryInwardLower_pos",
        "  exact boundary_contact_box_nonneg hu hv hgram hface hPt_deriv",
        "    (fun τ hτ => le_trans hpos_inward.le (hPt_bound τ hτ))",
        "",
        "end TwelveLocalBoxes",
        "end Mordell",
    ])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    out_path = Path(__file__).resolve().parents[1] / "Mordell/TwelveLocalBoxes.lean"
    out_path.write_text(emit_twelve_local_boxes(), encoding="utf-8", newline="\n")
    print("Wrote Mordell/TwelveLocalBoxes.lean")
