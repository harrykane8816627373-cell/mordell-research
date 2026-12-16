import Mordell.GeneralNRecurrence
import Mordell.SubsetDomain
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# General-`n` Second-Order Stability Operator & Double-Strengthened Thin-Strip Spectral Capacity

This module formalizes the full general-`n` complex stability matrix `B`, its exact operator-norm
bound `‖B‖_op ≤ λ = (n - 1) / 2`, the thin-strip spectral capacity theorem of
`studies/distribution-geometry/SUBSET_GEOMETRY.md`, AND two genuinely new finite-`n`/finite-`m`
improvements proved from first principles:

1. **Full General-`n` Stability Operator Norm (`n ≥ 2`)**:
   From `Variational.secondVariation_nonneg`, defining the complex symmetric matrix
   `B_{ij} = -(z_i - z_j)^{-2}` (`i ≠ j`), `B_{ii} = ∑_{l ≠ i} (z_i - z_l)^{-2}`, we prove:
   - Exact translation kernel `B · 1 = 0` (`∑_j B_{ij} = 0`),
   - Full complex quadratic bound `‖v^T B v‖ ≤ λ ‖v‖_2^2`,
   - Full complex bilinear / operator norm bound `‖u^T B v‖ ≤ λ ‖u‖_2 ‖v‖_2` and
     `‖B v‖_2 ≤ λ ‖v‖_2` for EVERY maximizer and EVERY `n ≥ 2`,
   - Sharp local minimum squared distance `2 n / (n - 1)^2 ≤ |z_i - z_j|^2` via `1^⊥` projection.
2. **NEW Boundary-Trimmed Odd-Hop Telescope Identity & Bound**:
   For any ordered longitudinal coordinates `x_0 < … < x_{m-1}` with consecutive gaps `≥ δ_0`
   and span `≤ L`, and any hop `1 ≤ k < m` with `v_k = min(k, m - k)`:
   `∑_{i=0}^{m-k-1} (x_{i+k} - x_i) = ∑_{r=0}^{v_k-1} (x_{m-1-r} - x_r) ≤ v_k L - v_k (v_k - 1) δ_0`.
   For every `m ≥ 5` this strictly tightens the `v_k L` upper bound used in `SUBSET_GEOMETRY.md`.
3. **NEW Double-Strengthened Thin-Strip Spectral Capacity Theorem**:
   Combining the boundary-trimmed odd-hop telescope on the LHS with **orthogonal projection onto
   the translation kernel `1^⊥`** on the RHS (`B · 1 = 0`, multiplying the RHS by
   `√((1 - h/n)(1 - (m - h)/n)) < 1`), we prove a strictly stronger finite-`n`/finite-`m`
   spectral capacity inequality, recover `SUBSET_GEOMETRY.md` Theorem 1 and the `n`-free
   microscopic strip bound as immediate corollaries, prove the exact collinear length bound
   `L^2 ≥ 4 a_m / ((n - 1) m)` and the exact Mathlib limit `a_m / m^3 → π^2 / 8` (yielding
   the collinear density ceiling `√2 / π`), and certify concrete `n = 200, m = 20, W = 1/100`
   rectangle exclusions both at `L = 27/10` (`SUBSET_GEOMETRY.md` §3) and strictly beyond the
   old ceilings at `L = 14/5 = 2.80` (local) and `L = 57/20 = 2.85` (global).
-/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Mordell
namespace GeneralNSpectralStrip

open GeneralNRecurrence

/-! ### 1. General-`n` second-order stability matrix `B` and full complex operator norm -/

/-- Complex symmetric second-order stability matrix `B` of a configuration `z`:
    `B_{ij} = -(z_i - z_j)^{-2}` for `i ≠ j` and `B_{ii} = ∑_{l ≠ i} (z_i - z_l)^{-2}`. -/
def stabilityMatrix {n : ℕ} (z : Configuration n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then ∑ l : Fin n, if i = l then 0 else ((z i - z l)⁻¹) ^ 2
    else -(((z i - z j)⁻¹) ^ 2)

theorem stabilityMatrix_symm {n : ℕ} (z : Configuration n) (i j : Fin n) :
    stabilityMatrix z i j = stabilityMatrix z j i := by
  unfold stabilityMatrix
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    have hsub : z j - z i = -(z i - z j) := by ring
    rw [hsub, inv_neg, neg_sq]

/-- Exact translation kernel: every row of `stabilityMatrix z` sums to `0` (`B · 1 = 0`). -/
theorem stabilityMatrix_row_sum {n : ℕ} (z : Configuration n) (i : Fin n) :
    (∑ j : Fin n, stabilityMatrix z i j) = 0 := by
  have h := Finset.add_sum_erase Finset.univ (fun j => stabilityMatrix z i j) (Finset.mem_univ i)
  dsimp only at h
  rw [← h]
  have hdiag : stabilityMatrix z i i = ∑ l ∈ Finset.univ.erase i, ((z i - z l)⁻¹) ^ 2 := by
    simp only [stabilityMatrix, Matrix.of_apply, ↓reduceIte]
    have h1 := Finset.add_sum_erase Finset.univ (fun l : Fin n => if i = l then (0 : ℂ) else ((z i - z l)⁻¹) ^ 2) (Finset.mem_univ i)
    dsimp only at h1
    rw [if_pos rfl, zero_add] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [if_neg (Finset.mem_erase.mp hl).1.symm]
  have hoff : (∑ j ∈ Finset.univ.erase i, stabilityMatrix z i j) =
      -(∑ j ∈ Finset.univ.erase i, ((z i - z j)⁻¹) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [stabilityMatrix, (Finset.mem_erase.mp hj).1.symm]
  rw [hdiag, hoff, add_neg_cancel]

/-- Exact column sum zero (`1^T B = 0`), by symmetry of `B`. -/
theorem stabilityMatrix_col_sum {n : ℕ} (z : Configuration n) (j : Fin n) :
    (∑ i : Fin n, stabilityMatrix z i j) = 0 := by
  simp_rw [stabilityMatrix_symm z _ j]
  exact stabilityMatrix_row_sum z j

/-- Translation-kernel invariance of the complex bilinear form `u^T B v`:
    shifting `u` and `v` by arbitrary complex constants leaves `u^T B v` unchanged. -/
theorem stabilityMatrix_bilinear_shift {n : ℕ} (z : Configuration n)
    (u v : Configuration n) (α β : ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * (u i - α) * (v j - β)) =
      ∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * u i * v j := by
  have hexp (i j : Fin n) :
      stabilityMatrix z i j * (u i - α) * (v j - β) =
        stabilityMatrix z i j * u i * v j -
          (β * u i) * stabilityMatrix z i j -
          (α * v j) * stabilityMatrix z i j +
          (α * β) * stabilityMatrix z i j := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (β * u i) * stabilityMatrix z i j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, stabilityMatrix_row_sum, mul_zero]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (α * v j) * stabilityMatrix z i j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, stabilityMatrix_col_sum, mul_zero]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, (α * β) * stabilityMatrix z i j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, stabilityMatrix_row_sum, mul_zero]
  rw [h1, h2, h3]; ring

/-- Quadratic form identity: `v^T B v = ∑_{i < j} ((v_i - v_j) / (z_i - z_j))^2`. -/
theorem stabilityMatrix_quad_eq_pairSum {n : ℕ} (z v : Configuration n) :
    (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * v i * v j) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then ((v i - v j) / (z i - z j)) ^ 2 else 0 := by
  let g (i j : Fin n) : ℂ := if i = j then 0 else ((v i - v j) / (z i - z j)) ^ 2
  have hgsym (i j : Fin n) : g i j = g j i := by
    dsimp only [g]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij)]
      have h1 : (v j - v i) / (z j - z i) = (v i - v j) / (z i - z j) := by
        rw [show v j - v i = -(v i - v j) by ring, show z j - z i = -(z i - z j) by ring, neg_div_neg_eq]
      rw [h1]
  have hdouble : (2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, if i < j then ((v i - v j) / (z i - z j)) ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, g i j := by
    have hsplit (i j : Fin n) : g i j =
        (if i < j then ((v i - v j) / (z i - z j)) ^ 2 else 0) +
        (if j < i then ((v i - v j) / (z i - z j)) ^ 2 else 0) := by
      dsimp only [g]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [ne_of_lt hlt, hlt, not_lt_of_gt hlt]
      · simp
      · simp [ne_of_gt hgt, hgt, not_lt_of_gt hgt]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then ((v i - v j) / (z i - z j)) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then ((v i - v j) / (z i - z j)) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · rw [if_pos h, if_pos h]
        rw [show v j - v i = -(v i - v j) by ring, show z j - z i = -(z i - z j) by ring, neg_div_neg_eq]
      · simp [h]
    rw [hswap]; ring
  have hBdouble : (2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * v i * v j) =
      ∑ i : Fin n, ∑ j : Fin n, g i j := by
    have hdiag_split (i : Fin n) :
        (∑ j : Fin n, stabilityMatrix z i j * v i * v j) =
          (∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i ^ 2) -
          (∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i * v j) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j => stabilityMatrix z i j * v i * v j) (Finset.mem_univ i)
      dsimp only at h1
      rw [← h1]
      have hdiag : stabilityMatrix z i i * v i * v i =
          ∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i ^ 2 := by
        simp only [stabilityMatrix, Matrix.of_apply, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
      have hoff : (∑ j ∈ Finset.univ.erase i, stabilityMatrix z i j * v i * v j) =
          -(∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i * v j) := by
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j : Fin n => if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i * v j) (Finset.mem_univ i)
        dsimp only at h2
        rw [if_pos rfl, zero_add] at h2
        rw [← h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [stabilityMatrix, (Finset.mem_erase.mp hj).1.symm]
      rw [hdiag, hoff]; ring
    simp_rw [hdiag_split, Finset.sum_sub_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (Ne.symm hij)]
        rw [show z j - z i = -(z i - z j) by ring, inv_neg, neg_sq]
    have hcomb :
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v j ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else ((z i - z j)⁻¹) ^ 2 * v i * v j) =
        ∑ i : Fin n, ∑ j : Fin n, g i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [if_neg hij, div_eq_mul_inv]; ring
    linear_combination hcomb + hswap
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  exact mul_left_cancel₀ h2 (hBdouble.trans hdouble.symm)

/-- Phase-rotation lemma: for every `w : ℂ`, there exists a unit complex number `ω` with
    `Complex.normSq ω = 1` and `(ω ^ 2 * w).re = -‖w‖`. -/
private lemma exists_unit_sq_mul_re_eq_neg_norm (w : ℂ) :
    ∃ ω : ℂ, Complex.normSq ω = 1 ∧ (ω ^ 2 * w).re = -‖w‖ := by
  let θ : ℝ := (Real.pi - Complex.arg w) / 2
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  · have hsq : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 =
        -Complex.exp ((-(Complex.arg w : ℂ)) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * ((θ : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I + (-(Complex.arg w : ℂ)) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hsq]
    have hpolar := Complex.norm_mul_exp_arg_mul_I w
    have hmul : -Complex.exp ((-(Complex.arg w : ℂ)) * Complex.I) * w = -(‖w‖ : ℂ) := by
      conv_lhs => rhs; rw [← hpolar]
      have hexp : Complex.exp ((-(Complex.arg w : ℂ)) * Complex.I) *
          Complex.exp ((Complex.arg w : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have : (-(Complex.arg w : ℂ)) * Complex.I + (Complex.arg w : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero]
      calc -Complex.exp (-(Complex.arg w : ℂ) * Complex.I) *
              ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I))
          = -(‖w‖ : ℂ) * (Complex.exp (-(Complex.arg w : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by ring
        _ = -(‖w‖ : ℂ) := by rw [hexp, mul_one]
    rw [hmul, Complex.neg_re, Complex.ofReal_re]

/-- **Complex Quadratic Norm Bound**: for EVERY `n ≥ 2`, `q > 0`, maximizer `z` at mass `q`,
    and EVERY complex test vector `v`, `‖v^T B v‖ ≤ ((pairCount n) / q) * mass v`. -/
theorem stabilityMatrix_quadratic_le {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 1 < n) (hq : 0 < q) (hz : IsMaximizer q z) (v : Configuration n) :
    ‖∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * v i * v j‖ ≤
      ((pairCount n : ℝ) / q) * mass v := by
  let S : ℂ := ∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * v i * v j
  obtain ⟨ω, hω1, hωre⟩ := exists_unit_sq_mul_re_eq_neg_norm S
  have h2nd := secondVariation_nonneg hn hq hz (scale ω v)
  have hmass_s : mass (scale ω v) = mass v := by rw [mass_scale, hω1, one_mul]
  have hpair_re : pairSum (fun i j => (((scale ω v i - scale ω v j) / (z i - z j)) ^ 2).re) =
      (ω ^ 2 * S).re := by
    have hqeq := stabilityMatrix_quad_eq_pairSum z (scale ω v)
    have hscale : (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * scale ω v i * scale ω v j) =
        ω ^ 2 * S := by
      dsimp only [S, scale]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hscale] at hqeq
    have hre := congrArg Complex.re hqeq
    rw [Complex.re_sum] at hre
    unfold pairSum
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hmass_s, hpair_re, hωre] at h2nd
  linarith

/-- **Full Complex Bilinear Operator Bound** (polarization + parallelogram law + optimal scaling):
    for EVERY `n ≥ 2`, `q > 0`, maximizer `z` at mass `q`, and ALL `u, v : Configuration n`:
    `‖u^T B v‖ ≤ ((pairCount n) / q) * √(mass u * mass v)`. -/
theorem stabilityMatrix_bilinear_le {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 1 < n) (hq : 0 < q) (hz : IsMaximizer q z) (u v : Configuration n) :
    ‖∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * u i * v j‖ ≤
      ((pairCount n : ℝ) / q) * Real.sqrt (mass u * mass v) := by
  let lam : ℝ := (pairCount n : ℝ) / q
  -- Polarization bound: ‖x^T B y‖ ≤ (lam / 2) * (mass x + mass y)
  have hpol (x y : Configuration n) :
      ‖∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * x i * y j‖ ≤
        (lam / 2) * (mass x + mass y) := by
    let Q (w : Configuration n) : ℂ := ∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * w i * w j
    have hid : (4 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * x i * y j) =
        Q (fun i => x i + y i) - Q (fun i => x i - y i) := by
      dsimp only [Q]
      rw [← Finset.sum_sub_distrib]
      have hsub : (∑ i : Fin n, (∑ j : Fin n, stabilityMatrix z i j * (x i + y i) * (x j + y j) -
            ∑ j : Fin n, stabilityMatrix z i j * (x i - y i) * (x j - y j))) =
          2 * (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * x i * y j) +
          2 * (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * y i * x j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hswap : (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * y i * x j) =
          ∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * x i * y j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [stabilityMatrix_symm z j i]; ring
      rw [hsub, hswap]; ring
    have hnorm4 : 4 * ‖∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * x i * y j‖ ≤
        ‖Q (fun i => x i + y i)‖ + ‖Q (fun i => x i - y i)‖ := by
      have h1 := congrArg norm hid
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at h1
      rw [h1]
      exact norm_sub_le _ _
    have hpar : mass (fun i => x i + y i) + mass (fun i => x i - y i) = 2 * (mass x + mass y) := by
      unfold mass
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have hq1 := stabilityMatrix_quadratic_le hn hq hz (fun i => x i + y i)
    have hq2 := stabilityMatrix_quadratic_le hn hq hz (fun i => x i - y i)
    change ‖Q (fun i => x i + y i)‖ ≤ lam * mass (fun i => x i + y i) at hq1
    change ‖Q (fun i => x i - y i)‖ ≤ lam * mass (fun i => x i - y i) at hq2
    have hsum : lam * mass (fun i => x i + y i) + lam * mass (fun i => x i - y i) =
        2 * lam * (mass x + mass y) := by
      rw [← mul_add, hpar]; ring
    linarith [hnorm4, hsum, hq1, hq2]
  have hmu_nn : 0 ≤ mass u := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hmv_nn : 0 ≤ mass v := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  by_cases hmu0 : mass u = 0
  · have hu0 (i : Fin n) : u i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).mp hmu0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp h
    have hzero : (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * u i * v j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hu0 i, mul_zero, zero_mul]
    rw [hzero, norm_zero, hmu0, zero_mul, Real.sqrt_zero, mul_zero]
  · by_cases hmv0 : mass v = 0
    · have hv0 (j : Fin n) : v j = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))).mp hmv0 j (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp h
      have hzero : (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * u i * v j) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hv0 j, mul_zero]
      rw [hzero, norm_zero, hmv0, mul_zero, Real.sqrt_zero, mul_zero]
    · have hmu_pos : 0 < mass u := lt_of_le_of_ne hmu_nn (Ne.symm hmu0)
      have hmv_pos : 0 < mass v := lt_of_le_of_ne hmv_nn (Ne.symm hmv0)
      let t : ℝ := Real.sqrt (Real.sqrt (mass v) / Real.sqrt (mass u))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hmv_pos) (Real.sqrt_pos.mpr hmu_pos))
      have ht_sq : t ^ 2 = Real.sqrt (mass v) / Real.sqrt (mass u) :=
        Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hscaled := hpol (scale (t : ℂ) u) (scale ((t⁻¹ : ℝ) : ℂ) v)
      have hbil_eq : (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * scale (t : ℂ) u i * scale ((t⁻¹ : ℝ) : ℂ) v j) =
          ∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * u i * v j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [scale]
        have htC : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one]
        calc stabilityMatrix z i j * ((t : ℂ) * u i) * (((t⁻¹ : ℝ) : ℂ) * v j)
            = ((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (stabilityMatrix z i j * u i * v j) := by ring
          _ = stabilityMatrix z i j * u i * v j := by rw [htC, one_mul]
      have hmass_sum : mass (scale (t : ℂ) u) + mass (scale ((t⁻¹ : ℝ) : ℂ) v) =
          2 * Real.sqrt (mass u * mass v) := by
        rw [mass_scale, mass_scale, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq,
          inv_pow, ht_sq, Real.sqrt_mul hmu_nn, inv_div]
        have hsu : Real.sqrt (mass u) ≠ 0 := (Real.sqrt_pos.mpr hmu_pos).ne'
        have hsv : Real.sqrt (mass v) ≠ 0 := (Real.sqrt_pos.mpr hmv_pos).ne'
        have hu_sq : Real.sqrt (mass u) ^ 2 = mass u := Real.sq_sqrt hmu_nn
        have hv_sq : Real.sqrt (mass v) ^ 2 = mass v := Real.sq_sqrt hmv_nn
        have h1 : Real.sqrt (mass v) / Real.sqrt (mass u) * mass u = Real.sqrt (mass u) * Real.sqrt (mass v) := by
          rw [div_mul_eq_mul_div, div_eq_iff hsu]
          calc Real.sqrt (mass v) * mass u = Real.sqrt (mass v) * Real.sqrt (mass u) ^ 2 := by rw [hu_sq]
            _ = Real.sqrt (mass u) * Real.sqrt (mass v) * Real.sqrt (mass u) := by ring
        have h2 : Real.sqrt (mass u) / Real.sqrt (mass v) * mass v = Real.sqrt (mass u) * Real.sqrt (mass v) := by
          rw [div_mul_eq_mul_div, div_eq_iff hsv]
          calc Real.sqrt (mass u) * mass v = Real.sqrt (mass u) * Real.sqrt (mass v) ^ 2 := by rw [hv_sq]
            _ = Real.sqrt (mass u) * Real.sqrt (mass v) * Real.sqrt (mass v) := by ring
        rw [h1, h2]; ring
      rw [hbil_eq, hmass_sum] at hscaled
      linarith

/-- **Full `ℓ² → ℓ²` Operator Norm Bound**: for EVERY `n ≥ 2`, `q > 0`, maximizer `z` at mass `q`,
    and EVERY complex vector `v`, `‖B v‖_2^2 ≤ ((pairCount n) / q)^2 * ‖v‖_2^2`. -/
theorem stabilityMatrix_opNorm_le {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 1 < n) (hq : 0 < q) (hz : IsMaximizer q z) (v : Configuration n) :
    mass (fun i => ∑ j : Fin n, stabilityMatrix z i j * v j) ≤
      ((pairCount n : ℝ) / q) ^ 2 * mass v := by
  let Bv : Configuration n := fun i => ∑ j : Fin n, stabilityMatrix z i j * v j
  let w : Configuration n := fun i => conj (Bv i)
  have hmw : mass w = mass Bv := by
    unfold mass w; refine Finset.sum_congr rfl fun i _ => Complex.normSq_conj (Bv i)
  have hbil : (∑ i : Fin n, ∑ j : Fin n, stabilityMatrix z i j * w i * v j) = (mass Bv : ℂ) := by
    have h1 (i : Fin n) : (∑ j : Fin n, stabilityMatrix z i j * w i * v j) = w i * Bv i := by
      dsimp only [Bv]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    unfold mass
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    rw [mul_comm, Complex.mul_conj]
  have hBv_nn : 0 ≤ mass Bv := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hv_nn : 0 ≤ mass v := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hle := stabilityMatrix_bilinear_le hn hq hz w v
  rw [hbil, hmw, Complex.norm_real, Real.norm_of_nonneg hBv_nn] at hle
  have hsq : mass Bv ^ 2 ≤ (((pairCount n : ℝ) / q) * Real.sqrt (mass Bv * mass v)) ^ 2 :=
    pow_le_pow_left₀ hBv_nn hle 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hBv_nn hv_nn)] at hsq
  by_cases h0 : mass Bv = 0
  · rw [h0]; positivity
  · have hpos : 0 < mass Bv := lt_of_le_of_ne hBv_nn (Ne.symm h0)
    nlinarith

/-- **Sharp Local Minimum Squared Distance** (`SUBSET_GEOMETRY.md` §1):
    For EVERY `n ≥ 2` and EVERY mass-`n` maximizer `z` (in fact any configuration obeying the
    second-order stability norm bound), `2 n / (n - 1)^2 ≤ |z_i - z_j|^2` for all `i ≠ j`.
    Proved in 5 lines by projecting `e_i, e_j` onto the translation kernel `1^⊥`. -/
theorem local_min_distanceSq_of_maximizer {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {i j : Fin n} (hij : i ≠ j) :
    2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ distanceSq z i j := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinj := injective_of_maximizer (by omega : 1 < n) hn_pos hz
  let ei : Configuration n := fun k => if k = i then 1 else 0
  let ej : Configuration n := fun k => if k = j then 1 else 0
  let c : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ)
  let u : Configuration n := fun k => ei k - c
  let v : Configuration n := fun k => ej k - c
  have hbil : (∑ a : Fin n, ∑ b : Fin n, stabilityMatrix z a b * u a * v b) =
      -((z i - z j)⁻¹) ^ 2 := by
    rw [stabilityMatrix_bilinear_shift z ei ej c c]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [ei, ej, stabilityMatrix, hij]
      · intro b _ hbj; simp [ej, hbj]
      · simp
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ => by simp [ei, hai]
    · simp
  have hmass_e (p : Fin n) : mass (fun k : Fin n => (if k = p then (1 : ℂ) else 0) - c) =
      ((n : ℝ) - 1) / (n : ℝ) := by
    unfold mass
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => Complex.normSq ((if k = p then (1 : ℂ) else 0) - c)) (Finset.mem_univ p)
    dsimp only at hsplit
    rw [← hsplit, if_pos rfl]
    have h1 : Complex.normSq ((1 : ℂ) - c) = (1 - 1 / (n : ℝ)) ^ 2 := by
      dsimp only [c]; rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.normSq_ofReal, ← sq]
    have hrest : (∑ k ∈ Finset.univ.erase p, Complex.normSq ((if k = p then (1 : ℂ) else 0) - c)) =
        ((n : ℝ) - 1) * (1 / (n : ℝ)) ^ 2 := by
      have hterm (k : Fin n) (hk : k ∈ Finset.univ.erase p) :
          Complex.normSq ((if k = p then (1 : ℂ) else 0) - c) = (1 / (n : ℝ)) ^ 2 := by
        rw [if_neg (Finset.mem_erase.mp hk).1, zero_sub, Complex.normSq_neg]
        dsimp only [c]; rw [Complex.normSq_ofReal, ← sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [h1, hrest]; field_simp [hn_pos.ne']; ring
  have hle := stabilityMatrix_bilinear_le (by omega : 1 < n) hn_pos hz u v
  rw [hbil, hmass_e i, hmass_e j, ← sq, Real.sqrt_sq (div_nonneg hn1_pos.le hn_pos.le),
    pairCount_formula, norm_neg, norm_pow, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq] at hle
  have hd_pos : 0 < distanceSq z i j := distanceSq_pos hinj hij
  have hsimp_rhs : (n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) =
      ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']
  rw [hsimp_rhs] at hle
  change (distanceSq z i j)⁻¹ ≤ ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) at hle
  rw [div_le_iff₀ (sq_pos_of_pos hn1_pos)]
  have hmul := mul_le_mul_of_nonneg_left hle hd_pos.le
  rw [mul_inv_cancel₀ hd_pos.ne'] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (mul_pos two_pos hn_pos).le
  have hcancel : ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) * (2 * (n : ℝ)) = ((n : ℝ) - 1) ^ 2 :=
    div_mul_cancel₀ _ (mul_pos two_pos hn_pos).ne'
  nlinarith

/-! ### 2. NEW Boundary-trimmed odd-hop telescope & convexity of `(t^2 + W^2)⁻¹` -/

/-- Exact telescoping identity for `k`-hop sums:
    for `1 ≤ k < m` and `v_k = min k (m - k)`,
    `∑_{i=0}^{m-k-1} (x(i + k) - x(i)) = ∑_{r=0}^{v_k-1} (x(m - 1 - r) - x(r))`. -/
theorem odd_hop_telescope_identity {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (x : Fin m → ℝ) :
    (∑ i : Fin (m - k), (x ⟨i.val + k, by omega⟩ - x ⟨i.val, by omega⟩)) =
      ∑ r : Fin (min k (m - k)), (x ⟨m - 1 - r.val, by omega⟩ - x ⟨r.val, by omega⟩) := by
  let v := min k (m - k)
  -- Express both sides over Finset.range using an extended function f : ℕ → ℝ
  let f : ℕ → ℝ := fun j => if h : j < m then x ⟨j, h⟩ else 0
  have hLHS : (∑ i : Fin (m - k), (x ⟨i.val + k, by omega⟩ - x ⟨i.val, by omega⟩)) =
      (∑ j ∈ Finset.Ico k m, f j) - (∑ j ∈ Finset.Ico 0 (m - k), f j) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · have h1 : (∑ i : Fin (m - k), x ⟨i.val + k, by omega⟩) = ∑ i : Fin (m - k), f (i.val + k) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [f]; rw [dif_pos (by omega)]
      rw [h1, Fin.sum_univ_eq_sum_range (fun i => f (i + k)) (m - k)]
      refine Finset.sum_bij (fun i _ => i + k) ?_ ?_ ?_ ?_
      · intro i hi; dsimp only; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; dsimp only at h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro _ _; rfl
    · have h2 : (∑ i : Fin (m - k), x ⟨i.val, by omega⟩) = ∑ i : Fin (m - k), f i.val :=
        Finset.sum_congr rfl fun i _ => by dsimp only [f]; rw [dif_pos (by omega)]
      rw [h2, Fin.sum_univ_eq_sum_range f (m - k)]
      refine Finset.sum_bij (fun i _ => i) ?_ ?_ ?_ ?_
      · intro i hi; dsimp only; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; exact h
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · intro _ _; rfl
  have hRHS : (∑ r : Fin v, (x ⟨m - 1 - r.val, by omega⟩ - x ⟨r.val, by omega⟩)) =
      (∑ j ∈ Finset.Ico (m - v) m, f j) - (∑ j ∈ Finset.Ico 0 v, f j) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · have h1 : (∑ r : Fin v, x ⟨m - 1 - r.val, by omega⟩) = ∑ r : Fin v, f (m - 1 - r.val) :=
        Finset.sum_congr rfl fun r _ => by dsimp only [f]; rw [dif_pos (by omega)]
      rw [h1, Fin.sum_univ_eq_sum_range (fun r => f (m - 1 - r)) v]
      refine Finset.sum_bij (fun r _ => m - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; dsimp only; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; dsimp only [v] at *; omega
      · intro r₁ hr₁ r₂ hr₂ h
        dsimp only at h; rw [Finset.mem_range] at hr₁ hr₂; dsimp only [v] at *; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; dsimp only [v] at *
        exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    · have h2 : (∑ r : Fin v, x ⟨r.val, by omega⟩) = ∑ r : Fin v, f r.val :=
        Finset.sum_congr rfl fun r _ => by dsimp only [f]; rw [dif_pos (by dsimp only [v] at *; omega)]
      rw [h2, Fin.sum_univ_eq_sum_range f v]
      refine Finset.sum_bij (fun r _ => r) ?_ ?_ ?_ ?_
      · intro r hr; dsimp only; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
      · intro r₁ _ r₂ _ h; exact h
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · intro _ _; rfl
  rw [hLHS, hRHS]
  by_cases hle : k ≤ m - k
  · have hv : v = k := min_eq_left hle
    rw [hv]
    have hsplit1 : (∑ j ∈ Finset.Ico k m, f j) =
        (∑ j ∈ Finset.Ico k (m - k), f j) + (∑ j ∈ Finset.Ico (m - k) m, f j) :=
      (Finset.sum_Ico_consecutive f hle (by omega)).symm
    have hsplit2 : (∑ j ∈ Finset.Ico 0 (m - k), f j) =
        (∑ j ∈ Finset.Ico 0 k, f j) + (∑ j ∈ Finset.Ico k (m - k), f j) :=
      (Finset.sum_Ico_consecutive f (Nat.zero_le k) hle).symm
    rw [hsplit1, hsplit2]; ring
  · have hv : v = m - k := min_eq_right (Nat.le_of_not_ge hle)
    rw [hv, show m - (m - k) = k by omega]

/-- **NEW Boundary-Trimmed Odd-Hop Telescope Bound**:
    If `x_0, …, x_{m-1}` satisfies `x(j+1) - x(j) ≥ δ_0` for all `j < m - 1` and
    `x(m - 1) - x(0) ≤ L`, then for every `1 ≤ k < m` with `v_k = min(k, m - k)`:
    `∑_{i=0}^{m-k-1} (x(i + k) - x(i)) ≤ v_k * L - v_k * (v_k - 1) * δ_0`. -/
theorem odd_hop_telescope_trimmed {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {x : Fin m → ℝ} {δ0 L : ℝ}
    (hgap : ∀ j : Fin (m - 1), δ0 ≤ x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)
    (hspan : x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ ≤ L) :
    (∑ i : Fin (m - k), (x ⟨i.val + k, by omega⟩ - x ⟨i.val, by omega⟩)) ≤
      ((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ0 := by
  have hstep : ∀ a b : ℕ, (ha : a ≤ b) → (hb : b < m) →
      ((b - a : ℕ) : ℝ) * δ0 ≤ x ⟨b, hb⟩ - x ⟨a, by omega⟩ := by
    intro a b ha hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b' ih =>
      by_cases hab : a = b' + 1
      · subst hab; simp
      · have ih' := ih (by omega) (by omega)
        have hg := hgap ⟨b', by omega⟩
        have hsub : ((b' + 1 - a : ℕ) : ℝ) = ((b' - a : ℕ) : ℝ) + 1 := by
          rw [show b' + 1 - a = (b' - a) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [hsub]; linarith
  rw [odd_hop_telescope_identity hk1 hkm x]
  let v := min k (m - k)
  have hterm (r : Fin v) :
      x ⟨m - 1 - r.val, by omega⟩ - x ⟨r.val, by omega⟩ ≤ L - 2 * (r.val : ℝ) * δ0 := by
    have hleft := hstep 0 r.val (Nat.zero_le _) (by omega)
    have hright := hstep (m - 1 - r.val) (m - 1) (by omega) (by omega)
    have hr1 : m - 1 - (m - 1 - r.val) = r.val := by
      have : r.val < v := r.isLt
      dsimp only [v] at this; omega
    rw [Nat.sub_zero] at hleft
    rw [hr1] at hright
    linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hterm r
  have hsum_rhs : (∑ r : Fin v, (L - 2 * (r.val : ℝ) * δ0)) =
      (v : ℝ) * L - ∑ r : Fin v, 2 * (r.val : ℝ) * δ0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_rhs] at hsum
  have hsum_r : (∑ r : Fin v, 2 * (r.val : ℝ) * δ0) = (((v * (v - 1) : ℕ) : ℝ)) * δ0 := by
    have h1 : (∑ r : Fin v, 2 * (r.val : ℝ) * δ0) = (2 * ∑ r : Fin v, (r.val : ℝ)) * δ0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]; congr 1
    have hnat : 2 * (∑ r ∈ Finset.range v, r) = v * (v - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two v
    have hcast : (2 : ℝ) * (∑ r : Fin v, (r.val : ℝ)) = ((2 * ∑ r ∈ Finset.range v, r : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← Fin.sum_univ_eq_sum_range (fun r : ℕ => r) v, Nat.cast_sum]
    rw [hcast, hnat]
  rw [hsum_r] at hsum
  exact hsum

/-- Convexity and antitonicity of `F(t) = (t^2 + W^2)⁻¹` on `[δ_0, ∞)` whenever `0 ≤ W < δ_0`. -/
private lemma inv_sq_add_convexOn {W δ0 : ℝ} (hW : 0 ≤ W) (hWδ : W < δ0) :
    ConvexOn ℝ (Set.Ici δ0) (fun t : ℝ => (t ^ 2 + W ^ 2)⁻¹) := by
  have hδ0 : 0 < δ0 := lt_of_le_of_lt hW hWδ
  let F : ℝ → ℝ := fun t => (t ^ 2 + W ^ 2)⁻¹
  let F' : ℝ → ℝ := fun t => -(2 * t) / (t ^ 2 + W ^ 2) ^ 2
  let F'' : ℝ → ℝ := fun t => (6 * t ^ 2 - 2 * W ^ 2) / (t ^ 2 + W ^ 2) ^ 3
  have hd1 (t : ℝ) (ht : 0 < t) : HasDerivAt F (F' t) t := by
    have hden : t ^ 2 + W ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_id t).pow 2).add_const (W ^ 2)
    convert h.inv hden using 1
    dsimp only [F']; simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
  have hd2 (t : ℝ) (ht : 0 < t) : HasDerivAt F' (F'' t) t := by
    have hden : t ^ 2 + W ^ 2 ≠ 0 := by positivity
    have hnum := ((hasDerivAt_id t).const_mul 2).neg
    have hbot := (((hasDerivAt_id t).pow 2).add_const (W ^ 2)).pow 2
    convert hnum.div hbot (pow_ne_zero 2 hden) using 1
    dsimp only [F'']; simp only [Pi.pow_apply, Pi.neg_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hden]; ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici δ0)
  · exact fun t ht => (hd1 t (lt_of_lt_of_le hδ0 ht)).continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Ici] at ht
    exact (hd1 t (lt_trans hδ0 ht)).hasDerivWithinAt
  · intro t ht; rw [interior_Ici] at ht
    exact (hd2 t (lt_trans hδ0 ht)).hasDerivWithinAt
  · intro t ht; rw [interior_Ici] at ht
    dsimp only [F'']
    have ht_pos : 0 < t := lt_trans hδ0 ht
    have ht_gt : W < t := lt_trans hWδ ht
    have hnum : 0 ≤ 6 * t ^ 2 - 2 * W ^ 2 := by nlinarith
    have hden : 0 < (t ^ 2 + W ^ 2) ^ 3 := pow_pos (by nlinarith) 3
    exact div_nonneg hnum hden.le

private lemma inv_sq_add_antitoneOn {W δ0 : ℝ} (hW : 0 ≤ W) (hWδ : W < δ0) :
    AntitoneOn (fun t : ℝ => (t ^ 2 + W ^ 2)⁻¹) (Set.Ici δ0) := by
  intro a ha b hb hab
  have hδ0 : 0 < δ0 := lt_of_le_of_lt hW hWδ
  have ha0 : 0 < a := lt_of_lt_of_le hδ0 ha
  have hsq : a ^ 2 + W ^ 2 ≤ b ^ 2 + W ^ 2 := by nlinarith
  exact inv_anti₀ (by positivity) hsq

/-- Jensen lower bound for a finite sum of `(t_i^2 + W^2)⁻¹` when `t_i ≥ δ_0 > W ≥ 0` and
    `∑ t_i ≤ S`: `∑_{i : Fin r} (t_i^2 + W^2)⁻¹ ≥ r^3 / (S^2 + W^2 r^2)`. -/
private lemma jensen_inv_sq_add_ge {r : ℕ} (hr : 0 < r) {W δ0 S : ℝ}
    (hW : 0 ≤ W) (hWδ : W < δ0) {t : Fin r → ℝ}
    (ht : ∀ i : Fin r, δ0 ≤ t i) (hsum : (∑ i : Fin r, t i) ≤ S) :
    ((r : ℝ) ^ 3) / (S ^ 2 + W ^ 2 * (r : ℝ) ^ 2) ≤ ∑ i : Fin r, (t i ^ 2 + W ^ 2)⁻¹ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hconv := inv_sq_add_convexOn hW hWδ
  have hanti := inv_sq_add_antitoneOn hW hWδ
  let μ : ℝ := (∑ i : Fin r, t i) / (r : ℝ)
  have hμ_ge : δ0 ≤ μ := by
    dsimp only [μ]; rw [le_div_iff₀ hr_pos]
    calc δ0 * (r : ℝ) = ∑ _ : Fin r, δ0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin r, t i := Finset.sum_le_sum fun i _ => ht i
  have hS_ge : μ ≤ S / (r : ℝ) := div_le_div_of_nonneg_right hsum hr_pos.le
  have hSr_ge : δ0 ≤ S / (r : ℝ) := le_trans hμ_ge hS_ge
  have hjensen : ((μ ^ 2 + W ^ 2)⁻¹) ≤ ∑ i : Fin r, (1 / (r : ℝ)) * (t i ^ 2 + W ^ 2)⁻¹ := by
    have h := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin r => (1 / (r : ℝ)))
      (p := t) (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hr_pos.ne'])
      (fun i _ => ht i)
    simp only [smul_eq_mul] at h
    have harg : (∑ i : Fin r, (1 / (r : ℝ)) * t i) = μ := by
      dsimp only [μ]; rw [← Finset.mul_sum]; ring
    rw [harg] at h
    exact h
  rw [← Finset.mul_sum] at hjensen
  have hmul : (r : ℝ) * (μ ^ 2 + W ^ 2)⁻¹ ≤ ∑ i : Fin r, (t i ^ 2 + W ^ 2)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hjensen hr_pos.le
    rw [← mul_assoc, mul_one_div_cancel hr_pos.ne', one_mul] at h
    exact h
  have hmono : ((S / (r : ℝ)) ^ 2 + W ^ 2)⁻¹ ≤ (μ ^ 2 + W ^ 2)⁻¹ :=
    hanti hμ_ge hSr_ge hS_ge
  have halg : (r : ℝ) * ((S / (r : ℝ)) ^ 2 + W ^ 2)⁻¹ =
      ((r : ℝ) ^ 3) / (S ^ 2 + W ^ 2 * (r : ℝ) ^ 2) := by
    have hden_pos : 0 < S ^ 2 + W ^ 2 * (r : ℝ) ^ 2 := by
      have hδ0 : 0 < δ0 := lt_of_le_of_lt hW hWδ
      have hS_pos : 0 < S := by nlinarith [le_trans hδ0.le hSr_ge, (le_div_iff₀ hr_pos).mp hSr_ge]
      positivity
    field_simp [hr_pos.ne', hden_pos.ne']
  calc ((r : ℝ) ^ 3) / (S ^ 2 + W ^ 2 * (r : ℝ) ^ 2)
      = (r : ℝ) * ((S / (r : ℝ)) ^ 2 + W ^ 2)⁻¹ := halg.symm
    _ ≤ (r : ℝ) * (μ ^ 2 + W ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hmono hr_pos.le
    _ ≤ ∑ i : Fin r, (t i ^ 2 + W ^ 2)⁻¹ := hmul

/-! ### 3. Double-strengthened thin-strip spectral capacity theorem & `SUBSET_GEOMETRY.md` corollaries -/

/-- **NEW Boundary-Trimmed Odd-Hop Spectral Sum**:
    `∑_{1 ≤ k < m, k odd} (m - k)^3 / ((v_k L - v_k (v_k - 1) δ_0)^2 + W^2 (m - k)^2)`
    where `v_k = min(k, m - k)`. -/
def trimmedStripSum (m : ℕ) (L W δ0 : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Ico 1 m).filter Odd,
    ((m - k : ℕ) : ℝ) ^ 3 /
      ((((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ0) ^ 2 +
        W ^ 2 * ((m - k : ℕ) : ℝ) ^ 2)

/-- Standard `SUBSET_GEOMETRY.md` odd-hop spectral sum (`δ_0 = 0` specialization):
    `A_m(L, W) = ∑_{1 ≤ k < m, k odd} (m - k)^3 / (v_k^2 L^2 + W^2 (m - k)^2)`. -/
def stripSum (m : ℕ) (L W : ℝ) : ℝ :=
  trimmedStripSum m L W 0

/-- Collinear (`W = 0`) odd-hop constant `a_m = ∑_{1 ≤ k < m, k odd} (m - k)^3 / v_k^2`. -/
def collinearOddSum (m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ico 1 m).filter Odd,
    ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2

/-- Rectangle-containment predicate (invariant under arbitrary planar translations and rotations):
    the `m` indexed points `idx : Fin m ↪ Fin n` of `z` lie in a rotated rectangle of
    longitudinal span `≤ L` and transverse width `≤ W`. -/
def InRotatedStrip {n m : ℕ} (z : Configuration n) (idx : Fin m ↪ Fin n) (L W : ℝ) : Prop :=
  ∃ u : ℂ, Complex.normSq u = 1 ∧
    (∀ i j : Fin m, |(u * (z (idx i) - z (idx j))).re| ≤ L) ∧
    (∀ i j : Fin m, |(u * (z (idx i) - z (idx j))).im| ≤ W)

/-- Parity partition count: `#{r : Fin m | Odd r.val} = m / 2` and
    `#{r : Fin m | Even r.val} = m - m / 2`. -/
private lemma card_fin_odd (m : ℕ) :
    (Finset.univ.filter (fun r : Fin m => Odd r.val)).card = m / 2 := by
  have hbij : (Finset.univ.filter (fun r : Fin m => Odd r.val)).card = (Finset.range (m / 2)).card := by
    refine Finset.card_bij (fun r _ => r.val / 2) ?_ ?_ ?_
    · intro r hr; dsimp only; rw [Finset.mem_filter] at hr; rw [Finset.mem_range]; rcases hr.2 with ⟨a, ha⟩; omega
    · intro r₁ hr₁ r₂ hr₂ h
      dsimp only at h
      rw [Finset.mem_filter] at hr₁ hr₂
      rcases hr₁.2 with ⟨a, ha⟩; rcases hr₂.2 with ⟨b, hb⟩
      exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨⟨2 * j + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩, by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

private lemma card_fin_even (m : ℕ) :
    (Finset.univ.filter (fun r : Fin m => Even r.val)).card = m - m / 2 := by
  have hcomp : (Finset.univ.filter (fun r : Fin m => Even r.val)).card +
      (Finset.univ.filter (fun r : Fin m => Odd r.val)).card = m := by
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin m => Even r.val))
        (Finset.univ.filter (fun r : Fin m => Odd r.val)) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact (Nat.not_odd_iff_even.mpr h1.2) h2.2
    have hunion : Finset.univ.filter (fun r : Fin m => Even r.val) ∪
        Finset.univ.filter (fun r : Fin m => Odd r.val) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.even_or_odd r.val
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_fin_odd] at hcomp; omega

/-- Exact bijection between alternating parity pairs `(Even × Odd)` in `Fin m` and odd-hop
    pairs `{(k, r) | 1 ≤ k < m, k odd, r < m - k}` for any symmetric function `f`. -/
private lemma sum_even_odd_eq_odd_hops {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsym : ∀ a b : Fin m, f a b = f b a) :
    (∑ a ∈ Finset.univ.filter (fun r : Fin m => Even r.val),
      ∑ b ∈ Finset.univ.filter (fun r : Fin m => Odd r.val), f a b) =
    ∑ k ∈ (Finset.Ico 1 m).filter Odd,
      ∑ r : Fin (m - k), f ⟨r.val, by omega⟩ ⟨r.val + k, by omega⟩ := by
  -- Express both as sums over Sigma types / Finsets of pairs and exhibit an explicit bijection
  let Lset : Finset (Fin m × Fin m) :=
    (Finset.univ.filter (fun r : Fin m => Even r.val)) ×ˢ
    (Finset.univ.filter (fun r : Fin m => Odd r.val))
  let Rset : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ Odd (p.2.val - p.1.val))
  have hLHS : (∑ a ∈ Finset.univ.filter (fun r : Fin m => Even r.val),
      ∑ b ∈ Finset.univ.filter (fun r : Fin m => Odd r.val), f a b) =
      ∑ p ∈ Lset, f p.1 p.2 :=
    (Finset.sum_product (s := Finset.univ.filter (fun r : Fin m => Even r.val))
      (t := Finset.univ.filter (fun r : Fin m => Odd r.val)) (f := fun p => f p.1 p.2)).symm
  have hLR : (∑ p ∈ Lset, f p.1 p.2) = ∑ p ∈ Rset, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => if p.1 < p.2 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Lset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := fun h => (Nat.not_odd_iff_even.mpr hp.1) (h ▸ hp.2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · dsimp only; rw [if_pos hlt]; simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hlt, ?_⟩
        rcases hp.1 with ⟨a, ha⟩; rcases hp.2 with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      · dsimp only; rw [if_neg (not_lt_of_gt hgt)]; simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hgt, ?_⟩
        rcases hp.1 with ⟨a, ha⟩; rcases hp.2 with ⟨b, hb⟩
        exact ⟨a - b - 1, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Lset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      by_cases h1 : p₁.1 < p₁.2 <;> by_cases h2 : p₂.1 < p₂.2
      · simp only [if_pos h1, if_pos h2] at heq; exact heq
      · simp only [if_pos h1, if_neg h2] at heq
        have hfst : p₁.1 = p₂.2 := congrArg Prod.fst heq
        exact ((Nat.not_odd_iff_even.mpr hp₁.1) (hfst ▸ hp₂.2)).elim
      · simp only [if_neg h1, if_pos h2] at heq
        have hfst : p₁.2 = p₂.1 := congrArg Prod.fst heq
        exact ((Nat.not_odd_iff_even.mpr hp₂.1) (hfst ▸ hp₁.2)).elim
      · simp only [if_neg h1, if_neg h2] at heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
      rcases Nat.even_or_odd q.1.val with hev | hodd
      · have hq2_odd : Odd q.2.val := by
          rcases hev with ⟨a, ha⟩; rcases hq.2 with ⟨c, hc⟩
          exact ⟨a + c, by omega⟩
        refine ⟨q, ?_, by dsimp only; rw [if_pos hq.1]⟩
        simp [Lset, hev, hq2_odd]
      · have hq2_even : Even q.2.val := by
          rcases hodd with ⟨a, ha⟩; rcases hq.2 with ⟨c, hc⟩
          exact ⟨a + c + 1, by omega⟩
        refine ⟨(q.2, q.1), ?_, by dsimp only; rw [if_neg (not_lt_of_gt hq.1)]⟩
        simp [Lset, hq2_even, hodd]
    · intro p _
      dsimp only
      split_ifs
      · rfl
      · exact hsym p.1 p.2
  have hRHS : (∑ k ∈ (Finset.Ico 1 m).filter Odd,
      ∑ r : Fin (m - k), f ⟨r.val, by omega⟩ ⟨r.val + k, by omega⟩) =
      ∑ p ∈ Rset, f p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (⟨x.2.val, by omega⟩, ⟨x.2.val + x.1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, and_true] at hx
      simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨Fin.mk_lt_mk.mpr (by omega), ?_⟩
      simpa [Nat.add_sub_cancel_left] using hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2.val = x₂.2.val := congrArg (fun p : Fin m × Fin m => p.1.val) heq
      have h2 : x₁.2.val + x₁.1 = x₂.2.val + x₂.1 := congrArg (fun p : Fin m × Fin m => p.2.val) heq
      have hk : x₁.1 = x₂.1 := by omega
      cases x₁; cases x₂; dsimp only at hk h1
      subst hk; congr 1; exact Fin.ext h1
    · intro p hp
      simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      let k := p.2.val - p.1.val
      have hk_mem : k ∈ (Finset.Ico 1 m).filter Odd := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      refine ⟨⟨k, ⟨p.1.val, by omega⟩⟩, Finset.mem_sigma.mpr ⟨hk_mem, Finset.mem_univ _⟩, ?_⟩
      apply Prod.ext
      · exact Fin.ext rfl
      · exact Fin.ext (by dsimp only [k]; omega)
    · intro _ _; rfl
  rw [hLHS, hLR, ← hRHS]

/-- **NEW Translation-Kernel Projected Bipartite Stability Bound**:
    For ANY `n ≥ 2`, ANY mass-`n` maximizer `z`, and ANY disjoint subsets `I, J ⊆ Fin n`,
    projecting `1_I` and `-1_J` onto the exact translation kernel `1^⊥` (`B · 1 = 0`) yields
    `‖∑_{a ∈ I} ∑_{b ∈ J} (z_a - z_b)^{-2}‖ ≤ ((n - 1) / 2) √(|I|(1 - |I|/n) · |J|(1 - |J|/n))`.
    Strictly improves the unprojected `√(|I| |J|)` bound for every nonempty `I, J`, and
    recovers the sharp local minimum-distance bound `2n / (n-1)^2` at `|I| = |J| = 1`. -/
theorem disjoint_block_stability_bound {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    ‖∑ a ∈ I, ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2‖ ≤
      (((n : ℝ) - 1) / 2) *
        Real.sqrt ((I.card : ℝ) * (1 - (I.card : ℝ) / (n : ℝ)) *
          ((J.card : ℝ) * (1 - (J.card : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let uI : Configuration n := fun a => if a ∈ I then 1 else 0
  let vJ : Configuration n := fun b => if b ∈ J then -1 else 0
  let αI : ℂ := (((I.card : ℝ) / (n : ℝ) : ℝ) : ℂ)
  let βJ : ℂ := ((-((J.card : ℝ) / (n : ℝ)) : ℝ) : ℂ)
  have hmass_proj (S : Finset (Fin n)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      mass (fun a : Fin n => (if a ∈ S then (s : ℂ) else 0) - ((s * (S.card : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    unfold mass
    rw [← Finset.sum_add_sum_compl S]
    have hIn : (∑ a ∈ S, Complex.normSq ((if a ∈ S then (s : ℂ) else 0) - ((s * (S.card : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
        (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) ^ 2 := by
      have ht (a : Fin n) (ha : a ∈ S) :
          Complex.normSq ((if a ∈ S then (s : ℂ) else 0) - ((s * (S.card : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            (1 - (S.card : ℝ) / (n : ℝ)) ^ 2 := by
        rw [if_pos ha, ← Complex.ofReal_sub, Complex.normSq_ofReal, ← sq]
        have hfac : (s - s * (S.card : ℝ) / (n : ℝ)) ^ 2 = s ^ 2 * (1 - (S.card : ℝ) / (n : ℝ)) ^ 2 := by ring
        rw [hfac, hs2, one_mul]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    have hOut : (∑ a ∈ Sᶜ, Complex.normSq ((if a ∈ S then (s : ℂ) else 0) - ((s * (S.card : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
        ((n : ℝ) - (S.card : ℝ)) * ((S.card : ℝ) / (n : ℝ)) ^ 2 := by
      have ht (a : Fin n) (ha : a ∈ Sᶜ) :
          Complex.normSq ((if a ∈ S then (s : ℂ) else 0) - ((s * (S.card : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            ((S.card : ℝ) / (n : ℝ)) ^ 2 := by
        rw [if_neg (Finset.mem_compl.mp ha), zero_sub, Complex.normSq_neg, Complex.normSq_ofReal, ← sq]
        have hfac : (s * (S.card : ℝ) / (n : ℝ)) ^ 2 = s ^ 2 * ((S.card : ℝ) / (n : ℝ)) ^ 2 := by ring
        rw [hfac, hs2, one_mul]
      have hcard_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hcard_le]
    rw [hIn, hOut]; field_simp [hn_pos.ne']; ring
  have hbil_val : (∑ a : Fin n, ∑ b : Fin n, stabilityMatrix z a b * (uI a - αI) * (vJ b - βJ)) =
      ∑ a ∈ I, ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2 := by
    rw [stabilityMatrix_bilinear_shift z uI vJ αI βJ]
    have hsum_mem (S : Finset (Fin n)) (g : Fin n → ℂ) :
        (∑ a : Fin n, if a ∈ S then g a else 0) = ∑ a ∈ S, g a := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h1 (a : Fin n) : (∑ b : Fin n, stabilityMatrix z a b * uI a * vJ b) =
        if a ∈ I then ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2 else 0 := by
      by_cases ha : a ∈ I
      · rw [if_pos ha, ← hsum_mem J]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ J
        · have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hIJ ha (heq ▸ hb)
          simp [uI, vJ, ha, hb, stabilityMatrix, hab]
        · simp [uI, vJ, ha, hb]
      · rw [if_neg ha]
        exact Finset.sum_eq_zero fun b _ => by simp [uI, ha]
    simp_rw [h1, hsum_mem]
  have hle := stabilityMatrix_bilinear_le (by omega : 1 < n) hn_pos hz (fun a => uI a - αI) (fun b => vJ b - βJ)
  rw [hbil_val] at hle
  have hmu : mass (fun a => uI a - αI) = (I.card : ℝ) * (1 - (I.card : ℝ) / (n : ℝ)) := by
    have h := hmass_proj I 1 (Or.inl rfl)
    have hfun : (fun a : Fin n => (if a ∈ I then ((1 : ℝ) : ℂ) else 0) - (((1 : ℝ) * (I.card : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        (fun a : Fin n => uI a - αI) := funext fun a => by
      dsimp only [uI, αI]; push_cast; ring
    rw [hfun] at h; exact h
  have hmv : mass (fun b => vJ b - βJ) = (J.card : ℝ) * (1 - (J.card : ℝ) / (n : ℝ)) := by
    have h := hmass_proj J (-1) (Or.inr rfl)
    have hfun : (fun b : Fin n => (if b ∈ J then ((-1 : ℝ) : ℂ) else 0) - (((-1 : ℝ) * (J.card : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        (fun b : Fin n => vJ b - βJ) := funext fun b => by
      dsimp only [vJ, βJ]; push_cast; ring
    rw [hfun] at h; exact h
  rw [hmu, hmv, pairCount_formula] at hle
  have hlam : (n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ) = ((n : ℝ) - 1) / 2 := by
    field_simp [hn_pos.ne']
  rw [hlam] at hle
  exact hle

/-- **NEW Double-Strengthened Thin-Strip Spectral Capacity Theorem**:
    For ANY `n ≥ 2`, `m ≥ 2`, ANY mass-`n` maximizer `z` (`IsMaximizer (n : ℝ) z`),
    ANY `m`-point subset `idx : Fin m ↪ Fin n` lying in a rotated/translated rectangle of
    length `L > 0` and width `W ≥ 0`, and ANY certified minimum squared distance `d0Sq > 2 W^2`
    on `idx`, we have (with `h = m / 2`, `δ_0 = √(d0Sq - W^2)`):
    `(1 - 2 W^2 / d0Sq) * trimmedStripSum m L W δ_0 ≤ ((n - 1) / 2) * √(h (1 - h/n) (m - h) (1 - (m - h)/n))`.
    Strictly strengthens `SUBSET_GEOMETRY.md` Theorem 1 on BOTH sides simultaneously
    (trimmed odd-hop telescope on the LHS + `1^⊥` translation-kernel projection on the RHS). -/
theorem thin_strip_spectral_capacity_double_sharp {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {idx : Fin m ↪ Fin n} {L W d0Sq : ℝ} (hW : 0 ≤ W) (hstrip : InRotatedStrip z idx L W)
    (hd0_thin : 2 * W ^ 2 < d0Sq)
    (hd0 : ∀ i j : Fin m, i ≠ j → d0Sq ≤ distanceSq z (idx i) (idx j)) :
    let h := m / 2
    (1 - 2 * W ^ 2 / d0Sq) * trimmedStripSum m L W (Real.sqrt (d0Sq - W ^ 2)) ≤
      (((n : ℝ) - 1) / 2) *
        Real.sqrt ((h : ℝ) * (1 - (h : ℝ) / (n : ℝ)) *
          (((m - h : ℕ) : ℝ) * (1 - ((m - h : ℕ) : ℝ) / (n : ℝ)))) := by
  intro h
  rcases hstrip with ⟨u, hu1, hL, hW_bd⟩
  have hd0_pos : 0 < d0Sq := lt_of_le_of_lt (by positivity) hd0_thin
  let δ0 : ℝ := Real.sqrt (d0Sq - W ^ 2)
  have hδ0_sq : δ0 ^ 2 = d0Sq - W ^ 2 := Real.sq_sqrt (by nlinarith only [hd0_thin, hW])
  have hWδ : W < δ0 := by
    have h1 : W ^ 2 < d0Sq - W ^ 2 := by linarith only [hd0_thin]
    have h2 : W ^ 2 < δ0 ^ 2 := by linarith only [h1, hδ0_sq]
    nlinarith only [h2, hW, Real.sqrt_nonneg (d0Sq - W ^ 2)]
  have hδ0_pos : 0 < δ0 := lt_of_le_of_lt hW hWδ
  let xraw : Fin m → ℝ := fun i => (u * z (idx i)).re
  have hgap_raw (i j : Fin m) (hij : i ≠ j) : δ0 ≤ |xraw i - xraw j| := by
    have hd := hd0 i j hij
    have hnorm : Complex.normSq (u * (z (idx i) - z (idx j))) = distanceSq z (idx i) (idx j) := by
      rw [Complex.normSq_mul, hu1, one_mul]; rfl
    have hre : (u * (z (idx i) - z (idx j))).re = xraw i - xraw j := by
      dsimp only [xraw]; rw [mul_sub, Complex.sub_re]
    have him := hW_bd i j
    have him_sq : (u * (z (idx i) - z (idx j))).im ^ 2 ≤ W ^ 2 := by
      nlinarith only [him, sq_abs (u * (z (idx i) - z (idx j))).im,
        abs_nonneg (u * (z (idx i) - z (idx j))).im, hW]
    have hre_sq : δ0 ^ 2 ≤ (xraw i - xraw j) ^ 2 := by
      rw [Complex.normSq_apply, hre] at hnorm
      nlinarith only [hδ0_sq, hnorm, hd, him_sq]
    nlinarith only [hre_sq, hδ0_pos, sq_abs (xraw i - xraw j), abs_nonneg (xraw i - xraw j)]
  have hxraw_inj : Function.Injective xraw := by
    intro i j hij
    by_contra hne
    have := hgap_raw i j hne
    rw [hij, sub_self, abs_zero] at this
    linarith only [this, hδ0_pos]
  let X : Finset ℝ := Finset.univ.image xraw
  have hXcard : X.card = m := by rw [Finset.card_image_of_injective _ hxraw_inj, Finset.card_univ, Fintype.card_fin]
  let eX : Fin m ≃o X := X.orderIsoOfFin hXcard
  have hmem_img (r : Fin m) : ∃ i : Fin m, xraw i = (eX r).val := by
    rcases Finset.mem_image.mp (eX r).property with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let σ : Fin m → Fin m := fun r => Classical.choose (hmem_img r)
  have hσ_spec (r : Fin m) : xraw (σ r) = (eX r).val := Classical.choose_spec (hmem_img r)
  have hσ_inj : Function.Injective σ := by
    intro r₁ r₂ h
    apply eX.injective
    apply Subtype.ext
    rw [← hσ_spec r₁, ← hσ_spec r₂, h]
  let π : Fin m ↪ Fin n := ⟨fun r => idx (σ r), idx.injective.comp hσ_inj⟩
  let x : Fin m → ℝ := fun r => (eX r).val
  have hx_eq (r : Fin m) : (u * z (π r)).re = x r := hσ_spec r
  have hx_strict : StrictMono x := fun a b hab => eX.strictMono hab
  have hx_gap (j : Fin (m - 1)) :
      δ0 ≤ x ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ - x ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ := by
    have hlt : x ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ <
        x ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ :=
      hx_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
    have hne : σ ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ≠
        σ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ :=
      hσ_inj.ne (fun h => by have := congrArg (Fin.val (n := m)) h; dsimp only at this; omega)
    have hg := hgap_raw (σ ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩)
      (σ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩) hne
    rw [hσ_spec, hσ_spec, abs_of_pos (sub_pos.mpr hlt)] at hg
    exact hg
  have hx_span : x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ ≤ L := by
    have h1 := hL (σ ⟨m - 1, by omega⟩) (σ ⟨0, by omega⟩)
    rw [mul_sub, Complex.sub_re] at h1
    change |xraw (σ ⟨m - 1, by omega⟩) - xraw (σ ⟨0, by omega⟩)| ≤ L at h1
    rw [hσ_spec, hσ_spec] at h1
    exact le_trans (le_abs_self _) h1
  -- Step 1: Apply disjoint_block_stability_bound to alternating parity sets I (even) and J (odd)
  let I : Finset (Fin n) := (Finset.univ.filter (fun r : Fin m => Even r.val)).image π
  let J : Finset (Fin n) := (Finset.univ.filter (fun r : Fin m => Odd r.val)).image π
  have hI_card : I.card = m - h := by
    rw [Finset.card_image_of_injective _ π.injective, card_fin_even]
  have hJ_card : J.card = h := by
    rw [Finset.card_image_of_injective _ π.injective, card_fin_odd]
  have hIJ_disj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro a haI haJ
    rcases Finset.mem_image.mp haI with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp haJ with ⟨r₂, hr₂, heq⟩
    have hr : r₁ = r₂ := π.injective heq.symm
    subst hr
    rw [Finset.mem_filter] at hr₁ hr₂
    exact (Nat.not_odd_iff_even.mpr hr₁.2) hr₂.2
  have hnorm_bound : ‖∑ a ∈ I, ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2‖ ≤
      (((n : ℝ) - 1) / 2) *
        Real.sqrt ((h : ℝ) * (1 - (h : ℝ) / (n : ℝ)) *
          (((m - h : ℕ) : ℝ) * (1 - ((m - h : ℕ) : ℝ) / (n : ℝ)))) := by
    have h0 := disjoint_block_stability_bound hn hz hIJ_disj
    rw [hI_card, hJ_card, mul_comm (((m - h : ℕ) : ℝ) * _)] at h0
    exact h0
  -- Step 2: Rotate the complex sum by u^(-2) and lower-bound its real part pointwise
  let η : ℝ := 1 - 2 * W ^ 2 / d0Sq
  have hη_pos : 0 < η := by
    dsimp only [η]; rw [sub_pos, div_lt_one hd0_pos]; exact hd0_thin
  have hrot_re : η * (∑ a ∈ I, ∑ b ∈ J, (distanceSq z a b)⁻¹) ≤
      ‖∑ a ∈ I, ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2‖ := by
    have hu_norm : ‖u‖ = 1 := by
      have hns := Complex.normSq_eq_norm_sq u; rw [hu1] at hns; nlinarith only [hns, norm_nonneg u]
    have hnorm_rot : ‖(u ^ 2)⁻¹ * ∑ a ∈ I, ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2‖ =
        ‖∑ a ∈ I, ∑ b ∈ J, ((z a - z b)⁻¹) ^ 2‖ := by
      rw [norm_mul, norm_inv, norm_pow, hu_norm, one_pow, inv_one, one_mul]
    rw [← hnorm_rot]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rcases Finset.mem_image.mp ha with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨r₂, _, rfl⟩
    have hr_ne : r₁ ≠ r₂ := fun heq => Finset.disjoint_left.mp hIJ_disj ha (heq ▸ hb)
    have hσ_ne : σ r₁ ≠ σ r₂ := hσ_inj.ne hr_ne
    let w : ℂ := u * (z (π r₁) - z (π r₂))
    have hw_normSq : Complex.normSq w = distanceSq z (π r₁) (π r₂) := by
      dsimp only [w]; rw [Complex.normSq_mul, hu1, one_mul]; rfl
    have hw_d0 : d0Sq ≤ Complex.normSq w := by rw [hw_normSq]; exact hd0 (σ r₁) (σ r₂) hσ_ne
    have hw_pos : 0 < Complex.normSq w := lt_of_lt_of_le hd0_pos hw_d0
    have hw_im : w.im ^ 2 ≤ W ^ 2 := by
      have h_abs : |w.im| ≤ W := hW_bd (σ r₁) (σ r₂)
      nlinarith only [h_abs, sq_abs w.im, abs_nonneg w.im, hW]
    have hre_formula : ((u ^ 2)⁻¹ * ((z (π r₁) - z (π r₂))⁻¹) ^ 2).re =
        (w.re ^ 2 - w.im ^ 2) / Complex.normSq w ^ 2 := by
      have heq : (u ^ 2)⁻¹ * ((z (π r₁) - z (π r₂))⁻¹) ^ 2 = (w⁻¹) ^ 2 := by
        dsimp only [w]; rw [mul_inv, mul_pow, ← inv_pow u 2]
      rw [heq, sq, Complex.mul_re, Complex.inv_re, Complex.inv_im]
      ring
    rw [hre_formula, ← hw_normSq]
    have hw_nsq_def : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    rw [show η * (Complex.normSq w)⁻¹ = η / Complex.normSq w from (div_eq_mul_inv _ _).symm]
    rw [div_le_div_iff₀ hw_pos (sq_pos_of_pos hw_pos)]
    have h1 : 2 * W ^ 2 / d0Sq * Complex.normSq w ≥ 2 * W ^ 2 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hd0_pos]
      exact mul_le_mul_of_nonneg_left hw_d0 (by positivity)
    dsimp only [η]
    nlinarith only [hw_nsq_def, hw_im, h1, hw_pos]
  -- Step 3: Re-index I × J by odd hops and apply trimmed odd-hop telescope + Jensen!
  have hsum_reindex : (∑ a ∈ I, ∑ b ∈ J, (distanceSq z a b)⁻¹) =
      ∑ k ∈ (Finset.Ico 1 m).filter Odd,
        ∑ r : Fin (m - k), (distanceSq z (π ⟨r.val, by omega⟩) (π ⟨r.val + k, by omega⟩))⁻¹ := by
    rw [Finset.sum_image (fun a _ b _ h => π.injective h)]
    have hinner (a : Fin m) : (∑ b ∈ J, (distanceSq z (π a) b)⁻¹) =
        ∑ b ∈ Finset.univ.filter (fun r : Fin m => Odd r.val), (distanceSq z (π a) (π b))⁻¹ :=
      Finset.sum_image (fun x _ y _ h => π.injective h)
    simp_rw [hinner]
    exact sum_even_odd_eq_odd_hops (fun a b => (distanceSq z (π a) (π b))⁻¹)
      (fun a b => by dsimp only; rw [distanceSq_symm])
  have htrimmed_le : trimmedStripSum m L W δ0 ≤ ∑ a ∈ I, ∑ b ∈ J, (distanceSq z a b)⁻¹ := by
    rw [hsum_reindex]
    unfold trimmedStripSum
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_ico := (Finset.mem_filter.mp hk).1
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk_ico).1
    have hkm : k < m := (Finset.mem_Ico.mp hk_ico).2
    let t : Fin (m - k) → ℝ := fun r => x ⟨r.val + k, by omega⟩ - x ⟨r.val, by omega⟩
    have ht_ge (r : Fin (m - k)) : δ0 ≤ t r := by
      have h1 : x ⟨r.val, by omega⟩ < x ⟨r.val + k, by omega⟩ :=
        hx_strict (Fin.mk_lt_mk.mpr (by omega))
      have hne : σ ⟨r.val + k, by omega⟩ ≠ σ ⟨r.val, by omega⟩ :=
        hσ_inj.ne (fun h => by have := congrArg (Fin.val (n := m)) h; dsimp only at this; omega)
      have hg := hgap_raw (σ ⟨r.val + k, by omega⟩) (σ ⟨r.val, by omega⟩) hne
      rw [hσ_spec, hσ_spec, abs_of_pos (sub_pos.mpr h1)] at hg
      exact hg
    have ht_sum := odd_hop_telescope_trimmed hk1 hkm hx_gap hx_span
    have hterm_ge (r : Fin (m - k)) :
        (t r ^ 2 + W ^ 2)⁻¹ ≤ (distanceSq z (π ⟨r.val, by omega⟩) (π ⟨r.val + k, by omega⟩))⁻¹ := by
      let w : ℂ := u * (z (π ⟨r.val + k, by omega⟩) - z (π ⟨r.val, by omega⟩))
      have hnorm : distanceSq z (π ⟨r.val, by omega⟩) (π ⟨r.val + k, by omega⟩) = Complex.normSq w := by
        dsimp only [w]
        rw [Complex.normSq_mul, hu1, one_mul, distanceSq, ← Complex.normSq_neg, neg_sub]
      have hre : w.re = t r := by
        dsimp only [w, t]
        rw [mul_sub, Complex.sub_re, hx_eq, hx_eq]
      have him : w.im ^ 2 ≤ W ^ 2 := by
        have h_abs : |w.im| ≤ W := hW_bd (σ ⟨r.val + k, by omega⟩) (σ ⟨r.val, by omega⟩)
        nlinarith only [h_abs, sq_abs w.im, abs_nonneg w.im, hW]
      have hd_le : distanceSq z (π ⟨r.val, by omega⟩) (π ⟨r.val + k, by omega⟩) ≤ t r ^ 2 + W ^ 2 := by
        rw [hnorm, Complex.normSq_apply, hre]; nlinarith only [him]
      have hd_pos : 0 < distanceSq z (π ⟨r.val, by omega⟩) (π ⟨r.val + k, by omega⟩) := by
        have hne : σ ⟨r.val, by omega⟩ ≠ σ ⟨r.val + k, by omega⟩ :=
          hσ_inj.ne (fun h => by have := congrArg (Fin.val (n := m)) h; dsimp only at this; omega)
        exact lt_of_lt_of_le hd0_pos (hd0 _ _ hne)
      exact inv_anti₀ hd_pos hd_le
    calc ((m - k : ℕ) : ℝ) ^ 3 /
            ((((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ0) ^ 2 +
              W ^ 2 * ((m - k : ℕ) : ℝ) ^ 2)
        ≤ ∑ r : Fin (m - k), (t r ^ 2 + W ^ 2)⁻¹ :=
          jensen_inv_sq_add_ge (by omega) hW hWδ ht_ge ht_sum
      _ ≤ ∑ r : Fin (m - k), (distanceSq z (π ⟨r.val, by omega⟩) (π ⟨r.val + k, by omega⟩))⁻¹ :=
          Finset.sum_le_sum fun r _ => hterm_ge r
  have h1 := mul_le_mul_of_nonneg_left htrimmed_le hη_pos.le
  exact le_trans (le_trans h1 hrot_re) hnorm_bound

/-- Monotonicity of `trimmedStripSum` in the trimming parameter `δ0`: if `δ1 ≤ δ2` and
    every trimmed denominator `v_k L - v_k (v_k - 1) δ2 ≥ 0`, then
    `trimmedStripSum m L W δ1 ≤ trimmedStripSum m L W δ2`. -/
theorem trimmedStripSum_mono_delta {m : ℕ} {L W δ1 δ2 : ℝ}
    (hδ12 : δ1 ≤ δ2)
    (hnonneg : ∀ k ∈ (Finset.Ico 1 m).filter Odd,
      0 ≤ ((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ2)
    (hpos_den : ∀ k ∈ (Finset.Ico 1 m).filter Odd,
      0 < (((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ2) ^ 2 +
        W ^ 2 * ((m - k : ℕ) : ℝ) ^ 2) :
    trimmedStripSum m L W δ1 ≤ trimmedStripSum m L W δ2 := by
  unfold trimmedStripSum
  refine Finset.sum_le_sum fun k hk => ?_
  have h2 := hnonneg k hk
  have hden2 := hpos_den k hk
  have hcoeff : (0 : ℝ) ≤ (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h12 : ((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ2 ≤
      ((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ1 := by
    nlinarith
  have hsq : (((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ2) ^ 2 ≤
      (((min k (m - k) : ℕ) : ℝ) * L - (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ1) ^ 2 := by
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hden2 (by linarith)

/-- **Standard `SUBSET_GEOMETRY.md` Theorem 1** (immediate corollary of our double-strengthened theorem):
    `(1 - 2 W^2 / d0Sq) * A_m(L, W) ≤ ((n - 1) / 2) * √(h * (m - h))`. -/
theorem thin_strip_spectral_capacity {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {idx : Fin m ↪ Fin n} {L W d0Sq : ℝ} (hW : 0 ≤ W) (hstrip : InRotatedStrip z idx L W)
    (hd0_thin : 2 * W ^ 2 < d0Sq)
    (hd0 : ∀ i j : Fin m, i ≠ j → d0Sq ≤ distanceSq z (idx i) (idx j)) :
    let h := m / 2
    (1 - 2 * W ^ 2 / d0Sq) * stripSum m L W ≤
      (((n : ℝ) - 1) / 2) * Real.sqrt ((h : ℝ) * ((m - h : ℕ) : ℝ)) := by
  intro h
  have hsharp := thin_strip_spectral_capacity_double_sharp hn hm hz hW hstrip hd0_thin hd0
  -- Note: under existence of m points in the strip, L ≥ (m - 1) * δ0, hence v_k L - v_k(v_k - 1) δ0 > 0
  have hd0_pos : 0 < d0Sq := lt_of_le_of_lt (by positivity) hd0_thin
  have hη_pos : 0 < 1 - 2 * W ^ 2 / d0Sq := by rw [sub_pos, div_lt_one hd0_pos]; exact hd0_thin
  let δ0 : ℝ := Real.sqrt (d0Sq - W ^ 2)
  have hδ0_pos : 0 < δ0 := Real.sqrt_pos.mpr (by nlinarith)
  -- Show stripSum m L W ≤ trimmedStripSum m L W δ0
  have hL_ge : ((m - 1 : ℕ) : ℝ) * δ0 ≤ L := by
    rcases hstrip with ⟨u, hu1, hLbd, hWbd⟩
    let xraw : Fin m → ℝ := fun i => (u * z (idx i)).re
    have hgap_raw (i j : Fin m) (hij : i ≠ j) : δ0 ≤ |xraw i - xraw j| := by
      have hd := hd0 i j hij
      have hnorm : Complex.normSq (u * (z (idx i) - z (idx j))) = distanceSq z (idx i) (idx j) := by
        rw [Complex.normSq_mul, hu1, one_mul]; rfl
      have hre : (u * (z (idx i) - z (idx j))).re = xraw i - xraw j := by
        dsimp only [xraw]; rw [mul_sub, Complex.sub_re]
      have him_sq : (u * (z (idx i) - z (idx j))).im ^ 2 ≤ W ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg hW] using hWbd i j)
      have hδ0_sq : δ0 ^ 2 = d0Sq - W ^ 2 := Real.sq_sqrt (by nlinarith)
      rw [Complex.normSq_apply, hre] at hnorm
      nlinarith [sq_abs (xraw i - xraw j), abs_nonneg (xraw i - xraw j)]
    have hxraw_inj : Function.Injective xraw := fun i j hij => by
      by_contra hne; have := hgap_raw i j hne; rw [hij, sub_self, abs_zero] at this; linarith
    let X : Finset ℝ := Finset.univ.image xraw
    have hXcard : X.card = m := by rw [Finset.card_image_of_injective _ hxraw_inj, Finset.card_univ, Fintype.card_fin]
    let eX : Fin m ≃o X := X.orderIsoOfFin hXcard
    have hmem (r : Fin m) : ∃ i : Fin m, xraw i = (eX r).val := by
      rcases Finset.mem_image.mp (eX r).property with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let σ : Fin m → Fin m := fun r => Classical.choose (hmem r)
    have hσ_spec (r : Fin m) : xraw (σ r) = (eX r).val := Classical.choose_spec (hmem r)
    have hstep (b : ℕ) (hb : b < m) : (b : ℝ) * δ0 ≤ (eX ⟨b, hb⟩).val - (eX ⟨0, by omega⟩).val := by
      induction b with
      | zero => simp
      | succ b' ih =>
        have ih' := ih (by omega)
        have hlt : (eX ⟨b', by omega⟩).val < (eX ⟨b' + 1, hb⟩).val :=
          eX.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hne : σ ⟨b' + 1, hb⟩ ≠ σ ⟨b', by omega⟩ := fun h => by
          have := congrArg xraw h; rw [hσ_spec, hσ_spec] at this; linarith
        have hg := hgap_raw _ _ hne
        rw [hσ_spec, hσ_spec, abs_of_pos (sub_pos.mpr hlt)] at hg
        push_cast; linarith
    have hspan : (eX ⟨m - 1, by omega⟩).val - (eX ⟨0, by omega⟩).val ≤ L := by
      have h1 := hLbd (σ ⟨m - 1, by omega⟩) (σ ⟨0, by omega⟩)
      rw [mul_sub, Complex.sub_re] at h1
      change |xraw (σ ⟨m - 1, by omega⟩) - xraw (σ ⟨0, by omega⟩)| ≤ L at h1
      rw [hσ_spec, hσ_spec] at h1
      exact le_trans (le_abs_self _) h1
    exact le_trans (hstep (m - 1) (by omega)) hspan
  have hlhs_mono : stripSum m L W ≤ trimmedStripSum m L W δ0 := by
    unfold stripSum
    refine trimmedStripSum_mono_delta hδ0_pos.le ?_ ?_
    · intro k hk
      have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hvk_le : min k (m - k) ≤ m - 1 := by omega
      have hvk_pos : 0 < min k (m - k) := by omega
      have hvk_cast : (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) =
          ((min k (m - k) : ℕ) : ℝ) * (((min k (m - k) - 1 : ℕ) : ℝ)) := by rw [Nat.cast_mul]
      rw [hvk_cast]
      have hle1 : ((min k (m - k) - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : min k (m - k) - 1 ≤ m - 1)
      have hmul := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hle1 hδ0_pos.le) hL_ge)
        (Nat.cast_nonneg (min k (m - k)))
      linarith
    · intro k hk
      have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hvk_pos : 0 < min k (m - k) := by omega
      have hvk_lt : min k (m - k) - 1 < m - 1 := by omega
      have hlt1 : ((min k (m - k) - 1 : ℕ) : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hvk_lt
      have hpos_v : (0 : ℝ) < ((min k (m - k) : ℕ) : ℝ) := Nat.cast_pos.mpr hvk_pos
      have hdiff_pos : 0 < ((min k (m - k) : ℕ) : ℝ) * L -
          (((min k (m - k)) * (min k (m - k) - 1) : ℕ) : ℝ) * δ0 := by
        rw [Nat.cast_mul]
        have hstrict : ((min k (m - k) - 1 : ℕ) : ℝ) * δ0 < L :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt1 hδ0_pos) hL_ge
        nlinarith
      have hWnn : 0 ≤ W ^ 2 * ((m - k : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith [sq_pos_of_pos hdiff_pos]
  have hrhs_le : Real.sqrt ((h : ℝ) * (1 - (h : ℝ) / (n : ℝ)) *
      (((m - h : ℕ) : ℝ) * (1 - ((m - h : ℕ) : ℝ) / (n : ℝ)))) ≤
      Real.sqrt ((h : ℝ) * ((m - h : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm_le_n : m ≤ n := by
      have := Fintype.card_le_of_injective idx idx.injective
      simpa using this
    have hh_le : (h : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast (show h ≤ n by omega)
    have hmh_le : ((m - h : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast (show m - h ≤ n by omega)
    have h1 : 1 - (h : ℝ) / (n : ℝ) ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg h) hn_pos.le]
    have h2 : 1 - ((m - h : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      linarith [div_nonneg (Nat.cast_nonneg (m - h)) hn_pos.le]
    have hprod_le : (1 - (h : ℝ) / (n : ℝ)) * (1 - ((m - h : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
      nlinarith
    have hhmh_nn : 0 ≤ (h : ℝ) * ((m - h : ℕ) : ℝ) := by positivity
    nlinarith
  have hlam_nn : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (1 - 2 * W ^ 2 / d0Sq) * stripSum m L W
      ≤ (1 - 2 * W ^ 2 / d0Sq) * trimmedStripSum m L W δ0 := mul_le_mul_of_nonneg_left hlhs_mono hη_pos.le
    _ ≤ (((n : ℝ) - 1) / 2) * Real.sqrt ((h : ℝ) * (1 - (h : ℝ) / (n : ℝ)) *
          (((m - h : ℕ) : ℝ) * (1 - ((m - h : ℕ) : ℝ) / (n : ℝ)))) := hsharp
    _ ≤ (((n : ℝ) - 1) / 2) * Real.sqrt ((h : ℝ) * ((m - h : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrhs_le hlam_nn

/-- **`n`-Free Microscopic Strip Capacity Bound** (`SUBSET_GEOMETRY.md` §2):
    For EVERY `n ≥ 3`, `m ≥ 2`, EVERY global mass-`n` maximizer `z`, and `m` points in a
    rotated rectangle of rescaled microscopic dimensions `ℓ = √(n - 1) * L`, `w = √(n - 1) * W`
    with `w^2 < 2`: `(1 - w^2 / 2) * A_m(ℓ, w) ≤ (1 / 2) * √(h * (m - h))`. -/
theorem microscopic_strip_capacity {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {idx : Fin m ↪ Fin n} {L W : ℝ} (hW : 0 ≤ W) (hstrip : InRotatedStrip z idx L W)
    (hw_thin : (Real.sqrt ((n : ℝ) - 1) * W) ^ 2 < 2) :
    let ℓ := Real.sqrt ((n : ℝ) - 1) * L
    let w := Real.sqrt ((n : ℝ) - 1) * W
    let h := m / 2
    (1 - w ^ 2 / 2) * stripSum m ℓ w ≤ (1 / 2 : ℝ) * Real.sqrt ((h : ℝ) * ((m - h : ℕ) : ℝ)) := by
  intro ℓ w h
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsq_n1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1_pos.le
  have hd0_thin : 2 * W ^ 2 < 4 / ((n : ℝ) - 1) := by
    rw [mul_pow, hsq_n1] at hw_thin
    rw [lt_div_iff₀ hn1_pos]; linarith
  have hd0 : ∀ i j : Fin m, i ≠ j → 4 / ((n : ℝ) - 1) ≤ distanceSq z (idx i) (idx j) := by
    intro i j hij
    have hlt := min_distanceSq_of_maximizer (by omega : 2 < n) hn_pos hz (idx.injective.ne hij)
    have hsimp : 4 * (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 4 / ((n : ℝ) - 1) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    linarith
  have hcap := thin_strip_spectral_capacity (by omega) hm hz hW hstrip hd0_thin hd0
  dsimp only at hcap
  have hscale_sum : stripSum m ℓ w = stripSum m L W / ((n : ℝ) - 1) := by
    unfold stripSum trimmedStripSum
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_zero, sub_zero, ℓ, w, mul_pow, hsq_n1]
    have hden_fac :
        ((min k (m - k) : ℕ) : ℝ) ^ 2 * (((n : ℝ) - 1) * L ^ 2) +
          ((n : ℝ) - 1) * W ^ 2 * ((m - k : ℕ) : ℝ) ^ 2 =
        ((n : ℝ) - 1) * (((min k (m - k) : ℕ) : ℝ) ^ 2 * L ^ 2 + W ^ 2 * ((m - k : ℕ) : ℝ) ^ 2) := by
      ring
    rw [hden_fac, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hη_eq : 1 - w ^ 2 / 2 = 1 - 2 * W ^ 2 / (4 / ((n : ℝ) - 1)) := by
    dsimp only [w]; rw [mul_pow, hsq_n1]; field_simp [hn1_pos.ne']; ring
  rw [hscale_sum, hη_eq, ← mul_div_assoc]
  exact (div_le_iff₀ hn1_pos).mpr (by
    have heq : (1 / 2 : ℝ) * Real.sqrt ((h : ℝ) * ((m - h : ℕ) : ℝ)) * ((n : ℝ) - 1) =
        (((n : ℝ) - 1) / 2) * Real.sqrt ((h : ℝ) * ((m - h : ℕ) : ℝ)) := by ring
    rw [heq]; exact hcap)

/-- **Collinear Length Lower Bound** (`SUBSET_GEOMETRY.md` §2):
    If `m ≥ 2` points of a global mass-`n` maximizer (`n ≥ 3`) are collinear (`W = 0`)
    within a segment of length `L > 0`, then `4 * a_m / ((n - 1) * m) ≤ L^2`. -/
theorem collinear_length_sq_ge {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {idx : Fin m ↪ Fin n} {L : ℝ} (hL : 0 < L) (hstrip : InRotatedStrip z idx L 0) :
    4 * collinearOddSum m / (((n : ℝ) - 1) * (m : ℝ)) ≤ L ^ 2 := by
  have hmic := microscopic_strip_capacity hn hm hz le_rfl hstrip (by norm_num)
  dsimp only at hmic
  simp only [mul_zero, zero_pow two_ne_zero, zero_div, sub_zero, one_mul] at hmic
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsq_n1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1_pos.le
  have hsum_eq : stripSum m (Real.sqrt ((n : ℝ) - 1) * L) 0 =
      collinearOddSum m / (((n : ℝ) - 1) * L ^ 2) := by
    unfold stripSum trimmedStripSum collinearOddSum
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_zero, sub_zero, zero_pow two_ne_zero, zero_mul, add_zero, mul_pow, hsq_n1]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  rw [hsum_eq] at hmic
  -- Use AM-GM: √(h (m - h)) ≤ m / 2
  have hamgm : Real.sqrt (((m / 2 : ℕ) : ℝ) * ((m - m / 2 : ℕ) : ℝ)) ≤ (m : ℝ) / 2 := by
    have hprod : ((m / 2 : ℕ) : ℝ) * ((m - m / 2 : ℕ) : ℝ) ≤ ((m : ℝ) / 2) ^ 2 := by
      have hadd : ((m / 2 : ℕ) : ℝ) + ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.div_le_self m 2)]
      nlinarith [sq_nonneg (((m / 2 : ℕ) : ℝ) - ((m - m / 2 : ℕ) : ℝ))]
    calc Real.sqrt (((m / 2 : ℕ) : ℝ) * ((m - m / 2 : ℕ) : ℝ))
        ≤ Real.sqrt (((m : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (m : ℝ) / 2 := Real.sqrt_sq (by positivity)
  have hle : collinearOddSum m / (((n : ℝ) - 1) * L ^ 2) ≤ (m : ℝ) / 4 := by linarith
  have hden_pos : 0 < ((n : ℝ) - 1) * L ^ 2 := mul_pos hn1_pos (sq_pos_of_pos hL)
  have hmul := (div_le_iff₀ hden_pos).mp hle
  rw [div_le_iff₀ (mul_pos hn1_pos hm_pos)]
  linarith

/-! ### 4. Exact asymptotic limit `a_m / m^3 → π^2 / 8` (collinear density ceiling `√2 / π`) -/

/-- Exact partial-sum limit of odd inverse squares:
    `∑_{r=0}^{N-1} 1 / (2r + 1)^2 → π^2 / 8`, derived from Mathlib's `hasSum_zeta_two`. -/
theorem odd_inv_sq_tendsto :
    Filter.Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 8)) := by
  have hzeta := hasSum_zeta_two.tendsto_sum_nat
  have h2N : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), (1 : ℝ) / (k : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) :=
    hzeta.comp (Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N) Filter.tendsto_id)
  have heven : Filter.Tendsto (fun N : ℕ => (1 / 4 : ℝ) * ∑ r ∈ Finset.range N, (1 : ℝ) / (r : ℝ) ^ 2)
      Filter.atTop (nhds ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6))) :=
    hzeta.const_mul (1 / 4 : ℝ)
  have hsplit (N : ℕ) :
      (∑ r ∈ Finset.range N, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) =
        (∑ k ∈ Finset.range (2 * N), (1 : ℝ) / (k : ℝ) ^ 2) -
          (1 / 4 : ℝ) * (∑ r ∈ Finset.range N, (1 : ℝ) / (r : ℝ) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have h2N_term : (1 : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 = (1 / 4 : ℝ) * ((1 : ℝ) / (N : ℝ) ^ 2) := by
        cases N with
        | zero => simp
        | succ k =>
          push_cast
          field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
          ring
      rw [h2N_term]; ring
  simp_rw [hsplit]
  have hsub := h2N.sub heven
  have hval : Real.pi ^ 2 / 6 - 1 / 4 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 8 := by ring
  rwa [hval] at hsub

private lemma odd_inv_sq_partial_le (N : ℕ) :
    (∑ r ∈ Finset.range N, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) ≤ Real.pi ^ 2 / 8 := by
  have hmono : Monotone (fun M : ℕ => ∑ r ∈ Finset.range M, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => by positivity)
  exact ge_of_tendsto odd_inv_sq_tendsto (Filter.eventually_atTop.mpr ⟨N, fun M hM => hmono hM⟩)

/-- **Exact Asymptotic Collinear Spectral Limit** (`SUBSET_GEOMETRY.md` §2):
    `a_m / m^3 → π^2 / 8` as `m → ∞`, establishing the asymptotic collinear density
    ceiling `lim sup m / (L √(n - 1)) ≤ √2 / π` (~10% tighter than the `1 / 2` global-gap ceiling). -/
theorem collinearOddSum_div_cube_tendsto :
    Filter.Tendsto (fun m : ℕ => collinearOddSum m / (m : ℝ) ^ 3)
      Filter.atTop (nhds (Real.pi ^ 2 / 8)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Pick R large enough that ∑_{r < R} 1 / (2r+1)^2 > π^2 / 8 - ε / 3
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp odd_inv_sq_tendsto) (ε / 3) hε3
  let S_R : ℝ := ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2
  have hSR_le : S_R ≤ Real.pi ^ 2 / 8 := odd_inv_sq_partial_le R
  have hSR_gt : Real.pi ^ 2 / 8 - ε / 3 < S_R := by
    have h := hR R le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at h
    linarith
  -- Step 2: Pick M large enough so 6 R (π^2 / 8) / M < ε / 3 and 1 / M < ε / 3 and M ≥ 4 R + 4
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((6 * (R : ℝ) * (Real.pi ^ 2 / 8) + 1) / (ε / 3))
  let M : ℕ := max (4 * R + 4) M0
  refine ⟨M, fun m hm => ?_⟩
  have hm_ge_R : 4 * R + 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge_M0 : M0 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hm_pos 3
  have hsmall : (6 * (R : ℝ) * (Real.pi ^ 2 / 8) + 1) / (m : ℝ) < ε / 3 := by
    have hlt : (6 * (R : ℝ) * (Real.pi ^ 2 / 8) + 1) / (ε / 3) < (m : ℝ) :=
      lt_of_lt_of_le hM0 (by exact_mod_cast hm_ge_M0)
    rw [div_lt_iff₀ hm_pos]
    have h1 := (div_lt_iff₀ hε3).mp hlt
    linarith
  have h1m_lt : 1 / (m : ℝ) < ε / 3 := by
    have hnn : 0 ≤ 6 * (R : ℝ) * (Real.pi ^ 2 / 8) / (m : ℝ) := by positivity
    have hadd : 6 * (R : ℝ) * (Real.pi ^ 2 / 8) / (m : ℝ) + 1 / (m : ℝ) =
        (6 * (R : ℝ) * (Real.pi ^ 2 / 8) + 1) / (m : ℝ) := by ring
    linarith
  have h6R_lt : 6 * (R : ℝ) * (Real.pi ^ 2 / 8) / (m : ℝ) < ε / 3 := by
    have hpos : 0 < 1 / (m : ℝ) := by positivity
    have hadd : 6 * (R : ℝ) * (Real.pi ^ 2 / 8) / (m : ℝ) + 1 / (m : ℝ) =
        (6 * (R : ℝ) * (Real.pi ^ 2 / 8) + 1) / (m : ℝ) := by ring
    linarith
  -- Step 3: Lower bound collinearOddSum m / m^3 ≥ (1 - 6 R / m) * S_R
  have hlower : (1 - 6 * (R : ℝ) / (m : ℝ)) * S_R ≤ collinearOddSum m / (m : ℝ) ^ 3 := by
    have hsub_inj : Finset.image (fun r => 2 * r + 1) (Finset.range R) ⊆ (Finset.Ico 1 m).filter Odd := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨r, rfl⟩⟩
    have hsum_sub :
        (∑ k ∈ Finset.image (fun r => 2 * r + 1) (Finset.range R),
          ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) ≤ collinearOddSum m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_inj (fun _ _ _ => by positivity)
    rw [Finset.sum_image (fun a _ b _ h => by omega)] at hsum_sub
    have hdiv_le :
        (∑ r ∈ Finset.range R,
          (((m - (2 * r + 1) : ℕ) : ℝ) ^ 3 / ((min (2 * r + 1) (m - (2 * r + 1)) : ℕ) : ℝ) ^ 2) / (m : ℝ) ^ 3) ≤
        collinearOddSum m / (m : ℝ) ^ 3 := by
      have h1 := div_le_div_of_nonneg_right hsum_sub hm3_pos.le
      simp_rw [div_eq_mul_inv] at h1 ⊢
      rw [Finset.sum_mul] at h1
      exact h1
    refine le_trans ?_ hdiv_le
    dsimp only [S_R]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hmin : min (2 * r + 1) (m - (2 * r + 1)) = 2 * r + 1 := min_eq_left (by omega)
    rw [hmin]
    have hsub_cast : ((m - (2 * r + 1) : ℕ) : ℝ) = (m : ℝ) - ((2 * r + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    rw [hsub_cast]
    let u : ℝ := ((2 * r + 1 : ℕ) : ℝ) / (m : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]; rw [div_le_one hm_pos]; exact_mod_cast (show 2 * r + 1 ≤ m by omega)
    have hcube : 1 - 3 * u ≤ (1 - u) ^ 3 := by
      have : (1 - u) ^ 3 - (1 - 3 * u) = u ^ 2 * (3 - u) := by ring
      nlinarith [sq_nonneg u]
    have hu_le_2R : 3 * u ≤ 6 * (R : ℝ) / (m : ℝ) := by
      dsimp only [u]
      have h1 : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ 2 * R by omega)
      have h2 := div_le_div_of_nonneg_right h1 hm_pos.le
      have h3 : 3 * (2 * (R : ℝ) / (m : ℝ)) = 6 * (R : ℝ) / (m : ℝ) := by ring
      linarith
    have hrew : (((m : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) ^ 3 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ) ^ 3 =
        (1 - u) ^ 3 * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [u]; field_simp [hm_pos.ne', (show ((2 * r + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- Step 4: Upper bound collinearOddSum m / m^3 ≤ π^2 / 8 + 1 / m
  have hupper : collinearOddSum m / (m : ℝ) ^ 3 ≤ Real.pi ^ 2 / 8 + 1 / (m : ℝ) := by
    let S := (Finset.Ico 1 m).filter Odd
    let S_lo := S.filter (fun k => 2 * k ≤ m)
    let S_hi := S.filter (fun k => ¬ (2 * k ≤ m))
    have hsplit : collinearOddSum m =
        (∑ k ∈ S_lo, ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) +
        (∑ k ∈ S_hi, ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not S (fun k => 2 * k ≤ m) _).symm
    have hlo_le : (∑ k ∈ S_lo, ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) / (m : ℝ) ^ 3 ≤
        Real.pi ^ 2 / 8 := by
      have hterm (k : ℕ) (hk : k ∈ S_lo) :
          (((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) / (m : ℝ) ^ 3 ≤
            (1 : ℝ) / (k : ℝ) ^ 2 := by
        have hk2 : 2 * k ≤ m := (Finset.mem_filter.mp hk).2
        have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
        have hmin : min k (m - k) = k := min_eq_left (by omega)
        rw [hmin]
        have hmk_le : ((m - k : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le m k) 3
        have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
          have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); positivity
        rw [div_div, div_le_div_iff₀ (mul_pos hk2_pos hm3_pos) hk2_pos]
        nlinarith
      rw [div_eq_mul_inv, Finset.sum_mul]
      have h1 : (∑ k ∈ S_lo, (((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) * ((m : ℝ) ^ 3)⁻¹) ≤
          ∑ k ∈ S_lo, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k hk => by simpa only [← div_eq_mul_inv] using hterm k hk
      have hsub_img : S_lo ⊆ Finset.image (fun r => 2 * r + 1) (Finset.range m) := by
        intro k hk
        have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp hk).1
        rcases h1'.2 with ⟨r, hr⟩
        have hkm := (Finset.mem_Ico.mp h1'.1).2
        exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), hr.symm⟩
      have h2 : (∑ k ∈ S_lo, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          ∑ r ∈ Finset.range m, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
        have himg : (∑ k ∈ Finset.image (fun r : ℕ => 2 * r + 1) (Finset.range m), (1 : ℝ) / (k : ℝ) ^ 2) =
            ∑ r ∈ Finset.range m, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_image (fun a _ b _ h => by omega)
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      exact le_trans (le_trans h1 h2) (odd_inv_sq_partial_le m)
    have hhi_le : (∑ k ∈ S_hi, ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) / (m : ℝ) ^ 3 ≤
        1 / (m : ℝ) := by
      have hterm (k : ℕ) (hk : k ∈ S_hi) :
          ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
        have hk2 : ¬ (2 * k ≤ m) := (Finset.mem_filter.mp hk).2
        have hmin : min k (m - k) = m - k := min_eq_right (by omega)
        rw [hmin]
        by_cases hmk0 : m - k = 0
        · rw [hmk0]; simp
        · have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmk0)
          have hsimp : ((m - k : ℕ) : ℝ) ^ 3 / ((m - k : ℕ) : ℝ) ^ 2 = ((m - k : ℕ) : ℝ) := by
            field_simp [hmk_pos.ne']
          rw [hsimp]
          exact_mod_cast Nat.sub_le m k
      have hcard_le : S_hi.card ≤ m := by
        calc S_hi.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ (Finset.Ico 1 m).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = m - 1 := Nat.card_Ico 1 m
          _ ≤ m := Nat.sub_le m 1
      have hsum_hi : (∑ k ∈ S_hi, ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
        calc (∑ k ∈ S_hi, ((m - k : ℕ) : ℝ) ^ 3 / ((min k (m - k) : ℕ) : ℝ) ^ 2)
            ≤ ∑ _ ∈ S_hi, (m : ℝ) := Finset.sum_le_sum hterm
          _ = (S_hi.card : ℝ) * (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hm_pos.le
          _ = (m : ℝ) ^ 2 := (sq _).symm
      rw [div_le_div_iff₀ hm3_pos hm_pos]
      nlinarith
    rw [hsplit, add_div]
    linarith
  -- Step 5: Combine lower and upper bounds
  rw [Real.dist_eq, abs_lt]
  have hprod_low : Real.pi ^ 2 / 8 - 2 * (ε / 3) < (1 - 6 * (R : ℝ) / (m : ℝ)) * S_R := by
    have hmul : 6 * (R : ℝ) / (m : ℝ) * S_R ≤ 6 * (R : ℝ) * (Real.pi ^ 2 / 8) / (m : ℝ) := by
      have h1 : 6 * (R : ℝ) / (m : ℝ) * S_R ≤ 6 * (R : ℝ) / (m : ℝ) * (Real.pi ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hSR_le (by positivity)
      have h2 : 6 * (R : ℝ) / (m : ℝ) * (Real.pi ^ 2 / 8) = 6 * (R : ℝ) * (Real.pi ^ 2 / 8) / (m : ℝ) := by ring
      linarith
    linarith
  constructor <;> linarith

/-! ### 5. Concrete kernel-verified `n = 200, m = 20` rectangle exclusions (old & new stronger bounds) -/

private lemma filter_odd_Ico_20 :
    (Finset.Ico 1 20).filter Odd = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19} := by decide

private lemma trimmedStripSum_20 (L W δ : ℝ) :
    trimmedStripSum 20 L W δ =
      (19 : ℝ) ^ 3 / ((1 * L - 0 * δ) ^ 2 + W ^ 2 * 19 ^ 2) +
      (17 : ℝ) ^ 3 / ((3 * L - 6 * δ) ^ 2 + W ^ 2 * 17 ^ 2) +
      (15 : ℝ) ^ 3 / ((5 * L - 20 * δ) ^ 2 + W ^ 2 * 15 ^ 2) +
      (13 : ℝ) ^ 3 / ((7 * L - 42 * δ) ^ 2 + W ^ 2 * 13 ^ 2) +
      (11 : ℝ) ^ 3 / ((9 * L - 72 * δ) ^ 2 + W ^ 2 * 11 ^ 2) +
      (9 : ℝ) ^ 3 / ((9 * L - 72 * δ) ^ 2 + W ^ 2 * 9 ^ 2) +
      (7 : ℝ) ^ 3 / ((7 * L - 42 * δ) ^ 2 + W ^ 2 * 7 ^ 2) +
      (5 : ℝ) ^ 3 / ((5 * L - 20 * δ) ^ 2 + W ^ 2 * 5 ^ 2) +
      (3 : ℝ) ^ 3 / ((3 * L - 6 * δ) ^ 2 + W ^ 2 * 3 ^ 2) +
      (1 : ℝ) ^ 3 / ((1 * L - 0 * δ) ^ 2 + W ^ 2 * 1 ^ 2) := by
  unfold trimmedStripSum
  rw [filter_odd_Ico_20]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({3, 5, 7, 9, 11, 13, 15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (3 : ℕ) ∉ ({5, 7, 9, 11, 13, 15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (5 : ℕ) ∉ ({7, 9, 11, 13, 15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (7 : ℕ) ∉ ({9, 11, 13, 15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (9 : ℕ) ∉ ({11, 13, 15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (11 : ℕ) ∉ ({13, 15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (13 : ℕ) ∉ ({15, 17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (15 : ℕ) ∉ ({17, 19} : Finset ℕ) by decide),
    Finset.sum_insert (show (17 : ℕ) ∉ ({19} : Finset ℕ) by decide),
    Finset.sum_singleton]
  norm_num
  ring

/-- **Concrete `SUBSET_GEOMETRY.md` §3 Exclusion (`n = 200, m = 20, L = 27/10, W = 1/100`)**:
    NO mass-200 maximizer (using ONLY the local minimum squared distance `400 / 39601`)
    can contain 20 points inside ANY rotated/translated `27/10 × 1/100` rectangle. -/
theorem twoHundred_thin_rectangle_excluded {z : Configuration 200} (hz : IsMaximizer (200 : ℝ) z)
    (idx : Fin 20 ↪ Fin 200) :
    ¬ InRotatedStrip z idx (27 / 10) (1 / 100) := by
  intro hstrip
  have hd0 : ∀ i j : Fin 20, i ≠ j → (400 / 39601 : ℝ) ≤ distanceSq z (idx i) (idx j) := by
    intro i j hij
    have h := local_min_distanceSq_of_maximizer (n := 200) (by decide) hz (idx.injective.ne hij)
    norm_num at h; exact h
  have hcap := thin_strip_spectral_capacity (n := 200) (m := 20) (by decide) (by decide) hz
    (by norm_num) hstrip (by norm_num) hd0
  dsimp only at hcap
  unfold stripSum at hcap
  rw [trimmedStripSum_20] at hcap
  have hsqrt : Real.sqrt (((20 / 2 : ℕ) : ℝ) * ((20 - 20 / 2 : ℕ) : ℝ)) = 10 := by
    have : ((20 / 2 : ℕ) : ℝ) * ((20 - 20 / 2 : ℕ) : ℝ) = 10 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hcap
  norm_num at hcap

/-- **NEW Extended Local Exclusion (`n = 200, m = 20, L = 14/5 = 2.80, W = 1/100`)**:
    Strictly beyond the old `SUBSET_GEOMETRY.md` local ceiling (`2.735`)! Using our
    double-strengthened theorem (trimmed odd-hop telescope + `1^⊥` translation projection),
    NO mass-200 maximizer (even using ONLY local `d0Sq = 400 / 39601`) can place 20 points
    inside ANY rotated/translated `14/5 × 1/100` rectangle. -/
theorem twoHundred_extended_rectangle_excluded_local {z : Configuration 200}
    (hz : IsMaximizer (200 : ℝ) z) (idx : Fin 20 ↪ Fin 200) :
    ¬ InRotatedStrip z idx (14 / 5) (1 / 100) := by
  intro hstrip
  have hd0 : ∀ i j : Fin 20, i ≠ j → (400 / 39601 : ℝ) ≤ distanceSq z (idx i) (idx j) := by
    intro i j hij
    have h := local_min_distanceSq_of_maximizer (n := 200) (by decide) hz (idx.injective.ne hij)
    norm_num at h; exact h
  have hcap := thin_strip_spectral_capacity_double_sharp (n := 200) (m := 20)
    (by decide) (by decide) hz (by norm_num) hstrip (by norm_num) hd0
  dsimp only at hcap
  -- Rational lower bound δ_lo = 1/10 ≤ √(400/39601 - 1/10000)
  have hδ_lo : (1 / 10 : ℝ) ≤ Real.sqrt (400 / 39601 - (1 / 100) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hδ_hi : Real.sqrt (400 / 39601 - (1 / 100) ^ 2) ≤ (11 / 100 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num at hδ_hi
  have hmono : trimmedStripSum 20 (14 / 5) (1 / 100) (1 / 10) ≤
      trimmedStripSum 20 (14 / 5) (1 / 100) (Real.sqrt (400 / 39601 - (1 / 100) ^ 2)) := by
    refine trimmedStripSum_mono_delta hδ_lo ?_ ?_
    · intro k hk
      rw [filter_odd_Ico_20] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    · intro k hk
      rw [filter_odd_Ico_20] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> positivity
  have hη_pos : (0 : ℝ) < 1 - 2 * (1 / 100) ^ 2 / (400 / 39601) := by norm_num
  have hcomb : (1 - 2 * (1 / 100) ^ 2 / (400 / 39601)) * trimmedStripSum 20 (14 / 5) (1 / 100) (1 / 10) ≤
      (((200 : ℝ) - 1) / 2) *
        Real.sqrt (((20 / 2 : ℕ) : ℝ) * (1 - ((20 / 2 : ℕ) : ℝ) / (200 : ℝ)) *
          (((20 - 20 / 2 : ℕ) : ℝ) * (1 - ((20 - 20 / 2 : ℕ) : ℝ) / (200 : ℝ)))) :=
    le_trans (mul_le_mul_of_nonneg_left hmono hη_pos.le) hcap
  rw [trimmedStripSum_20] at hcomb
  have hsqrt : Real.sqrt (((20 / 2 : ℕ) : ℝ) * (1 - ((20 / 2 : ℕ) : ℝ) / (200 : ℝ)) *
      (((20 - 20 / 2 : ℕ) : ℝ) * (1 - ((20 - 20 / 2 : ℕ) : ℝ) / (200 : ℝ)))) = 19 / 2 := by
    have : ((20 / 2 : ℕ) : ℝ) * (1 - ((20 / 2 : ℕ) : ℝ) / (200 : ℝ)) *
        (((20 - 20 / 2 : ℕ) : ℝ) * (1 - ((20 - 20 / 2 : ℕ) : ℝ) / (200 : ℝ))) = (19 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hcomb
  norm_num at hcomb

/-- **NEW Extended Global Exclusion (`n = 200, m = 20, L = 57/20 = 2.85, W = 1/100`)**:
    Strictly beyond the old `SUBSET_GEOMETRY.md` global ceiling (`2.749`)! Using our
    double-strengthened theorem together with global `d0Sq = 4 / 199`, NO mass-200 global
    maximizer can place 20 points inside ANY rotated/translated `57/20 × 1/100` rectangle. -/
theorem twoHundred_extended_rectangle_excluded_global {z : Configuration 200}
    (hz : IsMaximizer (200 : ℝ) z) (idx : Fin 20 ↪ Fin 200) :
    ¬ InRotatedStrip z idx (57 / 20) (1 / 100) := by
  intro hstrip
  have hd0 : ∀ i j : Fin 20, i ≠ j → (4 / 199 : ℝ) ≤ distanceSq z (idx i) (idx j) := by
    intro i j hij
    have h := min_distanceSq_of_maximizer (n := 200) (by decide) (by norm_num : (0 : ℝ) < 200) hz (idx.injective.ne hij)
    norm_num at h; linarith
  have hcap := thin_strip_spectral_capacity_double_sharp (n := 200) (m := 20)
    (by decide) (by decide) hz (by norm_num) hstrip (by norm_num) hd0
  dsimp only at hcap
  -- Rational lower bound δ_lo = 7/50 = 0.14 ≤ √(4/199 - 1/10000)
  have hδ_lo : (7 / 50 : ℝ) ≤ Real.sqrt (4 / 199 - (1 / 100) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hδ_hi : Real.sqrt (4 / 199 - (1 / 100) ^ 2) ≤ (3 / 20 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num at hδ_hi
  have hmono : trimmedStripSum 20 (57 / 20) (1 / 100) (7 / 50) ≤
      trimmedStripSum 20 (57 / 20) (1 / 100) (Real.sqrt (4 / 199 - (1 / 100) ^ 2)) := by
    refine trimmedStripSum_mono_delta hδ_lo ?_ ?_
    · intro k hk
      rw [filter_odd_Ico_20] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    · intro k hk
      rw [filter_odd_Ico_20] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> positivity
  have hη_pos : (0 : ℝ) < 1 - 2 * (1 / 100) ^ 2 / (4 / 199) := by norm_num
  have hcomb : (1 - 2 * (1 / 100) ^ 2 / (4 / 199)) * trimmedStripSum 20 (57 / 20) (1 / 100) (7 / 50) ≤
      (((200 : ℝ) - 1) / 2) *
        Real.sqrt (((20 / 2 : ℕ) : ℝ) * (1 - ((20 / 2 : ℕ) : ℝ) / (200 : ℝ)) *
          (((20 - 20 / 2 : ℕ) : ℝ) * (1 - ((20 - 20 / 2 : ℕ) : ℝ) / (200 : ℝ)))) :=
    le_trans (mul_le_mul_of_nonneg_left hmono hη_pos.le) hcap
  rw [trimmedStripSum_20] at hcomb
  have hsqrt : Real.sqrt (((20 / 2 : ℕ) : ℝ) * (1 - ((20 / 2 : ℕ) : ℝ) / (200 : ℝ)) *
      (((20 - 20 / 2 : ℕ) : ℝ) * (1 - ((20 - 20 / 2 : ℕ) : ℝ) / (200 : ℝ)))) = 19 / 2 := by
    have : ((20 / 2 : ℕ) : ℝ) * (1 - ((20 / 2 : ℕ) : ℝ) / (200 : ℝ)) *
        (((20 - 20 / 2 : ℕ) : ℝ) * (1 - ((20 - 20 / 2 : ℕ) : ℝ) / (200 : ℝ))) = (19 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hcomb
  norm_num at hcomb

end GeneralNSpectralStrip
end Mordell
