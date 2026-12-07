import Mordell.Stationarity
import Mordell.TenWard
import Mordell.PairGeometry

/-! Exact recovery of the two inner points of a mass-9 ten-point stationary configuration
    from its eight outer points, orthogonal (`O(2)`) symmetry extension from the outer
    eight-point set to the full ten-point configuration, perturbation stability of the
    recovered inner half-difference, and the Vandermonde equivalence between full
    ten-point stationarity and six outer force equations plus the four global moments.

    Formalizes `studies/ten-point-outer-recovery/README.md`. -/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Mordell
namespace TenOuterRecovery

/-- The eight outer indices complementary to the two inner indices `i₀, i₁`. -/
def outerIndices (i₀ i₁ : Fin 10) : Finset (Fin 10) :=
  Finset.univ \ {i₀, i₁}

/-- The midpoint `m = (z i₀ + z i₁) / 2` of the two inner points. -/
def innerMidpoint (z : Configuration 10) (i₀ i₁ : Fin 10) : ℂ :=
  (z i₀ + z i₁) / 2

/-- The half-difference `d = (z i₀ - z i₁) / 2` of the two inner points. -/
def innerHalfDiff (z : Configuration 10) (i₀ i₁ : Fin 10) : ℂ :=
  (z i₀ - z i₁) / 2

/-- The outer quartic sum `H = ∑_{j ∈ outer} (17 - 10 |z_j|²) z_j²`. -/
def outerQuarticSum (outer : Finset (Fin 10)) (z : Configuration 10) : ℂ :=
  ∑ j ∈ outer, ((17 - 10 * Complex.normSq (z j) : ℝ) : ℂ) * z j ^ 2

/-- Recovery coefficient `A = 17 - 10 |m|² - 30 t`. -/
def innerRecoveryA (m : ℂ) (t : ℝ) : ℝ :=
  17 - 10 * Complex.normSq m - 30 * t

/-- Recovery denominator `B = 17 - 30 |m|² - 10 t`. -/
def innerRecoveryB (m : ℂ) (t : ℝ) : ℝ :=
  17 - 30 * Complex.normSq m - 10 * t

/-- Outer-point recovery formula for the inner midpoint `m`. -/
def recoveredMidpoint (outer : Finset (Fin 10)) (z : Configuration 10) : ℂ :=
  -(1 / 2 : ℂ) * ∑ j ∈ outer, z j

/-- Outer-point recovery formula for the inner squared half-separation `t = |d|²`. -/
def recoveredRadiusSq (outer : Finset (Fin 10)) (z : Configuration 10) : ℝ :=
  (1 / 2 : ℝ) * (9 - ∑ j ∈ outer, Complex.normSq (z j)) -
    Complex.normSq (recoveredMidpoint outer z)

/-- Outer-point recovery formula for the squared inner half-difference `s = d²`. -/
def recoveredSquare (outer : Finset (Fin 10)) (z : Configuration 10) : ℂ :=
  let m := recoveredMidpoint outer z
  let t := recoveredRadiusSq outer z;
  -(outerQuarticSum outer z + 2 * (innerRecoveryA m t : ℂ) * m ^ 2) /
    (2 * (innerRecoveryB m t : ℂ))

private lemma sum_split_pair {α : Type*} [AddCommMonoid α]
    (f : Fin 10 → α) {i₀ i₁ : Fin 10} (h01 : i₀ ≠ i₁) :
    (∑ i : Fin 10, f i) = f i₀ + f i₁ + ∑ j ∈ outerIndices i₀ i₁, f j := by
  have hsub : ({i₀, i₁} : Finset (Fin 10)) ⊆ Finset.univ := Finset.subset_univ _
  have hpart := Finset.sum_sdiff (f := f) hsub
  rw [Finset.sum_pair h01] at hpart
  change ∑ j ∈ outerIndices i₀ i₁, f j + (f i₀ + f i₁) = ∑ i : Fin 10, f i at hpart
  rw [← hpart, add_comm]

/-! ### Exact Inner-Pair Recovery Formulas -/

/-- Exact midpoint recovery `m = -(1/2) ∑_{j ∈ outer} z_j` from center of mass. -/
theorem ten_inner_midpoint_eq {z : Configuration 10} (hstat : Stationary (5 : ℂ) z)
    {i₀ i₁ : Fin 10} (h01 : i₀ ≠ i₁) :
    innerMidpoint z i₀ i₁ = recoveredMidpoint (outerIndices i₀ i₁) z := by
  have hcent : ∑ i : Fin 10, z i = 0 :=
    centered_of_stationary (by norm_num : (5 : ℂ) ≠ 0) hstat
  rw [sum_split_pair z h01] at hcent
  unfold innerMidpoint recoveredMidpoint
  linear_combination hcent / 2

/-- Exact squared half-separation recovery `t = |d|² = (1/2)(9 - ∑_{j ∈ outer} |z_j|²) - |m|²`. -/
theorem ten_inner_radiusSq_eq {z : Configuration 10} (hstat : Stationary (5 : ℂ) z)
    (hmass : mass z = 9) {i₀ i₁ : Fin 10} (h01 : i₀ ≠ i₁) :
    Complex.normSq (innerHalfDiff z i₀ i₁) = recoveredRadiusSq (outerIndices i₀ i₁) z := by
  have hm := ten_inner_midpoint_eq hstat h01
  have hpar : Complex.normSq (z i₀) + Complex.normSq (z i₁) =
      2 * Complex.normSq (innerMidpoint z i₀ i₁) + 2 * Complex.normSq (innerHalfDiff z i₀ i₁) := by
    have h0 : z i₀ = innerMidpoint z i₀ i₁ + innerHalfDiff z i₀ i₁ := by
      unfold innerMidpoint innerHalfDiff; ring
    have h1 : z i₁ = innerMidpoint z i₀ i₁ - innerHalfDiff z i₀ i₁ := by
      unfold innerMidpoint innerHalfDiff; ring
    rw [h0, h1, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hsum : mass z = Complex.normSq (z i₀) + Complex.normSq (z i₁) +
      ∑ j ∈ outerIndices i₀ i₁, Complex.normSq (z j) := by
    unfold mass
    exact sum_split_pair (fun i => Complex.normSq (z i)) h01
  unfold recoveredRadiusSq
  rw [← hm]
  linarith

/-- Exact cubic moment of an inner pair `m ± d`:
    `|m+d|²(m+d) + |m-d|²(m-d) = 2 ((|m|² + 2|d|²) m + conj(m) d²)`. -/
theorem inner_pair_cubic_moment (m d : ℂ) :
    (Complex.normSq (m + d) : ℂ) * (m + d) + (Complex.normSq (m - d) : ℂ) * (m - d) =
      2 * (((Complex.normSq m + 2 * Complex.normSq d : ℝ) : ℂ) * m + conj m * d ^ 2) := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.normSq_eq_conj_mul_self, map_add, map_sub]
  ring

/-- Exact quartic moment of an inner pair `m ± d`:
    `|m+d|²(m+d)² + |m-d|²(m-d)² = 2 ((|m|² + 3|d|²) m² + (3|m|² + |d|²) d²)`. -/
theorem inner_pair_quartic_moment (m d : ℂ) :
    (Complex.normSq (m + d) : ℂ) * (m + d) ^ 2 + (Complex.normSq (m - d) : ℂ) * (m - d) ^ 2 =
      2 * (((Complex.normSq m + 3 * Complex.normSq d : ℝ) : ℂ) * m ^ 2 +
        ((3 * Complex.normSq m + Complex.normSq d : ℝ) : ℂ) * d ^ 2) := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.normSq_eq_conj_mul_self, map_add, map_sub]
  ring

/-- Exact second Ward identity for any injective mass-9 stationary 10-point configuration:
    `∑_i (17 - 10 |z_i|²) z_i² = 0`. -/
theorem ten_second_ward_zero {z : Configuration 10} (hz : Function.Injective z)
    (hstat : Stationary (5 : ℂ) z) :
    (∑ i : Fin 10, ((17 - 10 * Complex.normSq (z i) : ℝ) : ℂ) * z i ^ 2) = 0 := by
  have hp0 : powerMoment z 0 = 10 := by simp [powerMoment]
  have hp1 : powerMoment z 1 = 0 := by
    simpa [powerMoment] using centered_of_stationary (by norm_num : (5 : ℂ) ≠ 0) hstat
  have hw2 := ward_identity hz hstat 2
  norm_num [Finset.sum_range_succ, hp0, hp1] at hw2
  have hexp : (∑ i : Fin 10, ((17 - 10 * Complex.normSq (z i) : ℝ) : ℂ) * z i ^ 2) =
      17 * powerMoment z 2 - 10 * ∑ i : Fin 10, (Complex.normSq (z i) : ℂ) * z i ^ 2 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, powerMoment]
  rw [hexp]
  linear_combination -hw2

/-- Exact linear equation recovering `d²` from the eight outer points:
    `2 B d² = -(H + 2 A m²)`. -/
theorem ten_inner_square_recovery_eq {z : Configuration 10} (hz : Function.Injective z)
    (hstat : Stationary (5 : ℂ) z) {i₀ i₁ : Fin 10} (h01 : i₀ ≠ i₁) :
    let m := innerMidpoint z i₀ i₁
    let d := innerHalfDiff z i₀ i₁
    let t := Complex.normSq d
    2 * (innerRecoveryB m t : ℂ) * d ^ 2 =
      -(outerQuarticSum (outerIndices i₀ i₁) z + 2 * (innerRecoveryA m t : ℂ) * m ^ 2) := by
  dsimp only
  set m := innerMidpoint z i₀ i₁
  set d := innerHalfDiff z i₀ i₁
  set t := Complex.normSq d
  have h0 : z i₀ = m + d := by simp only [m, d, innerMidpoint, innerHalfDiff]; ring
  have h1 : z i₁ = m - d := by simp only [m, d, innerMidpoint, innerHalfDiff]; ring
  have hw := ten_second_ward_zero hz hstat
  rw [sum_split_pair (fun i => ((17 - 10 * Complex.normSq (z i) : ℝ) : ℂ) * z i ^ 2) h01] at hw
  have hpair :
      ((17 - 10 * Complex.normSq (z i₀) : ℝ) : ℂ) * z i₀ ^ 2 +
        ((17 - 10 * Complex.normSq (z i₁) : ℝ) : ℂ) * z i₁ ^ 2 =
      2 * (innerRecoveryA m t : ℂ) * m ^ 2 + 2 * (innerRecoveryB m t : ℂ) * d ^ 2 := by
    rw [h0, h1]
    have hq := inner_pair_quartic_moment m d
    simp only [innerRecoveryA, innerRecoveryB, t]
    push_cast at hq ⊢
    linear_combination -10 * hq
  rw [hpair] at hw
  unfold outerQuarticSum
  linear_combination hw

/-- Certified lower bound `B > 77/5` under the inner-midpoint bound `|m| < 87/1000`
    and the inner-edge bound `t = |d|² < 53/400`. -/
theorem ten_inner_recovery_B_gt {m : ℂ} {t : ℝ}
    (hm : Complex.normSq m < (87 / 1000 : ℝ) ^ 2) (ht : t < 53 / 400) :
    (77 / 5 : ℝ) < innerRecoveryB m t := by
  unfold innerRecoveryB
  linarith

/-- Explicit rational-function formula `d² = -(H + 2 A m²) / (2 B)` whenever `B ≠ 0`. -/
theorem ten_inner_square_eq_recovered {z : Configuration 10} (hz : Function.Injective z)
    (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (h01 : i₀ ≠ i₁)
    (hB : innerRecoveryB (innerMidpoint z i₀ i₁) (Complex.normSq (innerHalfDiff z i₀ i₁)) ≠ 0) :
    innerHalfDiff z i₀ i₁ ^ 2 = recoveredSquare (outerIndices i₀ i₁) z := by
  have hm := ten_inner_midpoint_eq hstat h01
  have ht := ten_inner_radiusSq_eq hstat hmass h01
  have heq := ten_inner_square_recovery_eq hz hstat h01
  have hden : (2 * (innerRecoveryB (innerMidpoint z i₀ i₁)
      (Complex.normSq (innerHalfDiff z i₀ i₁)) : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hB)
  unfold recoveredSquare
  dsimp only
  rw [← hm, ← ht]
  exact eq_div_of_mul_eq hden (by linear_combination heq)

/-! ### Orthogonal (`O(2)`) Symmetry Extension from the Eight Outer Points -/

private lemma recovered_equivariant_unit_mul {z w : Configuration 10}
    {outer₁ outer₂ : Finset (Fin 10)} {ζ : ℂ} (hζ : Complex.normSq ζ = 1)
    (e : outer₁ ≃ outer₂) (hmatch : ∀ a : outer₁, w (e a) = ζ * z a) :
    recoveredMidpoint outer₂ w = ζ * recoveredMidpoint outer₁ z ∧
    recoveredRadiusSq outer₂ w = recoveredRadiusSq outer₁ z ∧
    recoveredSquare outer₂ w = ζ ^ 2 * recoveredSquare outer₁ z := by
  have hsum_z : ∑ j ∈ outer₂, w j = ζ * ∑ j ∈ outer₁, z j := by
    rw [← Finset.sum_coe_sort outer₂, ← Finset.sum_coe_sort outer₁, Finset.mul_sum]
    exact (Fintype.sum_equiv e (fun a => ζ * z a) (fun b => w b) (fun a => (hmatch a).symm)).symm
  have hsum_n : ∑ j ∈ outer₂, Complex.normSq (w j) = ∑ j ∈ outer₁, Complex.normSq (z j) := by
    rw [← Finset.sum_coe_sort outer₂, ← Finset.sum_coe_sort outer₁]
    refine (Fintype.sum_equiv e (fun a => Complex.normSq (z a)) (fun b => Complex.normSq (w b))
      (fun a => ?_)).symm
    dsimp only
    rw [hmatch a, Complex.normSq_mul, hζ, one_mul]
  have hsum_H : outerQuarticSum outer₂ w = ζ ^ 2 * outerQuarticSum outer₁ z := by
    unfold outerQuarticSum
    rw [← Finset.sum_coe_sort outer₂, ← Finset.sum_coe_sort outer₁, Finset.mul_sum]
    refine (Fintype.sum_equiv e
      (fun a => ζ ^ 2 * (((17 - 10 * Complex.normSq (z a) : ℝ) : ℂ) * z a ^ 2))
      (fun b => ((17 - 10 * Complex.normSq (w b) : ℝ) : ℂ) * w b ^ 2)
      (fun a => ?_)).symm
    dsimp only
    rw [hmatch a, Complex.normSq_mul, hζ, one_mul, mul_pow]
    ring
  have hm : recoveredMidpoint outer₂ w = ζ * recoveredMidpoint outer₁ z := by
    unfold recoveredMidpoint
    rw [hsum_z]; ring
  have hmn : Complex.normSq (recoveredMidpoint outer₂ w) =
      Complex.normSq (recoveredMidpoint outer₁ z) := by
    rw [hm, Complex.normSq_mul, hζ, one_mul]
  have ht : recoveredRadiusSq outer₂ w = recoveredRadiusSq outer₁ z := by
    unfold recoveredRadiusSq
    rw [hsum_n, hmn]
  have hA : innerRecoveryA (recoveredMidpoint outer₂ w) (recoveredRadiusSq outer₂ w) =
      innerRecoveryA (recoveredMidpoint outer₁ z) (recoveredRadiusSq outer₁ z) := by
    unfold innerRecoveryA; rw [hmn, ht]
  have hB : innerRecoveryB (recoveredMidpoint outer₂ w) (recoveredRadiusSq outer₂ w) =
      innerRecoveryB (recoveredMidpoint outer₁ z) (recoveredRadiusSq outer₁ z) := by
    unfold innerRecoveryB; rw [hmn, ht]
  refine ⟨hm, ht, ?_⟩
  unfold recoveredSquare
  dsimp only
  rw [hsum_H, hA, hB, hm, mul_pow]
  ring

private lemma recovered_equivariant_conj {z w : Configuration 10}
    {outer₁ outer₂ : Finset (Fin 10)}
    (e : outer₁ ≃ outer₂) (hmatch : ∀ a : outer₁, w (e a) = conj (z a)) :
    recoveredMidpoint outer₂ w = conj (recoveredMidpoint outer₁ z) ∧
    recoveredRadiusSq outer₂ w = recoveredRadiusSq outer₁ z ∧
    recoveredSquare outer₂ w = conj (recoveredSquare outer₁ z) := by
  have hsum_z : ∑ j ∈ outer₂, w j = conj (∑ j ∈ outer₁, z j) := by
    rw [← Finset.sum_coe_sort outer₂, ← Finset.sum_coe_sort outer₁, map_sum]
    exact (Fintype.sum_equiv e (fun a => conj (z a)) (fun b => w b) (fun a => (hmatch a).symm)).symm
  have hsum_n : ∑ j ∈ outer₂, Complex.normSq (w j) = ∑ j ∈ outer₁, Complex.normSq (z j) := by
    rw [← Finset.sum_coe_sort outer₂, ← Finset.sum_coe_sort outer₁]
    refine (Fintype.sum_equiv e (fun a => Complex.normSq (z a)) (fun b => Complex.normSq (w b))
      (fun a => ?_)).symm
    dsimp only
    rw [hmatch a, Complex.normSq_conj]
  have hsum_H : outerQuarticSum outer₂ w = conj (outerQuarticSum outer₁ z) := by
    unfold outerQuarticSum
    rw [← Finset.sum_coe_sort outer₂, ← Finset.sum_coe_sort outer₁, map_sum]
    refine (Fintype.sum_equiv e
      (fun a => conj (((17 - 10 * Complex.normSq (z a) : ℝ) : ℂ) * z a ^ 2))
      (fun b => ((17 - 10 * Complex.normSq (w b) : ℝ) : ℂ) * w b ^ 2)
      (fun a => ?_)).symm
    dsimp only
    rw [hmatch a, Complex.normSq_conj, map_mul, Complex.conj_ofReal, map_pow]
  have hm : recoveredMidpoint outer₂ w = conj (recoveredMidpoint outer₁ z) := by
    unfold recoveredMidpoint
    rw [hsum_z, map_mul, map_neg, map_div₀, map_one, map_ofNat]
  have hmn : Complex.normSq (recoveredMidpoint outer₂ w) =
      Complex.normSq (recoveredMidpoint outer₁ z) := by
    rw [hm, Complex.normSq_conj]
  have ht : recoveredRadiusSq outer₂ w = recoveredRadiusSq outer₁ z := by
    unfold recoveredRadiusSq
    rw [hsum_n, hmn]
  have hA : innerRecoveryA (recoveredMidpoint outer₂ w) (recoveredRadiusSq outer₂ w) =
      innerRecoveryA (recoveredMidpoint outer₁ z) (recoveredRadiusSq outer₁ z) := by
    unfold innerRecoveryA; rw [hmn, ht]
  have hB : innerRecoveryB (recoveredMidpoint outer₂ w) (recoveredRadiusSq outer₂ w) =
      innerRecoveryB (recoveredMidpoint outer₁ z) (recoveredRadiusSq outer₁ z) := by
    unfold innerRecoveryB; rw [hmn, ht]
  refine ⟨hm, ht, ?_⟩
  unfold recoveredSquare
  dsimp only
  rw [hsum_H, hA, hB, hm, map_div₀, map_neg, map_add, map_mul, map_mul, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal, map_pow]

/-- **Rotational Symmetry Extension**: if the eight outer points of two mass-9 stationary
    ten-point configurations match under a unit rotation `ζ`, and both satisfy `B ≠ 0`, then
    their unordered inner pairs match under the exact same rotation `ζ`. -/
theorem ten_outer_rotation_extends {z w : Configuration 10}
    (hz : Function.Injective z) (hsz : Stationary (5 : ℂ) z) (hmz : mass z = 9)
    (hw : Function.Injective w) (hsw : Stationary (5 : ℂ) w) (hmw : mass w = 9)
    {i₀ i₁ j₀ j₁ : Fin 10} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hBz : innerRecoveryB (innerMidpoint z i₀ i₁) (Complex.normSq (innerHalfDiff z i₀ i₁)) ≠ 0)
    (hBw : innerRecoveryB (innerMidpoint w j₀ j₁) (Complex.normSq (innerHalfDiff w j₀ j₁)) ≠ 0)
    {ζ : ℂ} (hζ : Complex.normSq ζ = 1)
    (e : outerIndices i₀ i₁ ≃ outerIndices j₀ j₁)
    (hmatch : ∀ a : outerIndices i₀ i₁, w (e a) = ζ * z a) :
    (w j₀ = ζ * z i₀ ∧ w j₁ = ζ * z i₁) ∨ (w j₀ = ζ * z i₁ ∧ w j₁ = ζ * z i₀) := by
  obtain ⟨hm_eq, _, hs_eq⟩ := recovered_equivariant_unit_mul hζ e hmatch
  have hmz_eq := ten_inner_midpoint_eq hsz hi
  have hmw_eq := ten_inner_midpoint_eq hsw hj
  have hsz_eq := ten_inner_square_eq_recovered hz hsz hmz hi hBz
  have hsw_eq := ten_inner_square_eq_recovered hw hsw hmw hj hBw
  have hmid : innerMidpoint w j₀ j₁ = ζ * innerMidpoint z i₀ i₁ := by
    rw [hmw_eq, hm_eq, ← hmz_eq]
  have hsq : innerHalfDiff w j₀ j₁ ^ 2 = (ζ * innerHalfDiff z i₀ i₁) ^ 2 := by
    rw [hsw_eq, hs_eq, ← hsz_eq, mul_pow]
  have hdiff : innerHalfDiff w j₀ j₁ = ζ * innerHalfDiff z i₀ i₁ ∨
      innerHalfDiff w j₀ j₁ = -(ζ * innerHalfDiff z i₀ i₁) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hz0 : z i₀ = innerMidpoint z i₀ i₁ + innerHalfDiff z i₀ i₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  have hz1 : z i₁ = innerMidpoint z i₀ i₁ - innerHalfDiff z i₀ i₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  have hw0 : w j₀ = innerMidpoint w j₀ j₁ + innerHalfDiff w j₀ j₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  have hw1 : w j₁ = innerMidpoint w j₀ j₁ - innerHalfDiff w j₀ j₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  rcases hdiff with hpos | hneg
  · left
    rw [hw0, hw1, hz0, hz1, hmid, hpos]
    exact ⟨by ring, by ring⟩
  · right
    rw [hw0, hw1, hz0, hz1, hmid, hneg]
    exact ⟨by ring, by ring⟩

/-- **Reflection Symmetry Extension**: if the eight outer points of two mass-9 stationary
    ten-point configurations match under complex conjugation, and both satisfy `B ≠ 0`, then
    their unordered inner pairs match under complex conjugation as well. Together with
    `ten_outer_rotation_extends`, every `O(2)` symmetry of the eight outer points extends to
    the entire ten-point configuration. -/
theorem ten_outer_reflection_extends {z w : Configuration 10}
    (hz : Function.Injective z) (hsz : Stationary (5 : ℂ) z) (hmz : mass z = 9)
    (hw : Function.Injective w) (hsw : Stationary (5 : ℂ) w) (hmw : mass w = 9)
    {i₀ i₁ j₀ j₁ : Fin 10} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hBz : innerRecoveryB (innerMidpoint z i₀ i₁) (Complex.normSq (innerHalfDiff z i₀ i₁)) ≠ 0)
    (hBw : innerRecoveryB (innerMidpoint w j₀ j₁) (Complex.normSq (innerHalfDiff w j₀ j₁)) ≠ 0)
    (e : outerIndices i₀ i₁ ≃ outerIndices j₀ j₁)
    (hmatch : ∀ a : outerIndices i₀ i₁, w (e a) = conj (z a)) :
    (w j₀ = conj (z i₀) ∧ w j₁ = conj (z i₁)) ∨ (w j₀ = conj (z i₁) ∧ w j₁ = conj (z i₀)) := by
  obtain ⟨hm_eq, _, hs_eq⟩ := recovered_equivariant_conj e hmatch
  have hmz_eq := ten_inner_midpoint_eq hsz hi
  have hmw_eq := ten_inner_midpoint_eq hsw hj
  have hsz_eq := ten_inner_square_eq_recovered hz hsz hmz hi hBz
  have hsw_eq := ten_inner_square_eq_recovered hw hsw hmw hj hBw
  have hmid : innerMidpoint w j₀ j₁ = conj (innerMidpoint z i₀ i₁) := by
    rw [hmw_eq, hm_eq, ← hmz_eq]
  have hsq : innerHalfDiff w j₀ j₁ ^ 2 = (conj (innerHalfDiff z i₀ i₁)) ^ 2 := by
    rw [hsw_eq, hs_eq, ← hsz_eq, map_pow]
  have hdiff : innerHalfDiff w j₀ j₁ = conj (innerHalfDiff z i₀ i₁) ∨
      innerHalfDiff w j₀ j₁ = -conj (innerHalfDiff z i₀ i₁) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hz0 : z i₀ = innerMidpoint z i₀ i₁ + innerHalfDiff z i₀ i₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  have hz1 : z i₁ = innerMidpoint z i₀ i₁ - innerHalfDiff z i₀ i₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  have hw0 : w j₀ = innerMidpoint w j₀ j₁ + innerHalfDiff w j₀ j₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  have hw1 : w j₁ = innerMidpoint w j₀ j₁ - innerHalfDiff w j₀ j₁ := by
    unfold innerMidpoint innerHalfDiff; ring
  rcases hdiff with hpos | hneg
  · left
    rw [hw0, hw1, hz0, hz1, hmid, hpos, map_add, map_sub]
    exact ⟨rfl, rfl⟩
  · right
    rw [hw0, hw1, hz0, hz1, hmid, hneg, map_add, map_sub]
    exact ⟨by ring, by ring⟩

/-! ### Square-Root Perturbation Stability for Outer-Neighborhood Transfers -/

/-- Exact square-root perturbation bound used to transfer outer-layer `L²` neighborhoods to
    full ten-point neighborhoods: if `‖d² - t_*‖ ≤ η < t_*` with `d_* = √t_* > 0` and
    `d.re ≥ 0`, then `‖d - d_*‖ ≤ η / (d_* + √(t_* - η))`. -/
theorem ten_outer_recovery_sqrt_perturbation {d : ℂ} {tstar η : ℝ}
    (hη : 0 ≤ η) (hηt : η < tstar) (hre : 0 ≤ d.re)
    (hclose : ‖d ^ 2 - (tstar : ℂ)‖ ≤ η) :
    ‖d - (Real.sqrt tstar : ℂ)‖ ≤ η / (Real.sqrt tstar + Real.sqrt (tstar - η)) := by
  have htpos : 0 < tstar := by linarith
  have hsubpos : 0 < tstar - η := by linarith
  have hre_ge : tstar - η ≤ (d ^ 2).re := by
    have h1 : tstar - (d ^ 2).re ≤ |(d ^ 2 - (tstar : ℂ)).re| := by
      rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
      exact le_abs_self _
    have h2 : |(d ^ 2 - (tstar : ℂ)).re| ≤ ‖d ^ 2 - (tstar : ℂ)‖ := Complex.abs_re_le_norm _
    linarith
  have hdre_sq : tstar - η ≤ d.re ^ 2 := by
    have hsq : (d ^ 2).re = d.re ^ 2 - d.im ^ 2 := by
      simp [sq, Complex.mul_re]
    nlinarith [sq_nonneg d.im]
  have hdre_ge : Real.sqrt (tstar - η) ≤ d.re := by
    have h := Real.sqrt_le_sqrt hdre_sq
    rwa [Real.sqrt_sq hre] at h
  have hden_pos : 0 < Real.sqrt tstar + Real.sqrt (tstar - η) :=
    add_pos (Real.sqrt_pos.mpr htpos) (Real.sqrt_pos.mpr hsubpos)
  have hplus_ge : Real.sqrt tstar + Real.sqrt (tstar - η) ≤ ‖d + (Real.sqrt tstar : ℂ)‖ := by
    have h1 : (d + (Real.sqrt tstar : ℂ)).re ≤ ‖d + (Real.sqrt tstar : ℂ)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re] at h1
    linarith
  have hprod : ‖d - (Real.sqrt tstar : ℂ)‖ * ‖d + (Real.sqrt tstar : ℂ)‖ ≤ η := by
    rw [← norm_mul]
    have hfac : (d - (Real.sqrt tstar : ℂ)) * (d + (Real.sqrt tstar : ℂ)) = d ^ 2 - (tstar : ℂ) := by
      have hs : ((Real.sqrt tstar : ℝ) : ℂ) ^ 2 = (tstar : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt htpos.le]
      linear_combination -hs
    rw [hfac]
    exact hclose
  rw [le_div_iff₀ hden_pos]
  calc
    ‖d - (Real.sqrt tstar : ℂ)‖ * (Real.sqrt tstar + Real.sqrt (tstar - η))
        ≤ ‖d - (Real.sqrt tstar : ℂ)‖ * ‖d + (Real.sqrt tstar : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hplus_ge (norm_nonneg _)
    _ ≤ η := hprod

/-! ### Vandermonde Equivalence: Six Outer Forces + Four Global Moments ↔ Full Stationarity -/

private lemma sum_pow_force {n : ℕ} {z : Configuration n} (hz : Function.Injective z) (k : ℕ) :
    2 * (∑ i, z i ^ (k + 1) * force z i) =
      ∑ r ∈ Finset.range (k + 1), (powerMoment z r * powerMoment z (k - r) - powerMoment z k) := by
  classical
  let summand := fun i j r => z i ^ r * z j ^ (k - r)
  have hdiv (i j : Fin n) (hij : i ≠ j) :
      (z i ^ (k + 1) - z j ^ (k + 1)) * (z i - z j)⁻¹ =
        ∑ r ∈ Finset.range (k + 1), summand i j r := by
    rw [← geom_sum₂_mul (z i) (z j) (k + 1), mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr (hz.ne hij)), mul_one]
    rfl
  have hdiag (i : Fin n) (r : ℕ) (hr : r ∈ Finset.range (k + 1)) :
      summand i i r = z i ^ k := by
    have hr' : r ≤ k := by have := Finset.mem_range.mp hr; omega
    simp only [summand, ← pow_add, Nat.add_sub_of_le hr']
  have hsplit (i j : Fin n) :
      (if i = j then (0 : ℂ) else (z i ^ (k + 1) - z j ^ (k + 1)) * (z i - z j)⁻¹) =
        ∑ r ∈ Finset.range (k + 1), (summand i j r - if j = i then z i ^ k else 0) := by
    by_cases h : i = j
    · subst j
      simp only [if_true]
      rw [Finset.sum_eq_zero fun r hr => sub_eq_zero.mpr (hdiag i r hr)]
    · simp [h, (Ne.symm h), hdiv i j h]
  calc
    2 * (∑ i, z i ^ (k + 1) * force z i)
        = ∑ i, ∑ j, ∑ r ∈ Finset.range (k + 1),
            (summand i j r - if j = i then z i ^ k else 0) := by
          simp only [force_pairing, hsplit]
    _ = ∑ r ∈ Finset.range (k + 1), ∑ i, ∑ j,
            (summand i j r - if j = i then z i ^ k else 0) := by
          calc
            _ = ∑ i, ∑ r ∈ Finset.range (k + 1), ∑ j,
                (summand i j r - if j = i then z i ^ k else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [summand, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, powerMoment]

/-- The four residual moments `∑_i z_i^k E_i` (`k = 0, 1, 2, 3`) vanish whenever the
    four global ten-point moments (center of mass, mass 9, first and second Ward) hold. -/
theorem residual_moments_zero_of_global_moments {z : Configuration 10}
    (hz : Function.Injective z)
    (hcent : ∑ i : Fin 10, z i = 0)
    (hmass : mass z = 9)
    (hw1 : ∑ i : Fin 10, (Complex.normSq (z i) : ℂ) * z i = 0)
    (hw2 : ∑ i : Fin 10, ((17 - 10 * Complex.normSq (z i) : ℝ) : ℂ) * z i ^ 2 = 0) :
    (∑ i : Fin 10, forceResidual 5 z i) = 0 ∧
    (∑ i : Fin 10, z i * forceResidual 5 z i) = 0 ∧
    (∑ i : Fin 10, z i ^ 2 * forceResidual 5 z i) = 0 ∧
    (∑ i : Fin 10, z i ^ 3 * forceResidual 5 z i) = 0 := by
  have hp0 : powerMoment z 0 = 10 := by simp [powerMoment]
  have hp1 : powerMoment z 1 = 0 := by simpa [powerMoment] using hcent
  have hf0 : (∑ i : Fin 10, force z i) = 0 := by
    have h := force_pairing z (fun _ => 1)
    simp only [one_mul, sub_self, zero_mul, ite_self, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hf1 : 2 * (∑ i : Fin 10, z i * force z i) = 90 := by
    have h := sum_pow_force hz 0
    norm_num [Finset.sum_range_succ, hp0] at h
    exact h
  have hf2 : (∑ i : Fin 10, z i ^ 2 * force z i) = 0 := by
    have h := sum_pow_force hz 1
    norm_num [Finset.sum_range_succ, hp0, hp1] at h
    exact h
  have hf3 : 2 * (∑ i : Fin 10, z i ^ 3 * force z i) = 17 * powerMoment z 2 := by
    have h := sum_pow_force hz 2
    norm_num [Finset.sum_range_succ, hp0, hp1] at h
    linear_combination h
  have hnormsum : (∑ i : Fin 10, (Complex.normSq (z i) : ℂ)) = 9 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hmass
    simpa [mass, Complex.ofReal_sum] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [forceResidual, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum,
      hf0, hcent, map_zero, mul_zero, sub_self]
  · have hterm (i : Fin 10) : z i * forceResidual 5 z i =
        z i * force z i - 5 * (Complex.normSq (z i) : ℂ) := by
      unfold forceResidual
      rw [Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hnormsum]
    linear_combination hf1 / 2
  · have hterm (i : Fin 10) : z i ^ 2 * forceResidual 5 z i =
        z i ^ 2 * force z i - 5 * ((Complex.normSq (z i) : ℂ) * z i) := by
      unfold forceResidual
      rw [Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hf2]
    ring
  · have hterm (i : Fin 10) : z i ^ 3 * forceResidual 5 z i =
        z i ^ 3 * force z i - 5 * ((Complex.normSq (z i) : ℂ) * z i ^ 2) := by
      unfold forceResidual
      rw [Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    have hw2' : 17 * powerMoment z 2 - 10 * ∑ i : Fin 10, (Complex.normSq (z i) : ℂ) * z i ^ 2 = 0 := by
      have hexp : (∑ i : Fin 10, ((17 - 10 * Complex.normSq (z i) : ℝ) : ℂ) * z i ^ 2) =
          17 * powerMoment z 2 - 10 * ∑ i : Fin 10, (Complex.normSq (z i) : ℂ) * z i ^ 2 := by
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, mul_assoc,
          Finset.sum_sub_distrib, ← Finset.mul_sum, powerMoment]
      rwa [hexp] at hw2
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination hf3 / 2 + hw2' / 2

/-- Elementary 4×4 Vandermonde invertibility via cubic Lagrange annihilators:
    if four distinct complex nodes `T` satisfy `∑_{i ∈ T} z_i^k E_i = 0` for `k = 0, 1, 2, 3`,
    then `E_i = 0` for every `i ∈ T`. -/
theorem vandermonde_four_zero {z : Configuration 10} (hz : Function.Injective z)
    {T : Finset (Fin 10)} (hT : T.card = 4) {E : Fin 10 → ℂ}
    (h0 : ∑ i ∈ T, E i = 0)
    (h1 : ∑ i ∈ T, z i * E i = 0)
    (h2 : ∑ i ∈ T, z i ^ 2 * E i = 0)
    (h3 : ∑ i ∈ T, z i ^ 3 * E i = 0) :
    ∀ i ∈ T, E i = 0 := by
  intro i₀ hi₀
  have hcard3 : (T.erase i₀).card = 3 := by
    rw [Finset.card_erase_of_mem hi₀, hT]
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, herase⟩ := Finset.card_eq_three.mp hcard3
  have hi01 : i₀ ≠ i₁ := by
    intro h; subst h; exact Finset.notMem_erase i₀ T (herase ▸ by simp)
  have hi02 : i₀ ≠ i₂ := by
    intro h; subst h; exact Finset.notMem_erase i₀ T (herase ▸ by simp)
  have hi03 : i₀ ≠ i₃ := by
    intro h; subst h; exact Finset.notMem_erase i₀ T (herase ▸ by simp)
  let a := z i₁
  let b := z i₂
  let c := z i₃
  have hlin : ∑ i ∈ T, ((z i - a) * (z i - b) * (z i - c)) * E i = 0 := by
    have hterm (i : Fin 10) : ((z i - a) * (z i - b) * (z i - c)) * E i =
        z i ^ 3 * E i - (a + b + c) * (z i ^ 2 * E i) +
          (a * b + a * c + b * c) * (z i * E i) - a * b * c * E i := by ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2, h3]
    ring
  rw [← Finset.add_sum_erase _ _ hi₀, herase] at hlin
  have hrest : ∑ i ∈ ({i₁, i₂, i₃} : Finset (Fin 10)),
      ((z i - a) * (z i - b) * (z i - c)) * E i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [a, b, c]
  rw [hrest, add_zero] at hlin
  have hne : (z i₀ - a) * (z i₀ - b) * (z i₀ - c) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz.ne hi01))
      (sub_ne_zero.mpr (hz.ne hi02))) (sub_ne_zero.mpr (hz.ne hi03))
  exact (mul_eq_zero.mp hlin).resolve_left hne

/-- **Equivalent Ten-Point Stationarity Criterion**: for any injective ten-point configuration
    and any six-element subset `S`, full mass-9 ten-point stationarity holds if and only if
    the force residual vanishes on `S` and the four global moments (center of mass, mass 9,
    first Ward, and second Ward) vanish. -/
theorem ten_stationary_iff_six_and_moments {z : Configuration 10}
    (hz : Function.Injective z) {S : Finset (Fin 10)} (hS : S.card = 6) :
    (Stationary (5 : ℂ) z ∧ mass z = 9) ↔
      (∀ i ∈ S, forceResidual 5 z i = 0) ∧
      (∑ i : Fin 10, z i = 0) ∧
      mass z = 9 ∧
      (∑ i : Fin 10, (Complex.normSq (z i) : ℂ) * z i = 0) ∧
      (∑ i : Fin 10, ((17 - 10 * Complex.normSq (z i) : ℝ) : ℂ) * z i ^ 2 = 0) := by
  constructor
  · rintro ⟨hstat, hmass⟩
    have hcent : ∑ i : Fin 10, z i = 0 :=
      centered_of_stationary (by norm_num : (5 : ℂ) ≠ 0) hstat
    have hp0 : powerMoment z 0 = 10 := by simp [powerMoment]
    have hp1 : powerMoment z 1 = 0 := by simpa [powerMoment] using hcent
    have hw1 : ∑ i : Fin 10, (Complex.normSq (z i) : ℂ) * z i = 0 := by
      have h := ward_identity hz hstat 1
      norm_num [Finset.sum_range_succ, hp0, hp1] at h
      exact h
    refine ⟨fun i _ => sub_eq_zero.mpr (by simpa using hstat i), hcent, hmass, hw1,
      ten_second_ward_zero hz hstat⟩
  · rintro ⟨hSzero, hcent, hmass, hw1, hw2⟩
    obtain ⟨hm0, hm1, hm2, hm3⟩ :=
      residual_moments_zero_of_global_moments hz hcent hmass hw1 hw2
    have hcardT : (Sᶜ : Finset (Fin 10)).card = 4 := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    have hrestrict (f : Fin 10 → ℂ) (hf : ∑ i : Fin 10, f i * forceResidual 5 z i = 0) :
        ∑ i ∈ Sᶜ, f i * forceResidual 5 z i = 0 := by
      rw [← Finset.sum_add_sum_compl S (fun i => f i * forceResidual 5 z i)] at hf
      have hSz : ∑ i ∈ S, f i * forceResidual 5 z i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hSzero i hi, mul_zero]
      rwa [hSz, zero_add] at hf
    have hT0 : ∑ i ∈ Sᶜ, forceResidual 5 z i = 0 := by
      simpa using hrestrict (fun _ => 1) (by simpa using hm0)
    have hT1 : ∑ i ∈ Sᶜ, z i * forceResidual 5 z i = 0 := hrestrict (fun i => z i) hm1
    have hT2 : ∑ i ∈ Sᶜ, z i ^ 2 * forceResidual 5 z i = 0 := hrestrict (fun i => z i ^ 2) hm2
    have hT3 : ∑ i ∈ Sᶜ, z i ^ 3 * forceResidual 5 z i = 0 := hrestrict (fun i => z i ^ 3) hm3
    have hTzero := vandermonde_four_zero hz hcardT hT0 hT1 hT2 hT3
    refine ⟨fun i => ?_, hmass⟩
    have hres : forceResidual 5 z i = 0 := by
      by_cases hi : i ∈ S
      · exact hSzero i hi
      · exact hTzero i (Finset.mem_compl.mpr hi)
    simpa [forceResidual] using sub_eq_zero.mp hres

end TenOuterRecovery
end Mordell
