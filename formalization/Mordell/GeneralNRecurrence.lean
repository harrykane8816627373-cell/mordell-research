import Mordell.SubsetDomain
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! General-`n` cross-cardinality recurrence, strict adjacent monotonicity `D_n < D_{n-1}`
    for all `n ≥ 4`, exact planar subset-moment variance identity in terms of fourth moments
    `(R_4, P_2)`, universal variance lower bound with exact equality classification, and both
    the `1 / (2 μ L)` exponential discount (`studies/global-n/RECURRENCE_PROOF.md`) and a
    strictly tighter optimal quadratic-logarithm discount `c(L / μ) = (R - 1 - log R) / (R - 1)^2`
    exceeding `1 / (2 R)` for every `R > 1`. -/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Mordell
namespace GeneralNRecurrence

/-! ### 1. Global maximum value `M_n` and normalized maximum `D_n` -/

/-- Existence of a maximizer at any positive mass for any `n ≥ 1`. -/
lemma exists_maximizer_at_mass {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) :
    ∃ z : Configuration n, IsMaximizer q z := by
  let w : Configuration n := fun i => if i.val = 0 then (Real.sqrt q : ℂ) else 0
  have hw : mass w = q := by
    unfold mass
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [w, ↓reduceIte, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hq]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [w, hb0]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact exists_maximizer hq w hw

/-- Global maximum distance product `M_n = max_{mass z = n} Δ_n(z)`. -/
def mordellMax (n : ℕ) : ℝ :=
  if h : 0 < n then
    distanceProduct (exists_maximizer_at_mass h (Nat.cast_nonneg n)).choose
  else 1

lemma mordellMax_eq {n : ℕ} {z : Configuration n} (hz : IsMaximizer (n : ℝ) z) :
    distanceProduct z = mordellMax n := by
  by_cases hn : 0 < n
  · unfold mordellMax
    rw [dif_pos hn]
    have hch := (exists_maximizer_at_mass hn (Nat.cast_nonneg n)).choose_spec
    exact le_antisymm (hch.2 z hz.1) (hz.2 _ hch.1)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp [mordellMax, distanceProduct]

lemma distanceProduct_le_mordellMax {n : ℕ} {z : Configuration n} (hm : mass z = (n : ℝ)) :
    distanceProduct z ≤ mordellMax n := by
  by_cases hn : 0 < n
  · unfold mordellMax
    rw [dif_pos hn]
    exact (exists_maximizer_at_mass hn (Nat.cast_nonneg n)).choose_spec.2 z hm
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp [mordellMax, distanceProduct]

lemma mordellMax_pos {n : ℕ} (hn : 1 < n) : 0 < mordellMax n := by
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz⟩ := exists_maximizer_at_mass hn0 (Nat.cast_nonneg n)
  rw [← mordellMax_eq hz]
  exact distanceProduct_pos (injective_of_maximizer hn (by exact_mod_cast hn0) hz)

/-- Normalized cross-cardinality maximum `D_n = ((n - 1) / n) * M_n ^ (1 / N_n)`. -/
def normalizedMax (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / (n : ℝ) * (mordellMax n) ^ ((1 : ℝ) / (pairCount n : ℝ))

/-- Exact `n = 2` global maximum: `M_2 = 4`, `D_2 = 2`. -/
theorem mordellMax_two : mordellMax 2 = 4 := by
  let w : Configuration 2 := ![1, -1]
  have hw_mass : mass w = 2 := by
    simp [mass, Fin.sum_univ_two, w]; norm_num
  have hw_prod : distanceProduct w = 4 := by
    simp [distanceProduct, Fin.prod_univ_two, distanceSq, w]
    norm_num
  have hmax : IsMaximizer (2 : ℝ) w := by
    refine ⟨hw_mass, fun z hz => ?_⟩
    rw [hw_prod]
    have hprod : distanceProduct z = Complex.normSq (z 0 - z 1) := by
      simp [distanceProduct, Fin.prod_univ_two, distanceSq]
    rw [hprod]
    have hmass : Complex.normSq (z 0) + Complex.normSq (z 1) = 2 := by
      simpa [mass, Fin.sum_univ_two] using hz
    have hpar : Complex.normSq (z 0 - z 1) + Complex.normSq (z 0 + z 1) =
        2 * (Complex.normSq (z 0) + Complex.normSq (z 1)) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    nlinarith [Complex.normSq_nonneg (z 0 + z 1)]
  rw [← mordellMax_eq (show IsMaximizer ((2 : ℕ) : ℝ) w by simpa using hmax), hw_prod]

theorem normalizedMax_two : normalizedMax 2 = 2 := by
  have hp2 : pairCount 2 = 1 := by decide
  unfold normalizedMax
  rw [mordellMax_two, hp2]
  norm_num

/-- Exact `n = 3` global maximum: `M_3 = 27`, `D_3 = 2`. -/
theorem mordellMax_three : mordellMax 3 = 27 := by
  let ω : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
  let w : Configuration 3 := ![1, ω, starRingEnd ℂ ω]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw_mass : mass w = 3 := by
    simp only [mass, Fin.sum_univ_three, w, ω, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.normSq_apply,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    nlinarith [hsq3]
  have hw_prod : distanceProduct w = 27 := by
    have hd01 : distanceSq w 0 1 = 3 := by
      simp only [distanceSq, w, ω, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith [hsq3]
    have hd02 : distanceSq w 0 2 = 3 := by
      simp only [distanceSq, w, ω, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
      nlinarith [hsq3]
    have hd12 : distanceSq w 1 2 = 3 := by
      simp only [distanceSq, w, ω, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]
      nlinarith [hsq3]
    have hp : distanceProduct w = distanceSq w 0 1 * distanceSq w 0 2 * distanceSq w 1 2 := by
      simp [distanceProduct, Fin.prod_univ_three]
    rw [hp, hd01, hd02, hd12]; norm_num
  have hmax : IsMaximizer (3 : ℝ) w := by
    refine ⟨hw_mass, fun z hz => ?_⟩
    rw [hw_prod]
    have hprod : distanceProduct z = distanceSq z 0 1 * distanceSq z 0 2 * distanceSq z 1 2 := by
      simp [distanceProduct, Fin.prod_univ_three]
    rw [hprod]
    have hsum : distanceSq z 0 1 + distanceSq z 0 2 + distanceSq z 1 2 ≤ 9 := by
      have hid : distanceSq z 0 1 + distanceSq z 0 2 + distanceSq z 1 2 +
          Complex.normSq (z 0 + z 1 + z 2) = 3 * mass z := by
        simp only [distanceSq, mass, Fin.sum_univ_three, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        ring
      linarith [Complex.normSq_nonneg (z 0 + z 1 + z 2), hz]
    have ha := distanceSq_nonneg z 0 1
    have hb := distanceSq_nonneg z 0 2
    have hc := distanceSq_nonneg z 1 2
    -- Elementary AM-GM for 3 nonnegative reals: 27 a b c ≤ (a + b + c)^3
    have hamgm : 27 * (distanceSq z 0 1 * distanceSq z 0 2 * distanceSq z 1 2) ≤
        (distanceSq z 0 1 + distanceSq z 0 2 + distanceSq z 1 2) ^ 3 := by
      set a := distanceSq z 0 1; set b := distanceSq z 0 2; set c := distanceSq z 1 2
      have h1 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
      have h2 : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) =
          a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by ring
      have h3 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have h4 : 0 ≤ (a + b + c) ^ 3 - 27 * (a * b * c) := by
        have hex2 : (a + b + c) ^ 3 - 27 * (a * b * c) =
            (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) +
              3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
        nlinarith
      linarith
    have hcube : (distanceSq z 0 1 + distanceSq z 0 2 + distanceSq z 1 2) ^ 3 ≤ 9 ^ 3 := by
      exact pow_le_pow_left₀ (by linarith) hsum 3
    nlinarith
  rw [← mordellMax_eq (show IsMaximizer ((3 : ℕ) : ℝ) w by simpa using hmax), hw_prod]

theorem normalizedMax_three : normalizedMax 3 = 2 := by
  have hp3 : pairCount 3 = 3 := by decide
  unfold normalizedMax
  rw [mordellMax_three, hp3]
  have h27 : ((27 : ℝ) ^ ((1 : ℝ) / (3 : ℝ))) = 3 := by
    have h1 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]
    norm_num
  norm_num [h27]

/-! ### 2. Exact planar edge-sum and fourth-distance identities -/

/-- Fourth radial moment `R_4 = ∑ |z_i|^4`. -/
def fourthRadialMoment {n : ℕ} (z : Configuration n) : ℝ :=
  ∑ i : Fin n, Complex.normSq (z i) ^ 2

/-- Squared second holomorphic power sum `P_2 = |∑ z_i^2|^2`. -/
def secondPowerMomentSq {n : ℕ} (z : Configuration n) : ℝ :=
  Complex.normSq (∑ i : Fin n, z i ^ 2)

lemma fourthRadialMoment_ge {n : ℕ} {z : Configuration n} (hm : mass z = (n : ℝ)) :
    (n : ℝ) ≤ fourthRadialMoment z := by
  have hsq : 0 ≤ ∑ i : Fin n, (Complex.normSq (z i) - 1) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : (∑ i : Fin n, (Complex.normSq (z i) - 1) ^ 2) =
      fourthRadialMoment z - 2 * mass z + (n : ℝ) := by
    unfold fourthRadialMoment mass
    have h1 (i : Fin n) : (Complex.normSq (z i) - 1) ^ 2 =
        Complex.normSq (z i) ^ 2 - 2 * Complex.normSq (z i) + 1 := by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

lemma fourthRadialMoment_eq_iff {n : ℕ} {z : Configuration n} (hm : mass z = (n : ℝ)) :
    fourthRadialMoment z = (n : ℝ) ↔ ∀ i : Fin n, Complex.normSq (z i) = 1 := by
  have hexp : (∑ i : Fin n, (Complex.normSq (z i) - 1) ^ 2) =
      fourthRadialMoment z - (n : ℝ) := by
    have h1 (i : Fin n) : (Complex.normSq (z i) - 1) ^ 2 =
        Complex.normSq (z i) ^ 2 - 2 * Complex.normSq (z i) + 1 := by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change fourthRadialMoment z - 2 * mass z + (n : ℝ) = _
    linarith
  constructor
  · intro heq i
    have hz0 : (∑ j : Fin n, (Complex.normSq (z j) - 1) ^ 2) = 0 := by linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hz0 i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi0]
  · intro hall
    have hz0 : (∑ j : Fin n, (Complex.normSq (z j) - 1) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j]; ring
    linarith

private lemma sum_re_eq_zero {n : ℕ} {z : Configuration n} (hc : ∑ i : Fin n, z i = 0) :
    (∑ i : Fin n, (z i).re) = 0 := by
  have h := congrArg Complex.re hc
  simpa [map_sum Complex.reAddGroupHom] using h

private lemma sum_im_eq_zero {n : ℕ} {z : Configuration n} (hc : ∑ i : Fin n, z i = 0) :
    (∑ i : Fin n, (z i).im) = 0 := by
  have h := congrArg Complex.im hc
  simpa [map_sum Complex.imAddGroupHom] using h

/-- For a centered configuration of mass `n`, the row sum of squared distances from `z_i`
    is `∑_j |z_i - z_j|^2 = n (1 + |z_i|^2)`. -/
theorem centered_vertex_edge_sum {n : ℕ} {z : Configuration n}
    (hc : ∑ i : Fin n, z i = 0) (hm : mass z = (n : ℝ)) (i : Fin n) :
    (∑ j : Fin n, distanceSq z i j) = (n : ℝ) * (1 + Complex.normSq (z i)) := by
  have hre := sum_re_eq_zero hc
  have him := sum_im_eq_zero hc
  have hexp (j : Fin n) : distanceSq z i j =
      Complex.normSq (z i) + Complex.normSq (z j) -
        2 * (z i).re * (z j).re - 2 * (z i).im * (z j).im := by
    simp only [distanceSq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n : ℝ) * Complex.normSq (z i) + mass z - 2 * (z i).re * (∑ j, (z j).re) -
    2 * (z i).im * (∑ j, (z j).im) = _
  rw [hm, hre, him]; ring

/-- For a centered configuration of mass `n`, `∑_{i, j} |z_i - z_j|^2 = 2 n^2` and
    `∑_{i < j} |z_i - z_j|^2 = n^2`. -/
theorem centered_ordered_edge_sum {n : ℕ} {z : Configuration n}
    (hc : ∑ i : Fin n, z i = 0) (hm : mass z = (n : ℝ)) :
    (∑ i : Fin n, ∑ j : Fin n, distanceSq z i j) = 2 * (n : ℝ) ^ 2 := by
  simp_rw [centered_vertex_edge_sum hc hm, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change (n : ℝ) * ((n : ℝ) + mass z) = _
  rw [hm]; ring

theorem centered_edge_sum {n : ℕ} {z : Configuration n}
    (hc : ∑ i : Fin n, z i = 0) (hm : mass z = (n : ℝ)) :
    pairSum (distanceSq z) = (n : ℝ) ^ 2 := by
  have h := twice_pairSum (distanceSq z) (distanceSq_symm z)
  have hdiag : (∑ i : Fin n, distanceSq z i i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [distanceSq]
  rw [centered_ordered_edge_sum hc hm, hdiag, sub_zero] at h
  linarith

/-- Exact planar fourth-distance identity: for any centered configuration of mass `n`,
    `∑_{i, j} |z_i - z_j|^4 = 2 (n R_4 + 2 n^2 + P_2)` and
    `∑_{i < j} |z_i - z_j|^4 = n R_4 + 2 n^2 + P_2`. -/
theorem centered_ordered_fourth_distance_sum {n : ℕ} {z : Configuration n}
    (hc : ∑ i : Fin n, z i = 0) (hm : mass z = (n : ℝ)) :
    (∑ i : Fin n, ∑ j : Fin n, distanceSq z i j ^ 2) =
      2 * ((n : ℝ) * fourthRadialMoment z + 2 * (n : ℝ) ^ 2 + secondPowerMomentSq z) := by
  have hre := sum_re_eq_zero hc
  have him := sum_im_eq_zero hc
  let Sxx : ℝ := ∑ i : Fin n, (z i).re ^ 2
  let Syy : ℝ := ∑ i : Fin n, (z i).im ^ 2
  let Sxy : ℝ := ∑ i : Fin n, (z i).re * (z i).im
  have hmass_xy : Sxx + Syy = (n : ℝ) := by
    have : Sxx + Syy = mass z := by
      simp only [Sxx, Syy, mass, ← Finset.sum_add_distrib, Complex.normSq_apply, sq]
    linarith
  have hP2 : secondPowerMomentSq z = (Sxx - Syy) ^ 2 + 4 * Sxy ^ 2 := by
    unfold secondPowerMomentSq
    rw [Complex.normSq_apply]
    have hsum_re : (∑ i : Fin n, z i ^ 2).re = Sxx - Syy := by
      rw [Complex.re_sum]
      simp only [Sxx, Syy, ← Finset.sum_sub_distrib, sq, Complex.mul_re]
    have hsum_im : (∑ i : Fin n, z i ^ 2).im = 2 * Sxy := by
      rw [Complex.im_sum]
      simp only [Sxy, Finset.mul_sum, sq, Complex.mul_im]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_re, hsum_im]; ring
  have hinner (i : Fin n) :
      (∑ j : Fin n, distanceSq z i j ^ 2) =
        (n : ℝ) * Complex.normSq (z i) ^ 2 + fourthRadialMoment z +
          2 * (n : ℝ) * Complex.normSq (z i) +
          4 * ((z i).re ^ 2 * Sxx + 2 * ((z i).re * (z i).im) * Sxy + (z i).im ^ 2 * Syy) -
          4 * (z i).re * (∑ j : Fin n, Complex.normSq (z j) * (z j).re) -
          4 * (z i).im * (∑ j : Fin n, Complex.normSq (z j) * (z j).im) := by
    have hexp (j : Fin n) : distanceSq z i j ^ 2 =
        Complex.normSq (z i) ^ 2 + Complex.normSq (z j) ^ 2 +
          2 * Complex.normSq (z i) * Complex.normSq (z j) +
          4 * (z i).re ^ 2 * (z j).re ^ 2 +
          8 * ((z i).re * (z i).im) * ((z j).re * (z j).im) +
          4 * (z i).im ^ 2 * (z j).im ^ 2 -
          4 * (Complex.normSq (z i) * (z i).re) * (z j).re -
          4 * (Complex.normSq (z i) * (z i).im) * (z j).im -
          4 * (z i).re * (Complex.normSq (z j) * (z j).re) -
          4 * (z i).im * (Complex.normSq (z j) * (z j).im) := by
      simp only [distanceSq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (n : ℝ) * Complex.normSq (z i) ^ 2 + fourthRadialMoment z +
        2 * Complex.normSq (z i) * mass z +
        4 * (z i).re ^ 2 * Sxx + 8 * ((z i).re * (z i).im) * Sxy + 4 * (z i).im ^ 2 * Syy -
        4 * (Complex.normSq (z i) * (z i).re) * (∑ j, (z j).re) -
        4 * (Complex.normSq (z i) * (z i).im) * (∑ j, (z j).im) -
        4 * (z i).re * (∑ j, Complex.normSq (z j) * (z j).re) -
        4 * (z i).im * (∑ j, Complex.normSq (z j) * (z j).im) = _
    rw [hm, hre, him]; ring
  have hinner' (i : Fin n) :
      (∑ j : Fin n, distanceSq z i j ^ 2) =
        (n : ℝ) * Complex.normSq (z i) ^ 2 + fourthRadialMoment z +
          2 * (n : ℝ) * Complex.normSq (z i) +
          4 * Sxx * (z i).re ^ 2 + 8 * Sxy * ((z i).re * (z i).im) + 4 * Syy * (z i).im ^ 2 -
          4 * (∑ j : Fin n, Complex.normSq (z j) * (z j).re) * (z i).re -
          4 * (∑ j : Fin n, Complex.normSq (z j) * (z j).im) * (z i).im := by
    rw [hinner i]; ring
  simp_rw [hinner', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n : ℝ) * fourthRadialMoment z + (n : ℝ) * fourthRadialMoment z +
      2 * (n : ℝ) * mass z +
      4 * Sxx * Sxx + 8 * Sxy * Sxy + 4 * Syy * Syy -
      4 * (∑ j, Complex.normSq (z j) * (z j).re) * (∑ i, (z i).re) -
      4 * (∑ j, Complex.normSq (z j) * (z j).im) * (∑ i, (z i).im) = _
  rw [hm, hre, him, hP2]
  have htr : 2 * (Sxx * Sxx + 2 * Sxy * Sxy + Syy * Syy) = (Sxx + Syy) ^ 2 + ((Sxx - Syy) ^ 2 + 4 * Sxy ^ 2) := by
    ring
  nlinarith [hmass_xy, htr]

theorem centered_fourth_distance_sum {n : ℕ} {z : Configuration n}
    (hc : ∑ i : Fin n, z i = 0) (hm : mass z = (n : ℝ)) :
    pairSum (fun i j => distanceSq z i j ^ 2) =
      (n : ℝ) * fourthRadialMoment z + 2 * (n : ℝ) ^ 2 + secondPowerMomentSq z := by
  have hsym (i j : Fin n) : distanceSq z i j ^ 2 = distanceSq z j i ^ 2 := by
    rw [distanceSq_symm]
  have h := twice_pairSum (fun i j => distanceSq z i j ^ 2) hsym
  have hdiag : (∑ i : Fin n, distanceSq z i i ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [distanceSq]
  rw [centered_ordered_fourth_distance_sum hc hm, hdiag, sub_zero] at h
  linarith

/-! ### 3. Exact subset-moment mean and planar variance identity -/

/-- Exact relation between `subsetMass z S` and the ordered edge sum `∑_{i,j∈S} |z_i - z_j|^2`. -/
lemma ordered_edge_sum_eq_subsetMass {n : ℕ} (z : Configuration n)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (∑ i ∈ S, ∑ j ∈ S, distanceSq z i j) = 2 * (S.card : ℝ) * subsetMass z S := by
  let a := subsetMean z S
  have hzsum : ∑ i ∈ S, (z i - a) = 0 := sum_subsetOffset_eq_zero z hS
  have hre : (∑ i ∈ S, (z i - a).re) = 0 := by
    have h := congrArg Complex.re hzsum
    simpa [map_sum Complex.reAddGroupHom] using h
  have him : (∑ i ∈ S, (z i - a).im) = 0 := by
    have h := congrArg Complex.im hzsum
    simpa [map_sum Complex.imAddGroupHom] using h
  have hexp (i j : Fin n) : distanceSq z i j =
      Complex.normSq (z i - a) + Complex.normSq (z j - a) -
        2 * (z i - a).re * (z j - a).re - 2 * (z i - a).im * (z j - a).im := by
    have hsub : z i - z j = (z i - a) - (z j - a) := by ring
    rw [distanceSq, hsub]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  simp_rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hre, him, mul_zero]
  dsimp only [a]
  unfold subsetMass
  ring

private lemma subsetMass_pos_of_injective {n : ℕ} {z : Configuration n} (hz : Function.Injective z)
    {S : Finset (Fin n)} (hS2 : 2 ≤ S.card) : 0 < subsetMass z S := by
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hord := ordered_edge_sum_eq_subsetMass z hSnon
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hle : distanceSq z i j ≤ ∑ a ∈ S, ∑ b ∈ S, distanceSq z a b :=
    le_trans (Finset.single_le_sum (fun b _ => distanceSq_nonneg z i b) hj)
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => distanceSq_nonneg z a b) hi)
  have hcardpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  nlinarith [distanceSq_pos hz hij]

/-- Number of `m`-element subsets of `Fin n` containing a fixed subset `T`. -/
lemma card_powersetCard_superset {n m : ℕ} (T : Finset (Fin n)) :
    ((Finset.univ.powersetCard m).filter (fun S => T ⊆ S)).card =
      if T.card ≤ m then (n - T.card).choose (m - T.card) else 0 := by
  by_cases hle : T.card ≤ m
  · rw [if_pos hle]
    have hcard_compl : Tᶜ.card = n - T.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcard_compl, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_compl.mp (hR.1 hxR)) hxT
      refine ⟨R ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hR.2]
        omega
      · exact Finset.union_sdiff_cancel_right hdisj
  · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hsub
    have hcm := (Finset.mem_powersetCard.mp hS).2
    have := Finset.card_le_card hsub
    omega

/-- Uniform average of `subsetMass z S` over all `m`-subsets `S` of `Fin n`. -/
def subsetMassMean {n : ℕ} (z : Configuration n) (m : ℕ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, subsetMass z S) / (n.choose m : ℝ)

/-- Uniform variance of `subsetMass z S` over all `m`-subsets `S` of `Fin n`. -/
def subsetMassVar {n : ℕ} (z : Configuration n) (m : ℕ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      (subsetMass z S - subsetMassMean z m) ^ 2) / (n.choose m : ℝ)

/-- Exact mean of random `m`-subset internal second moment: `𝔼[Q_S] = n (m - 1) / (n - 1)`. -/
theorem subsetMassMean_eq {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) {z : Configuration n}
    (hc : ∑ i : Fin n, z i = 0) (hmass : mass z = (n : ℝ)) :
    subsetMassMean z m = (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hmn
  have hsumW : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∑ i ∈ S, ∑ j ∈ S, distanceSq z i j) =
      (((n - 2).choose (m - 2) : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2) := by
    have h1 (S : Finset (Fin n)) :
        (∑ i ∈ S, ∑ j ∈ S, distanceSq z i j) =
          ∑ i : Fin n, ∑ j : Fin n, if ({i, j} : Finset (Fin n)) ⊆ S then distanceSq z i j else 0 := by
      have hpair (i j : Fin n) : (({i, j} : Finset (Fin n)) ⊆ S) ↔ (i ∈ S ∧ j ∈ S) := by
        simp [Finset.insert_subset_iff]
      simp_rw [hpair]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      symm
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi, ← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [hi, hj]
      · rw [if_neg hi]; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : (∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∑ j : Fin n, if ({i, j} : Finset (Fin n)) ⊆ S then distanceSq z i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            if ({i, j} : Finset (Fin n)) ⊆ S then distanceSq z i j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h2]
    have h3 (i j : Fin n) :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            if ({i, j} : Finset (Fin n)) ⊆ S then distanceSq z i j else 0) =
          (((n - 2).choose (m - 2) : ℕ) : ℝ) * distanceSq z i j := by
      by_cases hij : i = j
      · subst hij; simp [distanceSq]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_superset,
          Finset.card_pair hij, if_pos hm2]
    simp_rw [h3, ← Finset.mul_sum, centered_ordered_edge_sum hc hmass]
  have hrel : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∑ i ∈ S, ∑ j ∈ S, distanceSq z i j) =
      2 * (m : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, subsetMass z S) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard := (Finset.mem_powersetCard.mp hS).2
    rw [ordered_edge_sum_eq_subsetMass z (Finset.card_pos.mp (by omega)), hcard]
  -- Binomial identity: n*(n-1)*choose(n-2, m-2) = m*(m-1)*choose(n, m)
  have hbin_nat : n * (n - 1) * (n - 2).choose (m - 2) = m * (m - 1) * n.choose m := by
    have h1 : n * (n - 1).choose (m - 1) = m * n.choose m := by
      have := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [hn1, hm1] at this
      linarith
    have h2 : (n - 1) * (n - 2).choose (m - 2) = (m - 1) * (n - 1).choose (m - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 2) (m - 2)
      have hn2 : n - 2 + 1 = n - 1 := by omega
      have hm2' : m - 2 + 1 = m - 1 := by omega
      rw [hn2, hm2'] at this
      linarith
    calc n * (n - 1) * (n - 2).choose (m - 2)
        = n * ((n - 1) * (n - 2).choose (m - 2)) := by ring
      _ = n * ((m - 1) * (n - 1).choose (m - 1)) := by rw [h2]
      _ = (m - 1) * (n * (n - 1).choose (m - 1)) := by ring
      _ = (m - 1) * (m * n.choose m) := by rw [h1]
      _ = m * (m - 1) * n.choose m := by ring
  have hbin : (n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose (m - 2) : ℕ) : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * (n.choose m : ℝ) := by
    have h' : ((n * (n - 1) * (n - 2).choose (m - 2) : ℕ) : ℝ) =
        ((m * (m - 1) * n.choose m : ℕ) : ℝ) := by exact_mod_cast hbin_nat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ m by omega)] at h'
    exact h'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  unfold subsetMassMean
  have hsumQ : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, subsetMass z S) =
      (((n - 2).choose (m - 2) : ℕ) : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
    field_simp [hm0.ne']; linarith
  rw [hsumQ]
  field_simp [hm0.ne', hch_pos.ne', hn1]
  linear_combination (n : ℝ) * hbin

private lemma quad_card_eq_two_iff {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ({i, j, k, l} : Finset (Fin n)).card = 2 ↔ (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  constructor
  · intro hc
    have hsub : ({i, j} : Finset (Fin n)) ⊆ {i, j, k, l} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> tauto
    have heq : ({i, j} : Finset (Fin n)) = {i, j, k, l} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hc])
    have hk : k ∈ ({i, j} : Finset (Fin n)) := by rw [heq]; simp
    have hl : l ∈ ({i, j} : Finset (Fin n)) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · exact absurd rfl hkl
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact absurd rfl hkl
  · rintro (⟨hk, hl⟩ | ⟨hk, hl⟩)
    · rw [hk, hl]
      have : ({i, j, i, j} : Finset (Fin n)) = {i, j} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this, Finset.card_pair hij]
    · rw [hk, hl]
      have : ({i, j, j, i} : Finset (Fin n)) = {i, j} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this, Finset.card_pair hij]

private lemma quad_card_eq_three_iff {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ({i, j, k, l} : Finset (Fin n)).card = 3 ↔
      (k = i ∧ l ≠ i ∧ l ≠ j) ∨ (k = j ∧ l ≠ i ∧ l ≠ j) ∨
      (l = i ∧ k ≠ i ∧ k ≠ j) ∨ (l = j ∧ k ≠ i ∧ k ≠ j) := by
  have hge2 : 2 ≤ ({i, j, k, l} : Finset (Fin n)).card := by
    rw [← Finset.card_pair hij]
    exact Finset.card_le_card (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> tauto)
  by_cases hk : k = i ∨ k = j
  · by_cases hl : l = i ∨ l = j
    · have h2 : ({i, j, k, l} : Finset (Fin n)).card = 2 := by
        rw [quad_card_eq_two_iff hij hkl]
        rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> first | exact absurd rfl hkl | tauto
      constructor <;> intro h
      · omega
      · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> tauto
    · push_neg at hl
      have h3 : ({i, j, k, l} : Finset (Fin n)).card = 3 := by
        have heq : ({i, j, k, l} : Finset (Fin n)) = insert l {i, j} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hk with rfl | rfl <;> tauto
        rw [heq, Finset.card_insert_of_notMem (by simp [hl.1, hl.2]), Finset.card_pair hij]
      constructor <;> intro _
      · rcases hk with rfl | rfl
        · left; exact ⟨rfl, hl.1, hl.2⟩
        · right; left; exact ⟨rfl, hl.1, hl.2⟩
      · exact h3
  · push_neg at hk
    by_cases hl : l = i ∨ l = j
    · have h3 : ({i, j, k, l} : Finset (Fin n)).card = 3 := by
        have heq : ({i, j, k, l} : Finset (Fin n)) = insert k {i, j} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hl with rfl | rfl <;> tauto
        rw [heq, Finset.card_insert_of_notMem (by simp [hk.1, hk.2]), Finset.card_pair hij]
      constructor <;> intro _
      · rcases hl with rfl | rfl
        · right; right; left; exact ⟨rfl, hk.1, hk.2⟩
        · right; right; right; exact ⟨rfl, hk.1, hk.2⟩
      · exact h3
    · push_neg at hl
      have h4 : ({i, j, k, l} : Finset (Fin n)).card = 4 := by
        have heq : ({i, j, k, l} : Finset (Fin n)) = insert k (insert l {i, j}) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq, Finset.card_insert_of_notMem (by simp [hkl, hk.1, hk.2]),
          Finset.card_insert_of_notMem (by simp [hl.1, hl.2]), Finset.card_pair hij]
      constructor <;> intro h
      · omega
      · rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> tauto

private lemma quad_card_mem {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) :
    ({i, j, k, l} : Finset (Fin n)).card = 2 ∨
    ({i, j, k, l} : Finset (Fin n)).card = 3 ∨
    ({i, j, k, l} : Finset (Fin n)).card = 4 := by
  have hge2 : 2 ≤ ({i, j, k, l} : Finset (Fin n)).card := by
    rw [← Finset.card_pair hij]
    exact Finset.card_le_card (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> tauto)
  have hle4 : ({i, j, k, l} : Finset (Fin n)).card ≤ 4 := by
    calc ({i, j, k, l} : Finset (Fin n)).card ≤ ({j, k, l} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({k, l} : Finset (Fin n)).card + 1) + 1 := by linarith [Finset.card_insert_le j {k, l}]
      _ ≤ ((({l} : Finset (Fin n)).card + 1) + 1) + 1 := by linarith [Finset.card_insert_le k {l}]
      _ = 4 := by simp
  omega

/-- Exact planar subset-moment variance identity (`RECURRENCE_PROOF.md` §1) for all
    `n ≥ 4` and `2 ≤ m < n`, with `h = n - m`. -/
theorem subsetMassVar_identity {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hmn : m < n)
    {z : Configuration n} (hc : ∑ i : Fin n, z i = 0) (hmass : mass z = (n : ℝ)) :
    subsetMassVar z m =
      (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
        ((m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) +
      ((m : ℝ) - 1) * ((n : ℝ) - m) * (((n : ℝ) - 1) * ((m : ℝ) - 1) - 2) /
        ((m : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
        (fourthRadialMoment z - (n : ℝ)) +
      ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
        ((m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
        secondPowerMomentSq z := by
  let ℱ := (Finset.univ : Finset (Fin n)).powersetCard m
  have hℱ_card : (ℱ.card : ℝ) = (n.choose m : ℝ) := by
    simp [ℱ, Finset.card_powersetCard]
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let c2 : ℝ := ((if 2 ≤ m then (n - 2).choose (m - 2) else 0 : ℕ) : ℝ)
  let c3 : ℝ := ((if 3 ≤ m then (n - 3).choose (m - 3) else 0 : ℕ) : ℝ)
  let c4 : ℝ := ((if 4 ≤ m then (n - 4).choose (m - 4) else 0 : ℕ) : ℝ)
  let w : Fin n → Fin n → ℝ := distanceSq z
  have hw0 (i : Fin n) : w i i = 0 := by simp [w, distanceSq]
  have hwsym (i j : Fin n) : w i j = w j i := distanceSq_symm z i j
  let S2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, w i j ^ 2
  let Sstar : ℝ := ∑ i : Fin n, (∑ j : Fin n, w i j) ^ 2
  let Stot : ℝ := (∑ i : Fin n, ∑ j : Fin n, w i j) ^ 2
  -- Expand ∑_{S ∈ ℱ} W(S)^2 by quadruple cardinality
  have hWsq : (∑ S ∈ ℱ, (∑ i ∈ S, ∑ j ∈ S, w i j) ^ 2) =
      (2 * c2 - 4 * c3 + 2 * c4) * S2 + 4 * (c3 - c4) * Sstar + c4 * Stot := by
    have hS_exp (S : Finset (Fin n)) :
        (∑ i ∈ S, ∑ j ∈ S, w i j) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            if ({i, j, k, l} : Finset (Fin n)) ⊆ S then w i j * w k l else 0 := by
      rw [sq, Finset.sum_mul]
      have h1 (i : Fin n) :
          (∑ j ∈ S, w i j) * (∑ k ∈ S, ∑ l ∈ S, w k l) =
            ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, w i j * w k l := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      simp_rw [h1]
      have hmem (i j k l : Fin n) :
          (({i, j, k, l} : Finset (Fin n)) ⊆ S) ↔ (i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ l ∈ S) := by
        simp [Finset.insert_subset_iff]
      simp_rw [hmem]
      have hsum_mem (f : Fin n → ℝ) : (∑ x ∈ S, f x) = ∑ x : Fin n, if x ∈ S then f x else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum_mem]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi, hsum_mem]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S
        · rw [if_pos hj, hsum_mem]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ∈ S
          · rw [if_pos hk, hsum_mem]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hl : l ∈ S <;> simp [hi, hj, hk, hl]
          · rw [if_neg hk]; exact (Finset.sum_eq_zero fun l _ => by simp [hk]).symm
        · rw [if_neg hj]; exact (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [hj]).symm
      · rw [if_neg hi]; exact (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [hi]).symm
    simp_rw [hS_exp]
    -- Swap ∑ S ∈ ℱ inside all 4 vertex sums
    rw [Finset.sum_comm]
    have hsw : (∑ i : Fin n, ∑ S ∈ ℱ, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if ({i, j, k, l} : Finset (Fin n)) ⊆ S then w i j * w k l else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ∑ S ∈ ℱ, if ({i, j, k, l} : Finset (Fin n)) ⊆ S then w i j * w k l else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hsw]
    -- Evaluate each inner count by card {i, j, k, l} ∈ {2, 3, 4}
    let f2 (i j k l : Fin n) : ℝ := if i ≠ j ∧ k ≠ l ∧ ({i, j, k, l} : Finset (Fin n)).card = 2 then w i j * w k l else 0
    let f3 (i j k l : Fin n) : ℝ := if i ≠ j ∧ k ≠ l ∧ ({i, j, k, l} : Finset (Fin n)).card = 3 then w i j * w k l else 0
    let f4 (i j k l : Fin n) : ℝ := if i ≠ j ∧ k ≠ l ∧ ({i, j, k, l} : Finset (Fin n)).card = 4 then w i j * w k l else 0
    have hinner (i j k l : Fin n) :
        (∑ S ∈ ℱ, if ({i, j, k, l} : Finset (Fin n)) ⊆ S then w i j * w k l else 0) =
          c2 * f2 i j k l + c3 * f3 i j k l + c4 * f4 i j k l := by
      by_cases hij : i = j
      · subst hij; simp [f2, f3, f4, hw0]
      · by_cases hkl : k = l
        · subst hkl; simp [f2, f3, f4, hw0]
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_superset]
          rcases quad_card_mem (k := k) (l := l) hij with h2 | h3 | h4
          · simp [f2, f3, f4, hij, hkl, h2, c2]
          · simp [f2, f3, f4, hij, hkl, h3, c3]
          · simp [f2, f3, f4, hij, hkl, h4, c4]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSum2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f2 i j k l) = 2 * S2 := by
      unfold S2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [f2, hw0]
      · have hsplit (k l : Fin n) : f2 i j k l =
            (if k = i ∧ l = j then w i j ^ 2 else 0) + (if k = j ∧ l = i then w i j ^ 2 else 0) := by
          unfold f2
          by_cases hkl : k = l
          · subst hkl
            have hne1 : ¬ (k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
            have hne2 : ¬ (k = j ∧ k = i) := fun h => hij (h.2.symm.trans h.1)
            simp [hne1, hne2]
          · simp only [quad_card_eq_two_iff hij hkl]
            by_cases h1 : k = i ∧ l = j
            · rcases h1 with ⟨hk, hl⟩
              rw [hk, hl]
              simp [hij, sq]
            · by_cases h2 : k = j ∧ l = i
              · rcases h2 with ⟨hk, hl⟩
                rw [hk, hl]
                simp [hij, Ne.symm hij, hwsym, sq]
              · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hp1 : (∑ k : Fin n, ∑ l : Fin n, if k = i ∧ l = j then w i j ^ 2 else 0) = w i j ^ 2 := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j] <;> simp +contextual
          · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
          · simp
        have hp2 : (∑ k : Fin n, ∑ l : Fin n, if k = j ∧ l = i then w i j ^ 2 else 0) = w i j ^ 2 := by
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i] <;> simp +contextual
          · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
          · simp
        rw [hp1, hp2]; ring
    have hSum3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f3 i j k l) = 4 * (Sstar - S2) := by
      have hterm (i j k l : Fin n) : f3 i j k l =
          (if i ≠ j ∧ k = i ∧ l ≠ i ∧ l ≠ j then w i j * w i l else 0) +
          (if i ≠ j ∧ k = j ∧ l ≠ i ∧ l ≠ j then w i j * w j l else 0) +
          (if i ≠ j ∧ l = i ∧ k ≠ i ∧ k ≠ j then w i j * w k i else 0) +
          (if i ≠ j ∧ l = j ∧ k ≠ i ∧ k ≠ j then w i j * w k j else 0) := by
        unfold f3
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hkl : k = l
          · subst hkl
            have h1 : ¬ (i ≠ j ∧ k = i ∧ k ≠ i ∧ k ≠ j) := by tauto
            have h2 : ¬ (i ≠ j ∧ k = j ∧ k ≠ i ∧ k ≠ j) := by tauto
            simp [h1, h2]
          · simp only [quad_card_eq_three_iff hij hkl]
            by_cases ha : k = i ∧ l ≠ i ∧ l ≠ j
            · rcases ha with ⟨rfl, hli, hlj⟩
              simp [hij, hkl, hli, hlj]
            · by_cases hb : k = j ∧ l ≠ i ∧ l ≠ j
              · rcases hb with ⟨rfl, hli, hlj⟩
                simp [hij, hkl, hli, hlj, Ne.symm hij]
              · by_cases hc' : l = i ∧ k ≠ i ∧ k ≠ j
                · rcases hc' with ⟨rfl, hki, hkj⟩
                  simp [hij, hkl, hkj]
                · by_cases hd : l = j ∧ k ≠ i ∧ k ≠ j
                  · rcases hd with ⟨rfl, hki, hkj⟩
                    simp [hij, hkl, hki, Ne.symm hij]
                  · simp [hij, hkl, ha, hb, hc', hd]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hbranch (i j : Fin n) :
          (∑ l : Fin n, if l ≠ i ∧ l ≠ j then w i j * w i l else 0) =
            w i j * (∑ l : Fin n, w i l) - w i j ^ 2 := by
        by_cases hij : i = j
        · subst hij; simp [hw0]
        · have hsub : (∑ l : Fin n, w i l) =
              w i i + w i j + ∑ l : Fin n, if l ≠ i ∧ l ≠ j then w i l else 0 := by
            have h1 (l : Fin n) : w i l = (if l = i then w i i else 0) + (if l = j then w i j else 0) +
                (if l ≠ i ∧ l ≠ j then w i l else 0) := by
              by_cases hli : l = i
              · subst hli; simp [hij]
              · by_cases hlj : l = j
                · subst hlj; simp [hli]
                · simp [hli, hlj]
            conv_lhs => arg 2; ext l; rw [h1 l]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hmul : (∑ l : Fin n, if l ≠ i ∧ l ≠ j then w i j * w i l else 0) =
              w i j * (∑ l : Fin n, if l ≠ i ∧ l ≠ j then w i l else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
          rw [hmul]
          rw [hw0, zero_add] at hsub
          linear_combination -w i j * hsub
      have hA : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i ≠ j ∧ k = i ∧ l ≠ i ∧ l ≠ j then w i j * w i l else 0) = Sstar - S2 := by
        have hstep (i j : Fin n) : (∑ k : Fin n, ∑ l : Fin n,
            if i ≠ j ∧ k = i ∧ l ≠ i ∧ l ≠ j then w i j * w i l else 0) =
            w i j * (∑ l : Fin n, w i l) - w i j ^ 2 := by
          by_cases hij : i = j
          · subst hij; simp [hw0]
          · rw [Finset.sum_eq_single i]
            · simp only [hij, true_and, ne_eq, not_false_eq_true]; exact hbranch i j
            · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
            · simp
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]
        rfl
      have hB : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i ≠ j ∧ k = j ∧ l ≠ i ∧ l ≠ j then w i j * w j l else 0) = Sstar - S2 := by
        rw [Finset.sum_comm]
        rw [← hA]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, and_comm, hwsym]
      have hC : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i ≠ j ∧ l = i ∧ k ≠ i ∧ k ≠ j then w i j * w k i else 0) = Sstar - S2 := by
        rw [← hA]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        simp [hwsym]
      have hD : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i ≠ j ∧ l = j ∧ k ≠ i ∧ k ≠ j then w i j * w k j else 0) = Sstar - S2 := by
        rw [← hB]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        simp [hwsym]
      rw [hA, hB, hC, hD]; ring
    have hSumTot : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (f2 i j k l + f3 i j k l + f4 i j k l)) = Stot := by
      have hall (i j k l : Fin n) : f2 i j k l + f3 i j k l + f4 i j k l = w i j * w k l := by
        by_cases hij : i = j
        · subst hij; simp [f2, f3, f4, hw0]
        · by_cases hkl : k = l
          · subst hkl; simp [f2, f3, f4, hw0]
          · rcases quad_card_mem (k := k) (l := l) hij with h2 | h3 | h4
            · simp [f2, f3, f4, hij, hkl, h2]
            · simp [f2, f3, f4, hij, hkl, h3]
            · simp [f2, f3, f4, hij, hkl, h4]
      simp_rw [hall]
      unfold Stot; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have hSum4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f4 i j k l) =
        Stot - 4 * Sstar + 2 * S2 := by
      simp_rw [Finset.sum_add_distrib] at hSumTot
      linarith [hSum2, hSum3]
    rw [hSum2, hSum3, hSum4]; ring
  -- Evaluate S2, Sstar, Stot
  have hS2 : S2 = 2 * ((n : ℝ) * fourthRadialMoment z + 2 * (n : ℝ) ^ 2 + secondPowerMomentSq z) :=
    centered_ordered_fourth_distance_sum hc hmass
  have hSstar : Sstar = (n : ℝ) ^ 2 * (fourthRadialMoment z + 3 * (n : ℝ)) := by
    unfold Sstar
    have hrow (i : Fin n) : (∑ j : Fin n, w i j) ^ 2 =
        (n : ℝ) ^ 2 * (1 + 2 * Complex.normSq (z i) + Complex.normSq (z i) ^ 2) := by
      rw [show (∑ j, w i j) = (n : ℝ) * (1 + Complex.normSq (z i)) from centered_vertex_edge_sum hc hmass i]
      ring
    simp_rw [hrow, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (n : ℝ) ^ 2 * ((n : ℝ) + 2 * mass z + fourthRadialMoment z) = _
    rw [hmass]; ring
  have hStot : Stot = 4 * (n : ℝ) ^ 4 := by
    unfold Stot; rw [show (∑ i, ∑ j, w i j) = 2 * (n : ℝ) ^ 2 from centered_ordered_edge_sum hc hmass]; ring
  -- Express Var(Q_S) = E[Q_S^2] - E[Q_S]^2
  have hvar_eq : subsetMassVar z m =
      (∑ S ∈ ℱ, (∑ i ∈ S, ∑ j ∈ S, w i j) ^ 2) / (4 * (m : ℝ) ^ 2 * (n.choose m : ℝ)) -
        subsetMassMean z m ^ 2 := by
    unfold subsetMassVar
    have hexp (S : Finset (Fin n)) : (subsetMass z S - subsetMassMean z m) ^ 2 =
        subsetMass z S ^ 2 - 2 * subsetMassMean z m * subsetMass z S + subsetMassMean z m ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [hℱ_card]
    have hsumQ : (∑ S ∈ ℱ, subsetMass z S) = (n.choose m : ℝ) * subsetMassMean z m := by
      unfold subsetMassMean; dsimp only [ℱ]; field_simp [hch_pos.ne']
    have hsumQ2 : (∑ S ∈ ℱ, (∑ i ∈ S, ∑ j ∈ S, w i j) ^ 2) =
        4 * (m : ℝ) ^ 2 * (∑ S ∈ ℱ, subsetMass z S ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
      have hcard := (Finset.mem_powersetCard.mp hS).2
      rw [ordered_edge_sum_eq_subsetMass z (Finset.card_pos.mp (by omega)), hcard]; ring
    rw [hsumQ, hsumQ2]
    field_simp [hch_pos.ne', hm0.ne']; ring
  -- Falling-factorial identities relating c2, c3, c4 to choose(n, m)
  have hp2 : (n : ℝ) * ((n : ℝ) - 1) * c2 = (m : ℝ) * ((m : ℝ) - 1) * (n.choose m : ℝ) := by
    have hnat : n * (n - 1) * (n - 2).choose (m - 2) = m * (m - 1) * n.choose m := by
      have h1 : n * (n - 1).choose (m - 1) = m * n.choose m := by
        have := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
        rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at this; linarith
      have h2 : (n - 1) * (n - 2).choose (m - 2) = (m - 1) * (n - 1).choose (m - 1) := by
        have := Nat.add_one_mul_choose_eq (n - 2) (m - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show m - 2 + 1 = m - 1 by omega] at this; linarith
      calc n * (n - 1) * (n - 2).choose (m - 2) = n * ((n - 1) * (n - 2).choose (m - 2)) := by ring
        _ = (m - 1) * (n * (n - 1).choose (m - 1)) := by rw [h2]; ring
        _ = m * (m - 1) * n.choose m := by rw [h1]; ring
    simp only [c2, if_pos hm2]
    have h' : ((n * (n - 1) * (n - 2).choose (m - 2) : ℕ) : ℝ) =
        ((m * (m - 1) * n.choose m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ m by omega)] at h'
    exact h'
  have hp3 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * c3 =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (n.choose m : ℝ) := by
    by_cases hm3 : 3 ≤ m
    · simp only [c3, if_pos hm3]
      have hnat : (n - 2) * (n - 3).choose (m - 3) = (m - 2) * (n - 2).choose (m - 2) := by
        have := Nat.add_one_mul_choose_eq (n - 3) (m - 3)
        rw [show n - 3 + 1 = n - 2 by omega, show m - 3 + 1 = m - 2 by omega] at this; linarith
      have h' : (((n - 2) * (n - 3).choose (m - 3) : ℕ) : ℝ) =
          (((m - 2) * (n - 2).choose (m - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 2 ≤ m by omega)] at h'
      have hp2' : (n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose (m - 2) : ℕ) : ℝ) =
          (m : ℝ) * ((m : ℝ) - 1) * (n.choose m : ℝ) := by simpa [c2, if_pos hm2] using hp2
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (m - 3) : ℕ) : ℝ)
          = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * (((n - 3).choose (m - 3) : ℕ) : ℝ)) := by ring
        _ = ((m : ℝ) - 2) * ((n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose (m - 2) : ℕ) : ℝ)) := by rw [h']; ring
        _ = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (n.choose m : ℝ) := by rw [hp2']; ring
    · have hm_eq2 : m = 2 := by omega
      subst hm_eq2
      simp [c3]
  have hp4 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * c4 =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * (n.choose m : ℝ) := by
    by_cases hm4 : 4 ≤ m
    · simp only [c4, if_pos hm4]
      have hnat : (n - 3) * (n - 4).choose (m - 4) = (m - 3) * (n - 3).choose (m - 3) := by
        have := Nat.add_one_mul_choose_eq (n - 4) (m - 4)
        rw [show n - 4 + 1 = n - 3 by omega, show m - 4 + 1 = m - 3 by omega] at this; linarith
      have h' : (((n - 3) * (n - 4).choose (m - 4) : ℕ) : ℝ) =
          (((m - 3) * (n - 3).choose (m - 3) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 3 ≤ m by omega)] at h'
      have hp3' : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (m - 3) : ℕ) : ℝ) =
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (n.choose m : ℝ) := by
        simpa [c3, if_pos (show 3 ≤ m by omega)] using hp3
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (((n - 4).choose (m - 4) : ℕ) : ℝ)
          = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n : ℝ) - 3) * (((n - 4).choose (m - 4) : ℕ) : ℝ)) := by ring
        _ = ((m : ℝ) - 3) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (m - 3) : ℕ) : ℝ)) := by rw [h']; ring
        _ = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * (n.choose m : ℝ) := by rw [hp3']; ring
    · have hm23 : m = 2 ∨ m = 3 := by omega
      rcases hm23 with rfl | rfl <;> simp [c4]
  -- Substitute everything and close the rational identity
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hc2_eq : c2 / (n.choose m : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [hch_pos.ne', hn0, hn1]; linarith
  have hc3_eq : c3 / (n.choose m : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    field_simp [hch_pos.ne', hn0, hn1, hn2]; linarith
  have hc4_eq : c4 / (n.choose m : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) /
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    field_simp [hch_pos.ne', hn0, hn1, hn2, hn3]; linarith
  rw [hvar_eq, hWsq, hS2, hSstar, hStot, subsetMassMean_eq hm2 (by omega) hc hmass]
  have hdiv_sep :
      ((2 * c2 - 4 * c3 + 2 * c4) * (2 * ((n : ℝ) * fourthRadialMoment z + 2 * (n : ℝ) ^ 2 + secondPowerMomentSq z)) +
        4 * (c3 - c4) * ((n : ℝ) ^ 2 * (fourthRadialMoment z + 3 * (n : ℝ))) +
        c4 * (4 * (n : ℝ) ^ 4)) / (4 * (m : ℝ) ^ 2 * (n.choose m : ℝ)) =
      ((c2 / (n.choose m : ℝ) - 2 * (c3 / (n.choose m : ℝ)) + c4 / (n.choose m : ℝ)) *
          ((n : ℝ) * fourthRadialMoment z + 2 * (n : ℝ) ^ 2 + secondPowerMomentSq z) +
        (c3 / (n.choose m : ℝ) - c4 / (n.choose m : ℝ)) *
          ((n : ℝ) ^ 2 * (fourthRadialMoment z + 3 * (n : ℝ))) +
        (c4 / (n.choose m : ℝ)) * (n : ℝ) ^ 4) / (m : ℝ) ^ 2 := by
    field_simp [hch_pos.ne', hm0.ne']; ring
  rw [hdiv_sep, hc2_eq, hc3_eq, hc4_eq]
  field_simp [hm0.ne', hn0, hn1, hn2, hn3]
  ring

/-- Universal strictly positive variance lower bound for `2 ≤ m ≤ n - 2` (`n ≥ 4`),
    with exact equality iff every point lies on the unit circle and `∑ z_i^2 = 0`. -/
theorem subsetMassVar_ge {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hmn : m < n)
    {z : Configuration n} (hc : ∑ i : Fin n, z i = 0) (hmass : mass z = (n : ℝ)) :
    (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
        ((m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) ≤ subsetMassVar z m := by
  rw [subsetMassVar_identity hn4 hm2 hmn hc hmass]
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmnr : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hR4 : 0 ≤ fourthRadialMoment z - (n : ℝ) := sub_nonneg.mpr (fourthRadialMoment_ge hmass)
  have hP2 : 0 ≤ secondPowerMomentSq z := Complex.normSq_nonneg _
  have hcR : 0 ≤ ((m : ℝ) - 1) * ((n : ℝ) - m) * (((n : ℝ) - 1) * ((m : ℝ) - 1) - 2) /
      ((m : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have hnum : 0 ≤ ((n : ℝ) - 1) * ((m : ℝ) - 1) - 2 := by nlinarith
    have hden : 0 < (m : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have : (0 : ℝ) < m := by linarith
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      positivity
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hnum) hden.le
  have hcP : 0 ≤ ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
      ((m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have hden : 0 < (m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have : (0 : ℝ) < m := by linarith
      have : (0 : ℝ) < n := by linarith
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      positivity
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hden.le
  linarith [mul_nonneg hcR hR4, mul_nonneg hcP hP2]

theorem subsetMassVar_eq_lower_iff {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hm2n : m + 2 ≤ n)
    {z : Configuration n} (hc : ∑ i : Fin n, z i = 0) (hmass : mass z = (n : ℝ)) :
    subsetMassVar z m =
        (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
          ((m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) ↔
      (∀ i : Fin n, Complex.normSq (z i) = 1) ∧ (∑ i : Fin n, z i ^ 2) = 0 := by
  rw [subsetMassVar_identity hn4 hm2 (by omega) hc hmass]
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm2nr : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm2n
  have hcR_pos : 0 < ((m : ℝ) - 1) * ((n : ℝ) - m) * (((n : ℝ) - 1) * ((m : ℝ) - 1) - 2) /
      ((m : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have hnum : 0 < ((n : ℝ) - 1) * ((m : ℝ) - 1) - 2 := by nlinarith
    have hden : 0 < (m : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have : (0 : ℝ) < m := by linarith
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      positivity
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hnum) hden
  have hcP_pos : 0 < ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
      ((m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have hden : 0 < (m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have : (0 : ℝ) < m := by linarith
      have : (0 : ℝ) < n := by linarith
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      positivity
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hden
  have hR4 : 0 ≤ fourthRadialMoment z - (n : ℝ) := sub_nonneg.mpr (fourthRadialMoment_ge hmass)
  have hP2 : 0 ≤ secondPowerMomentSq z := Complex.normSq_nonneg _
  rw [← fourthRadialMoment_eq_iff hmass]
  constructor
  · intro heq
    have hsum0 :
        ((m : ℝ) - 1) * ((n : ℝ) - m) * (((n : ℝ) - 1) * ((m : ℝ) - 1) - 2) /
            ((m : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
            (fourthRadialMoment z - (n : ℝ)) +
        ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
            ((m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
            secondPowerMomentSq z = 0 := by linarith
    have h1 : fourthRadialMoment z - (n : ℝ) = 0 := by nlinarith [mul_nonneg hcP_pos.le hP2]
    have h2 : secondPowerMomentSq z = 0 := by nlinarith [mul_nonneg hcR_pos.le hR4]
    exact ⟨by linarith, Complex.normSq_eq_zero.mp h2⟩
  · rintro ⟨hR, hP⟩
    rw [hR, sub_self, mul_zero, add_zero]
    have : secondPowerMomentSq z = 0 := by simp [secondPowerMomentSq, hP]
    rw [this, mul_zero, add_zero]

/-- Exact endpoint (`m = n - 1`) deletion-moment variance identity valid for ALL `n ≥ 3`. -/
theorem deletion_subsetMassVar_identity {n : ℕ} (hn3 : 3 ≤ n)
    {z : Configuration n} (hc : ∑ i : Fin n, z i = 0) (hmass : mass z = (n : ℝ)) :
    subsetMassVar z (n - 1) = (n : ℝ) / ((n : ℝ) - 1) ^ 2 * (fourthRadialMoment z - (n : ℝ)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hmean : subsetMassMean z (n - 1) = (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
    have h := subsetMassMean_eq (n := n) (m := n - 1) (by omega) (by omega) hc hmass
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h
    convert h using 2; ring
  have hdel (i : Fin n) : subsetMass z (Finset.univ.erase i) =
      (n : ℝ) - (n : ℝ) / ((n : ℝ) - 1) * Complex.normSq (z i) := by
    let S := Finset.univ.erase i
    have hcard : S.card = n - 1 := by simp [S]
    have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsumS : ∑ k ∈ S, z k = -z i := by
      have h := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
      linear_combination h + hc
    have hmeanS : subsetMean z S = -z i / ((n - 1 : ℕ) : ℂ) := by
      rw [subsetMean, hsumS, hcard]
    have hnormS : ∑ k ∈ S, Complex.normSq (z k) = (n : ℝ) - Complex.normSq (z i) := by
      have h := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z k)) (Finset.mem_univ i)
      change Complex.normSq (z i) + ∑ k ∈ S, Complex.normSq (z k) = mass z at h
      linarith
    have hid := subset_mass_identity z hSnon
    rw [hnormS, hcard, hmeanS, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_natCast,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hid
    have hsimp : ((n : ℝ) - 1) * (Complex.normSq (z i) / (((n : ℝ) - 1) * ((n : ℝ) - 1))) =
        Complex.normSq (z i) / ((n : ℝ) - 1) := by field_simp [hn1]
    rw [hsimp] at hid
    have hcomb : Complex.normSq (z i) + Complex.normSq (z i) / ((n : ℝ) - 1) =
        (n : ℝ) / ((n : ℝ) - 1) * Complex.normSq (z i) := by field_simp [hn1]; ring
    linarith
  have hbij : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1),
      (subsetMass z S - subsetMassMean z (n - 1)) ^ 2) =
      ∑ i : Fin n, (subsetMass z (Finset.univ.erase i) - subsetMassMean z (n - 1)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun i _ => Finset.univ.erase i) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, by simp⟩
    · intro i _ j _ heq
      dsimp only at heq
      by_contra hne
      have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      rw [← heq] at hi
      exact (Finset.mem_erase.mp hi).1 rfl
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hc1 : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      refine ⟨i, Finset.mem_univ i, ?_⟩
      ext x
      have hx : x ∈ Sᶜ ↔ x = i := by rw [hi, Finset.mem_singleton]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rw [← not_iff_not]
      simp only [← hx, Finset.mem_compl, not_not]
    · intro _ _; rfl
  have hch : n.choose (n - 1) = n := by
    rw [← Nat.choose_symm (show n - 1 ≤ n by omega), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
  unfold subsetMassVar
  rw [hbij, hch, hmean]
  have hterm (i : Fin n) :
      (subsetMass z (Finset.univ.erase i) - (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ 2 =
        ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 * (Complex.normSq (z i) - 1) ^ 2 := by
    rw [hdel i]; field_simp [hn1]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsq : (∑ i : Fin n, (Complex.normSq (z i) - 1) ^ 2) = fourthRadialMoment z - (n : ℝ) := by
    have h1 (i : Fin n) : (Complex.normSq (z i) - 1) ^ 2 =
        Complex.normSq (z i) ^ 2 - 2 * Complex.normSq (z i) + 1 := by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change fourthRadialMoment z - 2 * mass z + (n : ℝ) = _
    linarith
  rw [hsq]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn0, hn1]

/-! ### 4. Strengthened quadratic-logarithm inequalities (standard & sharp optimal constant) -/

/-- Elementary strengthened logarithm inequality (`RECURRENCE_PROOF.md` §3):
    `log x ≤ x - 1 - (x - 1)^2 / (2 * max 1 x)` for all `x > 0`. -/
theorem log_le_sub_sq_div_max {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x - 1 - (x - 1) ^ 2 / (2 * max 1 x) := by
  by_cases hx1 : x ≤ 1
  · rw [max_eq_left hx1]
    let g : ℝ → ℝ := fun t => t - 1 - Real.log t - (t - 1) ^ 2 / 2
    have hderiv (t : ℝ) (ht : t ∈ Set.Icc x 1) :
        HasDerivAt g (-(t - 1) ^ 2 / t) t := by
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hx ht.1)
      have h1 := ((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht0)
      have h2 := (((hasDerivAt_id t).sub_const 1).pow 2).div_const 2
      convert h1.sub h2 using 1
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]; field_simp [ht0]; ring
    have hanti : AntitoneOn g (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
        have htpos : 0 < t := lt_trans hx ht.1
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) htpos.le
    have hge := hanti (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1) hx1
    have hg1 : g 1 = 0 := by simp [g]
    rw [hg1] at hge
    dsimp only [g] at hge; linarith
  · push_neg at hx1
    rw [max_eq_right hx1.le]
    let g : ℝ → ℝ := fun t => t - 1 - Real.log t - (t - 1) ^ 2 / (2 * t)
    have hderiv (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
        HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
      have h1 := ((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht0)
      have hnum := ((hasDerivAt_id t).sub_const 1).pow 2
      have hden := (hasDerivAt_id t).const_mul 2
      have h2 := hnum.div hden (mul_ne_zero two_ne_zero ht0)
      convert h1.sub h2 using 1
      simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]
      field_simp [ht0]; ring
    have hmono : MonotoneOn g (Set.Icc 1 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
        positivity
    have hle := hmono (Set.left_mem_Icc.mpr hx1.le) (Set.right_mem_Icc.mpr hx1.le) hx1.le
    have hg1 : g 1 = 0 := by simp [g]
    rw [hg1] at hle
    dsimp only [g] at hle; linarith

/-- **Sharp optimal quadratic-logarithm constant** on `(0, R]` for `R > 1`:
    `sharpLogQuadConst R = (R - 1 - log R) / (R - 1)^2`. -/
def sharpLogQuadConst (R : ℝ) : ℝ :=
  (R - 1 - Real.log R) / (R - 1) ^ 2

/-- For every `R > 1`, `sharpLogQuadConst R` is strictly larger than `1 / (2 R)`
    (approaching `1 / R` as `R → ∞`, up to a 2× stronger exponential discount). -/
theorem sharpLogQuadConst_gt_inv_two_mul {R : ℝ} (hR : 1 < R) :
    1 / (2 * R) < sharpLogQuadConst R := by
  have hR0 : 0 < R := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  unfold sharpLogQuadConst
  rw [div_lt_div_iff₀ (by positivity) (sq_pos_of_ne_zero hR1)]
  -- Equivalent to 0 < R^2 - 1 - 2 R log R
  let f : ℝ → ℝ := fun t => t ^ 2 - 1 - 2 * t * Real.log t
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc 1 R) :
      HasDerivAt f (2 * (t - 1 - Real.log t)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    have h1 := ((hasDerivAt_id t).pow 2).sub_const 1
    have h2 := ((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_log ht0)
    convert h1.sub h2 using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]; field_simp [ht0]; ring
  have hstrict : StrictMonoOn f (Set.Icc 1 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 1 R)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have ht1 : 1 < t := ht.1
      have hlog : Real.log t < t - 1 := by
        have := Real.log_lt_sub_one_of_pos (by linarith : 0 < t) (ne_of_gt ht1)
        exact this
      linarith
  have hlt := hstrict (Set.left_mem_Icc.mpr hR.le) (Set.right_mem_Icc.mpr hR.le) hR
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hlt
  dsimp only [f] at hlt; nlinarith

/-- For every `R > 1`, `sharpLogQuadConst R < 1 / 2`. -/
theorem sharpLogQuadConst_lt_half {R : ℝ} (hR : 1 < R) :
    sharpLogQuadConst R < 1 / 2 := by
  have hR1 : R - 1 ≠ 0 := by linarith
  unfold sharpLogQuadConst
  rw [div_lt_div_iff₀ (sq_pos_of_ne_zero hR1) two_pos]
  let f : ℝ → ℝ := fun t => (t - 1) ^ 2 / 2 - (t - 1 - Real.log t)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc 1 R) :
      HasDerivAt f ((t - 1) ^ 2 / t) t := by
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    have h1 := (((hasDerivAt_id t).sub_const 1).pow 2).div_const 2
    have h2 := ((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht0)
    convert h1.sub h2 using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]; field_simp [ht0]
  have hstrict : StrictMonoOn f (Set.Icc 1 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 1 R)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact div_pos (sq_pos_of_ne_zero (by linarith [ht.1])) (by linarith [ht.1])
  have hlt := hstrict (Set.left_mem_Icc.mpr hR.le) (Set.right_mem_Icc.mpr hR.le) hR
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hlt
  dsimp only [f] at hlt; linarith

/-- **NEW Sharp Optimal Interval Logarithm Bound**: for EVERY `R > 1` and EVERY `x ∈ (0, R]`,
    `log x ≤ x - 1 - sharpLogQuadConst R * (x - 1)^2`, attaining exact equality at `x = 1`
    and `x = R` and strictly improving `log_le_sub_sq_div_max` across the entire interval. -/
theorem log_le_sub_sq_sharp_interval {R x : ℝ} (hR : 1 < R) (hx : 0 < x) (hxR : x ≤ R) :
    Real.log x ≤ x - 1 - sharpLogQuadConst R * (x - 1) ^ 2 := by
  let c := sharpLogQuadConst R
  have hc_pos : 0 < c := lt_trans (by positivity : (0 : ℝ) < 1 / (2 * R)) (sharpLogQuadConst_gt_inv_two_mul hR)
  have hc_half : c < 1 / 2 := sharpLogQuadConst_lt_half hR
  let g : ℝ → ℝ := fun t => t - 1 - Real.log t - c * (t - 1) ^ 2
  have hg1 : g 1 = 0 := by simp [g]
  have hgR : g R = 0 := by
    dsimp only [g, c, sharpLogQuadConst]
    have hR1 : R - 1 ≠ 0 := by linarith
    field_simp [hR1]; ring
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((t - 1) * (1 / t - 2 * c)) t := by
    have h1 := ((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht.ne')
    have h2 := (((hasDerivAt_id t).sub_const 1).pow 2).const_mul c
    convert h1.sub h2 using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]; field_simp [ht.ne']
  by_cases hx1 : x ≤ 1
  · have hanti : AntitoneOn g (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      · exact fun t ht => (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv t (lt_trans hx ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv t (lt_trans hx ht.1)).deriv]
        have htpos : 0 < t := lt_trans hx ht.1
        have h1t : 1 ≤ 1 / t := (one_le_div htpos).mpr ht.2.le
        have hfac : 0 ≤ 1 / t - 2 * c := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hfac
    have hge := hanti (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1) hx1
    rw [hg1] at hge
    dsimp only [g] at hge; linarith
  · push_neg at hx1
    let xstar := 1 / (2 * c)
    have hxs1 : 1 < xstar := by
      dsimp only [xstar]; rw [one_lt_div (by linarith)]; linarith
    by_cases hxs : x ≤ xstar
    · have hmono : MonotoneOn g (Set.Icc 1 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
        · exact fun t ht => (hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hderiv t (lt_trans zero_lt_one ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hderiv t (lt_trans zero_lt_one ht.1)).deriv]
          have htpos : 0 < t := lt_trans zero_lt_one ht.1
          have htxs : t ≤ 1 / (2 * c) := le_trans ht.2.le hxs
          have hfac : 0 ≤ 1 / t - 2 * c := by
            have h1 : t * (2 * c) ≤ 1 := (le_div_iff₀ (by linarith : 0 < 2 * c)).mp htxs
            rw [sub_nonneg, le_div_iff₀ htpos]; linarith
          exact mul_nonneg (by linarith [ht.1]) hfac
      have hle := hmono (Set.left_mem_Icc.mpr hx1.le) (Set.right_mem_Icc.mpr hx1.le) hx1.le
      rw [hg1] at hle
      dsimp only [g] at hle; linarith
    · push_neg at hxs
      have hanti : AntitoneOn g (Set.Icc x R) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x R)
        · exact fun t ht => (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hderiv t (lt_trans hx ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hderiv t (lt_trans hx ht.1)).deriv]
          have htpos : 0 < t := lt_trans hx ht.1
          have htxs : 1 / (2 * c) < t := lt_trans hxs ht.1
          have hfac : 1 / t - 2 * c ≤ 0 := by
            have : 1 < 2 * c * t := by
              have h1 := (div_lt_iff₀ (by linarith : 0 < 2 * c)).mp htxs
              linarith
            rw [sub_nonpos, div_le_iff₀ htpos]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hfac
      have hge := hanti (Set.left_mem_Icc.mpr hxR) (Set.right_mem_Icc.mpr hxR) hxR
      rw [hgR] at hge
      dsimp only [g] at hge; linarith

/-! ### 5. Cross-cardinality comparison, strict monotonicity `D_n < D_{n-1}`, and variance-discounted bounds -/

private lemma prod_ite_lt_const {m : ℕ} (c : ℝ) :
    (∏ k : Fin m, ∏ l : Fin m, if k < l then c else 1) = c ^ pairCount m := by
  have hrow (k : Fin m) : (∏ l : Fin m, if k < l then c else 1) = c ^ (∑ l : Fin m, if k < l then (1 : ℕ) else 0) := by
    simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.sum_boole, Nat.cast_id]
  simp_rw [hrow, Finset.prod_pow_eq_pow_sum]
  rfl

/-- Rescaling and translating an `m`-element subset `S` yields
    `∏_{i<j in S} |z_i - z_j|^2 ≤ M_m * (Q_S / m)^{N_m}`. -/
lemma subset_product_le_mordellMax {n m : ℕ} (hm2 : 2 ≤ m) {z : Configuration n}
    (hz : Function.Injective z) {S : Finset (Fin n)} (hcard : S.card = m) :
    (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) ≤
      mordellMax m * (subsetMass z S / (m : ℝ)) ^ (pairCount m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hQpos : 0 < subsetMass z S := by
    have hord := ordered_edge_sum_eq_subsetMass z hSnon
    rw [hcard] at hord
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hpos : 0 < distanceSq z i j := distanceSq_pos hz hij
    have hle : distanceSq z i j ≤ ∑ a ∈ S, ∑ b ∈ S, distanceSq z a b := by
      calc distanceSq z i j ≤ ∑ b ∈ S, distanceSq z i b :=
            Finset.single_le_sum (fun b _ => distanceSq_nonneg z i b) hj
        _ ≤ ∑ a ∈ S, ∑ b ∈ S, distanceSq z a b :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => distanceSq_nonneg z a b) hi
    nlinarith
  -- Enumerate S via order-preserving embedding e : Fin m ↪o Fin n
  let e : Fin m ≃o S := S.orderIsoOfFin hcard
  let a := subsetMean z S
  let s : ℝ := Real.sqrt ((m : ℝ) / subsetMass z S)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hm0 hQpos)
  have hs_sq : s ^ 2 = (m : ℝ) / subsetMass z S := Real.sq_sqrt (div_nonneg hm0.le hQpos.le)
  let u : Configuration m := fun k => (s : ℂ) * (z (e k).val - a)
  have hu_mass : mass u = (m : ℝ) := by
    unfold mass
    have hterm (k : Fin m) : Complex.normSq (u k) = s ^ 2 * Complex.normSq (z (e k).val - a) := by
      simp only [u, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : (∑ k : Fin m, Complex.normSq (z (e k).val - a)) = subsetMass z S := by
      unfold subsetMass
      rw [← Finset.sum_attach S]
      exact Equiv.sum_comp e.toEquiv (fun x : S => Complex.normSq (z x.val - a))
    rw [hsum, hs_sq]; field_simp [hQpos.ne']
  have hu_le : distanceProduct u ≤ mordellMax m := distanceProduct_le_mordellMax hu_mass
  have hu_prod : distanceProduct u =
      (s ^ 2) ^ (pairCount m) * (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) := by
    have hdist (k l : Fin m) : distanceSq u k l = s ^ 2 * distanceSq z (e k).val (e l).val := by
      unfold distanceSq u
      rw [← mul_sub, show (z (e k).val - a) - (z (e l).val - a) = z (e k).val - z (e l).val by ring,
        Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have hprod_eq : distanceProduct u =
        ∏ k : Fin m, ∏ l : Fin m, if k < l then s ^ 2 * distanceSq z (e k).val (e l).val else 1 := by
      unfold distanceProduct
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> simp [hdist]
    rw [hprod_eq]
    have hfactor : (∏ k : Fin m, ∏ l : Fin m, if k < l then s ^ 2 * distanceSq z (e k).val (e l).val else 1) =
        (∏ k : Fin m, ∏ l : Fin m, if k < l then s ^ 2 else 1) *
        (∏ k : Fin m, ∏ l : Fin m, if k < l then distanceSq z (e k).val (e l).val else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => by split_ifs <;> ring
    rw [hfactor]
    congr 1
    · exact prod_ite_lt_const (s ^ 2)
    · -- Order isomorphism e : Fin m ≃o S preserves `<`
      have he_lt (k l : Fin m) : k < l ↔ (e k).val < (e l).val := by
        exact e.lt_iff_lt.symm
      simp_rw [he_lt]
      have h1 : (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) =
          ∏ i ∈ S.attach, ∏ j ∈ S.attach, if i.val < j.val then distanceSq z i.val j.val else 1 := by
        rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun i _ => (Finset.prod_attach S _).symm
      rw [h1]
      calc (∏ k : Fin m, ∏ l : Fin m, if (e k).val < (e l).val then distanceSq z (e k).val (e l).val else 1)
          = ∏ k : Fin m, ∏ j ∈ S.attach, if (e k).val < j.val then distanceSq z (e k).val j.val else 1 :=
            Finset.prod_congr rfl fun k _ =>
              Equiv.prod_comp e.toEquiv (fun j : S => if (e k).val < j.val then distanceSq z (e k).val j.val else 1)
        _ = ∏ i ∈ S.attach, ∏ j ∈ S.attach, if i.val < j.val then distanceSq z i.val j.val else 1 :=
            Equiv.prod_comp e.toEquiv (fun i : S => ∏ j ∈ S.attach, if i.val < j.val then distanceSq z i.val j.val else 1)
  rw [hu_prod, hs_sq] at hu_le
  have hpow_pos : 0 < ((m : ℝ) / subsetMass z S) ^ (pairCount m) := pow_pos (div_pos hm0 hQpos) _
  have hinv : ((m : ℝ) / subsetMass z S) ^ (pairCount m) * (subsetMass z S / (m : ℝ)) ^ (pairCount m) = 1 := by
    rw [← mul_pow]
    have h1 : (m : ℝ) / subsetMass z S * (subsetMass z S / (m : ℝ)) = 1 := by
      field_simp [hm0.ne', hQpos.ne']
    rw [h1, one_pow]
  have hmul := mul_le_mul_of_nonneg_right hu_le (pow_nonneg (div_nonneg hQpos.le hm0.le) (pairCount m))
  calc (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1)
      = ((m : ℝ) / subsetMass z S) ^ pairCount m *
          (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) *
          (subsetMass z S / (m : ℝ)) ^ pairCount m := by
        rw [mul_assoc, mul_comm (∏ i ∈ S, _), ← mul_assoc, hinv, one_mul]
    _ ≤ mordellMax m * (subsetMass z S / (m : ℝ)) ^ pairCount m := hmul

/-- Fundamental logarithmic subset comparison: for any collision-free mass-`n` maximizer `z`,
    `log M_n ≤ (N_n / N_m) * log M_m + N_n * (𝔼[log Q_S] - log m)`. -/
theorem log_mordellMax_le_subset_log_avg {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z) :
    Real.log (mordellMax n) ≤
      (pairCount n : ℝ) / (pairCount m : ℝ) * Real.log (mordellMax m) +
        (pairCount n : ℝ) *
          ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, Real.log (subsetMass z S)) /
            (n.choose m : ℝ) - Real.log m) := by
  let ℱ := (Finset.univ : Finset (Fin n)).powersetCard m
  have hn0 : 0 < n := by omega
  have hinj := injective_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (show m ≤ n by omega)
  have hNm_pos : (0 : ℝ) < (pairCount m : ℝ) := by
    rw [pairCount_formula]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith
  have hNn_pos : (0 : ℝ) < (pairCount n : ℝ) := by
    rw [pairCount_formula]
    have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    nlinarith
  have hM_m_pos : 0 < mordellMax m := mordellMax_pos (by omega)
  have hsub_log (S : Finset (Fin n)) (hS : S ∈ ℱ) :
      (∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0) ≤
        Real.log (mordellMax m) + (pairCount m : ℝ) * (Real.log (subsetMass z S) - Real.log m) := by
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
    have hQpos : 0 < subsetMass z S := by
      have hord := ordered_edge_sum_eq_subsetMass z hSnon
      rw [hcard] at hord
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hle : distanceSq z i j ≤ ∑ a ∈ S, ∑ b ∈ S, distanceSq z a b :=
        le_trans (Finset.single_le_sum (fun b _ => distanceSq_nonneg z i b) hj)
          (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => distanceSq_nonneg z a b) hi)
      nlinarith [distanceSq_pos hinj hij]
    have hprod_pos : 0 < ∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1 := by
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      split_ifs with hlt
      · exact distanceSq_pos hinj (ne_of_lt hlt)
      · exact zero_lt_one
    have hlog_eq : Real.log (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) =
        ∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0 := by
      rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by
        split_ifs with hlt
        · exact (distanceSq_pos hinj (ne_of_lt hlt)).ne'
        · exact one_ne_zero)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_prod (fun j _ => by
        split_ifs with hlt
        · exact (distanceSq_pos hinj (ne_of_lt hlt)).ne'
        · exact one_ne_zero)]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hle := Real.log_le_log hprod_pos (subset_product_le_mordellMax hm2 hinj hcard)
    rw [hlog_eq, Real.log_mul hM_m_pos.ne' (pow_pos (div_pos hQpos hm0) _).ne',
      Real.log_pow, Real.log_div hQpos.ne' hm0.ne'] at hle
    exact hle
  -- Sum over all S ∈ ℱ
  have hsum_ineq := Finset.sum_le_sum hsub_log
  -- Count each edge (i < j) in exactly choose(n-2, m-2) subsets
  have hlhs : (∑ S ∈ ℱ, ∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0) =
      (((n - 2).choose (m - 2) : ℕ) : ℝ) * Real.log (mordellMax n) := by
    rw [← mordellMax_eq hz, log_distanceProduct hinj]
    have h1 (S : Finset (Fin n)) :
        (∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            if ({i, j} : Finset (Fin n)) ⊆ S then
              (if i < j then Real.log (distanceSq z i j) else 0)
            else 0 := by
      have hpair (i j : Fin n) : (({i, j} : Finset (Fin n)) ⊆ S) ↔ (i ∈ S ∧ j ∈ S) := by
        simp [Finset.insert_subset_iff]
      simp_rw [hpair]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      symm
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi, ← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [hi, hj]
      · rw [if_neg hi]; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hsw : (∑ i : Fin n, ∑ S ∈ ℱ, ∑ j : Fin n,
          if ({i, j} : Finset (Fin n)) ⊆ S then (if i < j then Real.log (distanceSq z i j) else 0) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ S ∈ ℱ,
          if ({i, j} : Finset (Fin n)) ⊆ S then (if i < j then Real.log (distanceSq z i j) else 0) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsw]
    unfold pairSum
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i < j
    · simp only [if_pos hlt]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_superset,
        Finset.card_pair (ne_of_lt hlt), if_pos hm2]
    · simp [hlt]
  -- Simplify RHS and divide by choose(n-2, m-2)
  have hch2_pos : (0 : ℝ) < (((n - 2).choose (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m - 2 ≤ n - 2 by omega)
  have hratio : (n.choose m : ℝ) / (((n - 2).choose (m - 2) : ℕ) : ℝ) =
      (pairCount n : ℝ) / (pairCount m : ℝ) := by
    rw [pairCount_formula, pairCount_formula]
    have hnat : n * (n - 1) * (n - 2).choose (m - 2) = m * (m - 1) * n.choose m := by
      have h1 : n * (n - 1).choose (m - 1) = m * n.choose m := by
        have := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
        rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at this; linarith
      have h2 : (n - 1) * (n - 2).choose (m - 2) = (m - 1) * (n - 1).choose (m - 1) := by
        have := Nat.add_one_mul_choose_eq (n - 2) (m - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show m - 2 + 1 = m - 1 by omega] at this; linarith
      calc n * (n - 1) * (n - 2).choose (m - 2) = n * ((n - 1) * (n - 2).choose (m - 2)) := by ring
        _ = (m - 1) * (n * (n - 1).choose (m - 1)) := by rw [h2]; ring
        _ = m * (m - 1) * n.choose m := by rw [h1]; ring
    have hcast : (n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose (m - 2) : ℕ) : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) * (n.choose m : ℝ) := by
      have h' : ((n * (n - 1) * (n - 2).choose (m - 2) : ℕ) : ℝ) =
          ((m * (m - 1) * n.choose m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ m by omega)] at h'
      exact h'
    have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hch2_pos.ne', hm0.ne', hm1']
    linarith
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_ineq
  have hℱ_c : (ℱ.card : ℝ) = (n.choose m : ℝ) := by simp [ℱ, Finset.card_powersetCard]
  rw [hℱ_c] at hsum_ineq
  have hdiv := (le_div_iff₀' hch2_pos).mpr hsum_ineq
  have hrew : ((n.choose m : ℝ) * Real.log (mordellMax m) +
      (pairCount m : ℝ) * ((∑ S ∈ ℱ, Real.log (subsetMass z S)) - (n.choose m : ℝ) * Real.log m)) /
      (((n - 2).choose (m - 2) : ℕ) : ℝ) =
      ((n.choose m : ℝ) / (((n - 2).choose (m - 2) : ℕ) : ℝ)) * Real.log (mordellMax m) +
        (pairCount m : ℝ) * ((n.choose m : ℝ) / (((n - 2).choose (m - 2) : ℕ) : ℝ)) *
          ((∑ S ∈ ℱ, Real.log (subsetMass z S)) / (n.choose m : ℝ) - Real.log m) := by
    field_simp [hch2_pos.ne', hch_pos.ne']
  rw [hrew, hratio] at hdiv
  have hcancel : (pairCount m : ℝ) * ((pairCount n : ℝ) / (pairCount m : ℝ)) = (pairCount n : ℝ) :=
    mul_div_cancel₀ _ hNm_pos.ne'
  rw [hcancel] at hdiv
  exact hdiv

/-- **Ordinary Cross-Cardinality Monotonicity**: `D_n ≤ D_m` for all `2 ≤ m < n`. -/
theorem normalizedMax_le {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n) :
    normalizedMax n ≤ normalizedMax m := by
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz⟩ := exists_maximizer_at_mass hn0 (Nat.cast_nonneg n)
  have hstat := stationary_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hmult : (((pairCount n : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [pairCount_formula]
    have hpos : (0 : ℝ) < ((n : ℝ) * ((n : ℝ) - 1) / 2) / (n : ℝ) := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    exact_mod_cast hpos.ne'
  have hc := centered_of_stationary hmult hstat
  have hlog := log_mordellMax_le_subset_log_avg hm2 hmn hz
  let ℱ := (Finset.univ : Finset (Fin n)).powersetCard m
  let μ := (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hμ_pos : 0 < μ := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    dsimp only [μ]; positivity
  have hmean : subsetMassMean z m = μ := subsetMassMean_eq hm2 (by omega) hc hz.1
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (show m ≤ n by omega)
  have hℱ_c : (ℱ.card : ℝ) = (n.choose m : ℝ) := by simp [ℱ, Finset.card_powersetCard]
  have hinj := injective_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hlog_avg : (∑ S ∈ ℱ, Real.log (subsetMass z S)) / (n.choose m : ℝ) ≤ Real.log μ := by
    have hpt (S : Finset (Fin n)) (hS : S ∈ ℱ) :
        Real.log (subsetMass z S) ≤ Real.log μ + (subsetMass z S - μ) / μ := by
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hQpos : 0 < subsetMass z S := subsetMass_pos_of_injective hinj (by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hQpos hμ_pos)
      rw [Real.log_div hQpos.ne' hμ_pos.ne'] at h1
      have h2 : subsetMass z S / μ - 1 = (subsetMass z S - μ) / μ := by field_simp [hμ_pos.ne']
      linarith
    have hsum := Finset.sum_le_sum hpt
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c,
      div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c] at hsum
    have hsumQ : (∑ S ∈ ℱ, subsetMass z S) = (n.choose m : ℝ) * μ := by
      rw [← hmean]; unfold subsetMassMean; dsimp only [ℱ]; field_simp [hch_pos.ne']
    rw [hsumQ, sub_self, zero_mul, add_zero] at hsum
    exact (div_le_iff₀ hch_pos).mpr (by linarith)
  have hNn_pos : (0 : ℝ) < (pairCount n : ℝ) := by
    rw [pairCount_formula]; nlinarith
  have hNm_pos : (0 : ℝ) < (pairCount m : ℝ) := by
    rw [pairCount_formula]; nlinarith
  have hlog_ineq : Real.log (mordellMax n) / (pairCount n : ℝ) ≤
      Real.log (mordellMax m) / (pairCount m : ℝ) + Real.log μ - Real.log m := by
    have hcomb : Real.log (mordellMax n) ≤
        (pairCount n : ℝ) / (pairCount m : ℝ) * Real.log (mordellMax m) +
          (pairCount n : ℝ) * (Real.log μ - Real.log m) := by
      nlinarith
    have heqr : (Real.log (mordellMax m) / (pairCount m : ℝ) + Real.log μ - Real.log m) * (pairCount n : ℝ) =
        (pairCount n : ℝ) / (pairCount m : ℝ) * Real.log (mordellMax m) +
          (pairCount n : ℝ) * (Real.log μ - Real.log m) := by ring
    exact (div_le_iff₀ hNn_pos).mpr (by linarith)
  have hDn_pos : 0 < normalizedMax n := by
    unfold normalizedMax
    exact mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (mordellMax_pos (by omega)) _)
  have hDm_pos : 0 < normalizedMax m := by
    unfold normalizedMax
    exact mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (mordellMax_pos (by omega)) _)
  rw [← Real.log_le_log_iff hDn_pos hDm_pos]
  have hlogD (k : ℕ) (hk : 2 ≤ k) :
      Real.log (normalizedMax k) = Real.log (((k : ℝ) - 1) / (k : ℝ)) +
        Real.log (mordellMax k) / (pairCount k : ℝ) := by
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hMpos := mordellMax_pos (by omega : 1 < k)
    unfold normalizedMax
    rw [Real.log_mul (div_pos (by linarith) (by linarith)).ne' (Real.rpow_pos_of_pos hMpos _).ne',
      Real.log_rpow hMpos]
    ring
  rw [hlogD n (by omega), hlogD m hm2]
  have hμ_div : Real.log μ - Real.log m =
      Real.log (((m : ℝ) - 1) / (m : ℝ)) - Real.log (((n : ℝ) - 1) / (n : ℝ)) := by
    have hm0 : (0 : ℝ) < m := by linarith
    have hn0' : (0 : ℝ) < n := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    dsimp only [μ]
    rw [Real.log_div (mul_pos hn0' hm1).ne' hn1.ne', Real.log_mul hn0'.ne' hm1.ne',
      Real.log_div hm1.ne' hm0.ne', Real.log_div hn1.ne' hn0'.ne']
    ring
  linarith

/-- Elementary planar Gram-determinant impossibility: no 4 points in `ℂ` can be
    pairwise equidistant at any positive squared distance `d > 0`. -/
theorem not_four_equidistant_complex {z : Fin 4 → ℂ} {d : ℝ} (hd : 0 < d)
    (heq : ∀ i j : Fin 4, i ≠ j → Complex.normSq (z i - z j) = d) : False := by
  let x1 := (z 1 - z 0).re; let y1 := (z 1 - z 0).im
  let x2 := (z 2 - z 0).re; let y2 := (z 2 - z 0).im
  let x3 := (z 3 - z 0).re; let y3 := (z 3 - z 0).im
  have h1 : x1 ^ 2 + y1 ^ 2 = d := by
    have := heq 1 0 (by decide); simp only [Complex.normSq_apply] at this; nlinarith
  have h2 : x2 ^ 2 + y2 ^ 2 = d := by
    have := heq 2 0 (by decide); simp only [Complex.normSq_apply] at this; nlinarith
  have h3 : x3 ^ 2 + y3 ^ 2 = d := by
    have := heq 3 0 (by decide); simp only [Complex.normSq_apply] at this; nlinarith
  have h12 : 2 * (x1 * x2 + y1 * y2) = d := by
    have h := heq 1 2 (by decide)
    have hsub : z 1 - z 2 = (z 1 - z 0) - (z 2 - z 0) := by ring
    rw [hsub, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    nlinarith
  have h23 : 2 * (x2 * x3 + y2 * y3) = d := by
    have h := heq 2 3 (by decide)
    have hsub : z 2 - z 3 = (z 2 - z 0) - (z 3 - z 0) := by ring
    rw [hsub, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    nlinarith
  have h31 : 2 * (x3 * x1 + y3 * y1) = d := by
    have h := heq 3 1 (by decide)
    have hsub : z 3 - z 1 = (z 3 - z 0) - (z 1 - z 0) := by ring
    rw [hsub, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    nlinarith
  have hgram_det :
      (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) * (x3 ^ 2 + y3 ^ 2) +
        2 * (x1 * x2 + y1 * y2) * (x2 * x3 + y2 * y3) * (x3 * x1 + y3 * y1) -
        (x1 ^ 2 + y1 ^ 2) * (x2 * x3 + y2 * y3) ^ 2 -
        (x2 ^ 2 + y2 ^ 2) * (x3 * x1 + y3 * y1) ^ 2 -
        (x3 ^ 2 + y3 ^ 2) * (x1 * x2 + y1 * y2) ^ 2 = 0 := by ring
  have h12' : x1 * x2 + y1 * y2 = d / 2 := by linarith
  have h23' : x2 * x3 + y2 * y3 = d / 2 := by linarith
  have h31' : x3 * x1 + y3 * y1 = d / 2 := by linarith
  rw [h1, h2, h3, h12', h23', h31'] at hgram_det
  have hd3 : d ^ 3 = 0 := by linarith [hgram_det]
  nlinarith [pow_pos hd 3]

/-- Helper for `normalizedMax_strict_mono_adj`: if a centered stationary mass-`n` configuration `z`
    has a deletion subset `S = univ.erase i` with `subsetMass z S = μ = n (n - 2) / (n - 1)`
    attaining `mordellMax (n - 1)` after rescaling, then `|z_j - z_i|^2 = 2 n / (n - 1)` for all `j ≠ i`. -/
private lemma deletion_maximizer_equidistant {n : ℕ} (hn4 : 4 ≤ n) {z : Configuration n}
    (hinj : Function.Injective z) (hc : ∑ k : Fin n, z k = 0)
    (hstat' : Stationary ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) z)
    (i j : Fin n) (hij : i ≠ j)
    (hQS : subsetMass z (Finset.univ.erase i) = (n : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1))
    (hsub_eq : (∏ a ∈ Finset.univ.erase i, ∏ b ∈ Finset.univ.erase i, if a < b then distanceSq z a b else 1) =
      mordellMax (n - 1) * (subsetMass z (Finset.univ.erase i) / ((n - 1 : ℕ) : ℝ)) ^ pairCount (n - 1)) :
    Complex.normSq (z j - z i) = 2 * (n : ℝ) / ((n : ℝ) - 1) := by
  let m := n - 1
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    simp only [m, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  let μ := (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; rw [hm_cast]; exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let S := Finset.univ.erase i
  have hcard : S.card = m := by simp [S, m]
  let e : Fin m ≃o S := S.orderIsoOfFin hcard
  let a := subsetMean z S
  let s : ℝ := Real.sqrt ((m : ℝ) / μ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (by rw [hm_cast]; linarith) hμ_pos)
  have hs_sq : s ^ 2 = (m : ℝ) / μ := Real.sq_sqrt (div_nonneg (by rw [hm_cast]; linarith) hμ_pos.le)
  let u : Configuration m := fun k => (s : ℂ) * (z (e k).val - a)
  have hu_mass : mass u = (m : ℝ) := by
    unfold mass
    have hterm (k : Fin m) : Complex.normSq (u k) = s ^ 2 * Complex.normSq (z (e k).val - a) := by
      simp only [u, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : (∑ k : Fin m, Complex.normSq (z (e k).val - a)) = subsetMass z S := by
      unfold subsetMass; rw [← Finset.sum_attach S]
      exact Equiv.sum_comp e.toEquiv (fun x : S => Complex.normSq (z x.val - a))
    have hQS' : subsetMass z S = μ := hQS
    rw [hsum, hQS', hs_sq]; field_simp [hμ_pos.ne']
  have hu_prod : distanceProduct u = mordellMax m := by
    have hdist (k l : Fin m) : distanceSq u k l = s ^ 2 * distanceSq z (e k).val (e l).val := by
      unfold distanceSq u
      rw [← mul_sub, show (z (e k).val - a) - (z (e l).val - a) = z (e k).val - z (e l).val by ring,
        Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have hprod_eq : distanceProduct u =
        (s ^ 2) ^ pairCount m * (∏ x ∈ S, ∏ y ∈ S, if x < y then distanceSq z x y else 1) := by
      have h1 : distanceProduct u =
          ∏ k : Fin m, ∏ l : Fin m, if k < l then s ^ 2 * distanceSq z (e k).val (e l).val else 1 := by
        unfold distanceProduct; refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
        split_ifs <;> simp [hdist]
      rw [h1]
      have hfac : (∏ k : Fin m, ∏ l : Fin m, if k < l then s ^ 2 * distanceSq z (e k).val (e l).val else 1) =
          (∏ k : Fin m, ∏ l : Fin m, if k < l then s ^ 2 else 1) *
          (∏ k : Fin m, ∏ l : Fin m, if k < l then distanceSq z (e k).val (e l).val else 1) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ => by split_ifs <;> ring
      rw [hfac]; congr 1
      · exact prod_ite_lt_const (s ^ 2)
      · have he_lt (k l : Fin m) : k < l ↔ (e k).val < (e l).val := e.lt_iff_lt.symm
        simp_rw [he_lt]
        have h2 : (∏ x ∈ S, ∏ y ∈ S, if x < y then distanceSq z x y else 1) =
            ∏ x ∈ S.attach, ∏ y ∈ S.attach, if x.val < y.val then distanceSq z x.val y.val else 1 := by
          rw [← Finset.prod_attach S]; exact Finset.prod_congr rfl fun x _ => (Finset.prod_attach S _).symm
        rw [h2]
        calc (∏ k : Fin m, ∏ l : Fin m, if (e k).val < (e l).val then distanceSq z (e k).val (e l).val else 1)
            = ∏ k : Fin m, ∏ y : S, if (e k).val < y.val then distanceSq z (e k).val y.val else 1 :=
              Finset.prod_congr rfl fun k _ =>
                Equiv.prod_comp e.toEquiv (fun y : S => if (e k).val < y.val then distanceSq z (e k).val y.val else 1)
          _ = ∏ x : S, ∏ y : S, if x.val < y.val then distanceSq z x.val y.val else 1 :=
              Equiv.prod_comp e.toEquiv (fun x : S => ∏ y : S, if x.val < y.val then distanceSq z x.val y.val else 1)
          _ = ∏ x ∈ S.attach, ∏ y ∈ S.attach, if x.val < y.val then distanceSq z x.val y.val else 1 := by
              rfl
    rw [hprod_eq, hsub_eq, hQS, hs_sq, ← mul_assoc, mul_comm _ (mordellMax m), mul_assoc, ← mul_pow]
    have h1 : (m : ℝ) / μ * (μ / (m : ℝ)) = 1 := by field_simp [hμ_pos.ne', show (m : ℝ) ≠ 0 by rw [hm_cast]; linarith]
    rw [h1, one_pow, mul_one]
  have hu_max : IsMaximizer (m : ℝ) u :=
    ⟨hu_mass, fun w hw => hu_prod ▸ distanceProduct_le_mordellMax hw⟩
  have hu_stat := stationary_of_maximizer (by omega : 1 < m) (by rw [hm_cast]; linarith) hu_max
  have hm_mult : (pairCount m : ℝ) / (m : ℝ) = ((m : ℝ) - 1) / 2 := by
    rw [pairCount_formula]; field_simp [show (m : ℝ) ≠ 0 by rw [hm_cast]; linarith]
  have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let kj : Fin m := e.symm ⟨j, hjS⟩
  have hkj : (e kj).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
  have hstat_u := hu_stat kj
  rw [hm_mult] at hstat_u
  have hforce_u : force u kj = ((s : ℂ)⁻¹) * (∑ l ∈ S, if j = l then (0 : ℂ) else (z j - z l)⁻¹) := by
    unfold force
    have h1 : (∑ l : Fin m, if kj = l then (0 : ℂ) else (u kj - u l)⁻¹) =
        (s : ℂ)⁻¹ * ∑ l : Fin m, if j = (e l).val then (0 : ℂ) else (z j - z (e l).val)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      have hiff : kj = l ↔ j = (e l).val := by
        constructor
        · intro h; subst h; exact hkj.symm
        · intro h; exact e.injective (Subtype.ext (by rw [hkj, h]))
      by_cases hl : kj = l
      · rw [if_pos hl, if_pos (hiff.mp hl), mul_zero]
      · rw [if_neg hl, if_neg (mt hiff.mpr hl)]
        dsimp only [u]; rw [hkj, ← mul_sub, show (z j - a) - (z (e l).val - a) = z j - z (e l).val by ring,
          mul_inv]
    rw [h1]; congr 1
    rw [← Finset.sum_attach S]
    exact Equiv.sum_comp e.toEquiv (fun x : S => if j = x.val then (0 : ℂ) else (z j - z x.val)⁻¹)
  rw [hforce_u] at hstat_u
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
  have hsumS_eq : (∑ l ∈ S, if j = l then (0 : ℂ) else (z j - z l)⁻¹) =
      ((((m : ℝ) - 1) / 2 * s ^ 2 : ℝ) : ℂ) * conj (z j - a) := by
    have hmul := congrArg ((s : ℂ) * ·) hstat_u
    dsimp only at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
    dsimp only [u] at hmul
    rw [hkj, map_mul, Complex.conj_ofReal] at hmul
    rw [hmul]; push_cast; ring
  have ha_val : a = -z i / ((m : ℝ) : ℂ) := by
    have hsumS : ∑ k ∈ S, z k = -z i := by
      have h := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
      linear_combination h + hc
    simp [a, subsetMean, hsumS, hcard]
  have hcoeff : ((m : ℝ) - 1) / 2 * s ^ 2 = ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) := by
    rw [hs_sq]; dsimp only [μ]; rw [hm_cast]
    have hsub2 : ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 := by ring
    rw [hsub2]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
  have hforce_full : force z j = (z j - z i)⁻¹ + ∑ l ∈ S, if j = l then (0 : ℂ) else (z j - z l)⁻¹ := by
    unfold force
    have h := Finset.add_sum_erase Finset.univ (fun l => if j = l then (0 : ℂ) else (z j - z l)⁻¹) (Finset.mem_univ i)
    dsimp only at h
    rw [if_neg hij.symm] at h
    exact h.symm
  have hstat_j := hstat' j
  rw [hforce_full, hsumS_eq, hcoeff] at hstat_j
  have hinv_eq : (z j - z i)⁻¹ = (((((n : ℝ) - 1) / (2 * (n : ℝ)) : ℝ)) : ℂ) * conj (z j - z i) := by
    have hconj_a : conj a = -conj (z i) / (((n : ℝ) - 1 : ℝ) : ℂ) := by
      rw [ha_val, map_div₀, map_neg, Complex.conj_ofReal, hm_cast]
    rw [map_sub, hconj_a] at hstat_j
    have hne_n : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_n1 : (n : ℂ) - 1 ≠ 0 := by
      have : (((n : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (n : ℝ) - 1 ≠ 0 by linarith)
      simpa using this
    have hdiff : (z j - z i)⁻¹ = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) * conj (z j) -
        ((((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) * (conj (z j) - -conj (z i) / (((n : ℝ) - 1 : ℝ) : ℂ)) := by
      linear_combination hstat_j
    rw [hdiff, map_sub]
    push_cast
    field_simp [hne_n, hne_n1]
    ring
  have hmul_eq := congrArg ((z j - z i) * ·) hinv_eq
  dsimp only at hmul_eq
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hinj.ne hij.symm)), mul_comm (z j - z i), mul_assoc,
    mul_comm (conj (z j - z i)), Complex.mul_conj] at hmul_eq
  have hre := congrArg Complex.re hmul_eq
  simp only [Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith] at hre ⊢
  linarith

/-- Helper for `normalizedMax_strict_mono_adj`: equality in the deletion log comparison forces
    every `(n-1)`-subset to attain exact equality in `subset_product_le_mordellMax`. -/
private lemma deletion_sub_eq_all {n : ℕ} (hn4 : 4 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (hinj : Function.Injective z)
    (hlog_eq_top : Real.log (mordellMax n) =
      (pairCount n : ℝ) / (pairCount (n - 1) : ℝ) * Real.log (mordellMax (n - 1)) +
        (pairCount n : ℝ) * (Real.log ((n : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1)) - Real.log ((n - 1 : ℕ) : ℝ)))
    (hQ_all_eq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1),
      subsetMass z S = (n : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1)) :
    ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1),
      (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) =
        mordellMax (n - 1) * (subsetMass z S / ((n - 1 : ℕ) : ℝ)) ^ pairCount (n - 1) := by
  let m := n - 1
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    simp only [m, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  let μ := (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; rw [hm_cast]; exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let ℱ := (Finset.univ : Finset (Fin n)).powersetCard m
  have hch : n.choose m = n := by
    dsimp only [m]; rw [← Nat.choose_symm (by omega), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
  have hℱ_c : (ℱ.card : ℝ) = (n : ℝ) := by simp [ℱ, Finset.card_powersetCard, hch]
  have hM_m_pos : 0 < mordellMax m := mordellMax_pos (by omega)
  have hlog_prod (S : Finset (Fin n)) :
      Real.log (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) =
        ∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0 := by
    rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by
      split_ifs with hlt
      · exact (distanceSq_pos hinj (ne_of_lt hlt)).ne'
      · exact one_ne_zero)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_prod (fun j _ => by
      split_ifs with hlt
      · exact (distanceSq_pos hinj (ne_of_lt hlt)).ne'
      · exact one_ne_zero)]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hprod_pos (S : Finset (Fin n)) :
      0 < ∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1 :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
      split_ifs with hlt
      · exact distanceSq_pos hinj (ne_of_lt hlt)
      · exact zero_lt_one
  have hdef_nn (S : Finset (Fin n)) (hS : S ∈ ℱ) :
      0 ≤ Real.log (mordellMax m) + (pairCount m : ℝ) * (Real.log (subsetMass z S) - Real.log m) -
        (∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0) := by
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hQpos : 0 < subsetMass z S := by rw [hQ_all_eq S hS]; exact hμ_pos
    have hle' := Real.log_le_log (hprod_pos S) (subset_product_le_mordellMax (by omega) hinj hcard)
    rw [hlog_prod S, Real.log_mul hM_m_pos.ne' (pow_pos (div_pos hQpos (by rw [hm_cast]; linarith)) _).ne',
      Real.log_pow, Real.log_div hQpos.ne' (by rw [hm_cast]; linarith)] at hle'
    linarith only [hle']
  have hsum_def : (∑ S ∈ ℱ,
      (Real.log (mordellMax m) + (pairCount m : ℝ) * (Real.log (subsetMass z S) - Real.log m) -
        (∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c]
    have hsumL : (∑ S ∈ ℱ, Real.log (subsetMass z S)) = (n : ℝ) * Real.log μ := by
      have hconst : (∑ S ∈ ℱ, Real.log (subsetMass z S)) = ∑ _ ∈ ℱ, Real.log μ :=
        Finset.sum_congr rfl fun S hS => by rw [hQ_all_eq S hS]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hℱ_c]
    have hlhs_sum : (∑ S ∈ ℱ, ∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0) =
        (((n - 2).choose (m - 2) : ℕ) : ℝ) * Real.log (mordellMax n) := by
      rw [← mordellMax_eq hz, log_distanceProduct hinj]
      have h1 (S : Finset (Fin n)) :
          (∑ i ∈ S, ∑ j ∈ S, if i < j then Real.log (distanceSq z i j) else 0) =
            ∑ i : Fin n, ∑ j : Fin n,
              if ({i, j} : Finset (Fin n)) ⊆ S then
                (if i < j then Real.log (distanceSq z i j) else 0) else 0 := by
        have hpair (i j : Fin n) : (({i, j} : Finset (Fin n)) ⊆ S) ↔ (i ∈ S ∧ j ∈ S) := by
          simp [Finset.insert_subset_iff]
        simp_rw [hpair]
        have hsum_mem (f : Fin n → ℝ) : (∑ x ∈ S, f x) = ∑ x : Fin n, if x ∈ S then f x else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_mem]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S
        · rw [if_pos hi, hsum_mem]
          exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [hi, hj]
        · rw [if_neg hi]; exact (Finset.sum_eq_zero fun j _ => by simp [hi]).symm
      simp_rw [h1]; rw [Finset.sum_comm]
      have hsw : (∑ i : Fin n, ∑ S ∈ ℱ, ∑ j : Fin n,
            if ({i, j} : Finset (Fin n)) ⊆ S then (if i < j then Real.log (distanceSq z i j) else 0) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ S ∈ ℱ,
            if ({i, j} : Finset (Fin n)) ⊆ S then (if i < j then Real.log (distanceSq z i j) else 0) else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hsw]; unfold pairSum
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i < j
      · simp only [if_pos hlt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_superset,
          Finset.card_pair (ne_of_lt hlt), if_pos (show 2 ≤ m by omega)]
      · simp [hlt]
    have hch2 : (n - 2).choose (m - 2) = n - 2 := by
      dsimp only [m]; rw [show n - 1 - 2 = n - 3 by omega, ← Nat.choose_symm (by omega),
        show n - 2 - (n - 3) = 1 by omega, Nat.choose_one_right]
    rw [hsumL, hlhs_sum, hch2, Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat, hlog_eq_top]
    dsimp only [μ, m]
    rw [pairCount_formula, pairCount_formula, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have hsub2 : ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 := by ring
    rw [hsub2]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
      show (n : ℝ) - 2 ≠ 0 by linarith]
    ring
  intro S hS
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hdef_nn).mp hsum_def S hS
  have hQpos : 0 < subsetMass z S := by rw [hQ_all_eq S hS]; exact hμ_pos
  have hrhs_pos : 0 < mordellMax m * (subsetMass z S / (m : ℝ)) ^ pairCount m :=
    mul_pos hM_m_pos (pow_pos (div_pos hQpos (by rw [hm_cast]; linarith)) _)
  apply Real.log_injOn_pos (hprod_pos S) hrhs_pos
  rw [hlog_prod S, Real.log_mul hM_m_pos.ne' (pow_pos (div_pos hQpos (by rw [hm_cast]; linarith)) _).ne',
    Real.log_pow, Real.log_div hQpos.ne' (by rw [hm_cast]; linarith)]
  linarith only [h0]

/-- **Strict Adjacent Monotonicity**: `D_n < D_{n-1}` for EVERY `n ≥ 4`.
    Proof: equality forces every deletion subset to attain `M_{n-1}` and every `|z_i|^2 = 1`;
    subtracting the `(n-1)`-point and `n`-point stationarity equations forces all pairwise
    squared distances to equal `2 n / (n - 1)`, contradicting `not_four_equidistant_complex`. -/
theorem normalizedMax_strict_mono_adj {n : ℕ} (hn4 : 4 ≤ n) :
    normalizedMax n < normalizedMax (n - 1) := by
  have hle := normalizedMax_le (n := n) (m := n - 1) (by omega) (by omega)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hn0 : 0 < n := by omega
  have hm_eq : n - 1 + 1 = n := by omega
  obtain ⟨z, hz⟩ := exists_maximizer_at_mass hn0 (Nat.cast_nonneg n)
  have hinj := injective_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hstat := stationary_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hmult_val : (pairCount n : ℝ) / (n : ℝ) = ((n : ℝ) - 1) / 2 := by
    rw [pairCount_formula]; field_simp [show (n : ℝ) ≠ 0 by linarith]
  have hstat' : Stationary ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) z := by
    simpa [hmult_val] using hstat
  have hc : ∑ i : Fin n, z i = 0 := centered_of_stationary
    (by exact_mod_cast (show ((n : ℝ) - 1) / 2 ≠ 0 by linarith)) hstat'
  -- Equality in D_n = D_{n-1} forces equality in the deletion log comparison
  let m := n - 1
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    simp only [m, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  let μ := (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; rw [hm_cast]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let ℱ := (Finset.univ : Finset (Fin n)).powersetCard m
  have hch : n.choose m = n := by
    dsimp only [m]; rw [← Nat.choose_symm (by omega), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
  have hℱ_c : (ℱ.card : ℝ) = (n : ℝ) := by simp [ℱ, Finset.card_powersetCard, hch]
  have hmean : subsetMassMean z m = μ := subsetMassMean_eq (by omega) (by omega) hc hz.1
  -- Show log M_n = (N_n / N_m) * log M_m + N_n * (log μ - log m) from D_n = D_m
  have hNn_pos : (0 : ℝ) < (pairCount n : ℝ) := by rw [pairCount_formula]; nlinarith
  have hNm_pos : (0 : ℝ) < (pairCount m : ℝ) := by rw [pairCount_formula, hm_cast]; nlinarith
  have hlog_eq_top : Real.log (mordellMax n) =
      (pairCount n : ℝ) / (pairCount m : ℝ) * Real.log (mordellMax m) +
        (pairCount n : ℝ) * (Real.log μ - Real.log m) := by
    have hDn_pos : 0 < normalizedMax n := by
      unfold normalizedMax; exact mul_pos (div_pos (by linarith) (by linarith))
        (Real.rpow_pos_of_pos (mordellMax_pos (by omega)) _)
    have hDm_pos : 0 < normalizedMax m := by
      unfold normalizedMax; rw [hm_cast]; exact mul_pos (div_pos (by linarith) (by linarith))
        (Real.rpow_pos_of_pos (mordellMax_pos (by omega)) _)
    have hlogD (k : ℕ) (hk : 2 ≤ k) :
        Real.log (normalizedMax k) = Real.log (((k : ℝ) - 1) / (k : ℝ)) +
          Real.log (mordellMax k) / (pairCount k : ℝ) := by
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hMpos := mordellMax_pos (by omega : 1 < k)
      unfold normalizedMax
      rw [Real.log_mul (div_pos (by linarith) (by linarith)).ne' (Real.rpow_pos_of_pos hMpos _).ne',
        Real.log_rpow hMpos]; ring
    have hle_eq := congrArg Real.log heq
    rw [hlogD n (by omega), hlogD m (by omega)] at hle_eq
    have hμ_div : Real.log μ - Real.log m =
        Real.log (((m : ℝ) - 1) / (m : ℝ)) - Real.log (((n : ℝ) - 1) / (n : ℝ)) := by
      dsimp only [μ]
      rw [Real.log_div (mul_pos (by linarith : (0 : ℝ) < n) (by rw [hm_cast]; linarith : (0 : ℝ) < (m : ℝ) - 1)).ne' (by linarith),
        Real.log_mul (by linarith) (by rw [hm_cast]; linarith),
        Real.log_div (by rw [hm_cast]; linarith) (by rw [hm_cast]; linarith),
        Real.log_div (by linarith) (by linarith)]; ring
    have hstep : Real.log (mordellMax n) / (pairCount n : ℝ) =
        Real.log (mordellMax m) / (pairCount m : ℝ) + (Real.log μ - Real.log m) := by linarith
    field_simp [hNn_pos.ne'] at hstep ⊢
    linarith
  -- Step A: All deletion subset masses equal μ (from strict concavity of log), hence |z_i|^2 = 1
  have hlog_avg_eq : (∑ S ∈ ℱ, Real.log (subsetMass z S)) / (n : ℝ) = Real.log μ := by
    have hge := log_mordellMax_le_subset_log_avg (n := n) (m := m) (by omega) (by omega) hz
    rw [hch, hlog_eq_top] at hge
    have hle' : (∑ S ∈ ℱ, Real.log (subsetMass z S)) / (n : ℝ) ≤ Real.log μ := by
      have hpt (S : Finset (Fin n)) (hS : S ∈ ℱ) :
          Real.log (subsetMass z S) ≤ Real.log μ + (subsetMass z S - μ) / μ := by
        have hcard := (Finset.mem_powersetCard.mp hS).2
        have hQpos : 0 < subsetMass z S := subsetMass_pos_of_injective hinj (by dsimp only [m] at hcard; omega)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hQpos hμ_pos)
        rw [Real.log_div hQpos.ne' hμ_pos.ne'] at h1
        have h2 : subsetMass z S / μ - 1 = (subsetMass z S - μ) / μ := by field_simp [hμ_pos.ne']
        linarith
      have hsum := Finset.sum_le_sum hpt
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c,
        div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c] at hsum
      have hsumQ : (∑ S ∈ ℱ, subsetMass z S) = (n : ℝ) * μ := by
        rw [← hmean]; unfold subsetMassMean; dsimp only [ℱ]; rw [hch]; field_simp [show (n : ℝ) ≠ 0 by linarith]
      rw [hsumQ, sub_self, zero_mul, add_zero] at hsum
      exact (div_le_iff₀ (by linarith : (0 : ℝ) < n)).mpr (by linarith)
    nlinarith
  have hQ_all_eq : ∀ S ∈ ℱ, subsetMass z S = μ := by
    have hnonneg (S : Finset (Fin n)) (hS : S ∈ ℱ) :
        0 ≤ (subsetMass z S - μ) / μ - (Real.log (subsetMass z S) - Real.log μ) := by
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hQpos : 0 < subsetMass z S := subsetMass_pos_of_injective hinj (by dsimp only [m] at hcard; omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hQpos hμ_pos)
      rw [Real.log_div hQpos.ne' hμ_pos.ne'] at h1
      have h2 : subsetMass z S / μ - 1 = (subsetMass z S - μ) / μ := by field_simp [hμ_pos.ne']
      linarith
    have hsum0 : (∑ S ∈ ℱ, ((subsetMass z S - μ) / μ - (Real.log (subsetMass z S) - Real.log μ))) = 0 := by
      simp_rw [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, hℱ_c]
      have hsumQ : (∑ S ∈ ℱ, subsetMass z S) = (n : ℝ) * μ := by
        rw [← hmean]; unfold subsetMassMean; dsimp only [ℱ]; rw [hch]; field_simp [show (n : ℝ) ≠ 0 by linarith]
      have hsumL : (∑ S ∈ ℱ, Real.log (subsetMass z S)) = (n : ℝ) * Real.log μ := by
        have := congrArg (· * (n : ℝ)) hlog_avg_eq
        field_simp [show (n : ℝ) ≠ 0 by linarith] at this; linarith
      rw [hsumQ, hsumL]; ring
    intro S hS
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hQpos : 0 < subsetMass z S := subsetMass_pos_of_injective hinj (by dsimp only [m] at hcard; omega)
    by_contra hne
    have hne1 : subsetMass z S / μ ≠ 1 := fun h => hne ((div_eq_one_iff_eq hμ_pos.ne').mp h)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hQpos hμ_pos) hne1
    rw [Real.log_div hQpos.ne' hμ_pos.ne'] at hlt
    have h2 : subsetMass z S / μ - 1 = (subsetMass z S - μ) / μ := by field_simp [hμ_pos.ne']
    linarith
  -- Step B: Each deletion subset S_i = univ.erase i attains equality in subset_product_le_mordellMax
  have hsub_eq_all : ∀ S ∈ ℱ,
      (∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1) =
        mordellMax m * (subsetMass z S / (m : ℝ)) ^ (pairCount m) :=
    deletion_sub_eq_all hn4 hz hinj hlog_eq_top hQ_all_eq
  -- Step C: Subtracting the stationary equations of z and S_i = univ.erase i forces |z_j - z_i|^2 = 2n/(n-1)
  have hequidist : ∀ i j : Fin n, i ≠ j → Complex.normSq (z j - z i) = 2 * (n : ℝ) / ((n : ℝ) - 1) := by
    intro i j hij
    have hSmem : Finset.univ.erase i ∈ ℱ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [m]⟩
    exact deletion_maximizer_equidistant hn4 hinj hc hstat' i j hij (hQ_all_eq _ hSmem) (hsub_eq_all _ hSmem)
  -- Extract 4 distinct points and contradict not_four_equidistant_complex
  let w4 : Fin 4 → ℂ := fun k => z ⟨k.val, by omega⟩
  apply not_four_equidistant_complex (z := w4) (d := 2 * (n : ℝ) / ((n : ℝ) - 1))
    (div_pos (by linarith) (by linarith))
  intro a b hab
  have hab' : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val, by omega⟩ :=
    fun h => hab (Fin.ext (congrArg (Fin.val (n := n)) h))
  exact hequidist ⟨b.val, by omega⟩ ⟨a.val, by omega⟩ hab'.symm

/-- **Strict Cross-Cardinality Monotonicity**: `D_n < D_m` for ALL `n ≥ 4` and `2 ≤ m < n`. -/
theorem normalizedMax_strict_mono {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hmn : m < n) :
    normalizedMax n < normalizedMax m := by
  by_cases h1 : m = n - 1
  · subst h1; exact normalizedMax_strict_mono_adj hn4
  · exact lt_of_lt_of_le (normalizedMax_strict_mono_adj hn4) (normalizedMax_le hm2 (by omega))

/-- **Quantitative Variance-Discounted Cross-Cardinality Bound (Standard & Sharp Optimal)**:
    For every `n ≥ 4`, `2 ≤ m ≤ n - 2`, and any upper bound `L > μ = n(m-1)/(n-1)` satisfied
    by every `m`-subset internal second moment of a mass-`n` maximizer `z`:
    1. With our **sharp optimal constant** `sharpLogQuadConst (L / μ)`:
       `log M_n ≤ (N_n / N_m) * log M_m + N_n * log(n(m-1)/(m(n-1))) - N_n * sharpLogQuadConst (L / μ) / μ^2 * Var(Q_S)`,
       and substituting the universal variance floor `v_{n,m}` yields a purely `z`-independent exponential discount.
    2. In particular, using `1 / (2 L / μ) < sharpLogQuadConst (L / μ)` recovers the exact
       `RECURRENCE_PROOF.md` bound `M_n ≤ M_m^{N_n/N_m} * (n(m-1)/(m(n-1)))^{N_n} * exp(-n(n-m)(n-m-1) / (4 m (n-2) L))`. -/
theorem log_mordellMax_sharp_variance_discount {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hm2n : m + 2 ≤ n)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {L : ℝ} (hL_gt : (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1) < L)
    (hL_ub : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, subsetMass z S ≤ L) :
    let μ := (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
    Real.log (mordellMax n) ≤
      (pairCount n : ℝ) / (pairCount m : ℝ) * Real.log (mordellMax m) +
        (pairCount n : ℝ) * Real.log ((n : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) -
        (pairCount n : ℝ) * sharpLogQuadConst (L / μ) / μ ^ 2 * subsetMassVar z m := by
  intro μ
  have hn0 : 0 < n := by omega
  have hinj := injective_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hstat := stationary_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmult : (((pairCount n : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [pairCount_formula]
    exact_mod_cast (div_pos (div_pos (mul_pos (by linarith : (0 : ℝ) < n) (by linarith : (0 : ℝ) < (n : ℝ) - 1)) two_pos) (by linarith : (0 : ℝ) < n)).ne'
  have hc := centered_of_stationary hmult hstat
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hR_gt : 1 < L / μ := (one_lt_div hμ_pos).mpr hL_gt
  let ℱ := (Finset.univ : Finset (Fin n)).powersetCard m
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (show m ≤ n by omega)
  have hℱ_c : (ℱ.card : ℝ) = (n.choose m : ℝ) := by simp [ℱ, Finset.card_powersetCard]
  have hmean : subsetMassMean z m = μ := subsetMassMean_eq hm2 (by omega) hc hz.1
  have hpt (S : Finset (Fin n)) (hS : S ∈ ℱ) :
      Real.log (subsetMass z S) ≤
        Real.log μ + (subsetMass z S - μ) / μ -
          sharpLogQuadConst (L / μ) / μ ^ 2 * (subsetMass z S - μ) ^ 2 := by
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hQpos : 0 < subsetMass z S := subsetMass_pos_of_injective hinj (by omega)
    have h1 := log_le_sub_sq_sharp_interval hR_gt (div_pos hQpos hμ_pos)
      ((div_le_div_iff_of_pos_right hμ_pos).mpr (hL_ub S hS))
    rw [Real.log_div hQpos.ne' hμ_pos.ne'] at h1
    have h2 : subsetMass z S / μ - 1 = (subsetMass z S - μ) / μ := by field_simp [hμ_pos.ne']
    rw [h2] at h1
    have h3 : sharpLogQuadConst (L / μ) * ((subsetMass z S - μ) / μ) ^ 2 =
        sharpLogQuadConst (L / μ) / μ ^ 2 * (subsetMass z S - μ) ^ 2 := by rw [div_pow]; ring
    linarith
  have hsum := Finset.sum_le_sum hpt
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c,
    div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hℱ_c,
    ← Finset.mul_sum] at hsum
  have hsumQ : (∑ S ∈ ℱ, subsetMass z S) = (n.choose m : ℝ) * μ := by
    rw [← hmean]; unfold subsetMassMean; dsimp only [ℱ]; field_simp [hch_pos.ne']
  rw [hsumQ, sub_self, zero_mul, add_zero] at hsum
  have havg : (∑ S ∈ ℱ, Real.log (subsetMass z S)) / (n.choose m : ℝ) ≤
      Real.log μ - sharpLogQuadConst (L / μ) / μ ^ 2 * subsetMassVar z m := by
    unfold subsetMassVar
    rw [hmean]
    have hvar_mul : sharpLogQuadConst (L / μ) / μ ^ 2 *
        ((∑ S ∈ ℱ, (subsetMass z S - μ) ^ 2) / (n.choose m : ℝ)) * (n.choose m : ℝ) =
        sharpLogQuadConst (L / μ) / μ ^ 2 * (∑ S ∈ ℱ, (subsetMass z S - μ) ^ 2) := by
      field_simp [hch_pos.ne']
    have hsum' : (∑ S ∈ ℱ, Real.log (subsetMass z S)) ≤
        (n.choose m : ℝ) * Real.log μ -
          sharpLogQuadConst (L / μ) / μ ^ 2 * (∑ S ∈ ℱ, (subsetMass z S - μ) ^ 2) := by
      simpa only [← div_eq_mul_inv] using hsum
    exact (div_le_iff₀ hch_pos).mpr (by linarith)
  have hbase := log_mordellMax_le_subset_log_avg hm2 (by omega) hz
  have hNn_nn : (0 : ℝ) ≤ (pairCount n : ℝ) := Nat.cast_nonneg _
  have hlog_quot : Real.log μ - Real.log m =
      Real.log ((n : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [← Real.log_div hμ_pos.ne' hm0.ne']
    congr 1; dsimp only [μ]; field_simp [hm0.ne', show (n : ℝ) - 1 ≠ 0 by linarith]
  dsimp only [ℱ] at havg
  have hmul_avg : (pairCount n : ℝ) *
      ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, Real.log (subsetMass z S)) / (n.choose m : ℝ) - Real.log m) ≤
      (pairCount n : ℝ) * (Real.log μ - Real.log m) -
        (pairCount n : ℝ) * sharpLogQuadConst (L / μ) / μ ^ 2 * subsetMassVar z m := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right havg (Real.log m)) hNn_nn
    have hring : (pairCount n : ℝ) * (Real.log μ - sharpLogQuadConst (L / μ) / μ ^ 2 * subsetMassVar z m - Real.log m) =
        (pairCount n : ℝ) * (Real.log μ - Real.log m) -
          (pairCount n : ℝ) * sharpLogQuadConst (L / μ) / μ ^ 2 * subsetMassVar z m := by ring
    linarith [h1, hring]
  rw [hlog_quot] at hmul_avg
  linarith [hbase, hmul_avg]

/-- Concrete valid upper bound `L = min n (min (2 m (n - 1) / n) (n - (n - m)(n - m - 1)/(n - 1)))`
    on every `m`-subset internal second moment of a global mass-`n` maximizer (`n ≥ 4`, `2 ≤ m ≤ n - 2`). -/
theorem maximizer_subsetMass_le_L {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hm2n : m + 2 ≤ n)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard m) :
    subsetMass z S ≤
      min (n : ℝ) (min (2 * (m : ℝ) * ((n : ℝ) - 1) / (n : ℝ))
        ((n : ℝ) - ((n : ℝ) - m) * ((n : ℝ) - m - 1) / ((n : ℝ) - 1))) := by
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hid := subset_mass_identity z hSnon
  have hle_sum : subsetMass z S ≤ ∑ i ∈ S, Complex.normSq (z i) := by
    have hnn : 0 ≤ (S.card : ℝ) * Complex.normSq (subsetMean z S) :=
      mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
    linarith
  have hle_n : subsetMass z S ≤ (n : ℝ) := by
    calc subsetMass z S ≤ ∑ i ∈ S, Complex.normSq (z i) := hle_sum
      _ ≤ ∑ i : Fin n, Complex.normSq (z i) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => Complex.normSq_nonneg (z i)
      _ = (n : ℝ) := hz.1
  have hle_rad : subsetMass z S ≤ 2 * (m : ℝ) * ((n : ℝ) - 1) / (n : ℝ) := by
    have hpt (i : Fin n) : Complex.normSq (z i) ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) := by
      have h := max_normSq_of_maximizer (by omega : 2 < n) hn0 hz i
      have hsimp : 2 * ((n : ℝ) - 1) * (n : ℝ) / (n : ℝ) ^ 2 = 2 * ((n : ℝ) - 1) / (n : ℝ) := by
        field_simp [hn0.ne']
      linarith
    calc subsetMass z S ≤ ∑ i ∈ S, Complex.normSq (z i) := hle_sum
      _ ≤ ∑ _ ∈ S, (2 * ((n : ℝ) - 1) / (n : ℝ)) := Finset.sum_le_sum fun i _ => hpt i
      _ = (m : ℝ) * (2 * ((n : ℝ) - 1) / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 2 * (m : ℝ) * ((n : ℝ) - 1) / (n : ℝ) := by ring
  have hle_comp : subsetMass z S ≤ (n : ℝ) - ((n : ℝ) - m) * ((n : ℝ) - m - 1) / ((n : ℝ) - 1) := by
    have hc_card : Sᶜ.card = n - m := by rw [Finset.card_compl, Fintype.card_fin, hcard]
    have hSc_bound := strict_subset_mass_bound hn0 hz (S := Sᶜ) (by omega) (by omega)
    rw [pairCount_formula, hc_card, Nat.cast_sub (show m ≤ n by omega)] at hSc_bound
    have hSc_non : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hid_c := subset_mass_identity z hSc_non
    have hsplit_norm : (∑ i ∈ S, Complex.normSq (z i)) + (∑ i ∈ Sᶜ, Complex.normSq (z i)) = (n : ℝ) := by
      rw [Finset.sum_add_sum_compl]; exact hz.1
    have hSc_le : subsetMass z Sᶜ ≤ ∑ i ∈ Sᶜ, Complex.normSq (z i) := by
      have hnn : 0 ≤ (Sᶜ.card : ℝ) * Complex.normSq (subsetMean z Sᶜ) :=
        mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
      linarith
    have hSc_ge : ((n : ℝ) - m) * ((n : ℝ) - m - 1) / ((n : ℝ) - 1) < subsetMass z Sᶜ := by
      have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [div_lt_iff₀ hn1]
      have hsimp : ((n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ)) * subsetMass z Sᶜ =
          (((n : ℝ) - 1) / 2) * subsetMass z Sᶜ := by field_simp [hn0.ne']
      rw [hsimp] at hSc_bound
      linarith
    linarith
  exact le_min hle_n (le_min hle_rad hle_comp)

/-- **Closed-Form Variance-Discounted Cross-Cardinality Recurrence** (`RECURRENCE_PROOF.md` §3):
    For ALL `n ≥ 4`, `2 ≤ m ≤ n - 2`, and `L = min(n, 2m(n-1)/n, n - (n-m)(n-m-1)/(n-1))`,
    `M_n ≤ M_m^{N_n / N_m} * (n(m-1)/(m(n-1)))^{N_n} * exp(-n(n-m)(n-m-1) / (4 m (n-2) L))`
    (with strictly better exponent available via `log_mordellMax_sharp_variance_discount`). -/
theorem mordellMax_variance_discounted_bound {n m : ℕ} (hn4 : 4 ≤ n) (hm2 : 2 ≤ m) (hm2n : m + 2 ≤ n) :
    let L := min (n : ℝ) (min (2 * (m : ℝ) * ((n : ℝ) - 1) / (n : ℝ))
      ((n : ℝ) - ((n : ℝ) - m) * ((n : ℝ) - m - 1) / ((n : ℝ) - 1)))
    mordellMax n ≤
      (mordellMax m) ^ ((pairCount n : ℝ) / (pairCount m : ℝ)) *
        ((n : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) ^ (pairCount n) *
        Real.exp (-((n : ℝ) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) / (4 * (m : ℝ) * ((n : ℝ) - 2) * L))) := by
  intro L
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz⟩ := exists_maximizer_at_mass hn0 (Nat.cast_nonneg n)
  have hstat := stationary_of_maximizer (by omega : 1 < n) (by exact_mod_cast hn0) hz
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm2nr : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm2n
  have hmult : (((pairCount n : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [pairCount_formula]
    exact_mod_cast (div_pos (div_pos (mul_pos (by linarith : (0 : ℝ) < n) (by linarith : (0 : ℝ) < (n : ℝ) - 1)) two_pos) (by linarith : (0 : ℝ) < n)).ne'
  have hc := centered_of_stationary hmult hstat
  let μ := (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hL_gt : μ < L := by
    dsimp only [L, μ]
    refine lt_min ?_ (lt_min ?_ ?_)
    · rw [div_lt_iff₀ (by linarith)]; nlinarith
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have h1 : (n : ℝ) ^ 2 * ((m : ℝ) - 1) < 2 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 := by
        -- 2 m (n-1)^2 - n^2 (m-1) = n^2 (m + 1) - 4 m n + 2 m = m (n^2 - 4n + 2) + n^2 > 0
        have : 2 * (m : ℝ) * ((n : ℝ) - 1) ^ 2 - (n : ℝ) ^ 2 * ((m : ℝ) - 1) =
            (m : ℝ) * ((n : ℝ) * ((n : ℝ) - 4) + 2) + (n : ℝ) ^ 2 := by ring
        nlinarith
      nlinarith
    · rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ (by linarith)]
      -- n(n-1) - (n(m-1) + (n-m)(n-m-1)) = (m + 1)(n - m) > 0
      have : (n : ℝ) * ((n : ℝ) - 1) - ((n : ℝ) * ((m : ℝ) - 1) + ((n : ℝ) - m) * ((n : ℝ) - m - 1)) =
          ((m : ℝ) + 1) * ((n : ℝ) - m) := by ring
      nlinarith
  have hL_pos : 0 < L := lt_trans hμ_pos hL_gt
  have hsharp := log_mordellMax_sharp_variance_discount hn4 hm2 hm2n hz hL_gt
    (fun S hS => maximizer_subsetMass_le_L hn4 hm2 hm2n hz hS)
  dsimp only at hsharp
  have hc_gt : 1 / (2 * (L / μ)) < sharpLogQuadConst (L / μ) :=
    sharpLogQuadConst_gt_inv_two_mul ((one_lt_div hμ_pos).mpr hL_gt)
  have hvar_ge := subsetMassVar_ge hn4 hm2 (by omega) hc hz.1
  have hvar_nn : 0 ≤ (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
      ((m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) := by
    have hden : (0 : ℝ) < (m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) :=
      mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (by linarith)
    have hnum : (0 : ℝ) ≤ (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact div_nonneg hnum hden.le
  have hterm_ge : (pairCount n : ℝ) * (1 / (2 * (L / μ))) / μ ^ 2 *
      ((n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
        ((m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) ≤
      (pairCount n : ℝ) * sharpLogQuadConst (L / μ) / μ ^ 2 * subsetMassVar z m := by
    have hNn_nn : (0 : ℝ) ≤ (pairCount n : ℝ) := Nat.cast_nonneg _
    have hc_pos : 0 < sharpLogQuadConst (L / μ) :=
      lt_trans (by positivity) hc_gt
    have h1 : 1 / (2 * (L / μ)) / μ ^ 2 ≤ sharpLogQuadConst (L / μ) / μ ^ 2 :=
      div_le_div_of_nonneg_right hc_gt.le (sq_nonneg μ)
    have h2 : (pairCount n : ℝ) * (1 / (2 * (L / μ))) / μ ^ 2 ≤
        (pairCount n : ℝ) * sharpLogQuadConst (L / μ) / μ ^ 2 := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hNn_nn
    exact mul_le_mul h2 hvar_ge hvar_nn (by positivity)
  have hexp_simp : (pairCount n : ℝ) * (1 / (2 * (L / μ))) / μ ^ 2 *
      ((n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) /
        ((m : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) =
      (n : ℝ) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) / (4 * (m : ℝ) * ((n : ℝ) - 2) * L) := by
    rw [pairCount_formula]; dsimp only [μ]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
      show (n : ℝ) - 2 ≠ 0 by linarith, show (m : ℝ) ≠ 0 by linarith,
      show (m : ℝ) - 1 ≠ 0 by linarith, hL_pos.ne']
    ring
  have hlog_fin : Real.log (mordellMax n) ≤
      (pairCount n : ℝ) / (pairCount m : ℝ) * Real.log (mordellMax m) +
        (pairCount n : ℝ) * Real.log ((n : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) -
        (n : ℝ) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) / (4 * (m : ℝ) * ((n : ℝ) - 2) * L) := by
    dsimp only [μ] at hterm_ge hexp_simp
    linarith only [hsharp, hterm_ge, hexp_simp]
  have hMn_pos : 0 < mordellMax n := mordellMax_pos (by omega)
  have hMm_pos : 0 < mordellMax m := mordellMax_pos (by omega)
  have hq_pos : 0 < (n : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hrhs_pos : 0 < (mordellMax m) ^ ((pairCount n : ℝ) / (pairCount m : ℝ)) *
      ((n : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) ^ pairCount n *
      Real.exp (-((n : ℝ) * ((n : ℝ) - m) * ((n : ℝ) - m - 1) / (4 * (m : ℝ) * ((n : ℝ) - 2) * L))) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hMm_pos _) (pow_pos hq_pos _)) (Real.exp_pos _)
  rw [← Real.log_le_log_iff hMn_pos hrhs_pos]
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos hMm_pos _) (pow_pos hq_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hMm_pos _).ne' (pow_pos hq_pos _).ne',
    Real.log_rpow hMm_pos, Real.log_pow, Real.log_exp]
  linarith

end GeneralNRecurrence
end Mordell
