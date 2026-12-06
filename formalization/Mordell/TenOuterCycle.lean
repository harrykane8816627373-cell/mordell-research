import Mordell.TenWard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Equivalence between the geometric outer cosine classes and the cyclic edge classes
    of the ten-point sharp certificate. -/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Mordell

/-- The normalized inner product (cosine of the angle) between two points in `ℂ`. -/
def pairCosine {n : ℕ} (z : Configuration n) (i j : Fin n) : ℝ :=
  realDot (z i) (z j) / Real.sqrt (Complex.normSq (z i) * Complex.normSq (z j))

/-- The four disjoint cosine classes among the eight outer points of the ten-point certificate:
    classes `0, 1, 2` correspond to cyclic steps `±1, ±2, ±3`, and class `3` to the near-antipodal
    step `4`. -/
def inOuterCosineClass (c : Fin 4) (x : ℝ) : Prop :=
  match c with
  | ⟨0, _⟩ => 59 / 100 < x ∧ x < 39 / 50
  | ⟨1, _⟩ => -(1519 / 5000) < x ∧ x < 271 / 1250
  | ⟨2, _⟩ => -(237121 / 250000) < x ∧ x < -(6903 / 15625)
  | ⟨3, _⟩ => x < -(31 / 32)

/-- The geometric indicator of outer cosine class `c` on a pair of indices. -/
def outerAngleIndicator (z : Configuration 10) (isOuter : Fin 10 → Prop)
    [DecidablePred isOuter] (c : Fin 4) (i j : Fin 10) : ℝ :=
  open Classical in
  if i ≠ j ∧ isOuter i ∧ isOuter j ∧ inOuterCosineClass c (pairCosine z i j) then 1 else 0

/-- The necessary outer cyclic geometry hypotheses from `ten-point-outer-gap` and
    `ten-point-tight-pairing`. -/
structure TenOuterCyclicOrder (z : Configuration 10) (isOuter : Fin 10 → Prop) where
  embed : ZMod 8 ↪ Fin 10
  theta : ℤ → ℝ
  mem_outer : ∀ i : Fin 10, isOuter i ↔ ∃ k : ZMod 8, embed k = i
  nonzero : ∀ k : ZMod 8, z (embed k) ≠ 0
  polar : ∀ m : ℤ,
    z (embed (m : ZMod 8)) =
      (Real.sqrt (Complex.normSq (z (embed (m : ZMod 8)))) : ℂ) *
        Complex.exp ((theta m : ℂ) * Complex.I)
  periodic : ∀ m : ℤ, theta (m + 8) = theta m + 2 * Real.pi
  gap_lower : ∀ m : ℤ, Real.arccos (39 / 50) < theta (m + 1) - theta m
  gap_upper : ∀ m : ℤ, theta (m + 1) - theta m < Real.arccos (59 / 100)
  antipodal_cosine : ∀ k : ZMod 8, pairCosine z (embed k) (embed (k + 4)) < -(31 / 32)

private lemma outerCosineClass_disjoint {c₁ c₂ : Fin 4} {x : ℝ}
    (h₁ : inOuterCosineClass c₁ x) (h₂ : inOuterCosineClass c₂ x) : c₁ = c₂ := by
  fin_cases c₁ <;> fin_cases c₂
  all_goals first | rfl | (simp only [inOuterCosineClass] at h₁ h₂; linarith)

private lemma alpha_pos : 0 < Real.arccos (39 / 50) := by
  rw [← Real.arccos_one]
  exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private lemma alpha_lt_beta : Real.arccos (39 / 50) < Real.arccos (59 / 100) :=
  Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private lemma beta_lt_pi_div_three : Real.arccos (59 / 100) < Real.pi / 3 := by
  have hpi3 : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [← hpi3]
  exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private lemma cos_alpha : Real.cos (Real.arccos (39 / 50)) = 39 / 50 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma cos_beta : Real.cos (Real.arccos (59 / 100)) = 59 / 100 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma cos_two_alpha : Real.cos (2 * Real.arccos (39 / 50)) = 271 / 1250 := by
  rw [Real.cos_two_mul, cos_alpha]
  norm_num

private lemma cos_two_beta : Real.cos (2 * Real.arccos (59 / 100)) = -(1519 / 5000) := by
  rw [Real.cos_two_mul, cos_beta]
  norm_num

private lemma cos_three_alpha : Real.cos (3 * Real.arccos (39 / 50)) = -(6903 / 15625) := by
  rw [Real.cos_three_mul, cos_alpha]
  norm_num

private lemma cos_three_beta : Real.cos (3 * Real.arccos (59 / 100)) = -(237121 / 250000) := by
  rw [Real.cos_three_mul, cos_beta]
  norm_num

private lemma TenOuterCyclicOrder.pairCosine_eq {z : Configuration 10} {isOuter : Fin 10 → Prop}
    (h : TenOuterCyclicOrder z isOuter) (m n : ℤ) :
    pairCosine z (h.embed (m : ZMod 8)) (h.embed (n : ZMod 8)) =
      Real.cos (h.theta n - h.theta m) := by
  let rm := Real.sqrt (Complex.normSq (z (h.embed (m : ZMod 8))))
  let rn := Real.sqrt (Complex.normSq (z (h.embed (n : ZMod 8))))
  have hrm : 0 < rm := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr (h.nonzero _))
  have hrn : 0 < rn := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr (h.nonzero _))
  have hden : Real.sqrt (Complex.normSq (z (h.embed (m : ZMod 8))) *
      Complex.normSq (z (h.embed (n : ZMod 8)))) = rm * rn := by
    rw [Real.sqrt_mul (Complex.normSq_nonneg _)]
  have hconj (θ : ℝ) : conj (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hneg : -(θ : ℂ) * Complex.I = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hneg]
    apply Complex.ext
    · rw [Complex.conj_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.conj_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hdot : realDot (z (h.embed (m : ZMod 8))) (z (h.embed (n : ZMod 8))) =
      rm * rn * Real.cos (h.theta m - h.theta n) := by
    unfold realDot
    rw [h.polar m, h.polar n, map_mul, Complex.conj_ofReal, hconj]
    have hmul : ((rm : ℂ) * Complex.exp ((h.theta m : ℂ) * Complex.I)) *
        ((rn : ℂ) * Complex.exp (-(h.theta n : ℂ) * Complex.I)) =
        ((rm * rn : ℝ) : ℂ) * Complex.exp (((h.theta m - h.theta n : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, sub_mul, neg_mul, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg]
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [pairCosine, hdot, hden, mul_div_cancel_left₀ _ (mul_pos hrm hrn).ne', ← Real.cos_neg, neg_sub]

private lemma TenOuterCyclicOrder.step_angle_bounds {z : Configuration 10} {isOuter : Fin 10 → Prop}
    (h : TenOuterCyclicOrder z isOuter) (m : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.arccos (39 / 50) < h.theta (m + k) - h.theta m ∧
      h.theta (m + k) - h.theta m < (k : ℝ) * Real.arccos (59 / 100) := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr : r = 0
    · subst hr
      simpa using And.intro (h.gap_lower m) (h.gap_upper m)
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨hlo, hhi⟩ := ih hr1
      have hgl := h.gap_lower (m + r)
      have hgu := h.gap_upper (m + r)
      have hcast : m + ((r + 1 : ℕ) : ℤ) = (m + (r : ℤ)) + 1 := by push_cast; ring
      rw [hcast, Nat.cast_succ]
      constructor <;> linarith

private lemma TenOuterCyclicOrder.step_cosine_class {z : Configuration 10} {isOuter : Fin 10 → Prop}
    (h : TenOuterCyclicOrder z isOuter) (x : ZMod 8) (s : ZMod 8) (hs : s ≠ 0) :
    (s = 1 ∨ s = -1 → inOuterCosineClass 0 (pairCosine z (h.embed x) (h.embed (x + s)))) ∧
    (s = 2 ∨ s = -2 → inOuterCosineClass 1 (pairCosine z (h.embed x) (h.embed (x + s)))) ∧
    (s = 3 ∨ s = -3 → inOuterCosineClass 2 (pairCosine z (h.embed x) (h.embed (x + s)))) ∧
    (s = 4 → inOuterCosineClass 3 (pairCosine z (h.embed x) (h.embed (x + s)))) := by
  let m : ℤ := (x.val : ℤ)
  have hm : (m : ZMod 8) = x := by simp [m]
  have hcos_pos (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
      Real.cos ((k : ℝ) * Real.arccos (59 / 100)) <
        pairCosine z (h.embed x) (h.embed (x + (k : ZMod 8))) ∧
      pairCosine z (h.embed x) (h.embed (x + (k : ZMod 8))) <
        Real.cos ((k : ℝ) * Real.arccos (39 / 50)) := by
    have hmn : ((m + (k : ℤ) : ℤ) : ZMod 8) = x + (k : ZMod 8) := by
      push_cast; rw [hm]
    rw [← hmn, ← hm, h.pairCosine_eq m (m + k)]
    obtain ⟨hlo, hhi⟩ := h.step_angle_bounds m k hk1
    have hk_real : (1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk3⟩
    have h0a : 0 ≤ (k : ℝ) * Real.arccos (39 / 50) := by nlinarith [alpha_pos]
    have hbp : (k : ℝ) * Real.arccos (59 / 100) ≤ Real.pi := by nlinarith [beta_lt_pi_div_three]
    have hmem_a : (k : ℝ) * Real.arccos (39 / 50) ∈ Set.Icc 0 Real.pi :=
      ⟨h0a, by nlinarith [alpha_lt_beta, hbp]⟩
    have hmem_b : (k : ℝ) * Real.arccos (59 / 100) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith [alpha_pos, alpha_lt_beta], hbp⟩
    have hmem_d : h.theta (m + k) - h.theta m ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith⟩
    exact ⟨Real.strictAntiOn_cos hmem_d hmem_b hhi, Real.strictAntiOn_cos hmem_a hmem_d hlo⟩
  have hcos_neg (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
      Real.cos ((k : ℝ) * Real.arccos (59 / 100)) <
        pairCosine z (h.embed x) (h.embed (x + -(k : ZMod 8))) ∧
      pairCosine z (h.embed x) (h.embed (x + -(k : ZMod 8))) <
        Real.cos ((k : ℝ) * Real.arccos (39 / 50)) := by
    have hsym : pairCosine z (h.embed x) (h.embed (x + -(k : ZMod 8))) =
        pairCosine z (h.embed (x - (k : ZMod 8))) (h.embed ((x - (k : ZMod 8)) + (k : ZMod 8))) := by
      have harg : (x - (k : ZMod 8)) + (k : ZMod 8) = x := sub_add_cancel x (k : ZMod 8)
      rw [harg, sub_eq_add_neg]
      unfold pairCosine realDot
      have hdot : (z (h.embed x) * conj (z (h.embed (x + -(k : ZMod 8))))).re =
          (z (h.embed (x + -(k : ZMod 8))) * conj (z (h.embed x))).re := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hdot, mul_comm (Complex.normSq (z (h.embed x)))]
    rw [hsym]
    exact by
      let y := x - (k : ZMod 8)
      let my : ℤ := (y.val : ℤ)
      have hmy : (my : ZMod 8) = y := by simp [my]
      have hmn : ((my + (k : ℤ) : ℤ) : ZMod 8) = y + (k : ZMod 8) := by push_cast; rw [hmy]
      change Real.cos ((k : ℝ) * Real.arccos (59 / 100)) <
          pairCosine z (h.embed y) (h.embed (y + (k : ZMod 8))) ∧
        pairCosine z (h.embed y) (h.embed (y + (k : ZMod 8))) <
          Real.cos ((k : ℝ) * Real.arccos (39 / 50))
      rw [← hmn, ← hmy, h.pairCosine_eq my (my + k)]
      obtain ⟨hlo, hhi⟩ := h.step_angle_bounds my k hk1
      have hk_real : (1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk3⟩
      have h0a : 0 ≤ (k : ℝ) * Real.arccos (39 / 50) := by nlinarith [alpha_pos]
      have hbp : (k : ℝ) * Real.arccos (59 / 100) ≤ Real.pi := by nlinarith [beta_lt_pi_div_three]
      have hmem_a : (k : ℝ) * Real.arccos (39 / 50) ∈ Set.Icc 0 Real.pi :=
        ⟨h0a, by nlinarith [alpha_lt_beta, hbp]⟩
      have hmem_b : (k : ℝ) * Real.arccos (59 / 100) ∈ Set.Icc 0 Real.pi :=
        ⟨by nlinarith [alpha_pos, alpha_lt_beta], hbp⟩
      have hmem_d : h.theta (my + k) - h.theta my ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith, by linarith⟩
      exact ⟨Real.strictAntiOn_cos hmem_d hmem_b hhi, Real.strictAntiOn_cos hmem_a hmem_d hlo⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    · simpa [inOuterCosineClass, cos_alpha, cos_beta] using hcos_pos 1 (by decide) (by decide)
    · simpa [inOuterCosineClass, cos_alpha, cos_beta] using hcos_neg 1 (by decide) (by decide)
  · rintro (rfl | rfl)
    · simpa [inOuterCosineClass, cos_two_alpha, cos_two_beta] using hcos_pos 2 (by decide) (by decide)
    · simpa [inOuterCosineClass, cos_two_alpha, cos_two_beta] using hcos_neg 2 (by decide) (by decide)
  · rintro (rfl | rfl)
    · simpa [inOuterCosineClass, cos_three_alpha, cos_three_beta] using hcos_pos 3 (by decide) (by decide)
    · simpa [inOuterCosineClass, cos_three_alpha, cos_three_beta] using hcos_neg 3 (by decide) (by decide)
  · rintro rfl
    exact h.antipodal_cosine x

/-- The step associated to each of the three short-arc outer classes `0, 1, 2`. -/
def outerClassStep (c : Fin 3) : ZMod 8 :=
  match c with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

/-- The geometric cosine-class indicators agree pointwise with the cyclic step indicators
    of `tenOuterStep` on every pair of indices. -/
theorem outerAngleIndicator_eq_cyclicStep {z : Configuration 10} {isOuter : Fin 10 → Prop}
    [DecidablePred isOuter] (h : TenOuterCyclicOrder z isOuter) (i j : Fin 10) :
    (∀ c : Fin 3, outerAngleIndicator z isOuter c.castSucc i j =
      tenOuterStep h.embed (outerClassStep c) i j +
        tenOuterStep h.embed (-(outerClassStep c)) i j) ∧
    outerAngleIndicator z isOuter 3 i j = tenOuterStep h.embed 4 i j := by
  have hnot_outer (hno : ¬ (isOuter i ∧ isOuter j)) :
      ∀ s : ZMod 8, tenOuterStep h.embed s i j = 0 := by
    intro s
    unfold tenOuterStep
    apply Finset.sum_eq_zero
    intro l _
    apply if_neg
    rintro ⟨hi, hj⟩
    exact hno ⟨(h.mem_outer i).mpr ⟨l, hi.symm⟩, (h.mem_outer j).mpr ⟨l + s, hj.symm⟩⟩
  by_cases hcond : i ≠ j ∧ isOuter i ∧ isOuter j
  · obtain ⟨hij, hiO, hjO⟩ := hcond
    obtain ⟨x, rfl⟩ := (h.mem_outer i).mp hiO
    obtain ⟨y, rfl⟩ := (h.mem_outer j).mp hjO
    obtain ⟨s, rfl⟩ : ∃ s : ZMod 8, y = x + s := ⟨y - x, by ring⟩
    have hs0 : s ≠ 0 := by
      intro h0
      apply hij
      rw [h0, add_zero]
    obtain ⟨h1, h2, h3, h4⟩ := h.step_cosine_class x s hs0
    have hclass : ∃ c : Fin 4, inOuterCosineClass c (pairCosine z (h.embed x) (h.embed (x + s))) ∧
        ((c = 0 ↔ s = 1 ∨ s = -1) ∧ (c = 1 ↔ s = 2 ∨ s = -2) ∧
         (c = 2 ↔ s = 3 ∨ s = -3) ∧ (c = 3 ↔ s = 4)) := by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = -3 ∨ s = -2 ∨ s = -1 :=
        (by decide : ∀ t : ZMod 8, t ≠ 0 →
          t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = -3 ∨ t = -2 ∨ t = -1) s hs0
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, h1 (Or.inl rfl), by decide⟩
      · exact ⟨1, h2 (Or.inl rfl), by decide⟩
      · exact ⟨2, h3 (Or.inl rfl), by decide⟩
      · exact ⟨3, h4 rfl, by decide⟩
      · exact ⟨2, h3 (Or.inr rfl), by decide⟩
      · exact ⟨1, h2 (Or.inr rfl), by decide⟩
      · exact ⟨0, h1 (Or.inr rfl), by decide⟩
    obtain ⟨c₀, hc₀, hiff⟩ := hclass
    have hind (c : Fin 4) :
        outerAngleIndicator z isOuter c (h.embed x) (h.embed (x + s)) =
          if c = c₀ then 1 else 0 := by
      unfold outerAngleIndicator
      by_cases he : c = c₀
      · subst he
        simp only [hij, hiO, hjO, hc₀, ne_eq, not_false_eq_true, and_self, ite_true]
      · have hn : ¬ inOuterCosineClass c (pairCosine z (h.embed x) (h.embed (x + s))) :=
          fun h' => he (outerCosineClass_disjoint h' hc₀)
        simp only [hn, and_false, ite_false, if_neg he]
    constructor
    · intro c
      rw [hind, tenOuterStep_on_cycle, tenOuterStep_on_cycle]
      fin_cases c
      · change (if (0 : Fin 4) = c₀ then (1 : ℝ) else 0) =
          (if x + s = x + 1 then 1 else 0) + (if x + s = x + -1 then 1 else 0)
        have he1 : x + s = x + 1 ↔ s = 1 := add_right_inj x
        have he2 : x + s = x + -1 ↔ s = -1 := add_right_inj x
        simp only [he1, he2]
        by_cases hs1 : s = 1
        · have hne : (1 : ZMod 8) ≠ -1 := by decide
          have hc : c₀ = 0 := hiff.1.mpr (Or.inl hs1)
          simp [hs1, hne, hc]
        · by_cases hsm1 : s = -1
          · have hne : (-1 : ZMod 8) ≠ 1 := by decide
            have hc : c₀ = 0 := hiff.1.mpr (Or.inr hsm1)
            simp [hsm1, hne, hc]
          · have hc : (0 : Fin 4) ≠ c₀ := fun he => (hiff.1.mp he.symm).elim hs1 hsm1
            simp [hs1, hsm1, hc]
      · change (if (1 : Fin 4) = c₀ then (1 : ℝ) else 0) =
          (if x + s = x + 2 then 1 else 0) + (if x + s = x + -2 then 1 else 0)
        have he1 : x + s = x + 2 ↔ s = 2 := add_right_inj x
        have he2 : x + s = x + -2 ↔ s = -2 := add_right_inj x
        simp only [he1, he2]
        by_cases hs2 : s = 2
        · have hne : (2 : ZMod 8) ≠ -2 := by decide
          have hc : c₀ = 1 := hiff.2.1.mpr (Or.inl hs2)
          simp [hs2, hne, hc]
        · by_cases hsm2 : s = -2
          · have hne : (-2 : ZMod 8) ≠ 2 := by decide
            have hc : c₀ = 1 := hiff.2.1.mpr (Or.inr hsm2)
            simp [hsm2, hne, hc]
          · have hc : (1 : Fin 4) ≠ c₀ := fun he => (hiff.2.1.mp he.symm).elim hs2 hsm2
            simp [hs2, hsm2, hc]
      · change (if (2 : Fin 4) = c₀ then (1 : ℝ) else 0) =
          (if x + s = x + 3 then 1 else 0) + (if x + s = x + -3 then 1 else 0)
        have he1 : x + s = x + 3 ↔ s = 3 := add_right_inj x
        have he2 : x + s = x + -3 ↔ s = -3 := add_right_inj x
        simp only [he1, he2]
        by_cases hs3 : s = 3
        · have hne : (3 : ZMod 8) ≠ -3 := by decide
          have hc : c₀ = 2 := hiff.2.2.1.mpr (Or.inl hs3)
          simp [hs3, hne, hc]
        · by_cases hsm3 : s = -3
          · have hne : (-3 : ZMod 8) ≠ 3 := by decide
            have hc : c₀ = 2 := hiff.2.2.1.mpr (Or.inr hsm3)
            simp [hsm3, hne, hc]
          · have hc : (2 : Fin 4) ≠ c₀ := fun he => (hiff.2.2.1.mp he.symm).elim hs3 hsm3
            simp [hs3, hsm3, hc]
    · rw [hind, tenOuterStep_on_cycle]
      have he4 : x + s = x + 4 ↔ s = 4 := add_right_inj x
      simp only [he4]
      by_cases hs4 : s = 4
      · have hc : c₀ = 3 := hiff.2.2.2.mpr hs4
        simp [hs4, hc]
      · have hc : (3 : Fin 4) ≠ c₀ := fun he => hs4 (hiff.2.2.2.mp he.symm)
        simp [hs4, hc]
  · have hzero_ind (c : Fin 4) : outerAngleIndicator z isOuter c i j = 0 := by
      unfold outerAngleIndicator
      apply if_neg
      intro ⟨h1, h2, h3, _⟩
      exact hcond ⟨h1, h2, h3⟩
    have hzero_step (s : ZMod 8) (hs : s ≠ 0) : tenOuterStep h.embed s i j = 0 := by
      by_cases hij : i = j
      · subst j
        unfold tenOuterStep
        apply Finset.sum_eq_zero
        intro l _
        apply if_neg
        rintro ⟨h1, h2⟩
        have he := h.embed.injective (h1.symm.trans h2)
        exact hs (by simpa using congrArg (· - l) he.symm)
      · exact hnot_outer (fun ⟨ho1, ho2⟩ => hcond ⟨hij, ho1, ho2⟩) s
    refine ⟨fun c => ?_, ?_⟩
    · have hsc : outerClassStep c ≠ 0 := by fin_cases c <;> decide
      rw [hzero_ind, hzero_step _ hsc, hzero_step _ (neg_ne_zero.mpr hsc), add_zero]
    · rw [hzero_ind, hzero_step 4 (by decide)]

/-- Any endpoint-weighted outer-angle class correction (short-arc class `c ∈ {0, 1, 2}`
    minus twice the near-antipodal class `3`), classified purely by pair cosines,
    has exact zero unordered pair sum. -/
theorem tenOuterAngleClass_pairSum_zero {z : Configuration 10} {isOuter : Fin 10 → Prop}
    [DecidablePred isOuter] (h : TenOuterCyclicOrder z isOuter) (c : Fin 3) (a : Fin 10 → ℝ) :
    pairSum (fun i j => (a i + a j) *
      (outerAngleIndicator z isOuter c.castSucc i j - 2 * outerAngleIndicator z isOuter 3 i j)) = 0 := by
  have he (i j : Fin 10) :
      (a i + a j) * (outerAngleIndicator z isOuter c.castSucc i j - 2 * outerAngleIndicator z isOuter 3 i j) =
      (a i + a j) * (tenOuterStep h.embed (outerClassStep c) i j +
        tenOuterStep h.embed (-(outerClassStep c)) i j - 2 * tenOuterStep h.embed 4 i j) := by
    obtain ⟨hshort, hanti⟩ := outerAngleIndicator_eq_cyclicStep h i j
    rw [hshort c, hanti]
  have hsc : outerClassStep c ≠ 0 := by fin_cases c <;> decide
  simpa only [he] using tenOuterAngleCorrection_pairSum_zero h.embed (outerClassStep c) hsc a

end Mordell
