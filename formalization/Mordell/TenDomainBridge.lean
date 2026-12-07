import Mordell.SubsetDomain
import Mordell.TenOuterCycle
import Mordell.TwelveDomainBridge

/-! Bridges the ten-point necessary domain (`SubsetDomain`), outer cyclic angle classification
    (`TenOuterCycle`), the six exact pair-domain root boxes of `ten-point-sharp-contacts`,
    and the exact unordered pair counts `(1, 16, 8, 8, 8, 4)` summing to `45 = C(10, 2)`. -/

open scoped BigOperators

noncomputable section

namespace Mordell

/-- The refined inner radial band `(21/250, 159/1000)` of the ten-point mass-9 sharp certificate. -/
def tenInnerBand (u : ℝ) : Prop := 21 / 250 < u ∧ u < 159 / 1000

/-- The refined outer radial band `(89/100, 1271/1000)` of the ten-point mass-9 sharp certificate. -/
def tenOuterBand (u : ℝ) : Prop := 89 / 100 < u ∧ u < 1271 / 1000

/-- The six exact rational pair-domain root boxes (`0..5`) of `ten-point-sharp-contacts`:
    `0`: inner-inner, `1`: mixed, `2..4`: outer cyclic steps `±1, ±2, ±3`, `5`: outer antipodal. -/
def tenPairRoot (cls : Fin 6) : RationalBox 3 :=
  match cls with
  | ⟨0, _⟩ => ⟨![21 / 250, 21 / 250, -(159 / 1000)], ![159 / 1000, 159 / 1000, 159 / 1000]⟩
  | ⟨1, _⟩ => ⟨![21 / 250, 89 / 100, -(9 / 20)], ![159 / 1000, 1271 / 1000, 9 / 20]⟩
  | ⟨2, _⟩ => ⟨![89 / 100, 89 / 100, (59 / 100) * (89 / 100)], ![1271 / 1000, 1271 / 1000, (39 / 50) * (1271 / 1000)]⟩
  | ⟨3, _⟩ => ⟨![89 / 100, 89 / 100, -(1519 / 5000) * (1271 / 1000)], ![1271 / 1000, 1271 / 1000, (271 / 1250) * (1271 / 1000)]⟩
  | ⟨4, _⟩ => ⟨![89 / 100, 89 / 100, -(237121 / 250000) * (1271 / 1000)], ![1271 / 1000, 1271 / 1000, -(6903 / 15625) * (89 / 100)]⟩
  | ⟨5, _⟩ => ⟨![89 / 100, 89 / 100, -(1271 / 1000)], ![1271 / 1000, 1271 / 1000, -(31 / 32) * (89 / 100)]⟩

/-- Geometric membership predicate for each of the six ten-point pair classes `0..5`. -/
def tenPairClass (z : Configuration 10) (isOuter : Fin 10 → Prop) (cls : Fin 6) (i j : Fin 10) : Prop :=
  match cls with
  | ⟨0, _⟩ => ¬ isOuter i ∧ ¬ isOuter j
  | ⟨1, _⟩ => (¬ isOuter i ∧ isOuter j) ∨ (isOuter i ∧ ¬ isOuter j)
  | ⟨2, _⟩ => isOuter i ∧ isOuter j ∧ inOuterCosineClass 0 (pairCosine z i j)
  | ⟨3, _⟩ => isOuter i ∧ isOuter j ∧ inOuterCosineClass 1 (pairCosine z i j)
  | ⟨4, _⟩ => isOuter i ∧ isOuter j ∧ inOuterCosineClass 2 (pairCosine z i j)
  | ⟨5, _⟩ => isOuter i ∧ isOuter j ∧ inOuterCosineClass 3 (pairCosine z i j)

private lemma abs_le_of_sq_le_sq' {t r : ℝ} (hr : 0 ≤ r) (h : t ^ 2 ≤ r ^ 2) : -r ≤ t ∧ t ≤ r := by
  have h1 : |t| ≤ r := by nlinarith [sq_abs t, abs_nonneg t]
  exact abs_le.mp h1

private lemma sqrt_mul_bounds {u v a b : ℝ} (ha : 0 ≤ a) (hu1 : a < u) (hu2 : u < b)
    (hv1 : a < v) (hv2 : v < b) :
    a < Real.sqrt (u * v) ∧ Real.sqrt (u * v) < b := by
  have hb : 0 ≤ b := le_trans ha (le_of_lt (lt_trans hu1 hu2))
  constructor
  · rw [← Real.sqrt_sq ha]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
  · rw [← Real.sqrt_sq hb]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

private lemma realDot_eq_pairCosine_mul_sqrt {n : ℕ} (z : Configuration n) (i j : Fin n)
    (hi : 0 < Complex.normSq (z i)) (hj : 0 < Complex.normSq (z j)) :
    realDot (z i) (z j) = pairCosine z i j * Real.sqrt (Complex.normSq (z i) * Complex.normSq (z j)) := by
  have hden : Real.sqrt (Complex.normSq (z i) * Complex.normSq (z j)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hi hj)).ne'
  unfold pairCosine
  field_simp [hden]

private lemma outer_pair_unique_cosine_class {z : Configuration 10} {isOuter : Fin 10 → Prop}
    [DecidablePred isOuter] (hcyc : TenOuterCyclicOrder z isOuter)
    {i j : Fin 10} (hij : i ≠ j) (hi : isOuter i) (hj : isOuter j) :
    ∃! c : Fin 4, inOuterCosineClass c (pairCosine z i j) := by
  have hsum : ∑ c : Fin 4, outerAngleIndicator z isOuter c i j = 1 := by
    obtain ⟨x, rfl⟩ := (hcyc.mem_outer i).mp hi
    obtain ⟨y, rfl⟩ := (hcyc.mem_outer j).mp hj
    obtain ⟨hshort, hanti⟩ := outerAngleIndicator_eq_cyclicStep hcyc (hcyc.embed x) (hcyc.embed y)
    rw [Fin.sum_univ_four]
    change outerAngleIndicator z isOuter (0 : Fin 3).castSucc _ _ +
      outerAngleIndicator z isOuter (1 : Fin 3).castSucc _ _ +
      outerAngleIndicator z isOuter (2 : Fin 3).castSucc _ _ +
      outerAngleIndicator z isOuter 3 _ _ = 1
    rw [hshort 0, hshort 1, hshort 2, hanti]
    simp only [outerClassStep, tenOuterStep_on_cycle]
    have hxy : x ≠ y := fun h => hij (by rw [h])
    obtain ⟨s, rfl⟩ : ∃ s : ZMod 8, y = x + s := ⟨y - x, by ring⟩
    have hs0 : s ≠ 0 := fun h => hxy (by rw [h, add_zero])
    have hadd (a : ZMod 8) : (x + s = x + a) ↔ (s = a) := add_right_inj x
    simp only [hadd]
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = -3 ∨ s = -2 ∨ s = -1 :=
      (by decide : ∀ t : ZMod 8, t ≠ 0 →
        t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = -3 ∨ t = -2 ∨ t = -1) s hs0
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [show (1 : ZMod 8) ≠ -1 by decide, show (1 : ZMod 8) ≠ 2 by decide,
        show (1 : ZMod 8) ≠ -2 by decide, show (1 : ZMod 8) ≠ 3 by decide,
        show (1 : ZMod 8) ≠ -3 by decide, show (1 : ZMod 8) ≠ 4 by decide,
        show (2 : ZMod 8) ≠ 1 by decide, show (2 : ZMod 8) ≠ -1 by decide,
        show (2 : ZMod 8) ≠ -2 by decide, show (2 : ZMod 8) ≠ 3 by decide,
        show (2 : ZMod 8) ≠ -3 by decide, show (2 : ZMod 8) ≠ 4 by decide,
        show (3 : ZMod 8) ≠ 1 by decide, show (3 : ZMod 8) ≠ -1 by decide,
        show (3 : ZMod 8) ≠ 2 by decide, show (3 : ZMod 8) ≠ -2 by decide,
        show (3 : ZMod 8) ≠ -3 by decide, show (3 : ZMod 8) ≠ 4 by decide,
        show (4 : ZMod 8) ≠ 1 by decide, show (4 : ZMod 8) ≠ -1 by decide,
        show (4 : ZMod 8) ≠ 2 by decide, show (4 : ZMod 8) ≠ -2 by decide,
        show (4 : ZMod 8) ≠ 3 by decide, show (4 : ZMod 8) ≠ -3 by decide,
        show (-3 : ZMod 8) ≠ 1 by decide, show (-3 : ZMod 8) ≠ -1 by decide,
        show (-3 : ZMod 8) ≠ 2 by decide, show (-3 : ZMod 8) ≠ -2 by decide,
        show (-3 : ZMod 8) ≠ 3 by decide, show (-3 : ZMod 8) ≠ 4 by decide,
        show (-2 : ZMod 8) ≠ 1 by decide, show (-2 : ZMod 8) ≠ -1 by decide,
        show (-2 : ZMod 8) ≠ 2 by decide, show (-2 : ZMod 8) ≠ 3 by decide,
        show (-2 : ZMod 8) ≠ -3 by decide, show (-2 : ZMod 8) ≠ 4 by decide,
        show (-1 : ZMod 8) ≠ 1 by decide, show (-1 : ZMod 8) ≠ 2 by decide,
        show (-1 : ZMod 8) ≠ -2 by decide, show (-1 : ZMod 8) ≠ 3 by decide,
        show (-1 : ZMod 8) ≠ -3 by decide, show (-1 : ZMod 8) ≠ 4 by decide]
  have hex : ∃ c : Fin 4, inOuterCosineClass c (pairCosine z i j) := by
    by_contra hnone
    push_neg at hnone
    have h0 : ∑ c : Fin 4, outerAngleIndicator z isOuter c i j = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      unfold outerAngleIndicator
      simp [hnone c]
    linarith
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, fun c' hc' => ?_⟩
  fin_cases c <;> fin_cases c'
  all_goals first | rfl | (simp only [inOuterCosineClass] at hc hc'; linarith)

/-- **Ten-Point Six-Domain Coverage Theorem**: for every mass-9 ten-point maximizer whose inner
    and outer points lie in `(21/250, 159/1000)` and `(89/100, 1271/1000)` with outer cyclic
    order `TenOuterCyclicOrder`, every distinct pair `(z_i, z_j)` (ordered `|z_i|² ≤ |z_j|²`)
    belongs to a UNIQUE pair class `cls : Fin 6`, lies inside `tenPairRoot cls`, satisfies
    Gram feasibility `t² ≤ u v`, and satisfies `gapDistance > 2/5` from `SubsetDomain`. -/
theorem ten_pair_in_six_domains {z : Configuration 10} (hz : IsMaximizer 9 z)
    {isOuter : Fin 10 → Prop} [DecidablePred isOuter]
    (hcyc : TenOuterCyclicOrder z isOuter)
    (hband : ∀ i : Fin 10, (¬ isOuter i → tenInnerBand (Complex.normSq (z i))) ∧
      (isOuter i → tenOuterBand (Complex.normSq (z i))))
    {i j : Fin 10} (hij : i ≠ j) (hord : Complex.normSq (z i) ≤ Complex.normSq (z j)) :
    (∃! cls : Fin 6, tenPairClass z isOuter cls i j) ∧
      (∀ cls : Fin 6, tenPairClass z isOuter cls i j → (tenPairRoot cls).Contains (pairVec z i j)) ∧
      (pairVec z i j 2) ^ 2 ≤ pairVec z i j 0 * pairVec z i j 1 ∧
      (2 / 5 : ℝ) < gapDistance (pairVec z i j) := by
  have hgram := pairVec_gram z i j
  have hdist : (2 / 5 : ℝ) < gapDistance (pairVec z i j) := by
    rw [pairVec_gapDistance]
    exact ten_min_distance hz hij
  have ht2 : (realDot (z i) (z j)) ^ 2 ≤ Complex.normSq (z i) * Complex.normSq (z j) := by
    simpa [pairVec] using hgram
  have huniq : ∃! cls : Fin 6, tenPairClass z isOuter cls i j := by
    by_cases hi : isOuter i <;> by_cases hj : isOuter j
    · obtain ⟨c, hc, hc_uniq⟩ := outer_pair_unique_cosine_class hcyc hij hi hj
      refine ⟨⟨c.val + 2, by omega⟩, ?_, ?_⟩
      · fin_cases c <;> exact ⟨hi, hj, hc⟩
      · intro cls hcls
        fin_cases cls
        · exact absurd hi hcls.1
        · rcases hcls with ⟨hni, _⟩ | ⟨_, hnj⟩
          · exact absurd hi hni
          · exact absurd hj hnj
        · have heq := hc_uniq 0 hcls.2.2; subst heq; rfl
        · have heq := hc_uniq 1 hcls.2.2; subst heq; rfl
        · have heq := hc_uniq 2 hcls.2.2; subst heq; rfl
        · have heq := hc_uniq 3 hcls.2.2; subst heq; rfl
    · refine ⟨1, Or.inr ⟨hi, hj⟩, fun cls hcls => ?_⟩
      fin_cases cls <;> simp only [tenPairClass] at hcls <;> tauto
    · refine ⟨1, Or.inl ⟨hi, hj⟩, fun cls hcls => ?_⟩
      fin_cases cls <;> simp only [tenPairClass] at hcls <;> tauto
    · refine ⟨0, ⟨hi, hj⟩, fun cls hcls => ?_⟩
      fin_cases cls <;> simp only [tenPairClass] at hcls <;> tauto
  refine ⟨huniq, ?_, hgram, hdist⟩
  intro cls hcls
  fin_cases cls
  · obtain ⟨hni, hnj⟩ := hcls
    obtain ⟨hui1, hui2⟩ := (hband i).1 hni
    obtain ⟨hvi1, hvi2⟩ := (hband j).1 hnj
    have htr := abs_le_of_sq_le_sq' (t := realDot (z i) (z j)) (r := 159 / 1000) (by norm_num)
      (by nlinarith [ht2, hui1, hui2, hvi1, hvi2])
    intro k
    fin_cases k <;> simp [tenPairRoot, pairVec, RationalBox.toBox] <;>
      exact ⟨by linarith [hui1, hvi1, htr.1], by linarith [hui2, hvi2, htr.2]⟩
  · rcases hcls with ⟨hni, hj⟩ | ⟨hi, hnj⟩
    · obtain ⟨hui1, hui2⟩ := (hband i).1 hni
      obtain ⟨hvo1, hvo2⟩ := (hband j).2 hj
      have htr := abs_le_of_sq_le_sq' (t := realDot (z i) (z j)) (r := 9 / 20) (by norm_num)
        (by nlinarith [ht2, hui1, hui2, hvo1, hvo2])
      intro k
      fin_cases k <;> simp [tenPairRoot, pairVec, RationalBox.toBox] <;>
        exact ⟨by linarith [hui1, hvo1, htr.1], by linarith [hui2, hvo2, htr.2]⟩
    · obtain ⟨huo1, _⟩ := (hband i).2 hi
      obtain ⟨_, hvi2⟩ := (hband j).1 hnj
      linarith
  · obtain ⟨hi, hj, hcos⟩ := hcls
    obtain ⟨hu1, hu2⟩ := (hband i).2 hi
    obtain ⟨hv1, hv2⟩ := (hband j).2 hj
    have hsq := sqrt_mul_bounds (by norm_num) hu1 hu2 hv1 hv2
    have hdot := realDot_eq_pairCosine_mul_sqrt z i j (by linarith) (by linarith)
    simp only [inOuterCosineClass] at hcos
    intro k
    fin_cases k <;> simp [tenPairRoot, pairVec, RationalBox.toBox]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by nlinarith [hsq.1, hdot, hcos.1], by nlinarith [hsq.2, hdot, hcos.2]⟩
  · obtain ⟨hi, hj, hcos⟩ := hcls
    obtain ⟨hu1, hu2⟩ := (hband i).2 hi
    obtain ⟨hv1, hv2⟩ := (hband j).2 hj
    have hsq := sqrt_mul_bounds (by norm_num) hu1 hu2 hv1 hv2
    have hdot := realDot_eq_pairCosine_mul_sqrt z i j (by linarith) (by linarith)
    simp only [inOuterCosineClass] at hcos
    intro k
    fin_cases k <;> simp [tenPairRoot, pairVec, RationalBox.toBox]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by nlinarith [hsq.1, hsq.2, hdot, hcos.1], by nlinarith [hsq.1, hsq.2, hdot, hcos.2]⟩
  · obtain ⟨hi, hj, hcos⟩ := hcls
    obtain ⟨hu1, hu2⟩ := (hband i).2 hi
    obtain ⟨hv1, hv2⟩ := (hband j).2 hj
    have hsq := sqrt_mul_bounds (by norm_num) hu1 hu2 hv1 hv2
    have hdot := realDot_eq_pairCosine_mul_sqrt z i j (by linarith) (by linarith)
    simp only [inOuterCosineClass] at hcos
    intro k
    fin_cases k <;> simp [tenPairRoot, pairVec, RationalBox.toBox]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by nlinarith [hsq.2, hdot, hcos.1], by nlinarith [hsq.1, hdot, hcos.2]⟩
  · obtain ⟨hi, hj, hcos⟩ := hcls
    obtain ⟨hu1, hu2⟩ := (hband i).2 hi
    obtain ⟨hv1, hv2⟩ := (hband j).2 hj
    have hsq := sqrt_mul_bounds (by norm_num) hu1 hu2 hv1 hv2
    have hdot := realDot_eq_pairCosine_mul_sqrt z i j (by linarith) (by linarith)
    have htr := abs_le_of_sq_le_sq' (t := realDot (z i) (z j)) (r := 1271 / 1000) (by norm_num)
      (by nlinarith [ht2, hu1, hu2, hv1, hv2])
    simp only [inOuterCosineClass] at hcos
    intro k
    fin_cases k <;> simp [tenPairRoot, pairVec, RationalBox.toBox]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · have hup : realDot (z i) (z j) ≤ -(31 / 32 : ℝ) * (89 / 100) := by
        nlinarith only [hsq.1, hdot, hcos]
      exact ⟨by linarith only [htr.1], by linarith only [hup]⟩

/-- Expected unordered pair count in each of the six ten-point pair classes `(1, 16, 8, 8, 8, 4)`. -/
def expectedTenClassCount : Fin 6 → ℕ := ![1, 16, 8, 8, 8, 4]

private lemma pairCosine_symm {n : ℕ} (z : Configuration n) (i j : Fin n) :
    pairCosine z i j = pairCosine z j i := by
  unfold pairCosine realDot
  have hd : (z i * starRingEnd ℂ (z j)).re = (z j * starRingEnd ℂ (z i)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hd, mul_comm (Complex.normSq (z i))]

private lemma tenPairClass_symm (z : Configuration 10) (isOuter : Fin 10 → Prop) (cls : Fin 6)
    (i j : Fin 10) : tenPairClass z isOuter cls i j ↔ tenPairClass z isOuter cls j i := by
  fin_cases cls <;> simp only [tenPairClass, pairCosine_symm z i j] <;> tauto

private lemma two_mul_unordered_card_eq_ordered (P : Fin 10 → Fin 10 → Prop) [DecidableRel P]
    (hsym : ∀ i j, P i j ↔ P j i) :
    2 * (Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 < p.2 ∧ P p.1 p.2).card =
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 ≠ p.2 ∧ P p.1 p.2).card := by
  let S_lt := Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 < p.2 ∧ P p.1 p.2
  let S_gt := Finset.univ.filter fun p : Fin 10 × Fin 10 => p.2 < p.1 ∧ P p.1 p.2
  let S_ne := Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 ≠ p.2 ∧ P p.1 p.2
  have hunion : S_ne = S_lt ∪ S_gt := by
    ext ⟨i, j⟩
    simp only [S_ne, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hP⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, hP⟩
      · exact Or.inr ⟨h, hP⟩
    · rintro (⟨h, hP⟩ | ⟨h, hP⟩)
      · exact ⟨ne_of_lt h, hP⟩
      · exact ⟨ne_of_gt h, hP⟩
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1.1 h2.1
  have hcard_eq : S_gt.card = S_lt.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro ⟨i, j⟩ h
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨h.1, (hsym i j).mp h.2⟩
    · intro ⟨a, b⟩ _ ⟨c, d⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨i, j⟩ h
      refine ⟨(j, i), ?_, rfl⟩
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨h.1, (hsym i j).mp h.2⟩
  change 2 * S_lt.card = S_ne.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, two_mul]

private lemma sum_tenOuterStep_all (embed : ZMod 8 ↪ Fin 10) (s : ZMod 8) :
    (∑ i : Fin 10, ∑ j : Fin 10, tenOuterStep embed s i j) = 8 := by
  unfold tenOuterStep
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hinner (l : ZMod 8) :
      (∑ i : Fin 10, ∑ j : Fin 10, if i = embed l ∧ j = embed (l + s) then (1 : ℝ) else 0) = 1 := by
    have h1 (i : Fin 10) :
        (∑ j : Fin 10, if i = embed l ∧ j = embed (l + s) then (1 : ℝ) else 0) =
          if i = embed l then 1 else 0 := by
      by_cases hi : i = embed l <;> simp [hi]
    simp_rw [h1]
    simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

open Classical in
/-- **Ten-Point Exact Pair-Class Count Theorem**: for every configuration with outer cyclic order
    `TenOuterCyclicOrder z isOuter`, the unordered pair counts across the six geometric pair
    classes `0..5` are **exact**: `(1, 16, 8, 8, 8, 4)` (summing to `45 = C(10, 2)`). -/
theorem ten_six_domain_pair_counts {z : Configuration 10} {isOuter : Fin 10 → Prop}
    [DecidablePred isOuter] (hcyc : TenOuterCyclicOrder z isOuter) (cls : Fin 6) :
    (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
      p.1 < p.2 ∧ tenPairClass z isOuter cls p.1 p.2).card = expectedTenClassCount cls := by
  have houter_card : (Finset.univ.filter isOuter).card = 8 := by
    have heq : Finset.univ.filter isOuter = Finset.univ.map hcyc.embed := by
      ext i; simp [hcyc.mem_outer]
    rw [heq, Finset.card_map, Finset.card_univ, ZMod.card]
  have hinner_card : (Finset.univ.filter fun i : Fin 10 => ¬ isOuter i).card = 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10))) (p := isOuter)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have htwo := two_mul_unordered_card_eq_ordered (tenPairClass z isOuter cls)
    (tenPairClass_symm z isOuter cls)
  suffices hord : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
      p.1 ≠ p.2 ∧ tenPairClass z isOuter cls p.1 p.2).card = 2 * expectedTenClassCount cls by
    omega
  have hcast : ((Finset.univ.filter fun p : Fin 10 × Fin 10 =>
      p.1 ≠ p.2 ∧ tenPairClass z isOuter cls p.1 p.2).card : ℝ) =
      ∑ i : Fin 10, ∑ j : Fin 10, if i ≠ j ∧ tenPairClass z isOuter cls i j then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type']
    simp [Finset.sum_boole]
  suffices hreal : (∑ i : Fin 10, ∑ j : Fin 10,
      if i ≠ j ∧ tenPairClass z isOuter cls i j then (1 : ℝ) else 0) =
      (2 * expectedTenClassCount cls : ℕ) by
    exact_mod_cast (hcast.trans hreal)
  fin_cases cls
  · -- cls = 0 (inner-inner): 2 * 1 = 2
    have hpt (i j : Fin 10) :
        (if i ≠ j ∧ tenPairClass z isOuter ⟨0, by decide⟩ i j then (1 : ℝ) else 0) =
          (if ¬ isOuter i then 1 else 0) * (if ¬ isOuter j then 1 else 0) -
          (if i = j ∧ ¬ isOuter i then 1 else 0) := by
      simp only [tenPairClass]
      by_cases hij : i = j <;> by_cases hi : isOuter i <;> by_cases hj : isOuter j <;> simp [hij, hi, hj]
    simp_rw [hpt, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin 10, ∑ j : Fin 10,
        (if ¬ isOuter i then (1 : ℝ) else 0) * (if ¬ isOuter j then 1 else 0)) =
        ((Finset.univ.filter fun i : Fin 10 => ¬ isOuter i).card : ℝ) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole, sq]
    have h2 : (∑ i : Fin 10, ∑ j : Fin 10, if i = j ∧ ¬ isOuter i then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin 10 => ¬ isOuter i).card : ℝ) := by
      have hinner (i : Fin 10) : (∑ j : Fin 10, if i = j ∧ ¬ isOuter i then (1 : ℝ) else 0) =
          if ¬ isOuter i then 1 else 0 := by
        by_cases hi : isOuter i <;> simp [hi]
      simp_rw [hinner, Finset.sum_boole]
    rw [h1, h2, hinner_card]
    norm_num [expectedTenClassCount]
  · -- cls = 1 (mixed): 2 * 16 = 32
    have hpt (i j : Fin 10) :
        (if i ≠ j ∧ tenPairClass z isOuter ⟨1, by decide⟩ i j then (1 : ℝ) else 0) =
          (if ¬ isOuter i then 1 else 0) * (if isOuter j then 1 else 0) +
          (if isOuter i then 1 else 0) * (if ¬ isOuter j then 1 else 0) := by
      simp only [tenPairClass]
      by_cases hij : i = j <;> by_cases hi : isOuter i <;> by_cases hj : isOuter j <;> simp [hij, hi, hj]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
    rw [hinner_card, houter_card]
    norm_num [expectedTenClassCount]
  · -- cls = 2 (outer step ±1): 2 * 8 = 16
    have heq (i j : Fin 10) :
        (if i ≠ j ∧ tenPairClass z isOuter ⟨2, by decide⟩ i j then (1 : ℝ) else 0) =
          outerAngleIndicator z isOuter (0 : Fin 3).castSucc i j := by
      unfold outerAngleIndicator
      by_cases h : i ≠ j ∧ isOuter i ∧ isOuter j ∧ inOuterCosineClass 0 (pairCosine z i j)
      · simp [tenPairClass, h]
      · simp [tenPairClass, h]
    simp_rw [heq, (outerAngleIndicator_eq_cyclicStep hcyc _ _).1 0, Finset.sum_add_distrib,
      sum_tenOuterStep_all]
    norm_num [expectedTenClassCount]
  · -- cls = 3 (outer step ±2): 2 * 8 = 16
    have heq (i j : Fin 10) :
        (if i ≠ j ∧ tenPairClass z isOuter ⟨3, by decide⟩ i j then (1 : ℝ) else 0) =
          outerAngleIndicator z isOuter (1 : Fin 3).castSucc i j := by
      unfold outerAngleIndicator
      by_cases h : i ≠ j ∧ isOuter i ∧ isOuter j ∧ inOuterCosineClass 1 (pairCosine z i j)
      · simp [tenPairClass, h]
      · simp [tenPairClass, h]
    simp_rw [heq, (outerAngleIndicator_eq_cyclicStep hcyc _ _).1 1, Finset.sum_add_distrib,
      sum_tenOuterStep_all]
    norm_num [expectedTenClassCount]
  · -- cls = 4 (outer step ±3): 2 * 8 = 16
    have heq (i j : Fin 10) :
        (if i ≠ j ∧ tenPairClass z isOuter ⟨4, by decide⟩ i j then (1 : ℝ) else 0) =
          outerAngleIndicator z isOuter (2 : Fin 3).castSucc i j := by
      unfold outerAngleIndicator
      by_cases h : i ≠ j ∧ isOuter i ∧ isOuter j ∧ inOuterCosineClass 2 (pairCosine z i j)
      · simp [tenPairClass, h]
      · simp [tenPairClass, h]
    simp_rw [heq, (outerAngleIndicator_eq_cyclicStep hcyc _ _).1 2, Finset.sum_add_distrib,
      sum_tenOuterStep_all]
    norm_num [expectedTenClassCount]
  · -- cls = 5 (outer antipodal step 4): 2 * 4 = 8
    have heq (i j : Fin 10) :
        (if i ≠ j ∧ tenPairClass z isOuter ⟨5, by decide⟩ i j then (1 : ℝ) else 0) =
          outerAngleIndicator z isOuter 3 i j := by
      unfold outerAngleIndicator
      by_cases h : i ≠ j ∧ isOuter i ∧ isOuter j ∧ inOuterCosineClass 3 (pairCosine z i j)
      · simp [tenPairClass, h]
      · simp [tenPairClass, h]
    simp_rw [heq, (outerAngleIndicator_eq_cyclicStep hcyc _ _).2, sum_tenOuterStep_all]
    norm_num [expectedTenClassCount]

end Mordell
