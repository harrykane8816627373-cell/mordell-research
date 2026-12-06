import Mordell.SubsetDomain
import Mordell.TwelveRadial
import Mordell.TwelveInnerPolynomial
import Mordell.ExtendedReplay

/-! Bridges the necessary global domain (`SubsetDomain`), radial band structure (`TwelveRadial`),
    the six exact signed root boxes of `studies/twelve-point-sharp-global/verify_all.py`,
    and the Lean-replayed positive-angle inner-inner cover (`TwelveInnerPolynomial`). -/

open scoped BigOperators

noncomputable section

namespace Mordell

/-- The inner radial band `(3/25, 6/25)` of the twelve-point mass-11 sharp certificate. -/
def twelveInnerBand (u : ℝ) : Prop := 3 / 25 < u ∧ u < 6 / 25

/-- The outer radial band `(47/50, 71/50)` of the twelve-point mass-11 sharp certificate. -/
def twelveOuterBand (u : ℝ) : Prop := 47 / 50 < u ∧ u < 71 / 50

/-- The six exact signed rational root boxes (`0..5`) of `studies/twelve-point-sharp-global/verify_all.py`. -/
def twelveSignedRoot (idx : Fin 6) : RationalBox 3 :=
  match idx with
  | ⟨0, _⟩ => ⟨![3 / 25, 3 / 25, -(6 / 25)], ![6 / 25, 6 / 25, 0]⟩
  | ⟨1, _⟩ => ⟨![3 / 25, 3 / 25, 0], ![6 / 25, 6 / 25, 6 / 25]⟩
  | ⟨2, _⟩ => ⟨![3 / 25, 47 / 50, -(3 / 5)], ![6 / 25, 71 / 50, 0]⟩
  | ⟨3, _⟩ => ⟨![3 / 25, 47 / 50, 0], ![6 / 25, 71 / 50, 3 / 5]⟩
  | ⟨4, _⟩ => ⟨![47 / 50, 47 / 50, -(71 / 50)], ![71 / 50, 71 / 50, 0]⟩
  | ⟨5, _⟩ => ⟨![47 / 50, 47 / 50, 0], ![71 / 50, 71 / 50, 71 / 50]⟩

/-- The pair coordinate vector `(u, v, t) = (|z_i|², |z_j|², Re(z_i conj(z_j)))`. -/
def pairVec {n : ℕ} (z : Configuration n) (i j : Fin n) : Fin 3 → ℝ :=
  ![Complex.normSq (z i), Complex.normSq (z j), realDot (z i) (z j)]

lemma pairVec_gapDistance {n : ℕ} (z : Configuration n) (i j : Fin n) :
    gapDistance (pairVec z i j) = distanceSq z i j := by
  simp [gapDistance, pairVec, distanceSq, realDot, Complex.normSq_apply]
  ring

lemma pairVec_gram {n : ℕ} (z : Configuration n) (i j : Fin n) :
    (pairVec z i j 2) ^ 2 ≤ pairVec z i j 0 * pairVec z i j 1 := by
  simp only [pairVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, realDot, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg ((z i).re * (z j).im - (z i).im * (z j).re)]

private lemma abs_le_of_sq_le_sq {t r : ℝ} (hr : 0 ≤ r) (h : t ^ 2 ≤ r ^ 2) : -r ≤ t ∧ t ≤ r := by
  have h1 : |t| ≤ r := by
    nlinarith [sq_abs t, abs_nonneg t]
  exact abs_le.mp h1

/-- **Signed Root-Box Coverage Theorem**: for every mass-11 twelve-point maximizer whose squared
    radii lie in the inner/outer bands `(3/25, 6/25) ∪ (47/50, 71/50)`, every distinct pair
    `(z_i, z_j)` (ordered so `|z_i|² ≤ |z_j|²`) belongs to one of the six exact signed root
    boxes `twelveSignedRoot 0..5`, satisfies the Gram inequality `t² ≤ u v`, and satisfies the
    Lean-proved strict separation `gapDistance > 1/3` from `SubsetDomain`. -/
theorem twelve_pair_in_signed_roots {z : Configuration 12} (hz : IsMaximizer 11 z)
    (hband : ∀ i : Fin 12, twelveInnerBand (Complex.normSq (z i)) ∨ twelveOuterBand (Complex.normSq (z i)))
    {i j : Fin 12} (hij : i ≠ j) (hord : Complex.normSq (z i) ≤ Complex.normSq (z j)) :
    (∃ idx : Fin 6, (twelveSignedRoot idx).Contains (pairVec z i j)) ∧
      (pairVec z i j 2) ^ 2 ≤ pairVec z i j 0 * pairVec z i j 1 ∧
      (1 / 3 : ℝ) < gapDistance (pairVec z i j) := by
  have hgram := pairVec_gram z i j
  have hdist : (1 / 3 : ℝ) < gapDistance (pairVec z i j) := by
    rw [pairVec_gapDistance]
    exact twelve_min_distance hz hij
  refine ⟨?_, hgram, hdist⟩
  have ht2 : (realDot (z i) (z j)) ^ 2 ≤ Complex.normSq (z i) * Complex.normSq (z j) := by
    simpa [pairVec] using hgram
  rcases hband i with ⟨hui1, hui2⟩ | ⟨huo1, huo2⟩ <;>
    rcases hband j with ⟨hvi1, hvi2⟩ | ⟨hvo1, hvo2⟩
  · have htr : -(6 / 25 : ℝ) ≤ realDot (z i) (z j) ∧ realDot (z i) (z j) ≤ 6 / 25 :=
      abs_le_of_sq_le_sq (by norm_num) (by nlinarith)
    by_cases ht0 : realDot (z i) (z j) ≤ 0
    · refine ⟨0, fun k => ?_⟩
      fin_cases k <;> simp [twelveSignedRoot, pairVec, RationalBox.toBox] <;> constructor <;> linarith
    · refine ⟨1, fun k => ?_⟩
      fin_cases k <;> simp [twelveSignedRoot, pairVec, RationalBox.toBox] <;> constructor <;> linarith
  · have htr : -(3 / 5 : ℝ) ≤ realDot (z i) (z j) ∧ realDot (z i) (z j) ≤ 3 / 5 :=
      abs_le_of_sq_le_sq (by norm_num) (by nlinarith)
    by_cases ht0 : realDot (z i) (z j) ≤ 0
    · refine ⟨2, fun k => ?_⟩
      fin_cases k <;> simp [twelveSignedRoot, pairVec, RationalBox.toBox] <;> constructor <;> linarith
    · refine ⟨3, fun k => ?_⟩
      fin_cases k <;> simp [twelveSignedRoot, pairVec, RationalBox.toBox] <;> constructor <;> linarith
  · linarith
  · have htr : -(71 / 50 : ℝ) ≤ realDot (z i) (z j) ∧ realDot (z i) (z j) ≤ 71 / 50 :=
      abs_le_of_sq_le_sq (by norm_num) (by nlinarith)
    by_cases ht0 : realDot (z i) (z j) ≤ 0
    · refine ⟨4, fun k => ?_⟩
      fin_cases k <;> simp [twelveSignedRoot, pairVec, RationalBox.toBox] <;> constructor <;> linarith
    · refine ⟨5, fun k => ?_⟩
      fin_cases k <;> simp [twelveSignedRoot, pairVec, RationalBox.toBox] <;> constructor <;> linarith

/-- **Inner-Inner Positive-Angle Archive Bridge**: on any mass-11 maximizer, every pair of
    distinct inner-band points with nonnegative dot product automatically satisfies the exact
    `gramPairDomain` hypotheses of `InnerCoverData.signed_inner_archive_power_bound`, so the
    Lean-replayed 39-node cover directly certifies `log |z_i - z_j|² ≤ archivedPowerPolynomial`. -/
theorem twelve_maximizer_inner_pos_bound {z : Configuration 12} (hz : IsMaximizer 11 z)
    {i j : Fin 12} (hij : i ≠ j)
    (hi : twelveInnerBand (Complex.normSq (z i)))
    (hj : twelveInnerBand (Complex.normSq (z j)))
    (hord : Complex.normSq (z i) ≤ Complex.normSq (z j))
    (ht0 : 0 ≤ realDot (z i) (z j)) :
    Real.log (distanceSq z i j) ≤ InnerCoverData.archivedPowerPolynomial (pairVec z i j) := by
  have hdist : (1 / 3 : ℝ) < distanceSq z i j := twelve_min_distance hz hij
  have hgram := pairVec_gram z i j
  have ht2 : (realDot (z i) (z j)) ^ 2 ≤ Complex.normSq (z i) * Complex.normSq (z j) := by
    simpa [pairVec] using hgram
  have htr : -(6 / 25 : ℝ) ≤ realDot (z i) (z j) ∧ realDot (z i) (z j) ≤ 6 / 25 :=
    abs_le_of_sq_le_sq (by norm_num) (by nlinarith [hi.1, hi.2, hj.1, hj.2, ht2])
  have hmem : InnerCoverData.root.Contains (pairVec z i j) := by
    intro k
    fin_cases k <;> simp [InnerCoverData.root, pairVec, RationalBox.toBox] <;>
      constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, htr.2]
  have hdom : gramPairDomain (1 / 3) true (pairVec z i j) := by
    refine ⟨Complex.normSq_nonneg _, Complex.normSq_nonneg _, hgram, ?_, ?_⟩
    · rw [pairVec_gapDistance]; exact hdist.le
    · intro _; simpa [pairVec] using hord
  rw [← pairVec_gapDistance]
  exact InnerCoverData.signed_inner_archive_power_bound hmem hdom

/-- **Twelve-Point Banded Population + Domain Synthesis**: combines `SubsetDomain.twelve_min_distance`,
    `TwelveRadial.twelve_inner_population_of_radial_budget`, and `twelve_pair_in_signed_roots`. -/
theorem twelve_banded_population_and_pairs {z : Configuration 12} (hz : IsMaximizer 11 z)
    (hband : ∀ i : Fin 12, twelveInnerBand (Complex.normSq (z i)) ∨ twelveOuterBand (Complex.normSq (z i)))
    (hbudget : |∑ i : Fin 12, twelveRadialCubic (Complex.normSq (z i))| < 41 / 100) :
    (Finset.univ.filter fun i : Fin 12 => Complex.normSq (z i) ≤ 6 / 25).card = 3 ∧
      ∀ i j : Fin 12, i ≠ j → Complex.normSq (z i) ≤ Complex.normSq (z j) →
        (∃ idx : Fin 6, (twelveSignedRoot idx).Contains (pairVec z i j)) ∧
          (1 / 3 : ℝ) < gapDistance (pairVec z i j) := by
  have hband_le : ∀ i : Fin 12,
      Complex.normSq (z i) ∈ Set.Icc (3 / 25 : ℝ) (6 / 25) ∨
      Complex.normSq (z i) ∈ Set.Icc (47 / 50 : ℝ) (71 / 50) := by
    intro i
    rcases hband i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.le, h2.le⟩
    · exact Or.inr ⟨h1.le, h2.le⟩
  refine ⟨twelve_inner_population_of_radial_budget (fun i => Complex.normSq (z i))
      hband_le hz.1 hbudget, ?_⟩
  intro i j hij hord
  obtain ⟨hroot, _, hdist⟩ := twelve_pair_in_signed_roots hz hband hij hord
  exact ⟨hroot, hdist⟩

end Mordell
