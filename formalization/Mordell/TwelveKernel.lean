import Mordell.TwelveCandidate
import Mordell.TwelveWard
import Mordell.GramReplay

/-! Assembly of the concrete 12-block harmonic Gram kernel and Ward corrections for the
    twelve-point sharp proof, identifying vanishing block moments with `TwelveGramMoments`. -/

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

namespace Mordell

/-- The block dimensions of the twelve-point Gram kernel match `twelveGramData`. -/
def twelveSharpDim (k : Fin 12) : ℕ := (twelveGramData k).1

/-- Candidate radial means `m_j = (3 a^j + 3 b^j + 6 c^j) / 12` for `j = 1, 2, 3, 4`. -/
def twelveRadialMean (p : TriangleParameters) (j : ℕ) : ℝ :=
  (3 * p.a ^ j + 3 * p.b ^ j + 6 * p.c ^ j) / 12

/-- Radial penalty polynomial `q(u) = (u - a)(u - b)(u - c)` for the twelve-point layers. -/
def twelveRadialPoly (p : TriangleParameters) (u : ℝ) : ℝ :=
  (u - p.a) * (u - p.b) * (u - p.c)

/-- Real projection ratios for the third-harmonic multiples `k = 3, 6, 9`. For `k = 3`,
    the ratios are fixed to `thirdReference(d) / thirdReference(0)` so zero moments yield
    `TwelveGramMoments.thirdProjected`. -/
def twelveThirdRatio (p : TriangleParameters) (d : ℕ) : ℝ :=
  (((p.a - 1 : ℝ) ^ d * (3 * p.inner ^ 3) +
    (p.b - 1 : ℝ) ^ d * (3 * (-p.middle) ^ 3) +
    (p.c - 1 : ℝ) ^ d * (3 * p.outerCubeSum.re)) /
   (3 * p.inner ^ 3 + 3 * (-p.middle) ^ 3 + 3 * p.outerCubeSum.re))

private lemma outerCubeSum_im_zero (p : TriangleParameters) : p.outerCubeSum.im = 0 := by
  unfold TriangleParameters.outerCubeSum
  have h : (conj p.outer) ^ 3 = conj (p.outer ^ 3) := (map_pow (starRingEnd ℂ) p.outer 3).symm
  rw [h, Complex.add_im, Complex.conj_im, add_neg_cancel]

private lemma thirdReference_eq_ofReal (p : TriangleParameters) (d : Fin 3) :
    p.thirdReference d =
      (((p.a - 1 : ℝ) ^ d.val * (3 * p.inner ^ 3) +
        (p.b - 1 : ℝ) ^ d.val * (3 * (-p.middle) ^ 3) +
        (p.c - 1 : ℝ) ^ d.val * (3 * p.outerCubeSum.re) : ℝ) : ℂ) := by
  have hoc : p.outerCubeSum = (p.outerCubeSum.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using outerCubeSum_im_zero p
  unfold TriangleParameters.thirdReference
  conv_lhs => rw [hoc]
  push_cast
  ring

private lemma twelveThirdRatio_cast (p : TriangleParameters) (d : Fin 3) :
    (twelveThirdRatio p d.val : ℂ) = p.thirdReference d / p.thirdReference 0 := by
  rw [thirdReference_eq_ofReal p d, thirdReference_eq_ofReal p 0]
  simp only [Fin.val_zero, pow_zero, one_mul, twelveThirdRatio, Complex.ofReal_div]

/-- Radial feature vector for harmonic block `k : Fin 12` evaluated at squared radius `u`,
    with projection ratio vectors `rho6, rho9 : Fin 4 → ℝ` for `k = 6, 9`. -/
def twelveSharpRadial (p : TriangleParameters) (rho6 rho9 : Fin 4 → ℝ)
    (k : Fin 12) (u : ℝ) : Fin (twelveSharpDim k) → ℝ :=
  match k with
  | ⟨0, _⟩ => fun a =>
      match a with
      | ⟨0, _⟩ => u - twelveRadialMean p 1
      | ⟨1, _⟩ => u ^ 2 - twelveRadialMean p 2
      | ⟨2, _⟩ => u ^ 3 - twelveRadialMean p 3
      | ⟨3, _⟩ => u ^ 4 - twelveRadialMean p 4
      | ⟨4, _⟩ => 10 * twelveRadialPoly p u ^ 2
  | ⟨3, _⟩ => fun a => (u - 1) ^ (a.val + 1) - twelveThirdRatio p (a.val + 1)
  | ⟨6, _⟩ => fun a => (u - 1) ^ (a.val + 1) - rho6 a
  | ⟨9, _⟩ => fun a => (u - 1) ^ (a.val + 1) - rho9 a
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ =>
      fun a => (u - 1) ^ a.val

/-- Complex feature family for all 12 positive-definite Gram blocks of the twelve-point kernel. -/
def twelveSharpFeature (p : TriangleParameters) (rho6 rho9 : Fin 4 → ℝ)
    (z : Configuration 12) (k : Fin 12) (i : Fin 12) (a : Fin (twelveSharpDim k)) : ℂ :=
  (twelveSharpRadial p rho6 rho9 k (Complex.normSq (z i)) a : ℂ) * z i ^ k.val

/-- Vanishing of the 12-block feature moments immediately recovers `TwelveGramMoments`. -/
theorem twelveGramMoments_of_sharpFeatures {p : TriangleParameters} {rho6 rho9 : Fin 4 → ℝ}
    {z : Configuration 12}
    (hzero : ∀ k a, ∑ i, twelveSharpFeature p rho6 rho9 z k i a = 0) :
    TwelveGramMoments p z := by
  have hradial : ∑ i, twelveRadialPoly p (Complex.normSq (z i)) ^ 2 = 0 := by
    have h04 := congrArg Complex.re (hzero 0 ⟨4, by decide⟩)
    simp only [twelveSharpFeature, twelveSharpRadial, Fin.val_zero, pow_zero, mul_one,
      Complex.zero_re] at h04
    rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum] at h04
    linarith
  have hsecond : ∑ i, Complex.normSq (z i) ^ 2 = 3 * p.a ^ 2 + 3 * p.b ^ 2 + 6 * p.c ^ 2 := by
    have h01 := congrArg Complex.re (hzero 0 ⟨1, by decide⟩)
    simp only [twelveSharpFeature, twelveSharpRadial, Fin.val_zero, pow_zero, mul_one,
      Complex.zero_re] at h01
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at h01
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, twelveRadialMean] at h01
    linarith
  refine ⟨⟨hradial, hsecond⟩, ?_, ?_⟩
  · intro k hk d
    rcases hk with rfl | rfl | rfl | rfl
    · simpa [twelveSharpFeature, twelveSharpRadial, weightedMoment] using
        hzero 1 ⟨d.val, by change d.val < 5; omega⟩
    · simpa [twelveSharpFeature, twelveSharpRadial, weightedMoment] using
        hzero 2 ⟨d.val, by change d.val < 5; omega⟩
    · simpa [twelveSharpFeature, twelveSharpRadial, weightedMoment] using
        hzero 4 ⟨d.val, by change d.val < 5; omega⟩
    · simpa [twelveSharpFeature, twelveSharpRadial, weightedMoment] using
        hzero 5 ⟨d.val, by change d.val < 5; omega⟩
  · intro d hd
    have hd_pos : 1 ≤ d.val := by omega
    let a : Fin (twelveSharpDim 3) := ⟨d.val - 1, by
      change d.val - 1 < 4
      omega⟩
    have ha_val : a.val + 1 = d.val := by
      change d.val - 1 + 1 = d.val
      omega
    have h3 : (∑ i : Fin 12,
        ((((Complex.normSq (z i) - 1) ^ d.val - twelveThirdRatio p d.val : ℝ) : ℂ) * z i ^ 3)) = 0 := by
      simpa [twelveSharpFeature, twelveSharpRadial, ha_val] using hzero 3 a
    have hcast : ∀ i : Fin 12,
        ((((Complex.normSq (z i) - 1) ^ d.val - twelveThirdRatio p d.val : ℝ) : ℂ) * z i ^ 3) =
        ((Complex.normSq (z i) - 1 : ℝ) : ℂ) ^ d.val * z i ^ 3 -
          (p.thirdReference d / p.thirdReference 0) * (((Complex.normSq (z i) - 1 : ℝ) : ℂ) ^ 0 * z i ^ 3) := by
      intro i
      rw [← twelveThirdRatio_cast p d]
      push_cast
      ring
    simp_rw [hcast] at h3
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    simpa [weightedMoment] using h3

/-- Data specifying a concrete twelve-point sharp certificate whose Gram blocks lie inside the
    Lean-checked rational boxes `twelveGramData` and whose Ward parameters vanish on maximizers. -/
structure TwelveSharpKernelData where
  rho6 : Fin 4 → ℝ
  rho9 : Fin 4 → ℝ
  gram : ∀ k : Fin 12, Matrix (Fin (twelveSharpDim k)) (Fin (twelveSharpDim k)) ℝ
  gram_herm : ∀ k, (gram k).IsHermitian
  gram_in_box : ∀ k j l,
    ((twelveGramData k).2.lower j l : ℝ) ≤ gram k j l ∧
      gram k j l ≤ ((twelveGramData k).2.upper j l : ℝ)
  wardA1 : Matrix (Fin 5) (Fin 5) ℝ
  wardA1_herm : wardA1.IsHermitian
  wardA1_sparse : ∀ r s, 2 ≤ r.val → 2 ≤ s.val → wardA1 r s = 0
  wardA0 : Fin 5 → ℝ
  wardA2 : Fin 5 → ℝ
  wardA3 : Fin 5 → ℝ

/-- The assembled pairwise majorant function of the concrete twelve-point sharp certificate. -/
def TwelveSharpKernelData.eval (D : TwelveSharpKernelData) (p : TriangleParameters)
    (z : Configuration 12) (i j : Fin 12) : ℝ :=
  baseKernel (Real.log (distanceProduct (candidateTwelve p)))
    (fun l => Complex.normSq (z l))
    (blockGram D.gram (twelveSharpFeature p D.rho6 D.rho9 z)) i j +
  (-twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 i j -
    (twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 i i +
      twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 j j) / 22)

/-- Assemble the concrete `BlockBound` for a mass-11 maximizer from `TwelveSharpKernelData`,
    using Lean-verified Gram box positive definiteness and exact Ward cancellation. -/
def TwelveSharpKernelData.toBlockBound (D : TwelveSharpKernelData)
    {z : Configuration 12} (hz : IsMaximizer 11 z)
    (hmajor : ∀ i j, i < j → Real.log (distanceSq z i j) ≤
      D.eval TwelveRootBox.isolatedTriangleParameters z i j) :
    BlockBound z (candidateTwelve TwelveRootBox.isolatedTriangleParameters) where
  blockCount := 12
  width := twelveSharpDim
  weights := D.gram
  positive := fun k => twelve_gram_box_posDef k (D.gram_herm k) (D.gram_in_box k)
  feature := twelveSharpFeature TwelveRootBox.isolatedTriangleParameters D.rho6 D.rho9 z
  ward := fun i j => -twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 i j -
    (twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 i i +
      twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 j j) / 22
  variation := fun _ _ => 0
  ward_zero := twelveWard_pairSum_zero hz D.wardA1 D.wardA1_herm D.wardA1_sparse
    D.wardA0 D.wardA2 D.wardA3
  variation_nonneg := by simp [pairSum]
  majorizes := fun i j hij => by simpa [TwelveSharpKernelData.eval] using hmajor i j hij

/-- **Concrete Twelve-Point Sharp Reduction**: once a `TwelveSharpKernelData` majorizes
    `log |z_i - z_j|²` on every pair of every mass-11 maximizer, the isolated four-triangle
    configuration `exactTwelveConfiguration` is the unique global twelve-point maximizer. -/
theorem TwelveRootBox.isolated_sharp_of_kernel_bound
    (h : ∀ z : Configuration 12, IsMaximizer 11 z → Function.Injective z →
      ∃ D : TwelveSharpKernelData, ∀ i j, i < j →
        Real.log (distanceSq z i j) ≤ D.eval isolatedTriangleParameters z i j) :
    IsMaximizer 12 exactTwelveConfiguration ∧
      (∀ z : Configuration 12, IsMaximizer 12 z → SameOrbit z exactTwelveConfiguration) := by
  apply isolated_sharp_of_gram_bounds
  intro z hz hi
  obtain ⟨D, hmajor⟩ := h z hz hi
  exact ⟨⟨D.toBlockBound hz hmajor, twelveGramMoments_of_sharpFeatures⟩⟩

end Mordell
