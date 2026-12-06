import Mordell.TenPoint
import Mordell.TenVariation
import Mordell.TenOuterCycle
import Mordell.GramReplay

/-! Assembly of the concrete 13-block harmonic/rigidity Gram kernel, two second-variation
    blocks, and five zero-sum correction families for the ten-point sharp certificate. -/

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

namespace Mordell

/-- Index embedding omitting a single projected pivot index in `Fin 6`. -/
def skipPivot (pivot : Fin 6) (a : Fin 5) : Fin 6 :=
  if a.val < pivot.val then ⟨a.val, by omega⟩ else ⟨a.val + 1, by omega⟩

private lemma skipPivot_ne (pivot : Fin 6) (a : Fin 5) : skipPivot pivot a ≠ pivot := by
  unfold skipPivot
  split_ifs with h
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; omega

private lemma skipPivot_surj (pivot : Fin 6) {j : Fin 6} (hj : j ≠ pivot) :
    ∃ a : Fin 5, skipPivot pivot a = j := by
  by_cases h : j.val < pivot.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [skipPivot, h]
  · have hgt : pivot.val < j.val := by
      have hne : j.val ≠ pivot.val := fun he => hj (Fin.ext he)
      omega
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hn : ¬ j.val - 1 < pivot.val := by omega
    simp only [skipPivot, if_neg hn]
    omega

/-- The archived even-harmonic projection pivots from `ten-point-sharp-contacts/seed.json`. -/
def tenHarmonicPivot : Fin 12 → Option (Fin 6)
  | ⟨0, _⟩ => some 3
  | ⟨2, _⟩ => some 4
  | ⟨4, _⟩ => some 4
  | ⟨6, _⟩ => some 4
  | ⟨8, _⟩ => some 3
  | ⟨10, _⟩ => some 4
  | _ => none

/-- The 13 positive-definite Gram block widths of the ten-point sharp kernel:
    blocks `0..11` match `tenGramData 0..11` (width 5 for even harmonics, 6 for odd),
    and block `12` is the 1×1 radial rigidity block with weight `2⁻⁴⁰`. -/
def tenSharpDim (k : Fin 13) : ℕ :=
  if h : k.val < 12 then (tenGramData ⟨k.val, by omega⟩).1 else 1

private lemma tenSecondReference_eq_ofReal (p : Parameters) (j : Fin 6) :
    tenSecondReference p j =
      ((tenBandFeatures p.a j * (2 * p.a) +
        tenBandFeatures p.b j * (4 * p.x) +
        tenBandFeatures p.c j * (4 * p.y) : ℝ) : ℂ) := by
  unfold tenSecondReference
  push_cast
  ring

/-- Real second-harmonic projection ratio for pivot `4`. -/
def tenSecondRatio (p : Parameters) (j : Fin 6) : ℝ :=
  (tenBandFeatures p.a j * (2 * p.a) +
    tenBandFeatures p.b j * (4 * p.x) +
    tenBandFeatures p.c j * (4 * p.y)) /
  (tenBandFeatures p.a 4 * (2 * p.a) +
    tenBandFeatures p.b 4 * (4 * p.x) +
    tenBandFeatures p.c 4 * (4 * p.y))

private lemma tenSecondRatio_cast (p : Parameters) (j : Fin 6) :
    (tenSecondRatio p j : ℂ) = tenSecondReference p j / tenSecondReference p 4 := by
  rw [tenSecondReference_eq_ofReal p j, tenSecondReference_eq_ofReal p 4]
  simp only [tenSecondRatio, Complex.ofReal_div]

/-- Radial feature vector for each of the 13 Gram blocks in the ten-point sharp kernel.
    For `k = 2` (even, pivot 4) the exact projection ratio `tenSecondRatio p` is used;
    for the other even harmonics `k ∈ {0, 4, 6, 8, 10}`, arbitrary real projection ratios
    `evenRatio k` are accepted. -/
def tenSharpRadial (p : Parameters) (evenRatio : Fin 12 → Fin 6 → ℝ)
    (k : Fin 13) (u : ℝ) : Fin (tenSharpDim k) → ℝ :=
  match k with
  | ⟨0, _⟩ => fun a => tenBandFeatures u (skipPivot 3 a) - evenRatio 0 (skipPivot 3 a) * tenBandFeatures u 3
  | ⟨1, _⟩ => fun a => tenBandFeatures u a
  | ⟨2, _⟩ => fun a => tenBandFeatures u (skipPivot 4 a) - tenSecondRatio p (skipPivot 4 a) * tenBandFeatures u 4
  | ⟨3, _⟩ => fun a => tenBandFeatures u a
  | ⟨4, _⟩ => fun a => tenBandFeatures u (skipPivot 4 a) - evenRatio 4 (skipPivot 4 a) * tenBandFeatures u 4
  | ⟨5, _⟩ => fun a => tenBandFeatures u a
  | ⟨6, _⟩ => fun a => tenBandFeatures u (skipPivot 4 a) - evenRatio 6 (skipPivot 4 a) * tenBandFeatures u 4
  | ⟨7, _⟩ => fun a => tenBandFeatures u a
  | ⟨8, _⟩ => fun a => tenBandFeatures u (skipPivot 3 a) - evenRatio 8 (skipPivot 3 a) * tenBandFeatures u 3
  | ⟨9, _⟩ => fun a => tenBandFeatures u a
  | ⟨10, _⟩ => fun a => tenBandFeatures u (skipPivot 4 a) - evenRatio 10 (skipPivot 4 a) * tenBandFeatures u 4
  | ⟨11, _⟩ => fun a => tenBandFeatures u a
  | ⟨12, _⟩ => fun _ => radialPenalty p u

/-- Complex feature family for all 13 Gram blocks of the ten-point sharp kernel. -/
def tenSharpFeature (p : Parameters) (evenRatio : Fin 12 → Fin 6 → ℝ)
    (z : Configuration 10) (k : Fin 13) (i : Fin 10) (a : Fin (tenSharpDim k)) : ℂ :=
  (tenSharpRadial p evenRatio k (Complex.normSq (z i)) a : ℂ) *
    (if k.val < 12 then z i ^ k.val else 1)

/-- Vanishing of the 13-block feature moments immediately yields `TenGramMoments p z 4`. -/
theorem tenGramMoments_of_sharpFeatures {p : Parameters} {evenRatio : Fin 12 → Fin 6 → ℝ}
    {z : Configuration 10}
    (hzero : ∀ k a, ∑ i, tenSharpFeature p evenRatio z k i a = 0) :
    TenGramMoments p z 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have h12 : (∑ i : Fin 10, (radialPenalty p (Complex.normSq (z i)) : ℂ)).re = 0 := by
      simpa [tenSharpFeature, tenSharpRadial] using congrArg Complex.re (hzero 12 ⟨0, by decide⟩)
    rw [Complex.re_sum] at h12
    simpa [Complex.ofReal_re] using h12
  · intro j
    simpa [tenSharpFeature, tenSharpRadial, tenBandMoment] using hzero 1 j
  · intro j hj
    obtain ⟨a, ha⟩ := skipPivot_surj 4 hj
    have h2 : (∑ i : Fin 10,
        ((tenBandFeatures (Complex.normSq (z i)) j -
            tenSecondRatio p j * tenBandFeatures (Complex.normSq (z i)) 4 : ℝ) : ℂ) * z i ^ 2) = 0 := by
      simpa [tenSharpFeature, tenSharpRadial, ha] using hzero 2 a
    have hcast (i : Fin 10) :
        ((tenBandFeatures (Complex.normSq (z i)) j -
            tenSecondRatio p j * tenBandFeatures (Complex.normSq (z i)) 4 : ℝ) : ℂ) * z i ^ 2 =
        (tenBandFeatures (Complex.normSq (z i)) j : ℂ) * z i ^ 2 -
          (tenSecondReference p j / tenSecondReference p 4) *
            ((tenBandFeatures (Complex.normSq (z i)) 4 : ℂ) * z i ^ 2) := by
      rw [← tenSecondRatio_cast p j]
      push_cast
      ring
    simp_rw [hcast] at h2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    simpa [tenBandMoment] using h2

/-- The 1×1 radial rigidity matrix `[[2⁻⁴⁰]]` is positive definite. -/
def tenRigidityMatrix : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => (1 / 2 ^ 40 : ℝ)

theorem tenRigidityMatrix_posDef : tenRigidityMatrix.PosDef := by
  have hsym : tenRigidityMatrix.IsHermitian := by
    ext i j
    fin_cases i; fin_cases j
    simp [tenRigidityMatrix]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hsym
  intro x hx
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hx
    funext i
    fin_cases i
    exact h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, tenRigidityMatrix, Matrix.of_apply,
    star_trivial]
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  have hc : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
  nlinarith

/-- The band-zeroed radial variation basis functions matching `ten-point-sharp-contacts/verify_all.py`. -/
def tenVariationBasis (p : Parameters) (u : ℝ) (a : Fin 6) : ℝ :=
  (if u ≤ 159 / 1000 then (u - p.a) / (49 / 1000) else (u - p.b) * (u - p.c) / (467 / 2000) ^ 2) *
    tenBandFeatures u a

/-- Data specifying a concrete ten-point sharp certificate whose 12 harmonic Gram blocks and
    2 radial second-variation blocks lie inside the Lean-checked rational boxes `tenGramData`,
    paired with the five zero-sum correction families. -/
structure TenSharpKernelData where
  evenRatio : Fin 12 → Fin 6 → ℝ
  gram : ∀ k : Fin 12, Matrix (Fin (tenGramData ⟨k.val, by omega⟩).1)
    (Fin (tenGramData ⟨k.val, by omega⟩).1) ℝ
  gram_herm : ∀ k, (gram k).IsHermitian
  gram_in_box : ∀ k j l,
    ((tenGramData ⟨k.val, by omega⟩).2.lower j l : ℝ) ≤ gram k j l ∧
      gram k j l ≤ ((tenGramData ⟨k.val, by omega⟩).2.upper j l : ℝ)
  varPos : Matrix (Fin 6) (Fin 6) ℝ
  varPos_herm : varPos.IsHermitian
  varPos_in_box : ∀ j l,
    ((tenGramData 12).2.lower j l : ℝ) ≤ varPos j l ∧
      varPos j l ≤ ((tenGramData 12).2.upper j l : ℝ)
  varNeg : Matrix (Fin 6) (Fin 6) ℝ
  varNeg_herm : varNeg.IsHermitian
  varNeg_in_box : ∀ j l,
    ((tenGramData 13).2.lower j l : ℝ) ≤ varNeg j l ∧
      varNeg j l ≤ ((tenGramData 13).2.upper j l : ℝ)
  wardWeight : Fin 5 → ℝ → ℝ
  forceWeight : ℝ → ℝ
  massWeight : ℝ → ℝ
  popWeight : ℝ → ℝ
  angleWeight : Fin 3 → ℝ → ℝ

private def castSqMatrix {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  h ▸ M

private lemma castSqMatrix_posDef {m n : ℕ} (h : m = n) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : (castSqMatrix h M).PosDef := by
  subst h; exact hM

/-- The 13 Gram block weight matrices (12 harmonic blocks plus the 1×1 rigidity block). -/
def TenSharpKernelData.allGrams (D : TenSharpKernelData) (k : Fin 13) :
    Matrix (Fin (tenSharpDim k)) (Fin (tenSharpDim k)) ℝ :=
  if h : k.val < 12 then
    castSqMatrix (dif_pos h : tenSharpDim k = (tenGramData ⟨k.val, by omega⟩).1).symm
      (D.gram ⟨k.val, h⟩)
  else
    castSqMatrix (dif_neg h : tenSharpDim k = 1).symm tenRigidityMatrix

private theorem TenSharpKernelData.allGrams_posDef (D : TenSharpKernelData) (k : Fin 13) :
    (D.allGrams k).PosDef := by
  unfold allGrams
  split_ifs with h
  · exact castSqMatrix_posDef _
      (ten_gram_box_posDef ⟨k.val, by omega⟩ (D.gram_herm ⟨k.val, h⟩) (D.gram_in_box ⟨k.val, h⟩))
  · exact castSqMatrix_posDef _ tenRigidityMatrix_posDef

/-- Combined zero-sum correction term for the ten-point sharp kernel (Ward, radial force,
    mass, band population, and angle-classified outer cyclic rows). -/
def TenSharpKernelData.wardSum (D : TenSharpKernelData) (z : Configuration 10)
    (isOuter : Fin 10 → Prop) [DecidablePred isOuter] (i j : Fin 10) : ℝ :=
  let u (l : Fin 10) := Complex.normSq (z l)
  let out (l : Fin 10) : ℝ := if isOuter l then 1 else 0
  (∑ row : Fin 5, tenWardCorrection row (D.wardWeight row) (u i) (u j) (realDot (z i) (z j))) +
  (D.forceWeight (u i) * tenRadialForceRow (u i) (realDot (z i) (z j)) (distanceSq z i j) +
   D.forceWeight (u j) * tenRadialForceRow (u j) (realDot (z j) (z i)) (distanceSq z j i)) +
  (D.massWeight (u i) * (u j - 1 + u i / 9) + D.massWeight (u j) * (u i - 1 + u j / 9)) +
  (D.popWeight (u i) * ((8 - out i) / 9 - out j) + D.popWeight (u j) * ((8 - out j) / 9 - out i)) +
  (∑ c : Fin 3, (D.angleWeight c (u i) + D.angleWeight c (u j)) *
    (outerAngleIndicator z isOuter c.castSucc i j - 2 * outerAngleIndicator z isOuter 3 i j))

private lemma pairSum_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → Fin n → ℝ) :
    pairSum (fun i j => ∑ k ∈ s, f k i j) = ∑ k ∈ s, pairSum (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pairSum]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [pairSum_add, ih]

theorem TenSharpKernelData.wardSum_pairSum_zero (D : TenSharpKernelData)
    {z : Configuration 10} (hz : IsMaximizer 9 z)
    {isOuter : Fin 10 → Prop} [DecidablePred isOuter]
    (hcyc : TenOuterCyclicOrder z isOuter) :
    pairSum (D.wardSum z isOuter) = 0 := by
  let u (l : Fin 10) := Complex.normSq (z l)
  let out (l : Fin 10) : ℝ := if isOuter l then 1 else 0
  have houter_sum : ∑ l : Fin 10, out l = 8 := by
    have hcard : (Finset.univ.filter isOuter).card = 8 := by
      have heq : Finset.univ.filter isOuter = Finset.univ.map hcyc.embed := by
        ext i
        simp [hcyc.mem_outer]
      rw [heq, Finset.card_map, Finset.card_univ, ZMod.card]
    have hsum : (∑ l : Fin 10, out l) = ((Finset.univ.filter isOuter).card : ℝ) := by
      simp [out]
    rw [hsum, hcard]
    norm_num
  unfold wardSum
  rw [pairSum_add, pairSum_add, pairSum_add, pairSum_add]
  have h1 : pairSum (fun i j => ∑ row : Fin 5,
      tenWardCorrection row (D.wardWeight row) (u i) (u j) (realDot (z i) (z j))) = 0 := by
    rw [pairSum_finset_sum]
    exact Finset.sum_eq_zero fun row _ => tenWardCorrection_pairSum_zero hz row (D.wardWeight row)
  have h2 : pairSum (fun i j =>
      D.forceWeight (u i) * tenRadialForceRow (u i) (realDot (z i) (z j)) (distanceSq z i j) +
      D.forceWeight (u j) * tenRadialForceRow (u j) (realDot (z j) (z i)) (distanceSq z j i)) = 0 :=
    tenRadialForceCorrection_pairSum_zero hz (fun i => D.forceWeight (u i))
  have h3 : pairSum (fun i j =>
      D.massWeight (u i) * (u j - 1 + u i / 9) + D.massWeight (u j) * (u i - 1 + u j / 9)) = 0 :=
    tenMassCorrection_pairSum_zero hz (fun i => D.massWeight (u i))
  have h4 : pairSum (fun i j =>
      D.popWeight (u i) * ((8 - out i) / 9 - out j) + D.popWeight (u j) * ((8 - out j) / 9 - out i)) = 0 :=
    tenPopulationCorrection_pairSum_zero out (fun i => D.popWeight (u i)) houter_sum
  have h5 : pairSum (fun i j => ∑ c : Fin 3, (D.angleWeight c (u i) + D.angleWeight c (u j)) *
      (outerAngleIndicator z isOuter c.castSucc i j - 2 * outerAngleIndicator z isOuter 3 i j)) = 0 := by
    rw [pairSum_finset_sum]
    exact Finset.sum_eq_zero fun c _ =>
      tenOuterAngleClass_pairSum_zero hcyc c (fun i => D.angleWeight c (u i))
  rw [h1, h2, h3, h4, h5]
  ring

/-- Combined radial second-variation budget of the ten-point sharp kernel. -/
def TenSharpKernelData.variationSum (D : TenSharpKernelData) (p : Parameters)
    (z : Configuration 10) (i j : Fin 10) : ℝ :=
  tenVariationBlock D.varPos (tenVariationBasis p) 1
    (Complex.normSq (z i)) (Complex.normSq (z j)) (realDot (z i) (z j)) +
  tenVariationBlock D.varNeg (tenVariationBasis p) (-1)
    (Complex.normSq (z i)) (Complex.normSq (z j)) (realDot (z i) (z j))

theorem TenSharpKernelData.variationSum_pairSum_nonneg (D : TenSharpKernelData) (p : Parameters)
    {z : Configuration 10} (hz : IsMaximizer 9 z) :
    0 ≤ pairSum (D.variationSum p z) :=
  tenVariation_pairSum_nonneg hz D.varPos D.varNeg
    (ten_gram_box_posDef 12 D.varPos_herm D.varPos_in_box).posSemidef
    (ten_gram_box_posDef 13 D.varNeg_herm D.varNeg_in_box).posSemidef
    (tenVariationBasis p)

/-- The full assembled pairwise majorant of the concrete ten-point sharp certificate. -/
def TenSharpKernelData.eval (D : TenSharpKernelData) (p : Parameters)
    (z : Configuration 10) (isOuter : Fin 10 → Prop) [DecidablePred isOuter] (i j : Fin 10) : ℝ :=
  baseKernel (Real.log (distanceProduct (candidate p)))
    (fun l => Complex.normSq (z l))
    (blockGram D.allGrams (tenSharpFeature p D.evenRatio z)) i j +
  D.wardSum z isOuter i j - D.variationSum p z i j

/-- Assemble the concrete `BlockBound` for a mass-9 maximizer from `TenSharpKernelData`. -/
def TenSharpKernelData.toBlockBound (D : TenSharpKernelData)
    {z : Configuration 10} (hz : IsMaximizer 9 z)
    {isOuter : Fin 10 → Prop} [DecidablePred isOuter]
    (hcyc : TenOuterCyclicOrder z isOuter)
    (hmajor : ∀ i j, i < j → Real.log (distanceSq z i j) ≤
      D.eval isolatedParameters z isOuter i j) :
    BlockBound z (candidate isolatedParameters) where
  blockCount := 13
  width := tenSharpDim
  weights := D.allGrams
  positive := D.allGrams_posDef
  feature := tenSharpFeature isolatedParameters D.evenRatio z
  ward := D.wardSum z isOuter
  variation := D.variationSum isolatedParameters z
  ward_zero := D.wardSum_pairSum_zero hz hcyc
  variation_nonneg := D.variationSum_pairSum_nonneg isolatedParameters hz
  majorizes := hmajor

/-- **Concrete Ten-Point Sharp Reduction**: once every mass-9 maximizer admits an outer cyclic
    order and a `TenSharpKernelData` majorizing `log |z_i - z_j|²` on every pair, the isolated
    two-rectangle configuration `exactTenConfiguration` is the unique global ten-point maximizer. -/
theorem sharp_ten_of_kernel_bound
    (h : ∀ z : Configuration 10, IsMaximizer 9 z → Function.Injective z →
      ∃ (isOuter : Fin 10 → Prop) (_ : DecidablePred isOuter) (_ : TenOuterCyclicOrder z isOuter)
        (D : TenSharpKernelData), ∀ i j, i < j →
          Real.log (distanceSq z i j) ≤ D.eval isolatedParameters z isOuter i j) :
    IsMaximizer 10 exactTenConfiguration ∧
      (∀ z : Configuration 10, IsMaximizer 10 z → SameOrbit z exactTenConfiguration) := by
  apply sharp_ten_of_gram_bounds
  intro z hz hi
  obtain ⟨isOuter, hdec, hcyc, D, hmajor⟩ := h z hz hi
  letI : DecidablePred isOuter := hdec
  exact ⟨⟨D.toBlockBound hz hcyc hmajor, tenGramMoments_of_sharpFeatures⟩⟩

end Mordell
