import Mordell.TwelveKernel
import Mordell.TwelveContactCert
import Mordell.TwelveDomainBridge
import Mordell.TwelveInnerBridge
import Mordell.TwelveInnerNegBridge
import Mordell.TwelveLocalBoxes
import Mordell.TenKernel
import Mordell.TenContactCert
import Mordell.TenDomainBridge
import Mordell.TenLocalBoxes
import Mordell.TenRadial
import Mordell.TenSharpKernel

/-! End-to-end sharp master assembly theorems for both `n = 12` and `n = 10`, wiring together:
    - kernel-checked 44×44 contact-correction linear systems (`TwelveContactCert`, `TenContactCert`),
    - all 26 corrected Gram/variation blocks strictly inside `twelveGramData` / `tenGramData`,
    - exact necessary domain & pair-root bridges (`TwelveDomainBridge`, `TenDomainBridge`),
    - concrete parameter-free sharp kernel assemblies for both `n = 12` (`TwelveInnerBridge`
      & `TwelveInnerNegBridge`, discharging BOTH inner-inner signed root boxes `0` (`0.txt`,
      all 7,595 SWAR nodes + Contact Box 13 `n` Hessian enclosure and `u ↔ v` symmetry) and
      `1` (`1.txt`, 39 nodes) — all 7,634 inner-inner nodes end-to-end) and `n = 10`
      (`TenSharpKernel`),
    - exact radial population proofs (`TwelveRadial`, `TenRadial`), and
    - the global uniqueness reductions (`TwelveKernel`, `TenKernel`). -/

open scoped BigOperators Matrix

noncomputable section

namespace Mordell

/-! ### Twelve-Point End-to-End Sharp Master Assembly -/

/-- Construct a concrete `TwelveSharpKernelData` directly from ANY solution `x` of the
    kernel-checked 44×44 twelve-point contact linear system (`TwelveContactCert`). -/
def twelveSharpKernelOfContactSolution (x : Fin 44 → ℝ)
    (hx : ∀ i : Fin 44, |x i - (TwelveContactCert.solNum i : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 112)
    (rho6 rho9 : Fin 4 → ℝ)
    (wardA1 : Matrix (Fin 5) (Fin 5) ℝ) (wardA1_herm : wardA1.IsHermitian)
    (wardA1_sparse : ∀ r s, 2 ≤ r.val → 2 ≤ s.val → wardA1 r s = 0)
    (wardA0 wardA2 wardA3 : Fin 5 → ℝ) :
    TwelveSharpKernelData where
  rho6 := rho6
  rho9 := rho9
  gram := TwelveContactCert.correctedGram x
  gram_herm := fun k => by
    ext j l
    obtain ⟨hs, hc⟩ := TwelveContactCert.corrected_gram_sym_ok k j l
    simp [TwelveContactCert.correctedGram, hs, hc]
  gram_in_box := fun k j l => by
    obtain ⟨hlo, hhi⟩ := TwelveContactCert.corrected_gram_box_ok k j l
    have hlo' : ((twelveGramData k).2.lower j l : ℝ) ≤ (TwelveContactCert.corrEntryLower k j l : ℝ) := by
      exact_mod_cast hlo
    have hhi' : (TwelveContactCert.corrEntryUpper k j l : ℝ) ≤ ((twelveGramData k).2.upper j l : ℝ) := by
      exact_mod_cast hhi
    cases hc : TwelveContactCert.corrIndex k j l with
    | none =>
      have he1 : (TwelveContactCert.corrEntryLower k j l : ℝ) = (TwelveContactCert.seedGram k j l : ℝ) := by
        simp [TwelveContactCert.corrEntryLower, hc]
      have he2 : (TwelveContactCert.corrEntryUpper k j l : ℝ) = (TwelveContactCert.seedGram k j l : ℝ) := by
        simp [TwelveContactCert.corrEntryUpper, hc]
      simp only [TwelveContactCert.correctedGram, hc, add_zero]
      exact ⟨by linarith, by linarith⟩
    | some c =>
      have hxc := abs_le.mp (hx c)
      have he1 : (TwelveContactCert.corrEntryLower k j l : ℝ) =
          (TwelveContactCert.seedGram k j l : ℝ) +
            ((TwelveContactCert.solNum c : ℝ) / (2 : ℝ) ^ 136 - 1 / (2 : ℝ) ^ 112) := by
        simp [TwelveContactCert.corrEntryLower, hc]
      have he2 : (TwelveContactCert.corrEntryUpper k j l : ℝ) =
          (TwelveContactCert.seedGram k j l : ℝ) +
            ((TwelveContactCert.solNum c : ℝ) / (2 : ℝ) ^ 136 + 1 / (2 : ℝ) ^ 112) := by
        simp [TwelveContactCert.corrEntryUpper, hc]
      simp only [TwelveContactCert.correctedGram, hc]
      exact ⟨by linarith, by linarith⟩
  wardA1 := wardA1
  wardA1_herm := wardA1_herm
  wardA1_sparse := wardA1_sparse
  wardA0 := wardA0
  wardA2 := wardA2
  wardA3 := wardA3

private lemma twelveSharpKernel_eval_symm (D : TwelveSharpKernelData) (p : TriangleParameters)
    (z : Configuration 12) (i j : Fin 12) :
    D.eval p z i j = D.eval p z j i := by
  unfold TwelveSharpKernelData.eval baseKernel
  have hbg : blockGram D.gram (twelveSharpFeature p D.rho6 D.rho9 z) i j =
      blockGram D.gram (twelveSharpFeature p D.rho6 D.rho9 z) j i := by
    unfold blockGram
    exact Finset.sum_congr rfl fun k _ => matrixGram_symm (D.gram_herm k) _ i j
  have hrt (c : ℝ) (a : Fin 5 → ℝ) : (twelveWardRankTwo c a).IsHermitian := by
    ext r s
    simp only [Matrix.conjTranspose_apply, star_trivial, twelveWardRankTwo]
    ring
  have hw : twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 i j =
      twelveWardKernel z D.wardA1 D.wardA0 D.wardA2 D.wardA3 j i := by
    unfold twelveWardKernel
    rw [matrixGram_symm D.wardA1_herm _ i j, matrixGram_symm (hrt _ _) _ i j,
      matrixGram_symm (hrt _ _) _ i j, matrixGram_symm (hrt _ _) _ i j]
  rw [hbg, hw]
  ring

/-- **Twelve-Point End-to-End Sharp Master Theorem**: given any 44×44 contact system `(M, b)`
    enclosed by `TwelveContactCert.cert` whose unique solution satisfies the three independent
    contact-13 equations (`value`, `∂_u`, `∂_t` at `x₁₃ = (a, a, -a/2)`), the concrete
    parameter-free sharp kernel `TwelveInnerBridge.sharpKernel x hx` automatically discharges
    BOTH inner-inner signed root boxes inside Lean's kernel:
    - root box `0` (`0.txt`, inner-inner `t ≤ 0`, all `7,595` bit-packed SWAR Bernstein nodes
      + Contact Box 13 `n` Hessian enclosure and automatic `u ↔ v` symmetry via
      `TwelveInnerNegBridge.twelve_sharp_inner_neg_bound`), and
    - root box `1` (`1.txt`, inner-inner `t ≥ 0`, `39`-node cover replay and 776-monomial
      coefficient bridge via `TwelveInnerBridge.twelve_sharp_inner_pos_bound`).
    Assuming it also dominates `log d` on the remaining 4 signed root boxes (`2, 3, 4, 5`) for
    banded mass-11 maximizers, `exactTwelveConfiguration` is the **unique global twelve-point
    maximizer**. -/
theorem twelve_sharp_master
    {M : Matrix (Fin 44) (Fin 44) ℝ} {b : Fin 44 → ℝ}
    (hM : ∀ i j, |M i j - (TwelveContactCert.matMid i j : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 136)
    (hb : ∀ i, |b i - (TwelveContactCert.rhsMid i : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 136)
    (hcontact13 : ∀ x : Fin 44 → ℝ, M *ᵥ x = b →
      TwelveInnerBridge.kernelPolyReal x TwelveInnerNegLocal13.contact13 =
          Real.log (3 * TwelveInnerNegLocal13.aReal) ∧
        TwelveInnerNegLocal13.kernelPolyDerivU x TwelveInnerNegLocal13.contact13 =
          1 / (3 * TwelveInnerNegLocal13.aReal) ∧
        TwelveInnerNegLocal13.kernelPolyDerivT x TwelveInnerNegLocal13.contact13 =
          -2 / (3 * TwelveInnerNegLocal13.aReal))
    (hband : ∀ z : Configuration 12, IsMaximizer 11 z →
      ∀ i : Fin 12, twelveInnerBand (Complex.normSq (z i)) ∨ twelveOuterBand (Complex.normSq (z i)))
    (hcover_other : ∀ (x : Fin 44 → ℝ) (hx : ∀ i, |x i - (TwelveContactCert.solNum i : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 112)
      (z : Configuration 12), IsMaximizer 11 z → ∀ i j : Fin 12, i ≠ j →
      Complex.normSq (z i) ≤ Complex.normSq (z j) →
      ∀ idx : Fin 6, idx ≠ 0 ∧ idx ≠ 1 → (twelveSignedRoot idx).Contains (pairVec z i j) →
      (pairVec z i j 2) ^ 2 ≤ pairVec z i j 0 * pairVec z i j 1 →
      (1 / 3 : ℝ) < gapDistance (pairVec z i j) →
      Real.log (distanceSq z i j) ≤
        (TwelveInnerBridge.sharpKernel x hx).eval TwelveRootBox.isolatedTriangleParameters z i j) :
    IsMaximizer 12 exactTwelveConfiguration ∧
      (∀ z : Configuration 12, IsMaximizer 12 z → SameOrbit z exactTwelveConfiguration) := by
  obtain ⟨_, x, ⟨hMx, hx, _⟩, _⟩ := TwelveContactCert.contact_system_and_grams_posDef hM hb
  obtain ⟨hval13, hdu13, hdt13⟩ := hcontact13 x hMx
  let D := TwelveInnerBridge.sharpKernel x hx
  apply TwelveRootBox.isolated_sharp_of_kernel_bound
  intro z hz _
  refine ⟨D, fun i j hij => ?_⟩
  have hord_step (a b : Fin 12) (hab : a ≠ b) (hle : Complex.normSq (z a) ≤ Complex.normSq (z b)) :
      Real.log (distanceSq z a b) ≤ D.eval TwelveRootBox.isolatedTriangleParameters z a b := by
    obtain ⟨⟨idx, hidx⟩, hgram, hdist⟩ := twelve_pair_in_signed_roots hz (hband z hz) hab hle
    by_cases h0 : idx = 0
    · subst h0
      have ha_in : twelveInnerBand (Complex.normSq (z a)) := by
        rcases hband z hz a with hin | hout
        · exact hin
        · have hmem := (hidx 0).2
          simp [twelveSignedRoot, pairVec, RationalBox.toBox] at hmem
          linarith [hout.1]
      have hb_in : twelveInnerBand (Complex.normSq (z b)) := by
        rcases hband z hz b with hin | hout
        · exact hin
        · have hmem := (hidx 1).2
          simp [twelveSignedRoot, pairVec, RationalBox.toBox] at hmem
          linarith [hout.1]
      have ht0 : realDot (z a) (z b) ≤ 0 := by
        have hmem := (hidx 2).2
        simpa [twelveSignedRoot, pairVec, RationalBox.toBox] using hmem
      exact TwelveInnerNegBridge.twelve_sharp_inner_neg_bound x hx hval13 hdu13 hdt13 hz hab
        ⟨ha_in.1.le, ha_in.2.le⟩ ⟨hb_in.1.le, hb_in.2.le⟩ hle ht0
    · by_cases h1 : idx = 1
      · subst h1
        have ha_in : twelveInnerBand (Complex.normSq (z a)) := by
          rcases hband z hz a with hin | hout
          · exact hin
          · have hmem := (hidx 0).2
            simp [twelveSignedRoot, pairVec, RationalBox.toBox] at hmem
            linarith [hout.1]
        have hb_in : twelveInnerBand (Complex.normSq (z b)) := by
          rcases hband z hz b with hin | hout
          · exact hin
          · have hmem := (hidx 1).2
            simp [twelveSignedRoot, pairVec, RationalBox.toBox] at hmem
            linarith [hout.1]
        have ht0 : 0 ≤ realDot (z a) (z b) := by
          have hmem := (hidx 2).1
          simpa [twelveSignedRoot, pairVec, RationalBox.toBox] using hmem
        exact TwelveInnerBridge.twelve_sharp_inner_pos_bound x hx hz hab
          ⟨ha_in.1.le, ha_in.2.le⟩ ⟨hb_in.1.le, hb_in.2.le⟩ hle ht0
      · exact hcover_other x hx z hz a b hab hle idx ⟨h0, h1⟩ hidx hgram hdist
  rcases le_total (Complex.normSq (z i)) (Complex.normSq (z j)) with hle | hge
  · exact hord_step i j (ne_of_lt hij) hle
  · have hstep := hord_step j i (ne_of_gt hij) hge
    have hdsym : distanceSq z i j = distanceSq z j i := by
      simp [distanceSq, Complex.normSq_apply]; ring
    rw [hdsym, twelveSharpKernel_eval_symm D TwelveRootBox.isolatedTriangleParameters z i j]
    exact hstep

/-! ### Ten-Point End-to-End Sharp Master Assembly -/

/-- Construct a concrete `TenSharpKernelData` directly from ANY solution `x` of the
    kernel-checked 44×44 ten-point contact linear system (`TenContactCert`). -/
def tenSharpKernelOfContactSolution (x : Fin 44 → ℝ)
    (hx : ∀ i : Fin 44, |x i - (TenContactCert.solNum i : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 112)
    (evenRatio : Fin 12 → Fin 6 → ℝ)
    (wardWeight : Fin 5 → ℝ → ℝ) (forceWeight massWeight popWeight : ℝ → ℝ)
    (angleWeight : Fin 3 → ℝ → ℝ) :
    TenSharpKernelData :=
  have hsym_all (k : Fin 14) : (TenContactCert.correctedGram x k).IsHermitian := by
    ext j l
    obtain ⟨hs, hc⟩ := TenContactCert.corrected_gram_sym_ok k j l
    simp [TenContactCert.correctedGram, hs, hc]
  have hbox_all (k : Fin 14) (j l : Fin (tenGramData k).1) :
      ((tenGramData k).2.lower j l : ℝ) ≤ TenContactCert.correctedGram x k j l ∧
        TenContactCert.correctedGram x k j l ≤ ((tenGramData k).2.upper j l : ℝ) := by
    obtain ⟨hlo, hhi⟩ := TenContactCert.corrected_gram_box_ok k j l
    have hlo' : ((tenGramData k).2.lower j l : ℝ) ≤ (TenContactCert.corrEntryLower k j l : ℝ) := by
      exact_mod_cast hlo
    have hhi' : (TenContactCert.corrEntryUpper k j l : ℝ) ≤ ((tenGramData k).2.upper j l : ℝ) := by
      exact_mod_cast hhi
    cases hc : TenContactCert.corrIndex k j l with
    | none =>
      have he1 : (TenContactCert.corrEntryLower k j l : ℝ) = (TenContactCert.seedGram k j l : ℝ) := by
        simp [TenContactCert.corrEntryLower, hc]
      have he2 : (TenContactCert.corrEntryUpper k j l : ℝ) = (TenContactCert.seedGram k j l : ℝ) := by
        simp [TenContactCert.corrEntryUpper, hc]
      simp only [TenContactCert.correctedGram, hc, add_zero]
      exact ⟨by linarith, by linarith⟩
    | some c =>
      have hxc := abs_le.mp (hx c)
      have he1 : (TenContactCert.corrEntryLower k j l : ℝ) =
          (TenContactCert.seedGram k j l : ℝ) +
            ((TenContactCert.solNum c : ℝ) / (2 : ℝ) ^ 136 - 1 / (2 : ℝ) ^ 112) := by
        simp [TenContactCert.corrEntryLower, hc]
      have he2 : (TenContactCert.corrEntryUpper k j l : ℝ) =
          (TenContactCert.seedGram k j l : ℝ) +
            ((TenContactCert.solNum c : ℝ) / (2 : ℝ) ^ 136 + 1 / (2 : ℝ) ^ 112) := by
        simp [TenContactCert.corrEntryUpper, hc]
      simp only [TenContactCert.correctedGram, hc]
      exact ⟨by linarith, by linarith⟩
  { evenRatio := evenRatio
    gram := fun k => TenContactCert.correctedGram x ⟨k.val, by omega⟩
    gram_herm := fun k => hsym_all ⟨k.val, by omega⟩
    gram_in_box := fun k => hbox_all ⟨k.val, by omega⟩
    varPos := TenContactCert.correctedGram x 12
    varPos_herm := hsym_all 12
    varPos_in_box := hbox_all 12
    varNeg := TenContactCert.correctedGram x 13
    varNeg_herm := hsym_all 13
    varNeg_in_box := hbox_all 13
    wardWeight := wardWeight
    forceWeight := forceWeight
    massWeight := massWeight
    popWeight := popWeight
    angleWeight := angleWeight }

private lemma tenVariationBlock_symm {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (f : ℝ → κ → ℝ)
    (sign u v t : ℝ) :
    tenVariationBlock Q f sign u v t = tenVariationBlock Q f sign v u t := by
  unfold tenVariationBlock
  have hX : (fun i => (u - t) * f u i + (v - t) * f v i) =
      (fun i => (v - t) * f v i + (u - t) * f u i) := by
    funext i; ring
  have hY : matrixForm Q (fun i => f u i - f v i) (fun i => f u i - f v i) =
      matrixForm Q (fun i => f v i - f u i) (fun i => f v i - f u i) := by
    unfold matrixForm
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  dsimp only
  rw [hX, hY, mul_comm u v]
  ring

private lemma tenSharpKernel_eval_symm (D : TenSharpKernelData) (p : Parameters)
    (z : Configuration 10) (isOuter : Fin 10 → Prop) [DecidablePred isOuter] (i j : Fin 10) :
    D.eval p z isOuter i j = D.eval p z isOuter j i := by
  unfold TenSharpKernelData.eval baseKernel
  have hbg : blockGram D.allGrams (tenSharpFeature p D.evenRatio z) i j =
      blockGram D.allGrams (tenSharpFeature p D.evenRatio z) j i := by
    unfold blockGram
    exact Finset.sum_congr rfl fun k _ => matrixGram_symm (D.allGrams_posDef k).isHermitian _ i j
  have hdot : realDot (z i) (z j) = realDot (z j) (z i) := by
    unfold realDot; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hdsq : distanceSq z i j = distanceSq z j i := by
    simp [distanceSq, Complex.normSq_apply]; ring
  have hind (c : Fin 4) : outerAngleIndicator z isOuter c i j = outerAngleIndicator z isOuter c j i := by
    unfold outerAngleIndicator
    have hcos : pairCosine z i j = pairCosine z j i := by
      unfold pairCosine; rw [hdot, mul_comm (Complex.normSq (z i))]
    by_cases h : i ≠ j ∧ isOuter i ∧ isOuter j ∧ inOuterCosineClass c (pairCosine z i j)
    · have h' : j ≠ i ∧ isOuter j ∧ isOuter i ∧ inOuterCosineClass c (pairCosine z j i) :=
        ⟨h.1.symm, h.2.2.1, h.2.1, hcos ▸ h.2.2.2⟩
      simp [h, h']
    · have h' : ¬ (j ≠ i ∧ isOuter j ∧ isOuter i ∧ inOuterCosineClass c (pairCosine z j i)) := by
        intro h1
        exact h ⟨h1.1.symm, h1.2.2.1, h1.2.1, hcos.symm ▸ h1.2.2.2⟩
      simp [h, h']
  have hward : D.wardSum z isOuter i j = D.wardSum z isOuter j i := by
    unfold TenSharpKernelData.wardSum
    have hwc (row : Fin 5) : tenWardCorrection row (D.wardWeight row) (Complex.normSq (z i))
        (Complex.normSq (z j)) (realDot (z i) (z j)) =
      tenWardCorrection row (D.wardWeight row) (Complex.normSq (z j))
        (Complex.normSq (z i)) (realDot (z j) (z i)) := by
      unfold tenWardCorrection
      rw [hdot, mul_comm (Complex.normSq (z i)) (Complex.normSq (z j))]
      ring
    have hang (c : Fin 3) :
        (D.angleWeight c (Complex.normSq (z i)) + D.angleWeight c (Complex.normSq (z j))) *
          (outerAngleIndicator z isOuter c.castSucc i j - 2 * outerAngleIndicator z isOuter 3 i j) =
        (D.angleWeight c (Complex.normSq (z j)) + D.angleWeight c (Complex.normSq (z i))) *
          (outerAngleIndicator z isOuter c.castSucc j i - 2 * outerAngleIndicator z isOuter 3 j i) := by
      rw [hind c.castSucc, hind 3]; ring
    simp_rw [hwc, hang]
    rw [hdot, hdsq]
    ring
  have hvar : D.variationSum p z i j = D.variationSum p z j i := by
    unfold TenSharpKernelData.variationSum
    rw [hdot, tenVariationBlock_symm D.varPos, tenVariationBlock_symm D.varNeg]
  rw [hbg, hward, hvar]
  ring

/-- **Ten-Point End-to-End Sharp Master Theorem**: given any 44×44 contact system `(M, b)`
    enclosed by `TenContactCert.cert`, if the concrete parameter-free sharp kernel
    `TenSharpKernel.sharpKernel x hx` dominates `log d` on each of the 6 exact pair domains
    `tenPairRoot 0..5` for banded cyclically ordered mass-9 maximizers, then
    `exactTenConfiguration` is the **unique global ten-point maximizer**. -/
theorem ten_sharp_master
    {M : Matrix (Fin 44) (Fin 44) ℝ} {b : Fin 44 → ℝ}
    (hM : ∀ i j, |M i j - (TenContactCert.matMid i j : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 136)
    (hb : ∀ i, |b i - (TenContactCert.rhsMid i : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 136)
    (hgeom : ∀ z : Configuration 10, IsMaximizer 9 z → Function.Injective z →
      ∃ (isOuter : Fin 10 → Prop) (_ : DecidablePred isOuter) (_ : TenOuterCyclicOrder z isOuter),
        ∀ i : Fin 10, (¬ isOuter i → tenInnerBand (Complex.normSq (z i))) ∧
          (isOuter i → tenOuterBand (Complex.normSq (z i))))
    (hcover : ∀ (x : Fin 44 → ℝ) (hx : ∀ i, |x i - (TenContactCert.solNum i : ℝ) / (2 : ℝ) ^ 136| ≤ 1 / (2 : ℝ) ^ 112)
      (z : Configuration 10), IsMaximizer 9 z →
      ∀ (isOuter : Fin 10 → Prop) [DecidablePred isOuter], TenOuterCyclicOrder z isOuter →
      ∀ i j : Fin 10, i ≠ j → Complex.normSq (z i) ≤ Complex.normSq (z j) →
      ∀ cls : Fin 6, tenPairClass z isOuter cls i j →
      (tenPairRoot cls).Contains (pairVec z i j) →
      (pairVec z i j 2) ^ 2 ≤ pairVec z i j 0 * pairVec z i j 1 →
      (2 / 5 : ℝ) < gapDistance (pairVec z i j) →
      Real.log (distanceSq z i j) ≤
        (TenSharpKernel.sharpKernel x hx).eval isolatedParameters z isOuter i j) :
    IsMaximizer 10 exactTenConfiguration ∧
      (∀ z : Configuration 10, IsMaximizer 10 z → SameOrbit z exactTenConfiguration) := by
  obtain ⟨_, x, ⟨_, hx, _⟩, _⟩ := TenContactCert.contact_system_and_grams_posDef hM hb
  let D := TenSharpKernel.sharpKernel x hx
  apply sharp_ten_of_kernel_bound
  intro z hz hi
  obtain ⟨isOuter, hdec, hcyc, hband⟩ := hgeom z hz hi
  letI : DecidablePred isOuter := hdec
  refine ⟨isOuter, hdec, hcyc, D, fun i j hij => ?_⟩
  have hord_step (a b : Fin 10) (hab : a ≠ b) (hle : Complex.normSq (z a) ≤ Complex.normSq (z b)) :
      Real.log (distanceSq z a b) ≤ D.eval isolatedParameters z isOuter a b := by
    obtain ⟨⟨cls, hcls, _⟩, hroot, hgram, hdist⟩ := ten_pair_in_six_domains hz hcyc hband hab hle
    exact hcover x hx z hz isOuter hcyc a b hab hle cls hcls (hroot cls hcls) hgram hdist
  rcases le_total (Complex.normSq (z i)) (Complex.normSq (z j)) with hle | hge
  · exact hord_step i j (ne_of_lt hij) hle
  · have hstep := hord_step j i (ne_of_gt hij) hge
    have hdsym : distanceSq z i j = distanceSq z j i := by
      simp [distanceSq, Complex.normSq_apply]; ring
    rw [hdsym, tenSharpKernel_eval_symm D isolatedParameters z isOuter i j]
    exact hstep

end Mordell
