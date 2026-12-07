import Mordell.SubsetDomain
import Mordell.RationalLog
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort

/-! # Second-Order Schwarz Inequality & Sharp Removal Domains (`n = 10` and `n = 12`)

This module formalizes:
1. The **general Second-Order Schwarz Inequality** (`second_order_schwarz_of_maximizer`)
   for any proper subset `S` (`2 ≤ |S| < n`) of a global maximizer `z : Configuration n`,
   using only the vanishing of the first Taylor coefficient of `interactionPoly z S` at `0`
   and the maximum modulus principle on the unit disk (`Mathlib.Analysis.Complex.AbsMax`).
2. Kernel-checked **integer witness lower bounds** (`ten_witness_lower_bound` for mass 9,
   `twelve_witness_lower_bound` for mass 11) directly from `studies/symmetry-breaking/integer_witnesses.json`.
3. The **sharp 10-point removal domain** (`studies/maximizer-domain`):
   - `|z_i|² < 15403 / 10000`,
   - nonlinear 2-point exclusion cut, and
   - complement mass `q > 142 / 25` (equivalently `9 (u + v) + 2 t < 664 / 25`).
4. The **sharp 12-point removal domain** (`studies/twelve-point-removal-domain`):
   - `|z_i|² < 81 / 50`,
   - nonlinear 2-point exclusion cut, and
   - complement mass `q > 7573 / 1000` (equivalently `11 (u + v) + 2 t < 3427 / 100`).
-/

open scoped BigOperators ComplexConjugate Topology
open Polynomial

noncomputable section

namespace Mordell

/-! ### Part 1: Vanishing First Derivative at `0` and General Second-Order Schwarz Inequality -/

private lemma coeff_mul_one (P Q : ℂ[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma prod_linear_coeff_one {ι : Type*} (s : Finset ι) (c : ℂ) (v : ι → ℂ) :
    (∏ i ∈ s, (C c + C (v i) * X)).coeff 1 =
      if s.Nonempty then c ^ (s.card - 1) * ∑ i ∈ s, v i else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul_one]
    have hca0 : (C c + C (v a) * X).coeff 0 = c := by simp
    have hca1 : (C c + C (v a) * X).coeff 1 = v a := by simp
    have hprod0 : (∏ i ∈ s, (C c + C (v i) * X)).coeff 0 = c ^ s.card := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp [Finset.prod_const]
    rw [hca0, hca1, hprod0, ih]
    simp only [Finset.insert_nonempty, ite_true, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel, Finset.sum_insert ha]
    by_cases hs : s.Nonempty
    · rw [if_pos hs]
      have hcard : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hs.card_pos
      calc
        c * (c ^ (s.card - 1) * ∑ x ∈ s, v x) + v a * c ^ s.card
          = (c ^ (s.card - 1) * c) * ∑ x ∈ s, v x + v a * c ^ s.card := by ring
        _ = c ^ s.card * ∑ x ∈ s, v x + v a * c ^ s.card := by rw [← pow_succ, hcard]
        _ = c ^ s.card * (v a + ∑ x ∈ s, v x) := by ring
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hempty
      simp

private lemma prod_coeff_one_eq_zero {ι : Type*} (s : Finset ι) (g : ι → ℂ[X])
    (h1 : ∀ i ∈ s, (g i).coeff 1 = 0) :
    (∏ i ∈ s, g i).coeff 1 = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul_one, h1 a (Finset.mem_insert_self a s),
      ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))]
    ring

lemma interactionPoly_coeff_one_eq_zero {n : ℕ} (z : Configuration n)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (interactionPoly z S).coeff 1 = 0 := by
  rw [interactionPoly, Finset.prod_comm]
  apply prod_coeff_one_eq_zero
  intro j _
  rw [prod_linear_coeff_one, if_pos hS, sum_subsetOffset_eq_zero z hS, mul_zero]

private lemma polynomial_differentiable (P : ℂ[X]) : Differentiable ℂ (fun w : ℂ => P.eval w) := by
  intro w
  exact (P.hasDerivAt w).differentiableAt

private lemma hasDerivAt_poly_ofReal (P : ℂ[X]) (r : ℝ) :
    HasDerivAt (fun x : ℝ => P.eval (x : ℂ)) ((Polynomial.derivative P).eval (r : ℂ)) r :=
  (P.hasDerivAt (r : ℂ)).comp_ofReal

private lemma hasDerivAt_normSq_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {r : ℝ}
    (hg : HasDerivAt g g' r) :
    HasDerivAt (fun x : ℝ => Complex.normSq (g x)) (2 * (g r * conj g').re) r := by
  have hre : HasDerivAt (fun x : ℝ => (g x).re) g'.re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hg
  have him : HasDerivAt (fun x : ℝ => (g x).im) g'.im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hg
  have hsq : HasDerivAt (fun x : ℝ => (g x).re ^ 2 + (g x).im ^ 2)
      (2 * (g r).re ^ (2 - 1) * g'.re + 2 * (g r).im ^ (2 - 1) * g'.im) r :=
    (hre.pow 2).add (him.pow 2)
  convert hsq using 1
  · funext x
    simp [Complex.normSq_apply, pow_two]
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

private lemma deriv_nonneg_of_max_on_Icc {φ : ℝ → ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d 1)
    (hle : ∀ r ∈ Set.Icc (0 : ℝ) 1, φ r ≤ φ 1) :
    0 ≤ d := by
  have htend : Filter.Tendsto (slope φ 1) (𝓝[<] (1 : ℝ)) (𝓝 d) :=
    hφ.tendsto_slope.mono_left (nhdsWithin_mono 1 fun x hx => ne_of_lt hx)
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ slope φ 1 r := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with r hr
    rw [slope_def_field]
    have hnum : φ r - φ 1 ≤ 0 := sub_nonpos.mpr (hle r ⟨hr.1.le, hr.2.le⟩)
    have hden : r - 1 < 0 := sub_neg.mpr hr.2
    exact div_nonneg_of_nonpos hnum hden.le
  exact ge_of_tendsto htend hev

/-- **General Second-Order Schwarz Inequality**: for every global maximizer `z` at positive mass `q`
    and every proper subset `S` with `2 ≤ |S| < n`, let
    `δ = ((pairCount n : ℝ) / q) * subsetMass z S - |S|(|S|-1)/2` (`> 0` by `strict_subset_mass_bound`).
    Whenever `δ < 2`, the interaction polynomial `P = interactionPoly z S` satisfies
    `|P(1)|² ≤ ((δ + 2) / (2 - δ))² |P(0)|²`. -/
theorem second_order_schwarz_of_maximizer {n : ℕ} {q : ℝ} {z : Configuration n}
    (hq : 0 < q) (hz : IsMaximizer q z) {S : Finset (Fin n)}
    (hge : 2 ≤ S.card) (hlt : S.card < n)
    (hδ_lt : ((pairCount n : ℝ) / q) * subsetMass z S -
      ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) < 2) :
    Complex.normSq ((interactionPoly z S).eval 1) ≤
      ((((pairCount n : ℝ) / q) * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) + 2) /
        (2 - (((pairCount n : ℝ) / q) * subsetMass z S -
          ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2)))) ^ 2 *
        Complex.normSq ((interactionPoly z S).eval 0) := by
  have hn : 1 < n := by omega
  have hi := injective_of_maximizer hn hq hz
  have hstat := stationary_of_maximizer hn hq hz
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  let δ : ℝ := ((pairCount n : ℝ) / q) * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2)
  have hδ_pos : 0 < δ := sub_pos.mpr (strict_subset_mass_bound hq hz hge hlt)
  let P := interactionPoly z S
  have hP1 : P.eval 1 ≠ 0 := interactionPoly_eval_one_ne_zero hi S
  let f : ℂ[X] := C (P.eval 1)⁻¹ * P
  have hf1 : f.eval 1 = 1 := by simp [f, inv_mul_cancel₀ hP1]
  have hfderiv1 : (Polynomial.derivative f).eval 1 = (δ : ℂ) := by
    simp only [f, Polynomial.derivative_C_mul, eval_mul, eval_C]
    rw [interactionPoly_deriv_one hi S, ← mul_assoc, inv_mul_cancel₀ hP1, one_mul]
    exact stationary_subset_sum hi hstat hSnon
  have hfcoeff1 : f.coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul, interactionPoly_coeff_one_eq_zero z hSnon, mul_zero]
  let A : ℂ := f.eval 0
  -- Factor `f - C A = X^2 * P₂` since `(f - C A).coeff 0 = 0` and `(f - C A).coeff 1 = 0`.
  have hdvd : (X : ℂ[X]) ^ 2 ∣ (f - C A) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp [A, Polynomial.coeff_zero_eq_eval_zero]
    · simp [hfcoeff1]
  obtain ⟨P₂, hP₂⟩ := hdvd
  -- Bound `‖f.eval w‖ ≤ 1` on the closed unit disk via the maximum modulus principle.
  have hcircle (w : ℂ) (hw : ‖w‖ = 1) : ‖f.eval w‖ ≤ 1 := by
    have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    have hle : Complex.normSq (f.eval w) ≤ 1 := by
      simp only [f, eval_mul, eval_C, Complex.normSq_mul, Complex.normSq_inv]
      have hpos : 0 < Complex.normSq (P.eval 1) := Complex.normSq_pos.mpr hP1
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact interactionPoly_normSq_le_on_circle hz hi hSnon hns
    rw [Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg (f.eval w)]
  have hdisk (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : ‖f.eval w‖ ≤ 1 := by
    have hcl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (polynomial_differentiable f).diffContOnCl (fun ζ hζ => ?_) hcl
    have hsph : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ; exact hζ
    exact hcircle ζ (by simpa [Metric.mem_sphere] using hsph)
  -- Strictly `‖A‖ < 1` because `f` is non-constant (`f'(1) = δ > 0`).
  have hA_le : ‖A‖ ≤ 1 := hdisk 0 (by simp)
  have hA_lt : ‖A‖ < 1 := by
    refine lt_of_le_of_ne hA_le ?_
    intro hA1
    have hmax : IsMaxOn (norm ∘ fun w : ℂ => f.eval w) (Metric.ball (0 : ℂ) 1) 0 := by
      intro w hw
      change ‖f.eval w‖ ≤ ‖f.eval 0‖
      have : ‖f.eval 0‖ = 1 := hA1
      rw [this]
      exact hdisk w (Metric.ball_subset_closedBall hw)
    have hconst := Complex.eqOn_closedBall_of_isMaxOn_norm
      (polynomial_differentiable f).diffContOnCl hmax
    have hsub_zero : f - C A = 0 := by
      by_contra hne
      have hinf : Set.Infinite {w : ℂ | w ∈ Metric.closedBall (0 : ℂ) 1} := by
        have hsub : (fun r : ℝ => (r : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := by
          rintro _ ⟨r, hr, rfl⟩
          simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg hr.1]; exact hr.2
        exact ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image
          (fun _ _ _ _ h => Complex.ofReal_injective h)).mono hsub
      have hroots : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, (f - C A).IsRoot w := by
        intro w hw
        simp only [Polynomial.IsRoot, eval_sub, eval_C, sub_eq_zero]
        exact hconst hw
      have hfin : {w : ℂ | (f - C A).IsRoot w}.Finite := (f - C A).roots.toFinset.finite_toSet.subset
        (fun w hw => by simpa [Polynomial.mem_roots hne] using hw)
      exact hinf (hfin.subset fun w hw => hroots w hw)
    have hfeq : f = C A := sub_eq_zero.mp hsub_zero
    have hfd0 : (Polynomial.derivative f).eval 1 = 0 := by rw [hfeq]; simp
    rw [hfderiv1] at hfd0
    have : δ = 0 := Complex.ofReal_eq_zero.mp hfd0
    linarith
  have hA_ns_lt : Complex.normSq A < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg A]
  -- Blaschke quotient `g(w) = P₂(w) / (1 - conj A * f(w))` satisfies `‖g(w)‖ ≤ 1` on `closedBall 0 1`.
  have hden_ne (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : 1 - conj A * f.eval w ≠ 0 := by
    intro h0
    have heq : conj A * f.eval w = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
    have hle : ‖A‖ * ‖f.eval w‖ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg A) (hdisk w hw)
    linarith
  let g : ℂ → ℂ := fun w => P₂.eval w / (1 - conj A * f.eval w)
  have hg_diff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) := by
    have hopen : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) := by
      intro w hw
      have hnum : DifferentiableWithinAt ℂ (fun w : ℂ => P₂.eval w) (Metric.closedBall 0 1) w :=
        (polynomial_differentiable P₂ w).differentiableWithinAt
      have hden : DifferentiableWithinAt ℂ (fun w : ℂ => 1 - conj A * f.eval w)
          (Metric.closedBall 0 1) w :=
        ((differentiableAt_const (1 : ℂ)).sub
          ((differentiableAt_const (conj A)).mul (polynomial_differentiable f w))).differentiableWithinAt
      exact hnum.div hden (hden_ne w hw)
    exact ⟨hopen.mono Metric.ball_subset_closedBall,
      by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hopen.continuousOn⟩
  have hg_disk (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : ‖g w‖ ≤ 1 := by
    have hcl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_diff (fun ζ hζ => ?_) hcl
    have hsph : ‖ζ‖ = 1 := by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
      simpa [Metric.mem_sphere] using hζ
    have hζ_cl : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, hsph]
    have hP2_eval : f.eval ζ - A = ζ ^ 2 * P₂.eval ζ := by
      have h := congrArg (Polynomial.eval ζ) hP₂
      simpa [eval_sub, eval_C, eval_mul, eval_pow, eval_X] using h
    have hnorm_P2 : Complex.normSq (P₂.eval ζ) = Complex.normSq (f.eval ζ - A) := by
      have h1 := congrArg Complex.normSq hP2_eval
      have hζ1 : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hsph, one_pow]
      rw [Complex.normSq_mul, map_pow, hζ1, one_pow, one_mul] at h1
      exact h1.symm
    -- Blaschke algebraic identity: `|1 - conj A * w|² - |w - A|² = (1 - |A|²)(1 - |w|²) ≥ 0`.
    have hblaschke : Complex.normSq (f.eval ζ - A) ≤ Complex.normSq (1 - conj A * f.eval ζ) := by
      have hid : Complex.normSq (1 - conj A * f.eval ζ) - Complex.normSq (f.eval ζ - A) =
          (1 - Complex.normSq A) * (1 - Complex.normSq (f.eval ζ)) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hfw : Complex.normSq (f.eval ζ) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [hcircle ζ hsph, norm_nonneg (f.eval ζ)]
      nlinarith
    have hden_pos : 0 < ‖1 - conj A * f.eval ζ‖ := norm_pos_iff.mpr (hden_ne ζ hζ_cl)
    change ‖P₂.eval ζ / (1 - conj A * f.eval ζ)‖ ≤ 1
    rw [norm_div, div_le_one hden_pos]
    have hns_le : Complex.normSq (P₂.eval ζ) ≤ Complex.normSq (1 - conj A * f.eval ζ) := by
      rw [hnorm_P2]; exact hblaschke
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns_le
    nlinarith [norm_nonneg (P₂.eval ζ), norm_nonneg (1 - conj A * f.eval ζ)]
  -- Differentiate `φ(r) = |P₂(r)|² - |1 - conj A * f(r)|²` at `r = 1⁻`.
  let φ : ℝ → ℝ := fun r =>
    Complex.normSq (P₂.eval (r : ℂ)) - Complex.normSq (1 - conj A * f.eval (r : ℂ))
  have hP2_1 : P₂.eval 1 = 1 - A := by
    have h := congrArg (Polynomial.eval (1 : ℂ)) hP₂
    simpa [hf1] using h.symm
  have hP2_deriv1 : (Polynomial.derivative P₂).eval 1 = (δ : ℂ) - 2 * (1 - A) := by
    have hd := congrArg (fun Q => (Polynomial.derivative Q).eval (1 : ℂ)) hP₂
    simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Nat.cast_ofNat, mul_one, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      one_pow, one_mul, hfderiv1, hP2_1] at hd
    linear_combination -hd
  have hφ1 : φ 1 = 0 := by
    simp only [φ, Complex.ofReal_one, hP2_1, hf1, mul_one]
    have hconj : 1 - conj A = conj (1 - A) := by simp
    rw [hconj, Complex.normSq_conj, sub_self]
  have hφ_le (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : φ r ≤ φ 1 := by
    rw [hφ1]
    have hr_cl : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg hr.1]; exact hr.2
    have hle := hg_disk (r : ℂ) hr_cl
    have hden_pos : 0 < ‖1 - conj A * f.eval (r : ℂ)‖ := norm_pos_iff.mpr (hden_ne (r : ℂ) hr_cl)
    change ‖P₂.eval (r : ℂ) / (1 - conj A * f.eval (r : ℂ))‖ ≤ 1 at hle
    rw [norm_div, div_le_one hden_pos] at hle
    have hsq : Complex.normSq (P₂.eval (r : ℂ)) ≤ Complex.normSq (1 - conj A * f.eval (r : ℂ)) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (P₂.eval (r : ℂ)), norm_nonneg (1 - conj A * f.eval (r : ℂ))]
    linarith
  have hφ_deriv : HasDerivAt φ (2 * (δ * (1 - Complex.normSq A) - 2 * Complex.normSq (1 - A))) 1 := by
    have hd1 := hasDerivAt_normSq_of_hasDerivAt (hasDerivAt_poly_ofReal P₂ 1)
    have hf_r : HasDerivAt (fun x : ℝ => 1 - conj A * f.eval (x : ℂ))
        (-(conj A * (Polynomial.derivative f).eval ((1 : ℝ) : ℂ))) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (1 : ℂ)).sub
        ((hasDerivAt_poly_ofReal f 1).const_mul (conj A))
    have hd2 := hasDerivAt_normSq_of_hasDerivAt hf_r
    convert hd1.sub hd2 using 1
    simp only [Complex.ofReal_one, hP2_1, hP2_deriv1, hf1, hfderiv1, mul_one,
      map_neg, map_sub, map_mul, map_one, Complex.conj_ofReal, Complex.conj_conj,
      map_ofNat]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hderiv_nn := deriv_nonneg_of_max_on_Icc hφ_deriv hφ_le
  -- From `2 * normSq (1 - A) ≤ δ * (1 - normSq A)` deduce `2 - δ ≤ (δ + 2) * ‖A‖`.
  have h1mA : 1 - ‖A‖ ≤ ‖1 - A‖ := by
    have := norm_sub_norm_le (1 : ℂ) A
    simpa using this
  have h1mA_pos : 0 < 1 - ‖A‖ := sub_pos.mpr hA_lt
  have hns_le : (1 - ‖A‖) ^ 2 ≤ Complex.normSq (1 - A) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hns_A : 1 - Complex.normSq A = (1 - ‖A‖) * (1 + ‖A‖) := by
    rw [Complex.normSq_eq_norm_sq]; ring
  have hlin : 2 * (1 - ‖A‖) ≤ δ * (1 + ‖A‖) := by
    have hmul : 2 * (1 - ‖A‖) ^ 2 ≤ δ * ((1 - ‖A‖) * (1 + ‖A‖)) := by nlinarith
    nlinarith
  have hA_lower : 2 - δ ≤ (δ + 2) * ‖A‖ := by linarith
  have h2mδ : 0 < 2 - δ := sub_pos.mpr hδ_lt
  have hsq_A : (2 - δ) ^ 2 ≤ (δ + 2) ^ 2 * Complex.normSq A := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg A]
  have hA_eq : Complex.normSq A = Complex.normSq (P.eval 0) / Complex.normSq (P.eval 1) := by
    simp [A, f, Complex.normSq_mul, div_eq_inv_mul]
  rw [hA_eq] at hsq_A
  have hP1_pos : 0 < Complex.normSq (P.eval 1) := Complex.normSq_pos.mpr hP1
  have hcleared : (2 - δ) ^ 2 * Complex.normSq (P.eval 1) ≤
      (δ + 2) ^ 2 * Complex.normSq (P.eval 0) := by
    have h1 := mul_le_mul_of_nonneg_right hsq_A hP1_pos.le
    have hrhs : (δ + 2) ^ 2 * (Complex.normSq (P.eval 0) / Complex.normSq (P.eval 1)) *
        Complex.normSq (P.eval 1) = (δ + 2) ^ 2 * Complex.normSq (P.eval 0) := by
      field_simp [hP1_pos.ne']
    linarith
  change Complex.normSq (P.eval 1) ≤ ((δ + 2) / (2 - δ)) ^ 2 * Complex.normSq (P.eval 0)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos h2mδ 2)]
  linarith

/-! ### Part 2: Exact Subset Distance-Product Factorizations -/

/-- For any subset `S` of cardinality `k` in `Configuration n`, the centered sub-configuration
    `k ↦ z (e k) - subsetMean z S` has mass `subsetMass z S` and its distance product equals
    the internal distance product over pairs inside `S`. -/
private lemma centered_subset_mass_and_prod {n k : ℕ} (z : Configuration n)
    (S : Finset (Fin n)) (hcard : S.card = k) :
    let e := S.orderEmbOfFin hcard
    let zS : Configuration k := fun a => z (e a) - subsetMean z S
    mass zS = subsetMass z S ∧
      distanceProduct zS = ∏ i ∈ S, ∏ j ∈ S, if i < j then distanceSq z i j else 1 := by
  intro e zS
  constructor
  · unfold mass subsetMass
    have hsum : (∑ a : Fin k, Complex.normSq (z (e a) - subsetMean z S)) =
        ∑ i ∈ Finset.univ.image e, Complex.normSq (z i - subsetMean z S) := by
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    have himg : Finset.univ.image e = S := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact S.orderEmbOfFin_mem hcard a
      · intro hi
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact hmem
    simpa [zS, himg] using hsum
  · unfold distanceProduct
    have hsub (a b : Fin k) : distanceSq zS a b = distanceSq z (e a) (e b) := by
      simp [distanceSq, zS]
    have himg : Finset.univ.image e = S := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact S.orderEmbOfFin_mem hcard a
      · intro hi
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact hmem
    have hinner (a : Fin k) :
        (∏ b : Fin k, if a < b then distanceSq zS a b else 1) =
          ∏ j ∈ S, if e a < j then distanceSq z (e a) j else 1 := by
      rw [← himg, Finset.prod_image (fun _ _ _ _ h => e.injective h)]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [e.lt_iff_lt, hsub]
    simp_rw [hinner]
    rw [← himg, Finset.prod_image (fun _ _ _ _ h => e.injective h)]

private lemma distanceProduct_erase_one {n m : ℕ} (z : Configuration n)
    (i : Fin n) (hcard : (Finset.univ.erase i).card = m) :
    let S := Finset.univ.erase i
    let e := S.orderEmbOfFin hcard
    let zS : Configuration m := fun a => z (e a) - subsetMean z S
    distanceProduct z = distanceProduct zS * Complex.normSq ((interactionPoly z S).eval 1) := by
  intro S e zS
  have hprodS := (centered_subset_mass_and_prod z S hcard).2
  change distanceProduct zS = ∏ p ∈ S, ∏ q ∈ S, if p < q then distanceSq z p q else 1 at hprodS
  have hcross : Complex.normSq ((interactionPoly z S).eval 1) =
      ∏ p ∈ S, distanceSq z p i := by
    rw [interactionPoly_eval_one, map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hcompl : Sᶜ = {i} := by ext j; simp [S]
    rw [hcompl, Finset.prod_singleton, distanceSq]
  rw [hprodS, hcross]
  unfold distanceProduct
  have hsplit : (∏ p : Fin n, ∏ q : Fin n, if p < q then distanceSq z p q else 1) =
      (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ p ≠ i ∧ q ≠ i then distanceSq z p q else 1) *
      (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ (p = i ∨ q = i) then distanceSq z p q else 1) := by
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
    by_cases hlt : p < q <;> by_cases hp : p = i <;> by_cases hq : q = i <;> simp [hlt, hp, hq]
  rw [hsplit]
  congr 1
  · have h1 (p : Fin n) :
        (∏ q : Fin n, if p < q ∧ p ≠ i ∧ q ≠ i then distanceSq z p q else 1) =
          if p ∈ S then ∏ q ∈ S, if p < q then distanceSq z p q else 1 else 1 := by
      by_cases hp : p = i
      · simp [S, hp]
      · have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
        rw [if_pos hpS]
        have hrew (q : Fin n) :
            (if p < q ∧ p ≠ i ∧ q ≠ i then distanceSq z p q else 1) =
              if q ∈ S then (if p < q then distanceSq z p q else 1) else 1 := by
          by_cases hq : q = i <;> by_cases hlt : p < q <;> simp [S, hp, hq, hlt]
        simp_rw [hrew, ← Finset.prod_filter]
        refine Finset.prod_congr (by ext q; simp) (fun _ _ => rfl)
    simp_rw [h1]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext p; simp) (fun _ _ => rfl)
  · have h2 : (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ (p = i ∨ q = i) then distanceSq z p q else 1) =
        (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ p = i then distanceSq z p q else 1) *
        (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ q = i then distanceSq z p q else 1) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
      by_cases hlt : p < q
      · by_cases hp : p = i <;> by_cases hq : q = i
        · exact ((ne_of_lt hlt) (hp.trans hq.symm)).elim
        · simp [hp, hq]
        · simp [hp, hq]
        · simp [hlt, hp, hq]
      · simp [hlt]
    rw [h2]
    have ha : (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ p = i then distanceSq z p q else 1) =
        ∏ p ∈ S, if i < p then distanceSq z p i else 1 := by
      rw [Finset.prod_comm]
      have hin (q : Fin n) :
          (∏ p : Fin n, if p < q ∧ p = i then distanceSq z p q else 1) =
            if q ∈ S then (if i < q then distanceSq z q i else 1) else 1 := by
        by_cases hq : q = i
        · subst hq
          have : ∀ p : Fin n, ¬(p < q ∧ p = q) := fun p ⟨h1, h2⟩ => (ne_of_lt h1) h2
          simp [S, this]
        · have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩
          rw [if_pos hqS, Finset.prod_eq_single i]
          · by_cases hlt : i < q
            · simp [hlt, distanceSq_symm]
            · simp [hlt]
          · intro p _ hpi; simp [hpi]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [hin]
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext q; simp) (fun _ _ => rfl)
    have hb : (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ q = i then distanceSq z p q else 1) =
        ∏ p ∈ S, if p < i then distanceSq z p i else 1 := by
      have hin (p : Fin n) :
          (∏ q : Fin n, if p < q ∧ q = i then distanceSq z p q else 1) =
            if p ∈ S then (if p < i then distanceSq z p i else 1) else 1 := by
        by_cases hp : p = i
        · subst hp
          have : ∀ q : Fin n, ¬(p < q ∧ q = p) := fun q ⟨h1, h2⟩ => (ne_of_lt h1) h2.symm
          simp [S, this]
        · have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
          rw [if_pos hpS, Finset.prod_eq_single i]
          · by_cases hlt : p < i <;> simp [hlt]
          · intro q _ hqi; simp [hqi]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [hin]
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext p; simp) (fun _ _ => rfl)
    rw [ha, hb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p ≠ i := (Finset.mem_erase.mp hp).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, hlt.not_gt]
    · simp [hgt, hgt.not_gt]

private lemma distanceProduct_erase_two {n m : ℕ} (z : Configuration n)
    {i j : Fin n} (hij : i ≠ j) (hcard : ((Finset.univ.erase i).erase j).card = m) :
    let S := (Finset.univ.erase i).erase j
    let e := S.orderEmbOfFin hcard
    let zS : Configuration m := fun a => z (e a) - subsetMean z S
    distanceProduct z =
      distanceProduct zS * distanceSq z i j * Complex.normSq ((interactionPoly z S).eval 1) := by
  intro S e zS
  have hprodS := (centered_subset_mass_and_prod z S hcard).2
  change distanceProduct zS = ∏ p ∈ S, ∏ q ∈ S, if p < q then distanceSq z p q else 1 at hprodS
  have hcompl : Sᶜ = {i, j} := by
    ext k; simp [S, or_comm]
  have hcross : Complex.normSq ((interactionPoly z S).eval 1) =
      ∏ p ∈ S, (distanceSq z p i * distanceSq z p j) := by
    rw [interactionPoly_eval_one, map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hcompl, Finset.prod_pair hij, Complex.normSq_mul, distanceSq, distanceSq]
  rw [hprodS, hcross]
  -- Split `distanceProduct z` into `(S, S)`, `{i, j}`, and cross `(S, {i, j})`.
  have hpair_ij : (∏ p : Fin n, ∏ q : Fin n,
      if p < q ∧ p ∉ S ∧ q ∉ S then distanceSq z p q else 1) = distanceSq z i j := by
    have hnotS (k : Fin n) : k ∉ S ↔ k = i ∨ k = j := by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not]; tauto
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Finset.prod_eq_single i]
      · rw [Finset.prod_eq_single j]
        · simp [hlt, hnotS]
        · intro q _ hqj
          by_cases hq : q ∉ S
          · rcases (hnotS q).mp hq with rfl | rfl
            · simp
            · exact (hqj rfl).elim
          · simp [hq]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro p _ hpi
        refine Finset.prod_eq_one fun q _ => ?_
        by_cases h : p < q ∧ p ∉ S ∧ q ∉ S
        · rcases (hnotS p).mp h.2.1 with rfl | rfl
          · exact (hpi rfl).elim
          · rcases (hnotS q).mp h.2.2 with rfl | rfl
            · exact ((lt_asymm hlt) h.1).elim
            · exact (lt_irrefl _ h.1).elim
        · simp [h]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.prod_eq_single j]
      · rw [Finset.prod_eq_single i]
        · simp [hgt, hnotS, distanceSq_symm]
        · intro q _ hqi
          by_cases hq : q ∉ S
          · rcases (hnotS q).mp hq with rfl | rfl
            · exact (hqi rfl).elim
            · simp
          · simp [hq]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro p _ hpj
        refine Finset.prod_eq_one fun q _ => ?_
        by_cases h : p < q ∧ p ∉ S ∧ q ∉ S
        · rcases (hnotS p).mp h.2.1 with rfl | rfl
          · rcases (hnotS q).mp h.2.2 with rfl | rfl
            · exact (lt_irrefl _ h.1).elim
            · exact ((lt_asymm hgt) h.1).elim
          · exact (hpj rfl).elim
        · simp [h]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hsame : (∏ p : Fin n, ∏ q : Fin n,
      if p < q ∧ p ∈ S ∧ q ∈ S then distanceSq z p q else 1) =
      ∏ p ∈ S, ∏ q ∈ S, if p < q then distanceSq z p q else 1 := by
    have h1 (p : Fin n) : (∏ q : Fin n, if p < q ∧ p ∈ S ∧ q ∈ S then distanceSq z p q else 1) =
        if p ∈ S then ∏ q ∈ S, if p < q then distanceSq z p q else 1 else 1 := by
      by_cases hp : p ∈ S
      · rw [if_pos hp]
        have hrew (q : Fin n) :
            (if p < q ∧ p ∈ S ∧ q ∈ S then distanceSq z p q else 1) =
              if q ∈ S then (if p < q then distanceSq z p q else 1) else 1 := by
          by_cases hq : q ∈ S <;> by_cases hlt : p < q <;> simp [hp, hq, hlt]
        simp_rw [hrew, ← Finset.prod_filter]
        refine Finset.prod_congr (by ext q; simp) (fun _ _ => rfl)
      · simp [hp]
    simp_rw [h1]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext p; simp) (fun _ _ => rfl)
  have hcross_eq : (∏ p : Fin n, ∏ q : Fin n,
      if p < q ∧ ¬(p ∈ S ↔ q ∈ S) then distanceSq z p q else 1) =
      ∏ p ∈ S, (distanceSq z p i * distanceSq z p j) := by
    have h1 : (∏ p : Fin n, ∏ q : Fin n,
        if p < q ∧ ¬(p ∈ S ↔ q ∈ S) then distanceSq z p q else 1) =
        (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ p ∈ S ∧ q ∉ S then distanceSq z p q else 1) *
        (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ p ∉ S ∧ q ∈ S then distanceSq z p q else 1) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
      by_cases hlt : p < q <;> by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hlt, hp, hq]
    rw [h1]
    have hswap : (∏ p : Fin n, ∏ q : Fin n, if p < q ∧ p ∉ S ∧ q ∈ S then distanceSq z p q else 1) =
        ∏ p : Fin n, ∏ q : Fin n, if q < p ∧ p ∈ S ∧ q ∉ S then distanceSq z p q else 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
      by_cases h : q < p ∧ q ∉ S ∧ p ∈ S
      · have h' : q < p ∧ p ∈ S ∧ q ∉ S := ⟨h.1, h.2.2, h.2.1⟩
        simp only [if_pos h, if_pos h', distanceSq_symm]
      · have h' : ¬(q < p ∧ p ∈ S ∧ q ∉ S) := fun ⟨a, b, c⟩ => h ⟨a, c, b⟩
        simp [if_neg h, if_neg h']
    rw [hswap]
    simp_rw [← Finset.prod_mul_distrib]
    have hmerge : (∏ p : Fin n, ∏ q : Fin n,
        (if p < q ∧ p ∈ S ∧ q ∉ S then distanceSq z p q else 1) *
        (if q < p ∧ p ∈ S ∧ q ∉ S then distanceSq z p q else 1)) =
        ∏ p : Fin n, ∏ q : Fin n, if p ∈ S ∧ q ∉ S then distanceSq z p q else 1 := by
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
      by_cases hp : p ∈ S <;> by_cases hq : q ∈ S
      · simp [hp, hq]
      · have hne : p ≠ q := fun h => hq (h ▸ hp)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hp, hq, hlt, hlt.not_gt]
        · simp [hp, hq, hgt, hgt.not_gt]
      · simp [hp, hq]
      · simp [hp, hq]
    rw [hmerge]
    have hin (p : Fin n) : (∏ q : Fin n, if p ∈ S ∧ q ∉ S then distanceSq z p q else 1) =
        if p ∈ S then distanceSq z p i * distanceSq z p j else 1 := by
      by_cases hp : p ∈ S
      · simp only [hp, true_and, ite_true]
        rw [← Finset.prod_filter]
        have hf : Finset.univ.filter (fun q : Fin n => q ∉ S) = {i, j} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_singleton, not_and]
          tauto
        rw [hf, Finset.prod_pair hij]
      · simp [hp]
    simp_rw [hin]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext p; simp) (fun _ _ => rfl)
  rw [← hsame, ← hpair_ij, ← hcross_eq]
  unfold distanceProduct
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
  by_cases hlt : p < q <;> by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hlt, hp, hq]

/-! ### Part 3: Kernel-Checked Integer Witness Lower Bounds (`n = 10` and `n = 12`) -/

private def listMassInt {n : ℕ} (pts : Fin n → ℤ × ℤ) : ℤ :=
  ((List.finRange n).map fun i => (pts i).1 ^ 2 + (pts i).2 ^ 2).sum

private def listProdInt {n : ℕ} (pts : Fin n → ℤ × ℤ) : ℤ :=
  ((List.finRange n).map fun i =>
    ((List.finRange n).map fun j =>
      if i.val < j.val then ((pts i).1 - (pts j).1) ^ 2 + ((pts i).2 - (pts j).2) ^ 2 else 1).prod).prod

private def tenWitnessPts (i : Fin 10) : ℤ × ℤ :=
  match i.val with
  | 0 => (35366156, 0)
  | 1 => (-35366156, 0)
  | 2 => (103612391, 46389391)
  | 3 => (38969722, 99842251)
  | 4 => (-38969722, 99842251)
  | 5 => (-103612391, 46389391)
  | 6 => (-103612391, -46389391)
  | 7 => (-38969722, -99842251)
  | 8 => (38969722, -99842251)
  | 9 => (103612391, -46389391)
  | _ => (0, 0)

private theorem tenWitness_check :
    0 < listMassInt tenWitnessPts ∧
      97 * 9 ^ 9 * (listMassInt tenWitnessPts) ^ 45 < 80 * 9 ^ 45 * listProdInt tenWitnessPts := by
  decide +kernel

private def twelveWitnessPts (i : Fin 12) : ℤ × ℤ :=
  match i.val with
  | 0 => (10849871, -42245135)
  | 1 => (-42010296, 11726304)
  | 2 => (105361180, 45483493)
  | 3 => (31160425, 30518831)
  | 4 => (-26974098, 105026541)
  | 5 => (-92070450, 68503712)
  | 6 => (-114239013, -10916699)
  | 7 => (-13290729, -113987205)
  | 8 => (66573645, -93475538)
  | 9 => (104442701, -29153016)
  | 10 => (47665368, 104392236)
  | 11 => (-77468603, -75873524)
  | _ => (0, 0)

private theorem twelveWitness_check :
    0 < listMassInt twelveWitnessPts ∧
      833371806900 * (listMassInt twelveWitnessPts) ^ 66 <
        11 ^ 66 * listProdInt twelveWitnessPts := by
  decide +kernel

private lemma distanceProduct_ge_of_intWitness {n : ℕ} {q L : ℝ}
    (pts : Fin n → ℤ × ℤ) (hq : 0 < q)
    (hDpos : 0 < listMassInt pts)
    (hineq : L * (listMassInt pts : ℝ) ^ pairCount n <
      q ^ pairCount n * (listProdInt pts : ℝ))
    {z : Configuration n} (hz : IsMaximizer q z) :
    L < distanceProduct z := by
  let w : Configuration n := fun i => ((pts i).1 : ℂ) + ((pts i).2 : ℂ) * Complex.I
  have hw_mass : mass w = (listMassInt pts : ℝ) := by
    have hl : listMassInt pts = ∑ i : Fin n, ((pts i).1 ^ 2 + (pts i).2 ^ 2) := by
      rw [listMassInt, ← Fin.sum_univ_def]
    rw [hl]
    unfold mass
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, Complex.normSq_apply, pow_two]
  have hw_prod : distanceProduct w = (listProdInt pts : ℝ) := by
    have hl : listProdInt pts = ∏ i : Fin n, ∏ j : Fin n,
        if i < j then ((pts i).1 - (pts j).1) ^ 2 + ((pts i).2 - (pts j).2) ^ 2 else 1 := by
      simp only [listProdInt, ← Fin.prod_univ_def, Fin.lt_def]
    rw [hl]
    unfold distanceProduct
    push_cast
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · simp [distanceSq, w, Complex.normSq_apply, pow_two]
    · norm_num
  have hDreal : (0 : ℝ) < mass w := by rw [hw_mass]; exact_mod_cast hDpos
  let s : ℂ := (Real.sqrt (q / mass w) : ℝ)
  have hs : Complex.normSq s = q / mass w := by
    simp only [s, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (div_pos hq hDreal).le]
  have hms : mass (scale s w) = q := by
    rw [mass_scale, hs, div_mul_cancel₀ _ hDreal.ne']
  have hle := hz.2 (scale s w) hms
  rw [distanceProduct_scale, hs, div_pow] at hle
  have hDpow : 0 < mass w ^ pairCount n := pow_pos hDreal _
  have hlt : L < q ^ pairCount n / mass w ^ pairCount n * distanceProduct w := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hDpow]
    rw [hw_mass, hw_prod]
    exact hineq
  exact hlt.trans_le hle

/-- Every mass-9 ten-point global maximizer satisfies `distanceProduct z > (97 / 80) * 9 ^ 9`. -/
theorem ten_witness_lower_bound {z : Configuration 10} (hz : IsMaximizer 9 z) :
    (97 / 80 : ℝ) * 9 ^ 9 < distanceProduct z := by
  have hpc : pairCount 10 = 45 := by decide
  refine distanceProduct_ge_of_intWitness tenWitnessPts (by norm_num) tenWitness_check.1 ?_ hz
  rw [hpc]
  have hcast : (97 : ℝ) * 9 ^ 9 * (listMassInt tenWitnessPts : ℝ) ^ 45 <
      80 * 9 ^ 45 * (listProdInt tenWitnessPts : ℝ) := by
    exact_mod_cast tenWitness_check.2
  have h80 : (0 : ℝ) < 80 := by norm_num
  have hdiv := div_lt_div_of_pos_right hcast h80
  convert hdiv using 1 <;> ring

/-- Every mass-11 twelve-point global maximizer satisfies `distanceProduct z > 833371806900`. -/
theorem twelve_witness_lower_bound {z : Configuration 12} (hz : IsMaximizer 11 z) :
    (833371806900 : ℝ) < distanceProduct z := by
  have hpc : pairCount 12 = 66 := by decide
  refine distanceProduct_ge_of_intWitness twelveWitnessPts (by norm_num) twelveWitness_check.1 ?_ hz
  rw [hpc]
  exact_mod_cast twelveWitness_check.2

/-! ### Part 4: Sharp Upper-Bound Hypotheses & Monotonicity Helpers -/

/-- Exact nine-point sharp upper bound (`studies/nine-point-global`):
    every 9-point configuration of mass `q` satisfies `distanceProduct z ≤ q ^ 36 / 8 ^ 28`. -/
def NineSharpBound : Prop :=
  ∀ z : Configuration 9, distanceProduct z ≤ mass z ^ 36 / 8 ^ 28

/-- Exact eight-point sharp upper bound (`studies/eight-point-global`):
    every 8-point configuration of mass `q` satisfies `distanceProduct z ≤ q ^ 28 / 7 ^ 21`. -/
def EightSharpBound : Prop :=
  ∀ z : Configuration 8, distanceProduct z ≤ mass z ^ 28 / 7 ^ 21

/-- Finite-`m` disk-smearing upper bound (`studies/asymptotics/proof.tex`, Theorem `thm:finite`):
    every `m`-point configuration of mass `q` satisfies
    `distanceProduct z ≤ √(m^m) * (2 q / (m - 1)) ^ pairCount m * exp (- pairCount m / 2)`. -/
def DiskSmearingUpperBound (m : ℕ) : Prop :=
  ∀ z : Configuration m,
    distanceProduct z ≤
      Real.sqrt ((m : ℝ) ^ m) * (2 * mass z / ((m : ℝ) - 1)) ^ pairCount m *
        Real.exp (-((pairCount m : ℝ) / 2))

private lemma inv_add_inv_ge_one {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2) :
    1 ≤ 1 / (δ + 2) + 1 / (2 - δ) := by
  have h1 : 0 < δ + 2 := by linarith
  have h3 : 0 < 2 - δ := by linarith
  have hcomb : 1 / (δ + 2) + 1 / (2 - δ) = 4 / ((δ + 2) * (2 - δ)) := by
    field_simp [h1.ne', h3.ne']; ring
  rw [hcomb, one_le_div (mul_pos h1 h3)]
  nlinarith

private lemma exp_half_ge_compact : (164872 / 100000 : ℝ) ≤ Real.exp (1 / 2) := by
  have hrat : logUpperRat 5 (164872 / 100000) ≤ (1 / 2 : ℚ) := by decide +kernel
  have hratR : (logUpperRat 5 (164872 / 100000) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hrat
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hratR
  have hlog : Real.log ((164872 / 100000 : ℚ) : ℝ) ≤ 1 / 2 :=
    (logUpperRat_sound (y := 164872 / 100000) (by norm_num) 5).trans hratR
  have hpos : (0 : ℝ) < (164872 / 100000 : ℝ) := by norm_num
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (by simpa using hlog)

private lemma hasDerivAt_log_linear (a b x : ℝ) (hpos : 0 < a + b * x) :
    HasDerivAt (fun t : ℝ => Real.log (a + b * t)) (b / (a + b * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ => a + b * t) (0 + b * 1) x :=
    (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)
  rw [zero_add, mul_one] at hlin
  exact hlin.log hpos.ne'

private lemma centered_sum_erase_one {n : ℕ} {z : Configuration n}
    (hcenter : (∑ k : Fin n, z k) = 0) (i : Fin n) :
    (∑ k ∈ Finset.univ.erase i, z k) = -z i := by
  have h := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
  linear_combination h + hcenter

private lemma centered_sum_erase_two {n : ℕ} {z : Configuration n}
    (hcenter : (∑ k : Fin n, z k) = 0) {i j : Fin n} (hij : i ≠ j) :
    (∑ k ∈ (Finset.univ.erase i).erase j, z k) = -(z i + z j) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h1 := Finset.add_sum_erase (Finset.univ.erase i) z hj
  have h2 := centered_sum_erase_one hcenter i
  linear_combination h1 + h2

private lemma erase_two_mass_formula {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 2 < n) (hm : mass z = q) (hcenter : (∑ k : Fin n, z k) = 0)
    {i j : Fin n} (hij : i ≠ j) :
    let S := (Finset.univ.erase i).erase j
    subsetMass z S =
      q - ((n : ℝ) - 1) / ((n : ℝ) - 2) * (Complex.normSq (z i) + Complex.normSq (z j)) -
        2 / ((n : ℝ) - 2) * realDot (z i) (z j) := by
  intro S
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = n - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsumS : (∑ k ∈ S, z k) = -(z i + z j) := centered_sum_erase_two hcenter hij
  have hmean : subsetMean z S = -(z i + z j) / ((n - 2 : ℕ) : ℂ) := by
    rw [subsetMean, hsumS, hcard]
  have hnormS : (∑ k ∈ S, Complex.normSq (z k)) = q - Complex.normSq (z i) - Complex.normSq (z j) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z k)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => Complex.normSq (z k)) hj
    change Complex.normSq (z i) + ∑ k ∈ Finset.univ.erase i, Complex.normSq (z k) = mass z at h1
    linarith
  have hid := subset_mass_identity z hSnon
  rw [hnormS, hcard, hmean, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_natCast] at hid
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast] at hid
  have hadd : Complex.normSq (z i + z j) =
      Complex.normSq (z i) + Complex.normSq (z j) + 2 * realDot (z i) (z j) := by
    rw [Complex.normSq_add]
    rfl
  rw [hadd] at hid
  have hdiv : ((n : ℝ) - 2) *
      ((Complex.normSq (z i) + Complex.normSq (z j) + 2 * realDot (z i) (z j)) /
        (((n : ℝ) - 2) * ((n : ℝ) - 2))) =
      (Complex.normSq (z i) + Complex.normSq (z j) + 2 * realDot (z i) (z j)) / ((n : ℝ) - 2) := by
    field_simp [hn2.ne']
  rw [hdiv] at hid
  have halg : q - Complex.normSq (z i) - Complex.normSq (z j) -
      (Complex.normSq (z i) + Complex.normSq (z j) + 2 * realDot (z i) (z j)) / ((n : ℝ) - 2) =
      q - ((n : ℝ) - 1) / ((n : ℝ) - 2) * (Complex.normSq (z i) + Complex.normSq (z j)) -
        2 / ((n : ℝ) - 2) * realDot (z i) (z j) := by
    field_simp [hn2.ne']
    ring
  linarith

private lemma erase_one_eval0_normSq {n : ℕ} {z : Configuration n}
    (hn : 1 < n) (hcenter : (∑ k : Fin n, z k) = 0) (i : Fin n) :
    let S := Finset.univ.erase i
    Complex.normSq ((interactionPoly z S).eval 0) =
      (((n : ℝ) / ((n : ℝ) - 1)) ^ 2 * Complex.normSq (z i)) ^ (n - 1) := by
  intro S
  have hcard : S.card = n - 1 := by simp [S]
  have hmean : subsetMean z S = -z i / ((n - 1 : ℕ) : ℂ) := by
    rw [subsetMean, centered_sum_erase_one hcenter i, hcard]
  have hcompl : Sᶜ = {i} := by ext k; simp [S]
  rw [interactionPoly_eval, map_prod]
  have hinner (k : Fin n) : Complex.normSq (∏ j ∈ Sᶜ, (subsetMean z S + 0 * (z k - subsetMean z S) - z j)) =
      ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 * Complex.normSq (z i) := by
    rw [hcompl, Finset.prod_singleton, zero_mul, add_zero, hmean]
    have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcastC : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hdiff : -z i / ((n - 1 : ℕ) : ℂ) - z i = -((n : ℂ) / ((n : ℂ) - 1)) * z i := by
      rw [hcastC] at hn1 ⊢
      field_simp [hn1]; ring
    rw [hdiff, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_div, Complex.normSq_natCast]
    have hns_den : Complex.normSq ((n : ℂ) - 1) = ((n : ℝ) - 1) ^ 2 := by
      have : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.normSq_ofReal, pow_two]
    have hn1R : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast hn
      linarith
    rw [hns_den]
    field_simp [hn1R]
  simp_rw [hinner, Finset.prod_const, hcard]

private lemma erase_two_eval0_normSq {n : ℕ} {z : Configuration n}
    (hn : 2 < n) (hcenter : (∑ k : Fin n, z k) = 0) {i j : Fin n} (hij : i ≠ j) :
    let S := (Finset.univ.erase i).erase j
    let u := Complex.normSq (z i)
    let v := Complex.normSq (z j)
    let t := realDot (z i) (z j)
    Complex.normSq ((interactionPoly z S).eval 0) =
      (((((n : ℝ) - 1) ^ 2 * u + v + 2 * ((n : ℝ) - 1) * t) *
        (u + ((n : ℝ) - 1) ^ 2 * v + 2 * ((n : ℝ) - 1) * t)) / ((n : ℝ) - 2) ^ 4) ^ (n - 2) := by
  intro S u v t
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = n - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmean : subsetMean z S = -(z i + z j) / ((n - 2 : ℕ) : ℂ) := by
    rw [subsetMean, centered_sum_erase_two hcenter hij, hcard]
  have hcompl : Sᶜ = {i, j} := by ext k; simp [S, or_comm]
  rw [interactionPoly_eval, map_prod]
  have hinner (k : Fin n) :
      Complex.normSq (∏ l ∈ Sᶜ, (subsetMean z S + 0 * (z k - subsetMean z S) - z l)) =
        ((((n : ℝ) - 1) ^ 2 * u + v + 2 * ((n : ℝ) - 1) * t) *
          (u + ((n : ℝ) - 1) ^ 2 * v + 2 * ((n : ℝ) - 1) * t)) / ((n : ℝ) - 2) ^ 4 := by
    rw [hcompl, Finset.prod_pair hij, Complex.normSq_mul, hmean]
    simp only [zero_mul, add_zero]
    have hn2C : ((n : ℂ) - 2) ≠ 0 := by
      have : (2 : ℝ) < n := by exact_mod_cast hn
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hcastC : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hcastC]
    have hdi : -(z i + z j) / ((n : ℂ) - 2) - z i = -((((n : ℂ) - 1) * z i + z j) / ((n : ℂ) - 2)) := by
      field_simp [hn2C]; ring
    have hdj : -(z i + z j) / ((n : ℂ) - 2) - z j = -((z i + ((n : ℂ) - 1) * z j) / ((n : ℂ) - 2)) := by
      field_simp [hn2C]; ring
    rw [hdi, hdj, Complex.normSq_neg, Complex.normSq_neg, Complex.normSq_div, Complex.normSq_div]
    have hns_den : Complex.normSq ((n : ℂ) - 2) = ((n : ℝ) - 2) ^ 2 := by
      have : (n : ℂ) - 2 = (((n : ℝ) - 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.normSq_ofReal, pow_two]
    have hns_i : Complex.normSq (((n : ℂ) - 1) * z i + z j) =
        ((n : ℝ) - 1) ^ 2 * u + v + 2 * ((n : ℝ) - 1) * t := by
      have h1 : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1]
      simp only [u, v, t, realDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have hns_j : Complex.normSq (z i + ((n : ℂ) - 1) * z j) =
        u + ((n : ℝ) - 1) ^ 2 * v + 2 * ((n : ℝ) - 1) * t := by
      have h1 : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1]
      simp only [u, v, t, realDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have hn2R : (n : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < n := by exact_mod_cast hn
      linarith
    rw [hns_den, hns_i, hns_j]
    field_simp [hn2R]
  simp_rw [hinner, Finset.prod_const, hcard]

/-! ### Part 5: Sharp 10-Point Removal Domain (`studies/maximizer-domain`) -/

/-- **10-Point Sharp Radius Upper Bound**: under `NineSharpBound`, every point of a mass-9
    ten-point global maximizer satisfies `|z_i|² < 15403 / 10000`. -/
theorem ten_sharp_radius_lt (h9 : NineSharpBound) {z : Configuration 10} (hz : IsMaximizer 9 z)
    (i : Fin 10) :
    Complex.normSq (z i) < 15403 / 10000 := by
  by_contra hge
  push_neg at hge
  have hu_lt : Complex.normSq (z i) < 81 / 50 := ten_radius_upper hz i
  have hstat := stationary_of_maximizer (by decide : 1 < 10) (by norm_num : (0 : ℝ) < 9) hz
  have hpc10 : (pairCount 10 : ℝ) / 9 = 5 := by rw [pairCount_formula]; norm_num
  have hcenter : (∑ k : Fin 10, z k) = 0 :=
    centered_of_stationary (by rw [hpc10]; norm_num) hstat
  let S : Finset (Fin 10) := Finset.univ.erase i
  have hcard : S.card = 9 := by simp [S]
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  let u := Complex.normSq (z i)
  have hq_eq : subsetMass z S = 9 - (10 / 9 : ℝ) * u := by
    have hnormS : (∑ k ∈ S, Complex.normSq (z k)) = 9 - u := by
      have h := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z k)) (Finset.mem_univ i)
      change u + ∑ k ∈ S, Complex.normSq (z k) = mass z at h
      linarith [hz.1]
    have hmean : subsetMean z S = -z i / (9 : ℂ) := by
      rw [subsetMean, centered_sum_erase_one hcenter i, hcard]; norm_num
    have hid := subset_mass_identity z hSnon
    rw [hnormS, hcard, hmean, Complex.normSq_div, Complex.normSq_neg] at hid
    have h9ns : Complex.normSq (9 : ℂ) = 81 := by norm_num [Complex.normSq_apply]
    rw [h9ns] at hid
    change 9 - u = subsetMass z S + 9 * (u / 81) at hid
    linarith
  have hδ_eq : (pairCount 10 : ℝ) / 9 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) =
      9 - (50 / 9 : ℝ) * u := by
    rw [hpc10, hq_eq, hcard]; norm_num; ring
  have hδ_lt2 : (pairCount 10 : ℝ) / 9 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) < 2 := by
    rw [hδ_eq]; linarith
  have hschw := second_order_schwarz_of_maximizer (by norm_num : (0 : ℝ) < 9) hz
    (S := S) (by omega) (by omega) hδ_lt2
  rw [hδ_eq] at hschw
  have heval0 := erase_one_eval0_normSq (by decide : 1 < 10) hcenter i
  have hsplit := distanceProduct_erase_one z i hcard
  have hmassS := (centered_subset_mass_and_prod z S hcard).1
  have h9bound := h9 (fun a => z (S.orderEmbOfFin hcard a) - subsetMean z S)
  rw [hmassS, hq_eq] at h9bound
  have hq_nn : 0 ≤ 9 - 10 / 9 * u := by linarith
  have hΔ_le : distanceProduct z ≤
      ((9 - 10 / 9 * u) ^ 36 / 8 ^ 28) *
        (((9 - 50 / 9 * u + 2) / (2 - (9 - 50 / 9 * u))) ^ 2 * ((100 / 81 : ℝ) * u) ^ 9) := by
    rw [hsplit]
    have hP0 : Complex.normSq ((interactionPoly z S).eval 0) = ((100 / 81 : ℝ) * u) ^ 9 := by
      change Complex.normSq ((interactionPoly z (Finset.univ.erase i)).eval 0) = _
      rw [heval0]
      norm_num [u]
    rw [hP0] at hschw
    exact mul_le_mul h9bound hschw (Complex.normSq_nonneg _) (by positivity)
  -- Show `g9(x) = 36 log(9 - 10/9 x) + 9 log x + 2 log(δ(x)+2) - 2 log(2-δ(x))` is antitone on `[15403/10000, u]`.
  let g9 : ℝ → ℝ := fun x =>
    36 * Real.log (9 - 10 / 9 * x) + 9 * Real.log x +
      2 * Real.log (11 - 50 / 9 * x) - 2 * Real.log (50 / 9 * x - 7)
  have hg9_anti : g9 u ≤ g9 (15403 / 10000) := by
    have hderiv : ∀ x ∈ Set.Icc (15403 / 10000 : ℝ) u,
        HasDerivAt g9
          (36 * (-(10 / 9) / (9 - 10 / 9 * x)) + 9 * (1 / x) +
            2 * (-(50 / 9) / (11 - 50 / 9 * x)) - 2 * ((50 / 9) / (50 / 9 * x - 7))) x := by
      intro x hx
      have hx1 : 0 < 9 + (-(10 / 9 : ℝ)) * x := by linarith [hx.1, hx.2]
      have hx2 : 0 < (0 : ℝ) + 1 * x := by linarith [hx.1]
      have hx3 : 0 < 11 + (-(50 / 9 : ℝ)) * x := by linarith [hx.1, hx.2]
      have hx4 : 0 < (-7 : ℝ) + (50 / 9) * x := by linarith [hx.1]
      have hd1 := (hasDerivAt_log_linear 9 (-(10 / 9)) x hx1).const_mul 36
      have hd2 := (hasDerivAt_log_linear 0 1 x hx2).const_mul 9
      have hd3 := (hasDerivAt_log_linear 11 (-(50 / 9)) x hx3).const_mul 2
      have hd4 := (hasDerivAt_log_linear (-7) (50 / 9) x hx4).const_mul 2
      convert ((hd1.add hd2).add hd3).sub hd4 using 1
      · funext t; dsimp only [g9, Pi.add_apply, Pi.sub_apply]
        rw [show 9 + -(10 / 9 : ℝ) * t = 9 - 10 / 9 * t by ring,
            show (0 : ℝ) + 1 * t = t by ring,
            show 11 + -(50 / 9 : ℝ) * t = 11 - 50 / 9 * t by ring,
            show (-7 : ℝ) + 50 / 9 * t = 50 / 9 * t - 7 by ring]
      · ring
    have hanti : AntitoneOn g9 (Set.Icc (15403 / 10000 : ℝ) u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hqpos : 0 < 9 - 10 / 9 * x := by linarith [hx'.2]
      have hδ0 : 0 < 9 - 50 / 9 * x := by linarith [hx'.2]
      have hδ2 : 9 - 50 / 9 * x < 2 := by linarith [hx'.1]
      have hinv := inv_add_inv_ge_one hδ0 hδ2
      have hcomb : 2 * (-(50 / 9) / (11 - 50 / 9 * x)) - 2 * ((50 / 9) / (50 / 9 * x - 7)) =
          -(100 / 9) * (1 / ((9 - 50 / 9 * x) + 2) + 1 / (2 - (9 - 50 / 9 * x))) := by
        have h1 : (9 - 50 / 9 * x) + 2 = 11 - 50 / 9 * x := by ring
        have h2 : 2 - (9 - 50 / 9 * x) = 50 / 9 * x - 7 := by ring
        rw [h1, h2]; ring
      have h9x : 9 * (1 / x) ≤ 9 / (15403 / 10000 : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx'.1
      have hneg1 : 36 * (-(10 / 9) / (9 - 10 / 9 * x)) ≤ 0 := by
        have hpos : 0 < 40 / (9 - 10 / 9 * x) := div_pos (by norm_num) hqpos
        have hrew : 36 * (-(10 / 9) / (9 - 10 / 9 * x)) = -(40 / (9 - 10 / 9 * x)) := by ring
        linarith
      linarith
    exact hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  have hexp_eq (x : ℝ) (hx1 : 15403 / 10000 ≤ x) (hx2 : x < 81 / 50) :
      Real.exp (g9 x) =
        (9 - 10 / 9 * x) ^ 36 * x ^ 9 * ((9 - 50 / 9 * x + 2) / (2 - (9 - 50 / 9 * x))) ^ 2 := by
    have hqpos : 0 < 9 - 10 / 9 * x := by linarith
    have hxpos : 0 < x := by linarith
    have hnum : 0 < 11 - 50 / 9 * x := by linarith
    have hden : 0 < 50 / 9 * x - 7 := by linarith
    have he1 : Real.exp (36 * Real.log (9 - 10 / 9 * x)) = (9 - 10 / 9 * x) ^ 36 := by
      rw [show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hqpos]
    have he2 : Real.exp (9 * Real.log x) = x ^ 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hxpos]
    have he3 : Real.exp (2 * Real.log (11 - 50 / 9 * x)) = (11 - 50 / 9 * x) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnum]
    have he4 : Real.exp (2 * Real.log (50 / 9 * x - 7)) = (50 / 9 * x - 7) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hden]
    dsimp [g9]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, he1, he2, he3, he4]
    have h1 : 9 - 50 / 9 * x + 2 = 11 - 50 / 9 * x := by ring
    have h2 : 2 - (9 - 50 / 9 * x) = 50 / 9 * x - 7 := by ring
    rw [h1, h2, div_pow]
    ring
  have hexp_le := Real.exp_le_exp.mpr hg9_anti
  rw [hexp_eq u hge hu_lt, hexp_eq (15403 / 10000) le_rfl (by norm_num)] at hexp_le
  have hF9_at :
      ((9 - 10 / 9 * (15403 / 10000 : ℝ)) ^ 36 / 8 ^ 28) *
        (((9 - 50 / 9 * (15403 / 10000 : ℝ) + 2) /
          (2 - (9 - 50 / 9 * (15403 / 10000 : ℝ)))) ^ 2 *
          ((100 / 81 : ℝ) * (15403 / 10000 : ℝ)) ^ 9) < (97 / 80 : ℝ) * 9 ^ 9 := by
    have hq : ((9 - 10 / 9 * (15403 / 10000 : ℚ)) ^ 36 / 8 ^ 28) *
        (((9 - 50 / 9 * (15403 / 10000 : ℚ) + 2) /
          (2 - (9 - 50 / 9 * (15403 / 10000 : ℚ)))) ^ 2 *
          ((100 / 81 : ℚ) * (15403 / 10000 : ℚ)) ^ 9) < (97 / 80 : ℚ) * 9 ^ 9 := by
      decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq
  have hscale_pos : (0 : ℝ) < (100 / 81 : ℝ) ^ 9 / 8 ^ 28 := by positivity
  have hF9_le : ((9 - 10 / 9 * u) ^ 36 / 8 ^ 28) *
        (((9 - 50 / 9 * u + 2) / (2 - (9 - 50 / 9 * u))) ^ 2 * ((100 / 81 : ℝ) * u) ^ 9) ≤
      ((9 - 10 / 9 * (15403 / 10000 : ℝ)) ^ 36 / 8 ^ 28) *
        (((9 - 50 / 9 * (15403 / 10000 : ℝ) + 2) /
          (2 - (9 - 50 / 9 * (15403 / 10000 : ℝ)))) ^ 2 *
          ((100 / 81 : ℝ) * (15403 / 10000 : ℝ)) ^ 9) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le hscale_pos.le
    calc
      ((9 - 10 / 9 * u) ^ 36 / 8 ^ 28) *
          (((9 - 50 / 9 * u + 2) / (2 - (9 - 50 / 9 * u))) ^ 2 * ((100 / 81 : ℝ) * u) ^ 9)
        = (100 / 81 : ℝ) ^ 9 / 8 ^ 28 *
            ((9 - 10 / 9 * u) ^ 36 * u ^ 9 * ((9 - 50 / 9 * u + 2) / (2 - (9 - 50 / 9 * u))) ^ 2) := by
          ring
      _ ≤ (100 / 81 : ℝ) ^ 9 / 8 ^ 28 *
            ((9 - 10 / 9 * (15403 / 10000 : ℝ)) ^ 36 * (15403 / 10000 : ℝ) ^ 9 *
              ((9 - 50 / 9 * (15403 / 10000 : ℝ) + 2) /
                (2 - (9 - 50 / 9 * (15403 / 10000 : ℝ)))) ^ 2) := hmul
      _ = _ := by ring
  have hlow := ten_witness_lower_bound hz
  exact lt_irrefl _ ((hlow.trans_le (hΔ_le.trans hF9_le)).trans hF9_at)

/-- **10-Point Nonlinear Two-Point Removal Cut**: under `EightSharpBound`, for any distinct pair
    `(i, j)` of a mass-9 ten-point global maximizer with complement mass `q = 9 - 9(u+v)/8 - t/4`
    satisfying `δ = 5 q - 28 < 2`, we have
    `(δ + 2)² d b⁸ q²⁸ > (2 - δ)² * ((97 / 80) * 9⁹) * 7²¹`. -/
theorem ten_sharp_nonlinear_pair_cut (h8 : EightSharpBound) {z : Configuration 10}
    (hz : IsMaximizer 9 z) {i j : Fin 10} (hij : i ≠ j)
    (hδ_lt : 5 * (9 - 9 / 8 * (Complex.normSq (z i) + Complex.normSq (z j)) -
      realDot (z i) (z j) / 4) - 28 < 2) :
    let u := Complex.normSq (z i)
    let v := Complex.normSq (z j)
    let t := realDot (z i) (z j)
    let d := distanceSq z i j
    let q := 9 - 9 / 8 * (u + v) - t / 4
    let δ := 5 * q - 28
    let b := ((81 * u + v + 18 * t) * (u + 81 * v + 18 * t)) / 4096
    (2 - δ) ^ 2 * ((97 / 80 : ℝ) * 9 ^ 9) * 7 ^ 21 < (δ + 2) ^ 2 * d * b ^ 8 * q ^ 28 := by
  intro u v t d q δ b
  have hstat := stationary_of_maximizer (by decide : 1 < 10) (by norm_num : (0 : ℝ) < 9) hz
  have hpc10 : (pairCount 10 : ℝ) / 9 = 5 := by rw [pairCount_formula]; norm_num
  have hcenter : (∑ k : Fin 10, z k) = 0 :=
    centered_of_stationary (by rw [hpc10]; norm_num) hstat
  let S : Finset (Fin 10) := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = 8 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hq_eq : subsetMass z S = q := by
    change subsetMass z ((Finset.univ.erase i).erase j) = q
    rw [erase_two_mass_formula (by decide : 2 < 10) hz.1 hcenter hij]
    dsimp [q, u, v, t]; ring
  have hδ_eq : (pairCount 10 : ℝ) / 9 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) = δ := by
    rw [hpc10, hq_eq, hcard]; norm_num [δ]
  have hδ_lt' : (pairCount 10 : ℝ) / 9 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) < 2 := by
    rw [hδ_eq]; exact hδ_lt
  have hschw := second_order_schwarz_of_maximizer (by norm_num : (0 : ℝ) < 9) hz
    (S := S) (by omega) (by omega) hδ_lt'
  rw [hδ_eq] at hschw
  have heval0 := erase_two_eval0_normSq (by decide : 2 < 10) hcenter hij
  have hP0 : Complex.normSq ((interactionPoly z S).eval 0) = b ^ 8 := by
    change Complex.normSq ((interactionPoly z ((Finset.univ.erase i).erase j)).eval 0) = _
    rw [heval0]
    norm_num [b, u, v, t]
  rw [hP0] at hschw
  have hsplit := distanceProduct_erase_two z hij hcard
  have hmassS := (centered_subset_mass_and_prod z S hcard).1
  have h8bound := h8 (fun a => z (S.orderEmbOfFin hcard a) - subsetMean z S)
  rw [hmassS, hq_eq] at h8bound
  have hd_nn : 0 ≤ d := Complex.normSq_nonneg _
  have hlow := ten_witness_lower_bound hz
  have hstep1 : distanceProduct z ≤ (q ^ 28 / 7 ^ 21) * d * (((δ + 2) / (2 - δ)) ^ 2 * b ^ 8) := by
    rw [hsplit]
    have h1 : distanceProduct (fun a : Fin 8 => z (S.orderEmbOfFin hcard a) - subsetMean z S) * d ≤
        (q ^ 28 / 7 ^ 21) * d := mul_le_mul_of_nonneg_right h8bound hd_nn
    exact mul_le_mul h1 hschw (Complex.normSq_nonneg _) (by positivity)
  have hlt : (97 / 80 : ℝ) * 9 ^ 9 < (q ^ 28 / 7 ^ 21) * d * (((δ + 2) / (2 - δ)) ^ 2 * b ^ 8) :=
    hlow.trans_le hstep1
  have h2mδ : 0 < 2 - δ := sub_pos.mpr hδ_lt
  have hpos_den : (0 : ℝ) < (2 - δ) ^ 2 * 7 ^ 21 := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt hpos_den
  have hrhs : (2 - δ) ^ 2 * 7 ^ 21 * ((q ^ 28 / 7 ^ 21) * d * (((δ + 2) / (2 - δ)) ^ 2 * b ^ 8)) =
      (δ + 2) ^ 2 * d * b ^ 8 * q ^ 28 := by
    field_simp [h2mδ.ne']
  have hlhs : (2 - δ) ^ 2 * 7 ^ 21 * ((97 / 80 : ℝ) * 9 ^ 9) =
      (2 - δ) ^ 2 * ((97 / 80 : ℝ) * 9 ^ 9) * 7 ^ 21 := by ring
  rwa [hlhs, hrhs] at hmul

private lemma amgm_ten_db (r d : ℝ) (hr : 0 < r) (hd0 : 0 < d) (hd : 4 * d < 5 * r) :
    d * (5 * r - 4 * d) ^ 16 ≤ (5 * r / 68) * (80 * r / 17) ^ 16 := by
  let y : ℝ := 68 * d / (5 * r)
  let w : ℝ := (17 - y) / 16
  have hy : 0 < y := by positivity
  have hw : 0 < w := by
    have : y < 17 := by
      dsimp [y]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * r)]
      linarith
    dsimp [w]; linarith
  have hlog : Real.log y + 16 * Real.log w ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos hy
    have h2 := Real.log_le_sub_one_of_pos hw
    have hsum : (y - 1) + 16 * (w - 1) = 0 := by dsimp [w]; ring
    linarith
  have hexp : Real.exp (Real.log y + 16 * Real.log w) ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
  rw [Real.exp_zero, Real.exp_add, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hy, Real.exp_log hw] at hexp
  have hyw : y * w ^ 16 = d * (5 * r - 4 * d) ^ 16 / ((5 * r / 68) * (80 * r / 17) ^ 16) := by
    dsimp [y, w]
    field_simp [hr.ne']
    ring
  rw [hyw, div_le_one (by positivity)] at hexp
  exact hexp

private lemma mono_ten_F8 {q : ℝ} (hq_gt : 28 / 5 < q) (hle : q ≤ 142 / 25) :
    q ^ 28 * (72 - 8 * q) ^ 17 * ((5 * q - 28 + 2) / (2 - (5 * q - 28))) ^ 2 ≤
      (142 / 25 : ℝ) ^ 28 * (72 - 8 * (142 / 25 : ℝ)) ^ 17 *
        ((5 * (142 / 25 : ℝ) - 28 + 2) / (2 - (5 * (142 / 25 : ℝ) - 28))) ^ 2 := by
  let g8 : ℝ → ℝ := fun x =>
    28 * Real.log x + 17 * Real.log (72 - 8 * x) +
      2 * Real.log (5 * x - 26) - 2 * Real.log (30 - 5 * x)
  have hg8_mono : g8 q ≤ g8 (142 / 25) := by
    have hderiv : ∀ x ∈ Set.Icc q (142 / 25 : ℝ),
        HasDerivAt g8
          (28 * (1 / x) + 17 * (-8 / (72 - 8 * x)) +
            2 * (5 / (5 * x - 26)) - 2 * (-5 / (30 - 5 * x))) x := by
      intro x hx
      have hx1 : 0 < (0 : ℝ) + 1 * x := by linarith [hx.1]
      have hx2 : 0 < 72 + (-8 : ℝ) * x := by linarith [hx.2]
      have hx3 : 0 < (-26 : ℝ) + 5 * x := by linarith [hx.1]
      have hx4 : 0 < 30 + (-5 : ℝ) * x := by linarith [hx.2]
      have hd1 := (hasDerivAt_log_linear 0 1 x hx1).const_mul 28
      have hd2 := (hasDerivAt_log_linear 72 (-8) x hx2).const_mul 17
      have hd3 := (hasDerivAt_log_linear (-26) 5 x hx3).const_mul 2
      have hd4 := (hasDerivAt_log_linear 30 (-5) x hx4).const_mul 2
      convert ((hd1.add hd2).add hd3).sub hd4 using 1
      · funext y; dsimp only [g8, Pi.add_apply, Pi.sub_apply]
        rw [show (0 : ℝ) + 1 * y = y by ring,
            show 72 + (-8 : ℝ) * y = 72 - 8 * y by ring,
            show (-26 : ℝ) + 5 * y = 5 * y - 26 by ring,
            show 30 + (-5 : ℝ) * y = 30 - 5 * y by ring]
      · ring
    have hmono : MonotoneOn g8 (Set.Icc q (142 / 25 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hδ0 : 0 < 5 * x - 28 := by linarith [hx'.1]
      have hδ2 : 5 * x - 28 < 2 := by linarith [hx'.2]
      have hinv := inv_add_inv_ge_one hδ0 hδ2
      have hcomb : 2 * (5 / (5 * x - 26)) - 2 * (-5 / (30 - 5 * x)) =
          10 * (1 / ((5 * x - 28) + 2) + 1 / (2 - (5 * x - 28))) := by
        have h1 : (5 * x - 28) + 2 = 5 * x - 26 := by ring
        have h2 : 2 - (5 * x - 28) = 30 - 5 * x := by ring
        rw [h1, h2]; ring
      have hpos1 : 0 ≤ 28 * (1 / x) := by
        have : 0 < x := by linarith [hx'.1]
        positivity
      have hbound2 : 136 / (72 - 8 * x) ≤ 136 / (664 / 25 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hx'.2])
      have hsub : 17 * (-8 / (72 - 8 * x)) = -(136 / (72 - 8 * x)) := by ring
      linarith
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hexp_eq (x : ℝ) (hx1 : 28 / 5 < x) (hx2 : x ≤ 142 / 25) :
      Real.exp (g8 x) =
        x ^ 28 * (72 - 8 * x) ^ 17 * ((5 * x - 28 + 2) / (2 - (5 * x - 28))) ^ 2 := by
    have hxpos : 0 < x := by linarith
    have hrpos : 0 < 72 - 8 * x := by linarith
    have hnum : 0 < 5 * x - 26 := by linarith
    have hden : 0 < 30 - 5 * x := by linarith
    have he1 : Real.exp (28 * Real.log x) = x ^ 28 := by
      rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hxpos]
    have he2 : Real.exp (17 * Real.log (72 - 8 * x)) = (72 - 8 * x) ^ 17 := by
      rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hrpos]
    have he3 : Real.exp (2 * Real.log (5 * x - 26)) = (5 * x - 26) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnum]
    have he4 : Real.exp (2 * Real.log (30 - 5 * x)) = (30 - 5 * x) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hden]
    dsimp [g8]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, he1, he2, he3, he4]
    have h1 : 5 * x - 28 + 2 = 5 * x - 26 := by ring
    have h2 : 2 - (5 * x - 28) = 30 - 5 * x := by ring
    rw [h1, h2, div_pow]
    ring
  have hexp_le := Real.exp_le_exp.mpr hg8_mono
  rwa [hexp_eq q hq_gt hle, hexp_eq (142 / 25) (by norm_num) le_rfl] at hexp_le

/-- **10-Point Sharp Complement Mass Bound**: under `EightSharpBound`, for every distinct pair
    `(i, j)` of a mass-9 ten-point global maximizer, the complement mass satisfies `q > 142 / 25`
    (equivalently `9 * (u + v) + 2 * t < 664 / 25`). -/
theorem ten_sharp_complement_mass_gt (h8 : EightSharpBound) {z : Configuration 10}
    (hz : IsMaximizer 9 z) {i j : Fin 10} (hij : i ≠ j) :
    (142 / 25 : ℝ) < 9 - 9 / 8 * (Complex.normSq (z i) + Complex.normSq (z j)) -
      realDot (z i) (z j) / 4 := by
  by_contra hle
  push_neg at hle
  let u := Complex.normSq (z i)
  let v := Complex.normSq (z j)
  let t := realDot (z i) (z j)
  let d := distanceSq z i j
  let q := 9 - 9 / 8 * (u + v) - t / 4
  let δ := 5 * q - 28
  let b := ((81 * u + v + 18 * t) * (u + 81 * v + 18 * t)) / 4096
  have hstat := stationary_of_maximizer (by decide : 1 < 10) (by norm_num : (0 : ℝ) < 9) hz
  have hpc10 : (pairCount 10 : ℝ) / 9 = 5 := by rw [pairCount_formula]; norm_num
  have hcenter : (∑ k : Fin 10, z k) = 0 :=
    centered_of_stationary (by rw [hpc10]; norm_num) hstat
  let S : Finset (Fin 10) := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = 8 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hq_eq : subsetMass z S = q := by
    change subsetMass z ((Finset.univ.erase i).erase j) = q
    rw [erase_two_mass_formula (by decide : 2 < 10) hz.1 hcenter hij]
    dsimp [q, u, v, t]; ring
  have hq_gt : (28 / 5 : ℝ) < q := by
    have hs := strict_subset_mass_bound (by norm_num : (0 : ℝ) < 9) hz (S := S) (by omega) (by omega)
    rw [hpc10, hq_eq, hcard] at hs
    norm_num at hs; linarith
  have hq_le : q ≤ 142 / 25 := hle
  have hδ_lt2 : δ < 2 := by dsimp [δ]; linarith only [hq_le]
  let r : ℝ := 72 - 8 * q
  have hr_eq : r = 9 * (u + v) + 2 * t := by dsimp [r, q]; ring
  have hd_eq : d = u + v - 2 * t := by
    simp [d, u, v, t, distanceSq, realDot, Complex.normSq_apply]; ring
  have hd_pos : 0 < d := (by norm_num : (0 : ℝ) < 2 / 5).trans (ten_min_distance hz hij)
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have h2t_le : -2 * t ≤ u + v := by
    have h : 0 ≤ Complex.normSq (z i + z j) := Complex.normSq_nonneg _
    rw [Complex.normSq_add] at h
    have : (z i * conj (z j)).re = t := rfl
    linarith
  have hd_le_r4 : 4 * d ≤ r := by
    have h : 4 * d = 4 * (u + v) - 8 * t := by linarith [hd_eq]
    have h1 : 5 * (u + v) + 10 * t ≥ 0 := by linarith
    linarith [hr_eq]
  have hb_le : b ≤ (5 * r - 4 * d) ^ 2 / 4096 := by
    have hsum : (81 * u + v + 18 * t) + (u + 81 * v + 18 * t) = 2 * (5 * r - 4 * d) := by
      rw [hr_eq, hd_eq]; ring
    have hsq : 4 * ((81 * u + v + 18 * t) * (u + 81 * v + 18 * t)) ≤
        ((81 * u + v + 18 * t) + (u + 81 * v + 18 * t)) ^ 2 := by
      nlinarith [sq_nonneg ((81 * u + v + 18 * t) - (u + 81 * v + 18 * t))]
    rw [hsum] at hsq
    dsimp [b]; linarith
  have hb_nn : 0 ≤ b := by
    have h1 : 0 ≤ 81 * u + v + 18 * t := by
      have : 0 ≤ Complex.normSq (9 * z i + z j) := Complex.normSq_nonneg _
      simp only [u, v, t, realDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
        Complex.im_ofNat] at this ⊢
      linarith
    have h2 : 0 ≤ u + 81 * v + 18 * t := by
      have : 0 ≤ Complex.normSq (z i + 9 * z j) := Complex.normSq_nonneg _
      simp only [u, v, t, realDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
        Complex.im_ofNat] at this ⊢
      linarith
    dsimp [b]; positivity
  have hdb8_le : d * b ^ 8 ≤ (5 * r / 68) * (80 * r / 17) ^ 16 / 2 ^ 96 := by
    have h1 : b ^ 8 ≤ ((5 * r - 4 * d) ^ 2 / 4096) ^ 8 := pow_le_pow_left₀ hb_nn hb_le 8
    have h2 : d * b ^ 8 ≤ d * (5 * r - 4 * d) ^ 16 / 2 ^ 96 := by
      have hpow : ((5 * r - 4 * d) ^ 2 / 4096) ^ 8 = (5 * r - 4 * d) ^ 16 / 2 ^ 96 := by
        rw [div_pow, ← pow_mul]; norm_num
      rw [hpow] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hd_pos.le
      rwa [← mul_div_assoc] at hmul
    have ham := amgm_ten_db r d hr_pos hd_pos (by linarith only [hd_le_r4, hr_pos])
    have hdiv := div_le_div_of_nonneg_right ham (by positivity : (0 : ℝ) ≤ 2 ^ 96)
    exact h2.trans hdiv
  have hexp_le := mono_ten_F8 hq_gt hle
  have hcut := ten_sharp_nonlinear_pair_cut h8 hz hij hδ_lt2
  dsimp only at hcut
  have hconst_pos : (0 : ℝ) < (5 / 68 : ℝ) * (80 / 17 : ℝ) ^ 16 / (2 ^ 96 * 7 ^ 21) := by positivity
  have hF8_at :
      ((5 / 68 : ℝ) * (80 / 17 : ℝ) ^ 16 / (2 ^ 96 * 7 ^ 21)) *
        ((142 / 25 : ℝ) ^ 28 * (72 - 8 * (142 / 25 : ℝ)) ^ 17 *
          ((5 * (142 / 25 : ℝ) - 28 + 2) / (2 - (5 * (142 / 25 : ℝ) - 28))) ^ 2) <
      (97 / 80 : ℝ) * 9 ^ 9 := by
    have hq : ((5 / 68 : ℚ) * (80 / 17 : ℚ) ^ 16 / (2 ^ 96 * 7 ^ 21)) *
        ((142 / 25 : ℚ) ^ 28 * (72 - 8 * (142 / 25 : ℚ)) ^ 17 *
          ((5 * (142 / 25 : ℚ) - 28 + 2) / (2 - (5 * (142 / 25 : ℚ) - 28))) ^ 2) <
      (97 / 80 : ℚ) * 9 ^ 9 := by
      decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq
  have h2mδ : 0 < 2 - δ := sub_pos.mpr hδ_lt2
  have hcut_div : (97 / 80 : ℝ) * 9 ^ 9 <
      ((δ + 2) / (2 - δ)) ^ 2 * (d * b ^ 8) * q ^ 28 / 7 ^ 21 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 7 ^ 21), div_pow]
    have h1 := mul_lt_mul_of_pos_right hcut (inv_pos.mpr (pow_pos h2mδ 2))
    have hlhs : (2 - δ) ^ 2 * ((97 / 80 : ℝ) * 9 ^ 9) * 7 ^ 21 * ((2 - δ) ^ 2)⁻¹ =
        (97 / 80 : ℝ) * 9 ^ 9 * 7 ^ 21 := by field_simp [h2mδ.ne']
    have hrhs : (δ + 2) ^ 2 * d * b ^ 8 * q ^ 28 * ((2 - δ) ^ 2)⁻¹ =
        (δ + 2) ^ 2 / (2 - δ) ^ 2 * (d * b ^ 8) * q ^ 28 := by
      generalize (δ + 2) ^ 2 = x1
      generalize (2 - δ) ^ 2 = x2
      generalize b ^ 8 = x3
      generalize q ^ 28 = x4
      ring
    rwa [hlhs, hrhs] at h1
  have hupper : ((δ + 2) / (2 - δ)) ^ 2 * (d * b ^ 8) * q ^ 28 / 7 ^ 21 ≤
      ((5 / 68 : ℝ) * (80 / 17 : ℝ) ^ 16 / (2 ^ 96 * 7 ^ 21)) *
        (q ^ 28 * (72 - 8 * q) ^ 17 * ((5 * q - 28 + 2) / (2 - (5 * q - 28))) ^ 2) := by
    have hq28 : 0 ≤ q ^ 28 := pow_nonneg (by linarith only [hq_gt]) 28
    have hmul := mul_le_mul_of_nonneg_left hdb8_le (sq_nonneg ((δ + 2) / (2 - δ)))
    have hmul2 := mul_le_mul_of_nonneg_right hmul hq28
    have hdiv := div_le_div_of_nonneg_right hmul2 (pow_nonneg (by norm_num) 21 : (0 : ℝ) ≤ 7 ^ 21)
    have hrew : ((δ + 2) / (2 - δ)) ^ 2 * ((5 * r / 68) * (80 * r / 17) ^ 16 / 2 ^ 96) * q ^ 28 / 7 ^ 21 =
        ((5 / 68 : ℝ) * (80 / 17 : ℝ) ^ 16 / (2 ^ 96 * 7 ^ 21)) *
          (q ^ 28 * r ^ 17 * ((δ + 2) / (2 - δ)) ^ 2) := by
      rw [show 80 * r / 17 = (80 / 17 : ℝ) * r by ring, mul_pow]
      generalize r = r'
      generalize q ^ 28 = q28
      generalize ((δ + 2) / (2 - δ)) ^ 2 = s2
      generalize (80 / 17 : ℝ) ^ 16 = c1
      generalize (2 : ℝ) ^ 96 = c2
      generalize (7 : ℝ) ^ 21 = c3
      ring
    exact hdiv.trans_eq hrew
  have hmono_mul := mul_le_mul_of_nonneg_left hexp_le hconst_pos.le
  exact lt_irrefl _ (((hcut_div.trans_le hupper).trans_le hmono_mul).trans hF8_at)

/-- Linear form of `ten_sharp_complement_mass_gt`: `9 (u + v) + 2 t < 664 / 25`. -/
theorem ten_sharp_linear_pair_cut (h8 : EightSharpBound) {z : Configuration 10}
    (hz : IsMaximizer 9 z) {i j : Fin 10} (hij : i ≠ j) :
    9 * (Complex.normSq (z i) + Complex.normSq (z j)) + 2 * realDot (z i) (z j) < 664 / 25 := by
  have h := ten_sharp_complement_mass_gt h8 hz hij
  linarith

/-! ### Part 6: Sharp 12-Point Removal Domain (`studies/twelve-point-removal-domain`) -/

/-- Rational upper constant for the 11-point disk-smearing bound. -/
def smearingC11 : ℝ :=
  11 ^ 5 * (33167 / 10000 : ℝ) * (1 / 5 : ℝ) ^ 55 * (100000 / 164872 : ℝ) ^ 55

/-- Rational upper constant for the 10-point disk-smearing bound. -/
def smearingC10 : ℝ :=
  10 ^ 5 * (2 / 9 : ℝ) ^ 45 * (100000 / 164872 : ℝ) ^ 45

private lemma smearingC11_pos : 0 < smearingC11 := by unfold smearingC11; positivity

private lemma smearingC10_pos : 0 < smearingC10 := by unfold smearingC10; positivity

private lemma mono_twelve_F11 {u : ℝ} (hge : 81 / 50 ≤ u) (hu_lt : u < 121 / 72) :
    (11 - 12 / 11 * u) ^ 55 * u ^ 11 * ((11 - 72 / 11 * u + 2) / (2 - (11 - 72 / 11 * u))) ^ 2 ≤
      (11 - 12 / 11 * (81 / 50 : ℝ)) ^ 55 * (81 / 50 : ℝ) ^ 11 *
        ((11 - 72 / 11 * (81 / 50 : ℝ) + 2) / (2 - (11 - 72 / 11 * (81 / 50 : ℝ)))) ^ 2 := by
  let g11 : ℝ → ℝ := fun x =>
    55 * Real.log (11 - 12 / 11 * x) + 11 * Real.log x +
      2 * Real.log (13 - 72 / 11 * x) - 2 * Real.log (72 / 11 * x - 9)
  have hg11_anti : g11 u ≤ g11 (81 / 50) := by
    have hderiv : ∀ x ∈ Set.Icc (81 / 50 : ℝ) u,
        HasDerivAt g11
          (55 * (-(12 / 11) / (11 - 12 / 11 * x)) + 11 * (1 / x) +
            2 * (-(72 / 11) / (13 - 72 / 11 * x)) - 2 * ((72 / 11) / (72 / 11 * x - 9))) x := by
      intro x hx
      have hx1 : 0 < 11 + (-(12 / 11 : ℝ)) * x := by linarith [hx.2]
      have hx2 : 0 < (0 : ℝ) + 1 * x := by linarith [hx.1]
      have hx3 : 0 < 13 + (-(72 / 11 : ℝ)) * x := by linarith [hx.2]
      have hx4 : 0 < (-9 : ℝ) + (72 / 11) * x := by linarith [hx.1]
      have hd1 := (hasDerivAt_log_linear 11 (-(12 / 11)) x hx1).const_mul 55
      have hd2 := (hasDerivAt_log_linear 0 1 x hx2).const_mul 11
      have hd3 := (hasDerivAt_log_linear 13 (-(72 / 11)) x hx3).const_mul 2
      have hd4 := (hasDerivAt_log_linear (-9) (72 / 11) x hx4).const_mul 2
      convert ((hd1.add hd2).add hd3).sub hd4 using 1
      · funext t; dsimp only [g11, Pi.add_apply, Pi.sub_apply]
        rw [show 11 + -(12 / 11 : ℝ) * t = 11 - 12 / 11 * t by ring,
            show (0 : ℝ) + 1 * t = t by ring,
            show 13 + -(72 / 11 : ℝ) * t = 13 - 72 / 11 * t by ring,
            show (-9 : ℝ) + 72 / 11 * t = 72 / 11 * t - 9 by ring]
      · ring
    have hanti : AntitoneOn g11 (Set.Icc (81 / 50 : ℝ) u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hqpos : 0 < 11 - 12 / 11 * x := by linarith [hx'.2]
      have hδ0 : 0 < 11 - 72 / 11 * x := by linarith [hx'.2]
      have hδ2 : 11 - 72 / 11 * x < 2 := by linarith [hx'.1]
      have hinv := inv_add_inv_ge_one hδ0 hδ2
      have hcomb : 2 * (-(72 / 11) / (13 - 72 / 11 * x)) - 2 * ((72 / 11) / (72 / 11 * x - 9)) =
          -(144 / 11) * (1 / ((11 - 72 / 11 * x) + 2) + 1 / (2 - (11 - 72 / 11 * x))) := by
        have h1 : (11 - 72 / 11 * x) + 2 = 13 - 72 / 11 * x := by ring
        have h2 : 2 - (11 - 72 / 11 * x) = 72 / 11 * x - 9 := by ring
        rw [h1, h2]; ring
      have h11x : 11 * (1 / x) ≤ 11 / (81 / 50 : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx'.1
      have hneg1 : 55 * (-(12 / 11) / (11 - 12 / 11 * x)) ≤ 0 := by
        have hpos : 0 < 60 / (11 - 12 / 11 * x) := div_pos (by norm_num) hqpos
        have hrew : 55 * (-(12 / 11) / (11 - 12 / 11 * x)) = -(60 / (11 - 12 / 11 * x)) := by ring
        linarith
      linarith
    exact hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  have hexp_eq (x : ℝ) (hx1 : 81 / 50 ≤ x) (hx2 : x < 121 / 72) :
      Real.exp (g11 x) =
        (11 - 12 / 11 * x) ^ 55 * x ^ 11 * ((11 - 72 / 11 * x + 2) / (2 - (11 - 72 / 11 * x))) ^ 2 := by
    have hqpos : 0 < 11 - 12 / 11 * x := by linarith
    have hxpos : 0 < x := by linarith
    have hnum : 0 < 13 - 72 / 11 * x := by linarith
    have hden : 0 < 72 / 11 * x - 9 := by linarith
    have he1 : Real.exp (55 * Real.log (11 - 12 / 11 * x)) = (11 - 12 / 11 * x) ^ 55 := by
      rw [show (55 : ℝ) = ((55 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hqpos]
    have he2 : Real.exp (11 * Real.log x) = x ^ 11 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hxpos]
    have he3 : Real.exp (2 * Real.log (13 - 72 / 11 * x)) = (13 - 72 / 11 * x) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnum]
    have he4 : Real.exp (2 * Real.log (72 / 11 * x - 9)) = (72 / 11 * x - 9) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hden]
    dsimp [g11]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, he1, he2, he3, he4]
    have h1 : 11 - 72 / 11 * x + 2 = 13 - 72 / 11 * x := by ring
    have h2 : 2 - (11 - 72 / 11 * x) = 72 / 11 * x - 9 := by ring
    rw [h1, h2, div_pow]
    ring
  have hexp_le := Real.exp_le_exp.mpr hg11_anti
  rwa [hexp_eq u hge hu_lt, hexp_eq (81 / 50) le_rfl (by norm_num)] at hexp_le

/-- **12-Point Sharp Radius Upper Bound**: under `DiskSmearingUpperBound 11`, every point of a
    mass-11 twelve-point global maximizer satisfies `|z_i|² < 81 / 50`. -/
theorem twelve_sharp_radius_lt_81_50 (h11 : DiskSmearingUpperBound 11) {z : Configuration 12}
    (hz : IsMaximizer 11 z) (i : Fin 12) :
    Complex.normSq (z i) < 81 / 50 := by
  by_contra hge
  push_neg at hge
  have hu_lt : Complex.normSq (z i) < 121 / 72 := twelve_radius_upper hz i
  have hstat := stationary_of_maximizer (by decide : 1 < 12) (by norm_num : (0 : ℝ) < 11) hz
  have hpc12 : (pairCount 12 : ℝ) / 11 = 6 := by rw [pairCount_formula]; norm_num
  have hcenter : (∑ k : Fin 12, z k) = 0 :=
    centered_of_stationary (by rw [hpc12]; norm_num) hstat
  let S : Finset (Fin 12) := Finset.univ.erase i
  have hcard : S.card = 11 := by simp [S]
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  let u := Complex.normSq (z i)
  have hq_eq : subsetMass z S = 11 - (12 / 11 : ℝ) * u := by
    have hnormS : (∑ k ∈ S, Complex.normSq (z k)) = 11 - u := by
      have h := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z k)) (Finset.mem_univ i)
      change u + ∑ k ∈ S, Complex.normSq (z k) = mass z at h
      linarith [hz.1]
    have hmean : subsetMean z S = -z i / (11 : ℂ) := by
      rw [subsetMean, centered_sum_erase_one hcenter i, hcard]; norm_num
    have hid := subset_mass_identity z hSnon
    rw [hnormS, hcard, hmean, Complex.normSq_div, Complex.normSq_neg] at hid
    have h11ns : Complex.normSq (11 : ℂ) = 121 := by norm_num [Complex.normSq_apply]
    rw [h11ns] at hid
    change 11 - u = subsetMass z S + 11 * (u / 121) at hid
    linarith
  have hδ_eq : (pairCount 12 : ℝ) / 11 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) =
      11 - (72 / 11 : ℝ) * u := by
    rw [hpc12, hq_eq, hcard]; norm_num; ring
  have hδ_lt2 : (pairCount 12 : ℝ) / 11 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) < 2 := by
    rw [hδ_eq]; linarith
  have hschw := second_order_schwarz_of_maximizer (by norm_num : (0 : ℝ) < 11) hz
    (S := S) (by omega) (by omega) hδ_lt2
  rw [hδ_eq] at hschw
  have heval0 := erase_one_eval0_normSq (by decide : 1 < 12) hcenter i
  have hsplit := distanceProduct_erase_one z i hcard
  have hmassS := (centered_subset_mass_and_prod z S hcard).1
  have h11bound := h11 (fun a => z (S.orderEmbOfFin hcard a) - subsetMean z S)
  rw [hmassS, hq_eq] at h11bound
  have hpc11 : pairCount 11 = 55 := by decide
  rw [hpc11] at h11bound
  push_cast at h11bound
  -- Upper bound `Real.sqrt (11^11) ≤ 11^5 * (33167/10000)` and `exp(-55/2) ≤ (100000/164872)^55`.
  have hsq11 : Real.sqrt ((11 : ℝ) ^ 11) ≤ 11 ^ 5 * (33167 / 10000 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hexp55 : Real.exp (-((55 : ℝ) / 2)) ≤ (100000 / 164872 : ℝ) ^ 55 := by
    have h1 : (164872 / 100000 : ℝ) ^ 55 ≤ Real.exp ((55 : ℝ) / 2) := by
      calc
        (164872 / 100000 : ℝ) ^ 55 ≤ (Real.exp (1 / 2)) ^ 55 :=
          pow_le_pow_left₀ (by norm_num) exp_half_ge_compact 55
        _ = Real.exp ((55 : ℝ) / 2) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [Real.exp_neg, inv_eq_one_div, show (100000 / 164872 : ℝ) ^ 55 = 1 / (164872 / 100000 : ℝ) ^ 55 by
      rw [one_div, ← inv_pow, inv_div]]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hq_nn : 0 ≤ 11 - 12 / 11 * u := by linarith only [hu_lt]
  have h11_rat : distanceProduct (fun a : Fin 11 => z (S.orderEmbOfFin hcard a) - subsetMean z S) ≤
      smearingC11 * (11 - 12 / 11 * u) ^ 55 := by
    have hrew : (2 * (11 - 12 / 11 * u) / ((11 : ℝ) - 1)) ^ 55 =
        (1 / 5 : ℝ) ^ 55 * (11 - 12 / 11 * u) ^ 55 := by
      rw [← mul_pow]; congr 1; ring
    rw [hrew] at h11bound
    have hpow55_nn : 0 ≤ (1 / 5 : ℝ) ^ 55 * (11 - 12 / 11 * u) ^ 55 :=
      mul_nonneg (pow_nonneg (by norm_num) 55) (pow_nonneg hq_nn 55)
    have h1 : Real.sqrt ((11 : ℝ) ^ 11) * ((1 / 5 : ℝ) ^ 55 * (11 - 12 / 11 * u) ^ 55) ≤
        (11 ^ 5 * (33167 / 10000 : ℝ)) * ((1 / 5 : ℝ) ^ 55 * (11 - 12 / 11 * u) ^ 55) :=
      mul_le_mul_of_nonneg_right hsq11 hpow55_nn
    have h2 := mul_le_mul h1 hexp55 (Real.exp_pos _).le (mul_nonneg (by norm_num) hpow55_nn)
    have h3 : (11 ^ 5 * (33167 / 10000 : ℝ)) * ((1 / 5 : ℝ) ^ 55 * (11 - 12 / 11 * u) ^ 55) *
        (100000 / 164872 : ℝ) ^ 55 = smearingC11 * (11 - 12 / 11 * u) ^ 55 := by
      unfold smearingC11
      generalize (1 / 5 : ℝ) ^ 55 = p1
      generalize (100000 / 164872 : ℝ) ^ 55 = p2
      generalize (11 - 12 / 11 * u) ^ 55 = q55
      ring
    exact h11bound.trans (h2.trans_eq h3)
  have hΔ_le : distanceProduct z ≤
      smearingC11 * (144 / 121 : ℝ) ^ 11 *
        ((11 - 12 / 11 * u) ^ 55 * u ^ 11 *
          ((11 - 72 / 11 * u + 2) / (2 - (11 - 72 / 11 * u))) ^ 2) := by
    rw [hsplit]
    have hP0 : Complex.normSq ((interactionPoly z S).eval 0) = ((144 / 121 : ℝ) * u) ^ 11 := by
      change Complex.normSq ((interactionPoly z (Finset.univ.erase i)).eval 0) = _
      rw [heval0]
      norm_num [u]
    rw [hP0] at hschw
    have hmul := mul_le_mul h11_rat hschw (Complex.normSq_nonneg _)
      (mul_nonneg smearingC11_pos.le (pow_nonneg hq_nn 55))
    have hrew : smearingC11 * (11 - 12 / 11 * u) ^ 55 *
        (((11 - 72 / 11 * u + 2) / (2 - (11 - 72 / 11 * u))) ^ 2 * ((144 / 121 : ℝ) * u) ^ 11) =
        smearingC11 * (144 / 121 : ℝ) ^ 11 *
          ((11 - 12 / 11 * u) ^ 55 * u ^ 11 *
            ((11 - 72 / 11 * u + 2) / (2 - (11 - 72 / 11 * u))) ^ 2) := by
      rw [mul_pow]
      generalize (11 - 12 / 11 * u) ^ 55 = q55
      generalize u ^ 11 = u11
      generalize (144 / 121 : ℝ) ^ 11 = c11
      generalize ((11 - 72 / 11 * u + 2) / (2 - (11 - 72 / 11 * u))) ^ 2 = s2
      ring
    exact hmul.trans_eq hrew
  have hexp_le := mono_twelve_F11 hge hu_lt
  have hF11_at :
      smearingC11 * (144 / 121 : ℝ) ^ 11 *
        ((11 - 12 / 11 * (81 / 50 : ℝ)) ^ 55 * (81 / 50 : ℝ) ^ 11 *
          ((11 - 72 / 11 * (81 / 50 : ℝ) + 2) / (2 - (11 - 72 / 11 * (81 / 50 : ℝ)))) ^ 2) <
      (833371806900 : ℝ) := by
    have hq : (11 ^ 5 * (33167 / 10000 : ℚ) * (1 / 5 : ℚ) ^ 55 * (100000 / 164872 : ℚ) ^ 55) *
        (144 / 121 : ℚ) ^ 11 *
        ((11 - 12 / 11 * (81 / 50 : ℚ)) ^ 55 * (81 / 50 : ℚ) ^ 11 *
          ((11 - 72 / 11 * (81 / 50 : ℚ) + 2) / (2 - (11 - 72 / 11 * (81 / 50 : ℚ)))) ^ 2) <
      (833371806900 : ℚ) := by
      decide +kernel
    unfold smearingC11
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq
  have hC11_pos : (0 : ℝ) < smearingC11 * (144 / 121 : ℝ) ^ 11 :=
    mul_pos smearingC11_pos (by positivity)
  have hmono_mul := mul_le_mul_of_nonneg_left hexp_le hC11_pos.le
  have hlow := twelve_witness_lower_bound hz
  exact lt_irrefl _ ((hlow.trans_le (hΔ_le.trans hmono_mul)).trans hF11_at)

/-- **12-Point Nonlinear Two-Point Removal Cut**: under `DiskSmearingUpperBound 10`, for any
    distinct pair `(i, j)` of a mass-11 twelve-point global maximizer with complement mass
    `q = 11 - 11(u+v)/10 - t/5` satisfying `δ = 6 q - 45 < 2`, we have
    `(2 - δ)² * 833371806900 < (δ + 2)² * smearingC10 * q⁴⁵ * d * b¹⁰`. -/
theorem twelve_sharp_nonlinear_pair_cut (h10 : DiskSmearingUpperBound 10)
    {z : Configuration 12} (hz : IsMaximizer 11 z) {i j : Fin 12} (hij : i ≠ j)
    (hδ_lt : 6 * (11 - 11 / 10 * (Complex.normSq (z i) + Complex.normSq (z j)) -
      realDot (z i) (z j) / 5) - 45 < 2) :
    let u := Complex.normSq (z i)
    let v := Complex.normSq (z j)
    let t := realDot (z i) (z j)
    let d := distanceSq z i j
    let q := 11 - 11 / 10 * (u + v) - t / 5
    let δ := 6 * q - 45
    let b := ((121 * u + v + 22 * t) * (u + 121 * v + 22 * t)) / 10000
    (2 - δ) ^ 2 * 833371806900 < (δ + 2) ^ 2 * smearingC10 * q ^ 45 * d * b ^ 10 := by
  intro u v t d q δ b
  have hstat := stationary_of_maximizer (by decide : 1 < 12) (by norm_num : (0 : ℝ) < 11) hz
  have hpc12 : (pairCount 12 : ℝ) / 11 = 6 := by rw [pairCount_formula]; norm_num
  have hcenter : (∑ k : Fin 12, z k) = 0 :=
    centered_of_stationary (by rw [hpc12]; norm_num) hstat
  let S : Finset (Fin 12) := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = 10 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hq_eq : subsetMass z S = q := by
    change subsetMass z ((Finset.univ.erase i).erase j) = q
    rw [erase_two_mass_formula (by decide : 2 < 12) hz.1 hcenter hij]
    dsimp [q, u, v, t]; ring
  have hδ_eq : (pairCount 12 : ℝ) / 11 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) = δ := by
    rw [hpc12, hq_eq, hcard]; norm_num [δ]
  have hδ_lt' : (pairCount 12 : ℝ) / 11 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) < 2 := by
    rw [hδ_eq]; exact hδ_lt
  have hschw := second_order_schwarz_of_maximizer (by norm_num : (0 : ℝ) < 11) hz
    (S := S) (by omega) (by omega) hδ_lt'
  rw [hδ_eq] at hschw
  have heval0 := erase_two_eval0_normSq (by decide : 2 < 12) hcenter hij
  have hP0 : Complex.normSq ((interactionPoly z S).eval 0) = b ^ 10 := by
    change Complex.normSq ((interactionPoly z ((Finset.univ.erase i).erase j)).eval 0) = _
    rw [heval0]
    norm_num [b, u, v, t]
  rw [hP0] at hschw
  have hsplit := distanceProduct_erase_two z hij hcard
  have hmassS := (centered_subset_mass_and_prod z S hcard).1
  have h10bound := h10 (fun a => z (S.orderEmbOfFin hcard a) - subsetMean z S)
  rw [hmassS, hq_eq] at h10bound
  have hpc10 : pairCount 10 = 45 := by decide
  rw [hpc10] at h10bound
  push_cast at h10bound
  have hsq10 : Real.sqrt ((10 : ℝ) ^ 10) = 10 ^ 5 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; norm_num
  have hexp45 : Real.exp (-((45 : ℝ) / 2)) ≤ (100000 / 164872 : ℝ) ^ 45 := by
    have h1 : (164872 / 100000 : ℝ) ^ 45 ≤ Real.exp ((45 : ℝ) / 2) := by
      calc
        (164872 / 100000 : ℝ) ^ 45 ≤ (Real.exp (1 / 2)) ^ 45 :=
          pow_le_pow_left₀ (by norm_num) exp_half_ge_compact 45
        _ = Real.exp ((45 : ℝ) / 2) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [Real.exp_neg, inv_eq_one_div, show (100000 / 164872 : ℝ) ^ 45 = 1 / (164872 / 100000 : ℝ) ^ 45 by
      rw [one_div, ← inv_pow, inv_div]]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hq_nn : 0 ≤ q := by
    rw [← hq_eq]; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h10_rat : distanceProduct (fun a : Fin 10 => z (S.orderEmbOfFin hcard a) - subsetMean z S) ≤
      smearingC10 * q ^ 45 := by
    rw [hsq10] at h10bound
    have hrew : (2 * q / ((10 : ℝ) - 1)) ^ 45 = (2 / 9 : ℝ) ^ 45 * q ^ 45 := by
      rw [← mul_pow]; congr 1; ring
    rw [hrew] at h10bound
    have hmul := mul_le_mul_of_nonneg_left hexp45
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 5)
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 9) 45) (pow_nonneg hq_nn 45)))
    have hcomb : (10 : ℝ) ^ 5 * ((2 / 9 : ℝ) ^ 45 * q ^ 45) * (100000 / 164872 : ℝ) ^ 45 = smearingC10 * q ^ 45 := by
      unfold smearingC10
      generalize (2 / 9 : ℝ) ^ 45 = p1
      generalize (100000 / 164872 : ℝ) ^ 45 = p2
      generalize q ^ 45 = q45
      ring
    exact h10bound.trans (hmul.trans_eq hcomb)
  have hd_nn : 0 ≤ d := Complex.normSq_nonneg _
  have hlow := twelve_witness_lower_bound hz
  have hstep1 : distanceProduct z ≤ (smearingC10 * q ^ 45) * d * (((δ + 2) / (2 - δ)) ^ 2 * b ^ 10) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right h10_rat hd_nn
    exact mul_le_mul h1 hschw (Complex.normSq_nonneg _)
      (mul_nonneg (mul_nonneg smearingC10_pos.le (pow_nonneg hq_nn 45)) hd_nn)
  have hlt : (833371806900 : ℝ) < (smearingC10 * q ^ 45) * d * (((δ + 2) / (2 - δ)) ^ 2 * b ^ 10) :=
    hlow.trans_le hstep1
  have h2mδ : 0 < 2 - δ := sub_pos.mpr hδ_lt
  have hmul := mul_lt_mul_of_pos_left hlt (pow_pos h2mδ 2)
  have hrhs : (2 - δ) ^ 2 * ((smearingC10 * q ^ 45) * d * (((δ + 2) / (2 - δ)) ^ 2 * b ^ 10)) =
      (δ + 2) ^ 2 * smearingC10 * q ^ 45 * d * b ^ 10 := by
    generalize smearingC10 = c10
    generalize q ^ 45 = q45
    generalize b ^ 10 = b10
    field_simp [h2mδ.ne']
  rwa [hrhs] at hmul

private lemma amgm_twelve_sb (R s : ℝ) (hR : 0 < R) (hs0 : 0 < s) (hs : s < 6 * R) :
    2 * s * ((6 * R - s) / 10) ^ 20 ≤ (4 * R / 7) ^ 21 := by
  let y : ℝ := 7 * s / (2 * R)
  let w : ℝ := (21 - y) / 20
  have hy : 0 < y := by positivity
  have hw : 0 < w := by
    have : y < 21 := by
      dsimp [y]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R)]
      linarith
    dsimp [w]; linarith
  have hlog : Real.log y + 20 * Real.log w ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos hy
    have h2 := Real.log_le_sub_one_of_pos hw
    have hsum : (y - 1) + 20 * (w - 1) = 0 := by dsimp [w]; ring
    linarith
  have hexp : Real.exp (Real.log y + 20 * Real.log w) ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
  rw [Real.exp_zero, Real.exp_add, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hy, Real.exp_log hw] at hexp
  have hyw : y * w ^ 20 = 2 * s * ((6 * R - s) / 10) ^ 20 / (4 * R / 7) ^ 21 := by
    dsimp [y, w]
    field_simp [hR.ne']
    ring
  rw [hyw, div_le_one (by positivity)] at hexp
  exact hexp

private lemma mono_twelve_F10 {q : ℝ} (hq_gt : 15 / 2 < q) (hle : q ≤ 7573 / 1000) :
    q ^ 45 * (11 - q) ^ 21 * ((6 * q - 45 + 2) / (2 - (6 * q - 45))) ^ 2 ≤
      (7573 / 1000 : ℝ) ^ 45 * (11 - (7573 / 1000 : ℝ)) ^ 21 *
        ((6 * (7573 / 1000 : ℝ) - 45 + 2) / (2 - (6 * (7573 / 1000 : ℝ) - 45))) ^ 2 := by
  let g10 : ℝ → ℝ := fun x =>
    45 * Real.log x + 21 * Real.log (11 - x) +
      2 * Real.log (6 * x - 43) - 2 * Real.log (47 - 6 * x)
  have hg10_mono : g10 q ≤ g10 (7573 / 1000) := by
    have hderiv : ∀ x ∈ Set.Icc q (7573 / 1000 : ℝ),
        HasDerivAt g10
          (45 * (1 / x) + 21 * (-1 / (11 - x)) +
            2 * (6 / (6 * x - 43)) - 2 * (-6 / (47 - 6 * x))) x := by
      intro x hx
      have hx1 : 0 < (0 : ℝ) + 1 * x := by linarith [hx.1]
      have hx2 : 0 < 11 + (-1 : ℝ) * x := by linarith [hx.2]
      have hx3 : 0 < (-43 : ℝ) + 6 * x := by linarith [hx.1]
      have hx4 : 0 < 47 + (-6 : ℝ) * x := by linarith [hx.2]
      have hd1 := (hasDerivAt_log_linear 0 1 x hx1).const_mul 45
      have hd2 := (hasDerivAt_log_linear 11 (-1) x hx2).const_mul 21
      have hd3 := (hasDerivAt_log_linear (-43) 6 x hx3).const_mul 2
      have hd4 := (hasDerivAt_log_linear 47 (-6) x hx4).const_mul 2
      convert ((hd1.add hd2).add hd3).sub hd4 using 1
      · funext y; dsimp only [g10, Pi.add_apply, Pi.sub_apply]
        rw [show (0 : ℝ) + 1 * y = y by ring,
            show 11 + (-1 : ℝ) * y = 11 - y by ring,
            show (-43 : ℝ) + 6 * y = 6 * y - 43 by ring,
            show 47 + (-6 : ℝ) * y = 47 - 6 * y by ring]
      · ring
    have hmono : MonotoneOn g10 (Set.Icc q (7573 / 1000 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hδ0 : 0 < 6 * x - 45 := by linarith [hx'.1]
      have hδ2 : 6 * x - 45 < 2 := by linarith [hx'.2]
      have hinv := inv_add_inv_ge_one hδ0 hδ2
      have hcomb : 2 * (6 / (6 * x - 43)) - 2 * (-6 / (47 - 6 * x)) =
          12 * (1 / ((6 * x - 45) + 2) + 1 / (2 - (6 * x - 45))) := by
        have h1 : (6 * x - 45) + 2 = 6 * x - 43 := by ring
        have h2 : 2 - (6 * x - 45) = 47 - 6 * x := by ring
        rw [h1, h2]; ring
      have hpos1 : 0 ≤ 45 * (1 / x) := by
        have : 0 < x := by linarith [hx'.1]
        positivity
      have hbound2 : 21 / (11 - x) ≤ 21 / (3427 / 1000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hx'.2])
      have hsub : 21 * (-1 / (11 - x)) = -(21 / (11 - x)) := by ring
      linarith
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hexp_eq (x : ℝ) (hx1 : 15 / 2 < x) (hx2 : x ≤ 7573 / 1000) :
      Real.exp (g10 x) =
        x ^ 45 * (11 - x) ^ 21 * ((6 * x - 45 + 2) / (2 - (6 * x - 45))) ^ 2 := by
    have hxpos : 0 < x := by linarith
    have hrpos : 0 < 11 - x := by linarith
    have hnum : 0 < 6 * x - 43 := by linarith
    have hden : 0 < 47 - 6 * x := by linarith
    have he1 : Real.exp (45 * Real.log x) = x ^ 45 := by
      rw [show (45 : ℝ) = ((45 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hxpos]
    have he2 : Real.exp (21 * Real.log (11 - x)) = (11 - x) ^ 21 := by
      rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hrpos]
    have he3 : Real.exp (2 * Real.log (6 * x - 43)) = (6 * x - 43) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnum]
    have he4 : Real.exp (2 * Real.log (47 - 6 * x)) = (47 - 6 * x) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hden]
    dsimp [g10]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, he1, he2, he3, he4]
    have h1 : 6 * x - 45 + 2 = 6 * x - 43 := by ring
    have h2 : 2 - (6 * x - 45) = 47 - 6 * x := by ring
    rw [h1, h2, div_pow]
    ring
  have hexp_le := Real.exp_le_exp.mpr hg10_mono
  rwa [hexp_eq q hq_gt hle, hexp_eq (7573 / 1000) (by norm_num) le_rfl] at hexp_le

/-- **12-Point Sharp Complement Mass Bound**: under `DiskSmearingUpperBound 10`, for every distinct
    pair `(i, j)` of a mass-11 twelve-point global maximizer, the complement mass satisfies
    `q > 7573 / 1000` (equivalently `11 * (u + v) + 2 * t < 3427 / 100`). -/
theorem twelve_sharp_complement_mass_gt (h10 : DiskSmearingUpperBound 10)
    {z : Configuration 12} (hz : IsMaximizer 11 z) {i j : Fin 12} (hij : i ≠ j) :
    (7573 / 1000 : ℝ) < 11 - 11 / 10 * (Complex.normSq (z i) + Complex.normSq (z j)) -
      realDot (z i) (z j) / 5 := by
  by_contra hle
  push_neg at hle
  let u := Complex.normSq (z i)
  let v := Complex.normSq (z j)
  let t := realDot (z i) (z j)
  let d := distanceSq z i j
  let q := 11 - 11 / 10 * (u + v) - t / 5
  let δ := 6 * q - 45
  let b := ((121 * u + v + 22 * t) * (u + 121 * v + 22 * t)) / 10000
  have hstat := stationary_of_maximizer (by decide : 1 < 12) (by norm_num : (0 : ℝ) < 11) hz
  have hpc12 : (pairCount 12 : ℝ) / 11 = 6 := by rw [pairCount_formula]; norm_num
  have hcenter : (∑ k : Fin 12, z k) = 0 :=
    centered_of_stationary (by rw [hpc12]; norm_num) hstat
  let S : Finset (Fin 12) := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : S.card = 10 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hq_eq : subsetMass z S = q := by
    change subsetMass z ((Finset.univ.erase i).erase j) = q
    rw [erase_two_mass_formula (by decide : 2 < 12) hz.1 hcenter hij]
    dsimp [q, u, v, t]; ring
  have hq_gt : (15 / 2 : ℝ) < q := by
    have hs := strict_subset_mass_bound (by norm_num : (0 : ℝ) < 11) hz (S := S) (by omega) (by omega)
    rw [hpc12, hq_eq, hcard] at hs
    norm_num at hs; linarith
  have hq_le : q ≤ 7573 / 1000 := hle
  have hδ_lt2 : δ < 2 := by dsimp [δ]; linarith only [hq_le]
  let R : ℝ := 11 - q
  let s : ℝ := d / 2
  have hR_eq : R = 11 / 10 * (u + v) + t / 5 := by dsimp [R, q]; ring
  have hd_eq : d = u + v - 2 * t := by
    simp [d, u, v, t, distanceSq, realDot, Complex.normSq_apply]; ring
  have hd_pos : 0 < d := (by norm_num : (0 : ℝ) < 1 / 3).trans (twelve_min_distance hz hij)
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hs_le_R : s ≤ R := by
    have h0 : 0 ≤ Complex.normSq (z i + z j) := Complex.normSq_nonneg _
    rw [Complex.normSq_add] at h0
    have hre : (z i * conj (z j)).re = t := rfl
    dsimp [s]; rw [hR_eq, hd_eq]; linarith
  have hb_le : b ≤ ((6 * R - s) / 10) ^ 2 := by
    have hsum : (121 * u + v + 22 * t) / 100 + (u + 121 * v + 22 * t) / 100 =
        2 * ((6 * R - s) / 10) := by
      dsimp [s]; rw [hR_eq, hd_eq]; ring
    have hsq : 4 * (((121 * u + v + 22 * t) / 100) * ((u + 121 * v + 22 * t) / 100)) ≤
        ((121 * u + v + 22 * t) / 100 + (u + 121 * v + 22 * t) / 100) ^ 2 := by
      nlinarith [sq_nonneg ((121 * u + v + 22 * t) / 100 - (u + 121 * v + 22 * t) / 100)]
    rw [hsum] at hsq
    dsimp [b]; linarith
  have hb_nn : 0 ≤ b := by
    have h1 : 0 ≤ 121 * u + v + 22 * t := by
      have : 0 ≤ Complex.normSq (11 * z i + z j) := Complex.normSq_nonneg _
      simp only [u, v, t, realDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
        Complex.im_ofNat] at this ⊢
      linarith
    have h2 : 0 ≤ u + 121 * v + 22 * t := by
      have : 0 ≤ Complex.normSq (z i + 11 * z j) := Complex.normSq_nonneg _
      simp only [u, v, t, realDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
        Complex.im_ofNat] at this ⊢
      linarith
    dsimp [b]; positivity
  have hdb10_le : d * b ^ 10 ≤ (4 * R / 7) ^ 21 := by
    have h1 : b ^ 10 ≤ (((6 * R - s) / 10) ^ 2) ^ 10 := pow_le_pow_left₀ hb_nn hb_le 10
    rw [← pow_mul] at h1
    have h2 : d * b ^ 10 ≤ 2 * s * ((6 * R - s) / 10) ^ 20 := by
      have hd2s : d = 2 * s := by dsimp [s]; ring
      rw [hd2s]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans (amgm_twelve_sb R s hR_pos hs_pos (by linarith only [hs_le_R, hR_pos]))
  have hexp_le := mono_twelve_F10 hq_gt hle
  have hcut := twelve_sharp_nonlinear_pair_cut h10 hz hij hδ_lt2
  dsimp only at hcut
  have hconst_pos : (0 : ℝ) < smearingC10 * (4 / 7 : ℝ) ^ 21 :=
    mul_pos smearingC10_pos (by positivity)
  have hF10_at :
      smearingC10 * (4 / 7 : ℝ) ^ 21 *
        ((7573 / 1000 : ℝ) ^ 45 * (11 - (7573 / 1000 : ℝ)) ^ 21 *
          ((6 * (7573 / 1000 : ℝ) - 45 + 2) / (2 - (6 * (7573 / 1000 : ℝ) - 45))) ^ 2) <
      (833371806900 : ℝ) := by
    have hq : (10 ^ 5 * (2 / 9 : ℚ) ^ 45 * (100000 / 164872 : ℚ) ^ 45) * (4 / 7 : ℚ) ^ 21 *
        ((7573 / 1000 : ℚ) ^ 45 * (11 - (7573 / 1000 : ℚ)) ^ 21 *
          ((6 * (7573 / 1000 : ℚ) - 45 + 2) / (2 - (6 * (7573 / 1000 : ℚ) - 45))) ^ 2) <
      (833371806900 : ℚ) := by
      decide +kernel
    unfold smearingC10
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq
  have h2mδ : 0 < 2 - δ := sub_pos.mpr hδ_lt2
  have hcut_div : (833371806900 : ℝ) <
      ((δ + 2) / (2 - δ)) ^ 2 * smearingC10 * q ^ 45 * (d * b ^ 10) := by
    have h1 := mul_lt_mul_of_pos_right hcut (inv_pos.mpr (pow_pos h2mδ 2))
    have hlhs : (2 - δ) ^ 2 * 833371806900 * ((2 - δ) ^ 2)⁻¹ = 833371806900 := by
      field_simp [h2mδ.ne']
    have hrhs : (δ + 2) ^ 2 * smearingC10 * q ^ 45 * d * b ^ 10 * ((2 - δ) ^ 2)⁻¹ =
        ((δ + 2) / (2 - δ)) ^ 2 * smearingC10 * q ^ 45 * (d * b ^ 10) := by
      rw [div_pow (δ + 2) (2 - δ) 2]
      exact (show ∀ a c10 x3 d' x4 f : ℝ,
        a * c10 * x3 * d' * x4 * f⁻¹ = a / f * c10 * x3 * (d' * x4) by intros; ring) _ _ _ _ _ _
    rwa [hlhs, hrhs] at h1
  have hupper : ((δ + 2) / (2 - δ)) ^ 2 * smearingC10 * q ^ 45 * (d * b ^ 10) ≤
      smearingC10 * (4 / 7 : ℝ) ^ 21 *
        (q ^ 45 * (11 - q) ^ 21 * ((6 * q - 45 + 2) / (2 - (6 * q - 45))) ^ 2) := by
    have hq_nn : 0 ≤ q := by linarith only [hq_gt]
    have hmul := mul_le_mul_of_nonneg_left hdb10_le
      (mul_nonneg (mul_nonneg (sq_nonneg ((δ + 2) / (2 - δ))) smearingC10_pos.le) (pow_nonneg hq_nn 45))
    have hrew : ((δ + 2) / (2 - δ)) ^ 2 * smearingC10 * q ^ 45 * (4 * R / 7) ^ 21 =
        smearingC10 * (4 / 7 : ℝ) ^ 21 * (q ^ 45 * R ^ 21 * ((δ + 2) / (2 - δ)) ^ 2) := by
      rw [show 4 * R / 7 = (4 / 7 : ℝ) * R by ring, mul_pow]
      generalize smearingC10 = c10
      generalize R ^ 21 = r21
      generalize q ^ 45 = q45
      generalize (4 / 7 : ℝ) ^ 21 = c21
      generalize ((δ + 2) / (2 - δ)) ^ 2 = s2
      ring
    exact hmul.trans_eq hrew
  have hmono_mul := mul_le_mul_of_nonneg_left hexp_le hconst_pos.le
  exact lt_irrefl _ (((hcut_div.trans_le hupper).trans_le hmono_mul).trans hF10_at)

/-- Linear form of `twelve_sharp_complement_mass_gt`: `11 (u + v) + 2 t < 3427 / 100`. -/
theorem twelve_sharp_linear_pair_cut (h10 : DiskSmearingUpperBound 10)
    {z : Configuration 12} (hz : IsMaximizer 11 z) {i j : Fin 12} (hij : i ≠ j) :
    11 * (Complex.normSq (z i) + Complex.normSq (z j)) + 2 * realDot (z i) (z j) < 3427 / 100 := by
  have h := twelve_sharp_complement_mass_gt h10 hz hij
  linarith

end Mordell
