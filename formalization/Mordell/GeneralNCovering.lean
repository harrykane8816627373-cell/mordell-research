import Mordell.GeneralNBounds
import Mordell.SubsetDomain
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-`n` Weighted Fekete Interpolation, Sharpened Microscopic Covering & Closed-Disk Edge Covering

This module formalizes the general-`n` weighted Fekete / coherent-state covering theory of
`studies/distribution-geometry/MICROSCOPIC_COVERING.md` and
`studies/stationary-screening/EDGE_COVERING.md`, and establishes **two genuinely new,
strictly sharper general-`n` analytical improvements**:

1. **Cauchy–Schwarz + Poisson–Markov Coherent Sampling** (`coherent_gaussian_sampling_sharp`):
   using `∑_j |z_j|^2 = n` and `poissonTail n s ≤ s / n`, reduces the coherent remainder from
   `n √τ` to `√(n(n - 1)/2) · √τ` (a universal `1 / √2` saving for every `n ≥ 2` and `u ∈ ℂ`).
2. **Exact Symmetrized Disk-Averaging Gaussian Tail Bound** (`separated_gaussian_sum_le_K1`):
   replacing the coarse Young inequality `|w|^2 ≤ 2|y_j|^2 + 1/2` (`8 e^{-23/8} ≈ 0.451` at `R = 3`)
   by exact antipodal symmetrization `cosh(2 ⟨y, v⟩) ≥ 1 + 2 ⟨y, v⟩^2` and polar integration over
   disjoint balls `B(y_j, 1/2)`, giving
   `∑_j e^{-|y_j|^2} ≤ e^{-(R - 1/2)^2} / ((1 - e^{-1/4}) + R^2 (1 - (5/4) e^{-1/4}))`
   (> 100× tighter at `R = 3`: `0.0042` vs `0.451`!).

These immediately yield strictly sharper covering theorems on every domain:
* **Unit disk `|u| ≤ 1`**: `min_i |z_i - u| < (17 / 5) / √(n - 1)` for all `n ≥ 55`
  (`unit_disk_covering_sharp`, cutting `6 / √(n - 1)` by **43.3%** and ratio to min distance `< 1.7`!)
  and `< 4 / √(n - 1)` for all `n ≥ 39` (`unit_disk_covering_four`).
* **Larger inner disks**: `< (18 / 5) / √(n - 1)` on `|u|^2 ≤ 3/2` for `n ≥ 360` (vs old `6` at `512`)
  and on `|u|^2 ≤ 7/4` for `n ≥ 1950` (vs old `6` at `4096`).
* **Entire closed background disk `|u| ≤ √2`** (`closed_background_disk_covering_sharp` / `_simple`):
  for ALL `n ≥ 14` (vs old `n ≥ 64`),
  `min_i |z_i - u| < (18 / 5) / √(n - 1) + √2 - √(2(1 - ε_n)) ≤ (18 / 5) / √(n - 1) + 2 √(2 log(2n) / n)`,
  strictly improving `EDGE_COVERING.md` on all three parameters (`6 → 18/5`, `8n → 2n`, `n ≥ 64 → n ≥ 14`).
* **Microscopic disk population bounds** (`microscopic_disk_population_upper` / `_lower`,
  upgrading the unit-disk density lower bound by `> 3.11×`).
-/

open scoped BigOperators ComplexConjugate ENNReal Real
open Polynomial MeasureTheory Filter Topology

noncomputable section

namespace Mordell
namespace GeneralNCovering

/-! ### 1. Global Gaussian Penalty & Weighted Fekete–Lagrange Interpolation -/

/-- For every `n ≥ 2` and every global mass-`n` maximizer `z`, `z` globally maximizes the
    unconstrained Gaussian-weighted objective `Δ_n(w) * exp(-((n - 1)/2) * mass w)` over `ℂ^n`. -/
theorem maximizer_gaussian_global {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (w : Configuration n) :
    distanceProduct w * Real.exp (-(((n : ℝ) - 1) / 2) * mass w) ≤
      distanceProduct z * Real.exp (-(((n : ℝ) - 1) / 2) * mass z) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlam_eq : (((n : ℝ) - 1) / 2) * (n : ℝ) = (pairCount n : ℝ) := by
    rw [pairCount_formula]; ring
  by_cases hmw : mass w = 0
  · have hw0 (i : Fin n) : w i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (w k))).mp
        hmw i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp h
    have hdp0 : distanceProduct w = 0 := by
      unfold distanceProduct
      have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨1, by omega⟩ : Fin n)) ?_
      simp [h01, distanceSq, hw0]
    rw [hdp0, zero_mul]
    have hdp_z_nn : 0 ≤ distanceProduct z := by
      unfold distanceProduct
      refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · exact Complex.normSq_nonneg _
      · norm_num
    exact mul_nonneg hdp_z_nn (Real.exp_pos _).le
  · have hmw_nn : 0 ≤ mass w := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hmw_pos : 0 < mass w := lt_of_le_of_ne hmw_nn (Ne.symm hmw)
    let r : ℝ := Real.sqrt ((n : ℝ) / mass w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hn_pos hmw_pos)
    have hr_sq : r ^ 2 = (n : ℝ) / mass w := Real.sq_sqrt (div_nonneg hn_pos.le hmw_pos.le)
    let w' : Configuration n := scale (r : ℂ) w
    have hmw' : mass w' = (n : ℝ) := by
      rw [mass_scale, Complex.normSq_ofReal, ← sq, hr_sq, div_mul_cancel₀ _ hmw_pos.ne']
    have hmax := hz.2 w' hmw'
    rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq, hr_sq] at hmax
    have hdp_w_nn : 0 ≤ distanceProduct w := by
      unfold distanceProduct
      refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · exact Complex.normSq_nonneg _
      · norm_num
    -- From x ≤ exp(x - 1) applied to x = mass w / n:
    -- (mass w / n)^N * exp(-N * (mass w / n - 1)) ≤ 1
    have hlog_ineq : (mass w / (n : ℝ)) ^ pairCount n *
        Real.exp (-((pairCount n : ℝ) * (mass w / (n : ℝ) - 1))) ≤ 1 := by
      have hx : mass w / (n : ℝ) ≤ Real.exp (mass w / (n : ℝ) - 1) := by
        linarith [Real.add_one_le_exp (mass w / (n : ℝ) - 1)]
      have hpow : (mass w / (n : ℝ)) ^ pairCount n ≤ (Real.exp (mass w / (n : ℝ) - 1)) ^ pairCount n :=
        pow_le_pow_left₀ (div_nonneg hmw_pos.le hn_pos.le) hx (pairCount n)
      rw [← Real.exp_nat_mul] at hpow
      calc (mass w / (n : ℝ)) ^ pairCount n * Real.exp (-((pairCount n : ℝ) * (mass w / (n : ℝ) - 1)))
          ≤ Real.exp ((pairCount n : ℝ) * (mass w / (n : ℝ) - 1)) *
              Real.exp (-((pairCount n : ℝ) * (mass w / (n : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hscale_w : distanceProduct w = ((mass w / (n : ℝ)) ^ pairCount n) *
        (((n : ℝ) / mass w) ^ pairCount n * distanceProduct w) := by
      rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hn_pos.ne', div_self hmw_pos.ne', one_pow, one_mul]
    have hexp_split : Real.exp (-(((n : ℝ) - 1) / 2) * mass w) =
        Real.exp (-((pairCount n : ℝ) * (mass w / (n : ℝ) - 1))) *
          Real.exp (-(((n : ℝ) - 1) / 2) * mass z) := by
      rw [← Real.exp_add, hz.1]
      congr 1
      rw [← hlam_eq]
      field_simp [hn_pos.ne']
      ring
    calc distanceProduct w * Real.exp (-(((n : ℝ) - 1) / 2) * mass w)
        = (((mass w / (n : ℝ)) ^ pairCount n) * Real.exp (-((pairCount n : ℝ) * (mass w / (n : ℝ) - 1)))) *
            ((((n : ℝ) / mass w) ^ pairCount n * distanceProduct w) *
              Real.exp (-(((n : ℝ) - 1) / 2) * mass z)) := by
          conv_lhs => rw [hscale_w, hexp_split]
          ring
      _ ≤ 1 * (distanceProduct z * Real.exp (-(((n : ℝ) - 1) / 2) * mass z)) := by
          refine mul_le_mul hlog_ineq
            (mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hn_pos.le hmw_pos.le) _) hdp_w_nn)
              (Real.exp_pos _).le)
            zero_le_one
      _ = distanceProduct z * Real.exp (-(((n : ℝ) - 1) / 2) * mass z) := one_mul _

/-- **Single-Point Replacement / Lagrange Basis Bound** (`MICROSCOPIC_COVERING.md` §2):
    For every `n ≥ 2`, mass-`n` maximizer `z`, index `j : Fin n`, and `w : ℂ`,
    `|L_j(w)| * exp(-λ (|w|^2 - |z_j|^2) / 2) ≤ 1` where `λ = (n - 1) / 2`. -/
theorem single_point_lagrange_bound {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (j : Fin n) (w : ℂ) :
    ‖∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k)‖ *
        Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq w - Complex.normSq (z j)) / 2) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hinj : Function.Injective z := injective_of_maximizer (by omega) hn_pos hz
  let z' : Configuration n := Function.update z j w
  have hmass_diff : mass z' - mass z = Complex.normSq w - Complex.normSq (z j) := by
    unfold mass
    have h1 := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z' k)) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z k)) (Finset.mem_univ j)
    have hrest : (∑ k ∈ Finset.univ.erase j, Complex.normSq (z' k)) =
        ∑ k ∈ Finset.univ.erase j, Complex.normSq (z k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp [z', hkj]
    have hj' : z' j = w := Function.update_self j w z
    dsimp only at h1 h2
    rw [hj', hrest] at h1
    linarith
  -- Split distanceProduct into pairs not touching j and pairs touching j
  let dpOff (x : Configuration n) : ℝ :=
    ∏ a : Fin n, ∏ b : Fin n, if a < b ∧ a ≠ j ∧ b ≠ j then distanceSq x a b else 1
  let dpTouch (x : Configuration n) : ℝ :=
    ∏ k ∈ Finset.univ.erase j, distanceSq x j k
  have hdp_split (x : Configuration n) : distanceProduct x = dpOff x * dpTouch x := by
    let g1 (a b : Fin n) : ℝ := if a < b ∧ a ≠ j ∧ b ≠ j then distanceSq x a b else 1
    let g2 (a b : Fin n) : ℝ := if a < b ∧ (a = j ∨ b = j) then distanceSq x a b else 1
    have h1 : distanceProduct x = (∏ a, ∏ b, g1 a b) * (∏ a, ∏ b, g2 a b) := by
      unfold distanceProduct
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
      by_cases hlt : a < b <;> by_cases ha : a = j <;> by_cases hb : b = j <;>
        simp [g1, g2, hlt, ha, hb]
    rw [h1]; congr 1
    -- Show ∏ a, ∏ b, g2 a b = ∏ k ∈ erase j, distanceSq x j k
    have hsplit2 : (∏ a : Fin n, ∏ b : Fin n, g2 a b) =
        (∏ a : Fin n, ∏ b : Fin n, if a < b ∧ a = j then distanceSq x a b else 1) *
        (∏ a : Fin n, ∏ b : Fin n, if a < b ∧ b = j then distanceSq x a b else 1) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
      by_cases hlt : a < b <;> by_cases ha : a = j <;> by_cases hb : b = j
      · subst ha; subst hb; exact (lt_irrefl _ hlt).elim
      · simp [g2, ha, hb]
      · simp [g2, ha, hb]
      · simp [g2, hlt, ha, hb]
      all_goals simp [g2, hlt]
    rw [hsplit2]
    have hpart1 : (∏ a : Fin n, ∏ b : Fin n, if a < b ∧ a = j then distanceSq x a b else 1) =
        ∏ b : Fin n, if j < b then distanceSq x j b else 1 := by
      rw [Finset.prod_eq_single j]
      · refine Finset.prod_congr rfl fun b _ => by simp
      · intro a _ haj; refine Finset.prod_eq_one fun b _ => by simp [haj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hpart2 : (∏ a : Fin n, ∏ b : Fin n, if a < b ∧ b = j then distanceSq x a b else 1) =
        ∏ a : Fin n, if a < j then distanceSq x j a else 1 := by
      rw [Finset.prod_comm, Finset.prod_eq_single j]
      · refine Finset.prod_congr rfl fun a _ => by
          by_cases h : a < j
          · simp [h, distanceSq_symm]
          · simp [h]
      · intro b _ hbj; refine Finset.prod_eq_one fun a _ => by simp [hbj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hpart1, hpart2, ← Finset.prod_mul_distrib]
    have hmerge : (∏ k : Fin n, (if j < k then distanceSq x j k else 1) *
        (if k < j then distanceSq x j k else 1)) =
        ∏ k : Fin n, if k ≠ j then distanceSq x j k else 1 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rcases lt_trichotomy k j with hlt | heq | hgt
      · simp [hlt, hlt.not_gt, hlt.ne]
      · subst heq; simp
      · simp [hgt, hgt.not_gt, hgt.ne']
    rw [hmerge, ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext k; simp
  have hoff_eq : dpOff z' = dpOff z := by
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    by_cases h : a < b ∧ a ≠ j ∧ b ≠ j
    · simp [z', distanceSq, h]
    · simp [h]
  have hoff_pos : 0 < dpOff z := by
    refine Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => ?_
    by_cases h : a < b ∧ a ≠ j ∧ b ≠ j
    · simp only [if_pos h]; exact distanceSq_pos hinj h.1.ne
    · simp [h]
  have htouch_z_pos : 0 < dpTouch z := by
    refine Finset.prod_pos fun k hk => distanceSq_pos hinj (Finset.ne_of_mem_erase hk).symm
  have htouch_ratio : dpTouch z' / dpTouch z =
      ‖∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k)‖ ^ 2 := by
    dsimp only [dpTouch]
    rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp only [distanceSq, z', Function.update_self, Function.update_of_ne hkj,
      norm_div, div_pow, Complex.normSq_eq_norm_sq]
  have hglob := maximizer_gaussian_global hn hz z'
  rw [hdp_split z', hdp_split z, hoff_eq] at hglob
  have hcancel : dpTouch z' * Real.exp (-(((n : ℝ) - 1) / 2) * mass z') ≤
      dpTouch z * Real.exp (-(((n : ℝ) - 1) / 2) * mass z) := by
    nlinarith [hoff_pos]
  have hsq : ‖∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k)‖ ^ 2 *
      Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq w - Complex.normSq (z j))) ≤ 1 := by
    rw [← htouch_ratio, ← hmass_diff]
    have h1 : dpTouch z' / dpTouch z * Real.exp (-(((n : ℝ) - 1) / 2) * (mass z' - mass z)) =
        (dpTouch z' * Real.exp (-(((n : ℝ) - 1) / 2) * mass z')) /
          (dpTouch z * Real.exp (-(((n : ℝ) - 1) / 2) * mass z)) := by
      have hexp : Real.exp (-(((n : ℝ) - 1) / 2) * (mass z' - mass z)) =
          Real.exp (-(((n : ℝ) - 1) / 2) * mass z') / Real.exp (-(((n : ℝ) - 1) / 2) * mass z) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hexp]; ring
    rw [h1, div_le_one (mul_pos htouch_z_pos (Real.exp_pos _))]
    exact hcancel
  have hsq_eq : (‖∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k)‖ *
      Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq w - Complex.normSq (z j)) / 2)) ^ 2 =
      ‖∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k)‖ ^ 2 *
        Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq w - Complex.normSq (z j))) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hnn : 0 ≤ ‖∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k)‖ *
      Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq w - Complex.normSq (z j)) / 2) := by
    positivity
  nlinarith [hsq_eq, hsq, hnn]

/-- Exact Lagrange interpolation identity on `ℂ`: every polynomial `p` of degree `< n`
    is reconstructed from its values at any `n` distinct points `z : Fin n → ℂ`. -/
theorem lagrange_interpolation_eval {n : ℕ} {z : Fin n → ℂ} (hinj : Function.Injective z)
    {p : ℂ[X]} (hdeg : p = 0 ∨ p.natDegree < n) (u : ℂ) :
    p.eval u = ∑ j : Fin n, p.eval (z j) * ∏ k ∈ Finset.univ.erase j, (u - z k) / (z j - z k) := by
  by_cases hn0 : n = 0
  · subst hn0
    rcases hdeg with rfl | hlt
    · simp
    · omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let L (j : Fin n) : ℂ[X] :=
      ∏ k ∈ Finset.univ.erase j, C ((z j - z k)⁻¹) * (X - C (z k))
    have hL_eval (j : Fin n) (w : ℂ) :
        (L j).eval w = ∏ k ∈ Finset.univ.erase j, (w - z k) / (z j - z k) := by
      dsimp only [L]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [div_eq_inv_mul]
    have hL_self (j : Fin n) : (L j).eval (z j) = 1 := by
      rw [hL_eval]
      refine Finset.prod_eq_one fun k hk => ?_
      exact div_self (sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hk).symm))
    have hL_other (j i : Fin n) (hij : i ≠ j) : (L j).eval (z i) = 0 := by
      rw [hL_eval]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) ?_
      simp
    have hL_deg (j : Fin n) : (L j).natDegree ≤ n - 1 := by
      dsimp only [L]
      calc (∏ k ∈ Finset.univ.erase j, C ((z j - z k)⁻¹) * (X - C (z k))).natDegree
          ≤ ∑ k ∈ Finset.univ.erase j, (C ((z j - z k)⁻¹) * (X - C (z k))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc (C ((z j - z k)⁻¹) * (X - C (z k))).natDegree
                ≤ (C ((z j - z k)⁻¹)).natDegree + (X - C (z k)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 1 := by simp
        _ = n - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
    let Q : ℂ[X] := p - ∑ j : Fin n, C (p.eval (z j)) * L j
    have hQ_deg : Q.natDegree < n := by
      have hp_lt : p.natDegree < n := by
        rcases hdeg with rfl | hlt
        · simp; omega
        · exact hlt
      have hsum_le : (∑ j : Fin n, C (p.eval (z j)) * L j).natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        calc (C (p.eval (z j)) * L j).natDegree
            ≤ (C (p.eval (z j))).natDegree + (L j).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + (n - 1) := by simp [hL_deg j]
          _ = n - 1 := zero_add _
      have hsub := Polynomial.natDegree_sub_le p (∑ j : Fin n, C (p.eval (z j)) * L j)
      dsimp only [Q]
      omega
    have hQ_zero : Q = 0 := by
      by_contra hQne
      have hroots : Finset.univ.image z ⊆ Q.roots.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
        dsimp only [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_finset_sum]
        rw [Finset.sum_eq_single i]
        · simp [hL_self i]
        · intro j _ hji; simp [hL_other j i hji.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hcard_img : (Finset.univ.image z).card = n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hcard_le : n ≤ Q.natDegree := by
        calc n = (Finset.univ.image z).card := hcard_img.symm
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card hroots
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
          _ ≤ Q.natDegree := Polynomial.card_roots' Q
      omega
    have heval := congrArg (Polynomial.eval u) hQ_zero
    dsimp only [Q] at heval
    rw [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero, Polynomial.eval_finset_sum] at heval
    rw [heval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hL_eval]

/-- **Weighted Fekete Interpolation Inequality** (`MICROSCOPIC_COVERING.md` §2):
    For every `n ≥ 2`, mass-`n` maximizer `z`, polynomial `p : ℂ[X]` of degree `< n`, and `u ∈ ℂ`:
    `|p(u)| e^{-λ|u|^2/2} ≤ ∑_j |p(z_j)| e^{-λ|z_j|^2/2}` with `λ = (n - 1) / 2`. -/
theorem weighted_fekete_interpolation {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {p : ℂ[X]} (hdeg : p = 0 ∨ p.natDegree < n) (u : ℂ) :
    ‖p.eval u‖ * Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq u / 2) ≤
      ∑ j : Fin n, ‖p.eval (z j)‖ * Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq (z j) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hinj : Function.Injective z := injective_of_maximizer (by omega) hn_pos hz
  rw [lagrange_interpolation_eval hinj hdeg u]
  calc ‖∑ j : Fin n, p.eval (z j) * ∏ k ∈ Finset.univ.erase j, (u - z k) / (z j - z k)‖ *
          Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq u / 2)
      ≤ (∑ j : Fin n, ‖p.eval (z j) * ∏ k ∈ Finset.univ.erase j, (u - z k) / (z j - z k)‖) *
          Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq u / 2) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ j : Fin n, (‖p.eval (z j)‖ * Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq (z j) / 2)) *
          (‖∏ k ∈ Finset.univ.erase j, (u - z k) / (z j - z k)‖ *
            Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq u - Complex.normSq (z j)) / 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul]
        have hexp : Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq u / 2) =
            Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq (z j) / 2) *
              Real.exp (-(((n : ℝ) - 1) / 2) * (Complex.normSq u - Complex.normSq (z j)) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ ≤ ∑ j : Fin n, (‖p.eval (z j)‖ * Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq (z j) / 2)) * 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (single_point_lagrange_bound hn hz j u) (by positivity)
    _ = ∑ j : Fin n, ‖p.eval (z j)‖ * Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq (z j) / 2) := by
        simp

/-! ### 2. Poisson Tail Bounds & NEW `√2×` Sharper Coherent Gaussian Sampling -/

/-- Upper Poisson tail `Pr(Poisson(s) ≥ n) = 1 - e^{-s} ∑_{k < n} s^k / k!`. -/
def poissonTail (n : ℕ) (s : ℝ) : ℝ :=
  1 - Real.exp (-s) * ∑ k ∈ Finset.range n, s ^ k / (k.factorial : ℝ)

private lemma real_exp_hasSum (s : ℝ) :
    HasSum (fun k : ℕ => s ^ k / (k.factorial : ℝ)) (Real.exp s) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp s

private lemma complex_exp_hasSum (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

lemma poissonTail_eq_tsum (n : ℕ) (s : ℝ) :
    poissonTail n s = Real.exp (-s) * ∑' k : ℕ, s ^ (n + k) / ((n + k).factorial : ℝ) := by
  have hsum := real_exp_hasSum s
  have hshift := (hasSum_nat_add_iff' n).mpr hsum
  have htsum : (∑' k : ℕ, s ^ (n + k) / ((n + k).factorial : ℝ)) =
      Real.exp s - ∑ k ∈ Finset.range n, s ^ k / (k.factorial : ℝ) := by
    have h1 := hshift.tsum_eq
    simpa [add_comm] using h1
  unfold poissonTail
  rw [htsum, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem poissonTail_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ poissonTail n s := by
  rw [poissonTail_eq_tsum]
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => by positivity)

theorem poissonTail_le_one (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : poissonTail n s ≤ 1 := by
  unfold poissonTail
  have hnn : 0 ≤ Real.exp (-s) * ∑ k ∈ Finset.range n, s ^ k / (k.factorial : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => by positivity)
  linarith

/-- First-moment Poisson–Markov bound: `Pr(Poisson(s) ≥ n) ≤ s / n` for all `n ≥ 1` and `s ≥ 0`. -/
theorem poissonTail_le_div {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    poissonTail n s ≤ s / (n : ℝ) := by
  rw [poissonTail_eq_tsum]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum_full := real_exp_hasSum s
  have hsum_tail : Summable (fun k : ℕ => s ^ (n + k) / ((n + k).factorial : ℝ)) := by
    simpa only [add_comm] using (summable_nat_add_iff n).mpr hsum_full.summable
  have hsum_shift : Summable (fun k : ℕ => (s / (n : ℝ)) * (s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ))) := by
    have h0 : Summable (fun k : ℕ => s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ)) := by
      simpa only [add_comm] using (summable_nat_add_iff (n - 1)).mpr hsum_full.summable
    exact h0.mul_left _
  have hterm (k : ℕ) :
      s ^ (n + k) / ((n + k).factorial : ℝ) ≤
        (s / (n : ℝ)) * (s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ)) := by
    have hnk : n + k = (n - 1 + k) + 1 := by omega
    rw [hnk, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfac_pos : (0 : ℝ) < ((n - 1 + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnk_ge : (n : ℝ) ≤ ((n - 1 + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n - 1 + k + 1 by omega)
    have hnk_pos : (0 : ℝ) < ((n - 1 + k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hn_pos hnk_ge
    rw [show s ^ (n - 1 + k) * s / (((n - 1 + k + 1 : ℕ) : ℝ) * ((n - 1 + k).factorial : ℝ)) =
        (s / ((n - 1 + k + 1 : ℕ) : ℝ)) * (s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hs hn_pos hnk_ge) (by positivity)
  have hle1 : (∑' k : ℕ, s ^ (n + k) / ((n + k).factorial : ℝ)) ≤
      (s / (n : ℝ)) * ∑' k : ℕ, s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ) := by
    rw [← tsum_mul_left]
    exact hsum_tail.tsum_le_tsum hterm hsum_shift
  have hle2 : (∑' k : ℕ, s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ)) ≤ Real.exp s := by
    have h1 := ((hasSum_nat_add_iff' (n - 1)).mpr hsum_full).tsum_eq
    have hnn : 0 ≤ ∑ k ∈ Finset.range (n - 1), s ^ k / (k.factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    have h2 : (∑' k : ℕ, s ^ (n - 1 + k) / ((n - 1 + k).factorial : ℝ)) =
        Real.exp s - ∑ k ∈ Finset.range (n - 1), s ^ k / (k.factorial : ℝ) := by
      simpa [add_comm] using h1
    linarith
  calc Real.exp (-s) * ∑' k : ℕ, s ^ (n + k) / ((n + k).factorial : ℝ)
      ≤ Real.exp (-s) * ((s / (n : ℝ)) * Real.exp s) := by
        refine mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity)))
          (Real.exp_pos _).le
    _ = s / (n : ℝ) := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Exponential Markov / Chernoff upper bound for the Poisson tail:
    for all `n ≥ 1` and `0 ≤ s ≤ n`, `poissonTail n s ≤ exp(n - s) * (s / n)^n`. -/
theorem poissonTail_exp_markov {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hsn : s ≤ n) :
    poissonTail n s ≤ Real.exp ((n : ℝ) - s) * (s / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hs_zero : s = 0
  · subst hs_zero
    rw [poissonTail_eq_tsum]
    have hz : (∑' k : ℕ, (0 : ℝ) ^ (n + k) / ((n + k).factorial : ℝ)) = 0 := by
      have h0 : (fun k : ℕ => (0 : ℝ) ^ (n + k) / ((n + k).factorial : ℝ)) = fun _ => 0 := by
        ext k; rw [zero_pow (by omega), zero_div]
      rw [h0, tsum_zero]
    rw [hz, mul_zero]
    positivity
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    rw [poissonTail_eq_tsum]
    have hsum_n := real_exp_hasSum (n : ℝ)
    have hsum_tail : Summable (fun k : ℕ => s ^ (n + k) / ((n + k).factorial : ℝ)) := by
      simpa only [add_comm] using (summable_nat_add_iff n).mpr (real_exp_hasSum s).summable
    have hsum_dom : Summable (fun k : ℕ => (s / (n : ℝ)) ^ n * ((n : ℝ) ^ (n + k) / ((n + k).factorial : ℝ))) := by
      have h0 : Summable (fun k : ℕ => (n : ℝ) ^ (n + k) / ((n + k).factorial : ℝ)) := by
        simpa only [add_comm] using (summable_nat_add_iff n).mpr hsum_n.summable
      exact h0.mul_left _
    have hterm (k : ℕ) :
        s ^ (n + k) / ((n + k).factorial : ℝ) ≤
          (s / (n : ℝ)) ^ n * ((n : ℝ) ^ (n + k) / ((n + k).factorial : ℝ)) := by
      have h1 : s ^ (n + k) = (s / (n : ℝ)) ^ n * (n : ℝ) ^ n * s ^ k := by
        rw [pow_add, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hn_pos.ne')]
      have h2 : (n : ℝ) ^ (n + k) = (n : ℝ) ^ n * (n : ℝ) ^ k := pow_add _ _ _
      have hsk : s ^ k ≤ (n : ℝ) ^ k := pow_le_pow_left₀ hs0 hsn k
      rw [h1, h2]
      have hfac_pos : (0 : ℝ) < ((n + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [show (s / (n : ℝ)) ^ n * ((n : ℝ) ^ n * (n : ℝ) ^ k / ((n + k).factorial : ℝ)) =
          (s / (n : ℝ)) ^ n * (n : ℝ) ^ n * (n : ℝ) ^ k / ((n + k).factorial : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsk (by positivity)) hfac_pos.le
    have hle1 : (∑' k : ℕ, s ^ (n + k) / ((n + k).factorial : ℝ)) ≤
        (s / (n : ℝ)) ^ n * ∑' k : ℕ, (n : ℝ) ^ (n + k) / ((n + k).factorial : ℝ) := by
      rw [← tsum_mul_left]
      exact hsum_tail.tsum_le_tsum hterm hsum_dom
    have hle2 : (∑' k : ℕ, (n : ℝ) ^ (n + k) / ((n + k).factorial : ℝ)) ≤ Real.exp (n : ℝ) := by
      have h1 := ((hasSum_nat_add_iff' n).mpr hsum_n).tsum_eq
      have hnn : 0 ≤ ∑ k ∈ Finset.range n, (n : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.sum_nonneg fun k _ => by positivity
      have h2 : (∑' k : ℕ, (n : ℝ) ^ (n + k) / ((n + k).factorial : ℝ)) =
          Real.exp (n : ℝ) - ∑ k ∈ Finset.range n, (n : ℝ) ^ k / (k.factorial : ℝ) := by
        simpa [add_comm] using h1
      linarith
    calc Real.exp (-s) * ∑' k : ℕ, s ^ (n + k) / ((n + k).factorial : ℝ)
        ≤ Real.exp (-s) * ((s / (n : ℝ)) ^ n * Real.exp (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity)))
            (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) - s) * (s / (n : ℝ)) ^ n := by
          rw [mul_comm ((s / (n : ℝ)) ^ n), ← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Uniform Bargmann / Fock coherent-polynomial remainder bound:
    for `p_u(w) = ∑_{k < n} (λ conj(u) w)^k / k!`,
    `|e^{-λ(|w|^2+|u|^2)/2} p_u(w) - e^{-λ(|w|^2+|u|^2)/2 + λ conj(u) w}| ≤ √τ(λ|u|^2) · √τ(λ|w|^2)`. -/
lemma coherent_remainder_bound {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (u w : ℂ) :
    ‖(Real.exp (-lam * (Complex.normSq w + Complex.normSq u) / 2) : ℂ) *
        (∑ k ∈ Finset.range n, ((lam : ℂ) * conj u * w) ^ k / (k.factorial : ℂ)) -
      Complex.exp (-(lam : ℂ) * ((Complex.normSq w + Complex.normSq u : ℝ) : ℂ) / 2 +
        (lam : ℂ) * conj u * w)‖ ≤
      Real.sqrt (poissonTail n (lam * Complex.normSq u)) *
        Real.sqrt (poissonTail n (lam * Complex.normSq w)) := by
  let a : ℂ := (lam : ℂ) * conj u * w
  have hu_nn : 0 ≤ lam * Complex.normSq u := mul_nonneg hlam (Complex.normSq_nonneg u)
  have hw_nn : 0 ≤ lam * Complex.normSq w := mul_nonneg hlam (Complex.normSq_nonneg w)
  have hexp_split :
      Complex.exp (-(lam : ℂ) * ((Complex.normSq w + Complex.normSq u : ℝ) : ℂ) / 2 + a) =
        (Real.exp (-lam * (Complex.normSq w + Complex.normSq u) / 2) : ℂ) * Complex.exp a := by
    rw [Complex.exp_add]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hexp_split, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  -- Write exp a - partial sum as tsum over k ≥ n
  have hsum_a := complex_exp_hasSum a
  have htail_a := (hasSum_nat_add_iff' n).mpr hsum_a
  have hdiff : (∑ k ∈ Finset.range n, a ^ k / (k.factorial : ℂ)) - Complex.exp a =
      -(∑' k : ℕ, a ^ (n + k) / ((n + k).factorial : ℂ)) := by
    have h1 := htail_a.tsum_eq
    have h2 : (∑' k : ℕ, a ^ (n + k) / ((n + k).factorial : ℂ)) =
        Complex.exp a - ∑ k ∈ Finset.range n, a ^ k / (k.factorial : ℂ) := by
      simpa [add_comm] using h1
    rw [h2]; ring
  rw [hdiff, norm_neg]
  -- Bound norm of tsum by tsum of norms, then Cauchy–Schwarz on finite partial sums
  have hnorm_a : ‖a‖ = lam * ‖u‖ * ‖w‖ := by
    dsimp only [a]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam, RCLike.norm_conj]
  have hnorm_term (k : ℕ) :
      ‖a ^ (n + k) / ((n + k).factorial : ℂ)‖ =
        Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
        Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) := by
    rw [norm_div, norm_pow, hnorm_a, Complex.norm_natCast]
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
        ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) =
        ((lam * ‖u‖ * ‖w‖) ^ (n + k) / ((n + k).factorial : ℝ)) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (n + k))).ne']
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hsu : Summable (fun k : ℕ => (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) := by
    simpa only [add_comm] using (summable_nat_add_iff n).mpr (real_exp_hasSum (lam * Complex.normSq u)).summable
  have hsw : Summable (fun k : ℕ => (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) := by
    simpa only [add_comm] using (summable_nat_add_iff n).mpr (real_exp_hasSum (lam * Complex.normSq w)).summable
  have hnorm_summable : Summable (fun k : ℕ => ‖a ^ (n + k) / ((n + k).factorial : ℂ)‖) := by
    have h0 : Summable (fun k : ℕ => ‖a‖ ^ (n + k) / ((n + k).factorial : ℝ)) := by
      simpa only [add_comm] using (summable_nat_add_iff n).mpr (real_exp_hasSum ‖a‖).summable
    refine h0.congr fun k => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have htsum_le : ‖∑' k : ℕ, a ^ (n + k) / ((n + k).factorial : ℂ)‖ ≤
      Real.sqrt (∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
      Real.sqrt (∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) := by
    refine (norm_tsum_le_tsum_norm hnorm_summable).trans ?_
    have htend : Tendsto
        (fun M : ℕ => ∑ k ∈ Finset.range M, ‖a ^ (n + k) / ((n + k).factorial : ℂ)‖)
        atTop (nhds (∑' k : ℕ, ‖a ^ (n + k) / ((n + k).factorial : ℂ)‖)) :=
      hnorm_summable.hasSum.tendsto_sum_nat
    refine le_of_tendsto htend (Eventually.of_forall fun M => ?_)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
      (fun k => Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)))
      (fun k => Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)))
    simp_rw [hnorm_term]
    have hsq1 : (∑ k ∈ Finset.range M,
        Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) ^ 2) ≤
        ∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ) := by
      have heq : (∑ k ∈ Finset.range M,
          Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) ^ 2) =
          ∑ k ∈ Finset.range M, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ) :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by positivity)
      rw [heq]
      exact hsu.sum_le_tsum (Finset.range M) (fun k _ => by positivity)
    have hsq2 : (∑ k ∈ Finset.range M,
        Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) ^ 2) ≤
        ∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ) := by
      have heq : (∑ k ∈ Finset.range M,
          Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) ^ 2) =
          ∑ k ∈ Finset.range M, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ) :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by positivity)
      rw [heq]
      exact hsw.sum_le_tsum (Finset.range M) (fun k _ => by positivity)
    have hprod_le : (∑ k ∈ Finset.range M,
        Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
        Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ))) ^ 2 ≤
        (∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
        (∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) := by
      exact hcs.trans (mul_le_mul hsq1 hsq2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => by positivity))
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M,
        Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
        Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ k ∈ Finset.range M,
            Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
            Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ))
        = Real.sqrt ((∑ k ∈ Finset.range M,
            Real.sqrt ((lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
            Real.sqrt ((lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ))) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt ((∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
            (∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ))) :=
          Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt (∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
            Real.sqrt (∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ)) :=
          Real.sqrt_mul (tsum_nonneg fun _ => by positivity) _
  -- Combine exponential factor with the two tsums
  have hexp_sqrt : Real.exp (-lam * (Complex.normSq w + Complex.normSq u) / 2) =
      Real.sqrt (Real.exp (-(lam * Complex.normSq u))) *
      Real.sqrt (Real.exp (-(lam * Complex.normSq w))) := by
    rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add]
    have h1 : Real.exp (-lam * (Complex.normSq w + Complex.normSq u) / 2) ^ 2 =
        Real.exp (-(lam * Complex.normSq u) + -(lam * Complex.normSq w)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← h1, Real.sqrt_sq (Real.exp_pos _).le]
  calc Real.exp (-lam * (Complex.normSq w + Complex.normSq u) / 2) *
          ‖∑' k : ℕ, a ^ (n + k) / ((n + k).factorial : ℂ)‖
      ≤ (Real.sqrt (Real.exp (-(lam * Complex.normSq u))) *
          Real.sqrt (Real.exp (-(lam * Complex.normSq w)))) *
        (Real.sqrt (∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ)) *
          Real.sqrt (∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ))) := by
        rw [hexp_sqrt]
        exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (Real.sqrt (Real.exp (-(lam * Complex.normSq u))) *
          Real.sqrt (∑' k : ℕ, (lam * Complex.normSq u) ^ (n + k) / ((n + k).factorial : ℝ))) *
        (Real.sqrt (Real.exp (-(lam * Complex.normSq w))) *
          Real.sqrt (∑' k : ℕ, (lam * Complex.normSq w) ^ (n + k) / ((n + k).factorial : ℝ))) := by
        ring
    _ = Real.sqrt (poissonTail n (lam * Complex.normSq u)) *
          Real.sqrt (poissonTail n (lam * Complex.normSq w)) := by
        rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.sqrt_mul (Real.exp_pos _).le,
          ← poissonTail_eq_tsum, ← poissonTail_eq_tsum]

/-- **NEW Sharpened Coherent Gaussian Sampling Inequality** (universal `√2×` sharper remainder):
    For EVERY `n ≥ 2`, mass-`n` maximizer `z`, and `u ∈ ℂ` (with `λ = (n - 1) / 2`,
    `τ = poissonTail n (λ |u|^2)`):
    `1 - τ ≤ ∑_j exp(-λ |z_j - u|^2 / 2) + √(n(n - 1)/2) * √τ`. -/
theorem coherent_gaussian_sampling_sharp {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (u : ℂ) :
    let lam : ℝ := ((n : ℝ) - 1) / 2
    1 - poissonTail n (lam * Complex.normSq u) ≤
      (∑ j : Fin n, Real.exp (-lam * Complex.normSq (z j - u) / 2)) +
        Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.sqrt (poissonTail n (lam * Complex.normSq u)) := by
  intro lam
  have hlam : 0 ≤ lam := by
    dsimp only [lam]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let p : ℂ[X] := ∑ k ∈ Finset.range n, C (((lam : ℂ) * conj u) ^ k / (k.factorial : ℂ)) * X ^ k
  have hp_deg : p = 0 ∨ p.natDegree < n := by
    right
    have hle : p.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      calc (C (((lam : ℂ) * conj u) ^ k / (k.factorial : ℂ)) * X ^ k).natDegree
          ≤ (C (((lam : ℂ) * conj u) ^ k / (k.factorial : ℂ))).natDegree + (X ^ k).natDegree :=
            Polynomial.natDegree_mul_le
        _ = k := by simp
        _ ≤ n - 1 := by omega
    omega
  have hp_eval (w : ℂ) :
      p.eval w = ∑ k ∈ Finset.range n, ((lam : ℂ) * conj u * w) ^ k / (k.factorial : ℂ) := by
    dsimp only [p]
    rw [Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
    ring
  -- Evaluate at u: p(u) * exp(-lam |u|^2) = 1 - poissonTail n (lam |u|^2)
  have hu_nn : 0 ≤ lam * Complex.normSq u := mul_nonneg hlam (Complex.normSq_nonneg u)
  have hpu_real : p.eval u = ((∑ k ∈ Finset.range n, (lam * Complex.normSq u) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    rw [hp_eval, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcu : conj u * u = (Complex.normSq u : ℂ) := by rw [mul_comm, Complex.mul_conj]
    rw [mul_assoc, hcu]
    push_cast; rfl
  have hlhs_eq : ‖p.eval u‖ * Real.exp (-lam * Complex.normSq u / 2) *
      Real.exp (-lam * Complex.normSq u / 2) = 1 - poissonTail n (lam * Complex.normSq u) := by
    rw [hpu_real, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => by positivity),
      mul_assoc, ← Real.exp_add]
    have hsum_exp : -lam * Complex.normSq u / 2 + -lam * Complex.normSq u / 2 = -(lam * Complex.normSq u) := by ring
    rw [hsum_exp, mul_comm]
    unfold poissonTail; ring
  have hfek := weighted_fekete_interpolation hn hz hp_deg u
  have hfek_scaled := mul_le_mul_of_nonneg_right hfek (Real.exp_pos (-lam * Complex.normSq u / 2)).le
  rw [hlhs_eq, Finset.sum_mul] at hfek_scaled
  -- Bound each term j via coherent_remainder_bound + triangle inequality
  have hterm (j : Fin n) :
      ‖p.eval (z j)‖ * Real.exp (-lam * Complex.normSq (z j) / 2) *
          Real.exp (-lam * Complex.normSq u / 2) ≤
        Real.exp (-lam * Complex.normSq (z j - u) / 2) +
          Real.sqrt (poissonTail n (lam * Complex.normSq u)) *
            Real.sqrt (poissonTail n (lam * Complex.normSq (z j))) := by
    have hexp_comb : Real.exp (-lam * Complex.normSq (z j) / 2) * Real.exp (-lam * Complex.normSq u / 2) =
        Real.exp (-lam * (Complex.normSq (z j) + Complex.normSq u) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hexp_comb, mul_comm ‖p.eval (z j)‖]
    let A : ℂ := (Real.exp (-lam * (Complex.normSq (z j) + Complex.normSq u) / 2) : ℂ) * p.eval (z j)
    let B : ℂ := Complex.exp (-(lam : ℂ) * ((Complex.normSq (z j) + Complex.normSq u : ℝ) : ℂ) / 2 +
      (lam : ℂ) * conj u * z j)
    have hA_norm : ‖A‖ = Real.exp (-lam * (Complex.normSq (z j) + Complex.normSq u) / 2) * ‖p.eval (z j)‖ := by
      dsimp only [A]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hB_norm : ‖B‖ = Real.exp (-lam * Complex.normSq (z j - u) / 2) := by
      dsimp only [B]
      rw [Complex.norm_exp]
      congr 1
      have hre : (-(lam : ℂ) * ((Complex.normSq (z j) + Complex.normSq u : ℝ) : ℂ) / 2 +
          (lam : ℂ) * conj u * z j).re = -lam * Complex.normSq (z j - u) / 2 := by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      exact hre
    have htri : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
      calc ‖A‖ = ‖B + (A - B)‖ := by ring_nf
        _ ≤ ‖B‖ + ‖A - B‖ := norm_add_le _ _
    have hrem : ‖A - B‖ ≤ Real.sqrt (poissonTail n (lam * Complex.normSq u)) *
        Real.sqrt (poissonTail n (lam * Complex.normSq (z j))) := by
      simpa only [A, B, hp_eval] using coherent_remainder_bound (n := n) hlam u (z j)
    linarith [hA_norm, hB_norm, htri, hrem]
  have hsum_le := (hfek_scaled).trans (Finset.sum_le_sum fun j _ => hterm j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  -- Sharpen ∑_j √(poissonTail n (lam |z_j|^2)) ≤ √(n(n-1)/2) via Cauchy–Schwarz + Poisson–Markov
  have hsum_sqrt : (∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j)))) ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun j => Real.sqrt (poissonTail n (lam * Complex.normSq (z j))))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq_eq : (∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j))) ^ 2) =
        ∑ j : Fin n, poissonTail n (lam * Complex.normSq (z j)) :=
      Finset.sum_congr rfl fun j _ =>
        Real.sq_sqrt (poissonTail_nonneg n (mul_nonneg hlam (Complex.normSq_nonneg (z j))))
    rw [hsq_eq] at hcs
    have hmarkov : (∑ j : Fin n, poissonTail n (lam * Complex.normSq (z j))) ≤ lam := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      calc (∑ j : Fin n, poissonTail n (lam * Complex.normSq (z j)))
          ≤ ∑ j : Fin n, (lam * Complex.normSq (z j)) / (n : ℝ) :=
            Finset.sum_le_sum fun j _ =>
              poissonTail_le_div (by omega) (mul_nonneg hlam (Complex.normSq_nonneg (z j)))
        _ = (lam / (n : ℝ)) * mass z := by
            unfold mass; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = lam := by rw [hz.1, div_mul_cancel₀ _ hn_pos.ne']
    have hsq_le : (∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j)))) ^ 2 ≤
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      calc (∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j)))) ^ 2
          ≤ (n : ℝ) * ∑ j : Fin n, poissonTail n (lam * Complex.normSq (z j)) := hcs
        _ ≤ (n : ℝ) * lam := mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg _)
        _ = (n : ℝ) * ((n : ℝ) - 1) / 2 := by dsimp only [lam]; ring
    have hnn : 0 ≤ ∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j))) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    calc (∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j))))
        = Real.sqrt ((∑ j : Fin n, Real.sqrt (poissonTail n (lam * Complex.normSq (z j)))) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) := Real.sqrt_le_sqrt hsq_le
  have hfinal := mul_le_mul_of_nonneg_left hsum_sqrt (Real.sqrt_nonneg (poissonTail n (lam * Complex.normSq u)))
  rw [mul_comm (Real.sqrt (poissonTail n (lam * Complex.normSq u))) (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2))] at hfinal
  linarith

/-- Standard Coherent Gaussian Sampling Inequality (`MICROSCOPIC_COVERING.md` §3):
    immediate corollary of `coherent_gaussian_sampling_sharp` since `√(n(n-1)/2) ≤ n`. -/
theorem coherent_gaussian_sampling {n : ℕ} (hn : 2 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (u : ℂ) :
    let lam : ℝ := ((n : ℝ) - 1) / 2
    1 - poissonTail n (lam * Complex.normSq u) ≤
      (∑ j : Fin n, Real.exp (-lam * Complex.normSq (z j - u) / 2)) +
        (n : ℝ) * Real.sqrt (poissonTail n (lam * Complex.normSq u)) := by
  intro lam
  have hsharp := coherent_gaussian_sampling_sharp hn hz u
  have hle : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ (n : ℝ) := by
    have h1 : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (poissonTail n (lam * Complex.normSq u)))
  linarith

/-! ### 3. NEW Exact Symmetrized Disk-Averaging Gaussian Tail Bounds -/

/-- Level-0 (`cosh ≥ 1`) disk-averaging Gaussian tail constant. -/
def gaussBoundK0 (R : ℝ) : ℝ :=
  Real.exp (-(R - 1 / 2) ^ 2) / (1 - Real.exp (-1 / 4))

/-- Level-1 (`cosh(t) ≥ 1 + t²/2`) disk-averaging Gaussian tail constant. -/
def gaussBoundK1 (R : ℝ) : ℝ :=
  Real.exp (-(R - 1 / 2) ^ 2) /
    ((1 - Real.exp (-1 / 4)) + R ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)))

private lemma cosh_ge_one_add_half_sq (t : ℝ) :
    1 + t ^ 2 / 2 ≤ (Real.exp t + Real.exp (-t)) / 2 := by
  have h : 0 ≤ Real.exp t + Real.exp (-t) - 2 - t ^ 2 := by
    let g : ℝ → ℝ := fun x => Real.exp x + Real.exp (-x) - 2 - x ^ 2
    let g' : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
    let g'' : ℝ → ℝ := fun x => Real.exp x + Real.exp (-x) - 2
    have hd1 (x : ℝ) : HasDerivAt g (g' x) x := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa [g, g', sub_eq_add_neg] using (((Real.hasDerivAt_exp x).add h1).sub_const 2).sub h2
    have hd2 (x : ℝ) : HasDerivAt g' (g'' x) x := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have h3 := ((Real.hasDerivAt_exp x).sub h1).sub h2
      simpa [g', g'', sub_neg_eq_add] using h3
    have hg''_nn (x : ℝ) : 0 ≤ g'' x := by
      dsimp only [g'']
      have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : 0 ≤ (Real.exp (x / 2) - Real.exp (-x / 2)) ^ 2 := sq_nonneg _
      have he1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have he3 : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith
    have hg'_mono : Monotone g' := monotone_of_deriv_nonneg (fun x => (hd2 x).differentiableAt)
      (fun x => by rw [(hd2 x).deriv]; exact hg''_nn x)
    have hg'_0 : g' 0 = 0 := by simp [g']
    have hg_0 : g 0 = 0 := by simp [g]; norm_num
    by_cases ht : 0 ≤ t
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
          (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [(hd1 x).deriv]
            exact hg'_0 ▸ hg'_mono hx.le)
      exact hg_0 ▸ hmono Set.self_mem_Ici ht ht
    · have hlt : t ≤ 0 := le_of_not_ge ht
      have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
          (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Iic] at hx
            rw [(hd1 x).deriv]
            exact hg'_0 ▸ hg'_mono hx.le)
      exact hg_0 ▸ hanti hlt Set.self_mem_Iic hlt
  linarith

private lemma one_sub_five_fourths_exp_pos : 0 < 1 - (5 / 4 : ℝ) * Real.exp (-1 / 4) := by
  have h1 : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have h2 : Real.exp (-1 / 4) = (Real.exp (1 / 4))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h2, sub_pos, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact h1

private lemma one_sub_exp_neg_quarter_pos : 0 < 1 - Real.exp (-1 / 4) := by
  have h := one_sub_five_fourths_exp_pos
  have he : 0 < Real.exp (-1 / 4) := Real.exp_pos _
  linarith

/-- Exact polar integral of `exp(-|w|^2)` outside `{w : ℂ | a ≤ ‖w‖}` for `a ≥ 0`. -/
private lemma lintegral_exp_neg_normSq_outer {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ w in {w : ℂ | a ≤ ‖w‖}, ENNReal.ofReal (Real.exp (-Complex.normSq w)) =
      ENNReal.ofReal (Real.pi * Real.exp (-a ^ 2)) := by
  have hmeas_set : MeasurableSet {w : ℂ | a ≤ ‖w‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  rw [← lintegral_indicator hmeas_set]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  -- Simplify the integrand on polarCoord.target
  have hfun : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ({w : ℂ | a ≤ ‖w‖}.indicator
        (fun w => ENNReal.ofReal (Real.exp (-Complex.normSq w))) (Complex.polarCoord.symm p)) =
      ({r : ℝ | a ≤ r}.indicator (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) p.1) * 1 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have hnsq : Complex.normSq (Complex.polarCoord.symm p) = p.1 ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
    simp only [smul_eq_mul, mul_one, Set.indicator, Set.mem_setOf_eq, hnorm, hnsq]
    split_ifs
    · rw [← ENNReal.ofReal_mul hp1.le]
    · simp
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun]
  have hprod : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ({r : ℝ | a ≤ r}.indicator (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) p.1) * 1 =
      (∫⁻ r in Set.Ioi (0 : ℝ), {r : ℝ | a ≤ r}.indicator
        (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) r) *
      (∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul (Measurable.aemeasurable
      ((measurable_id.mul (measurable_id.pow_const 2 |>.neg.exp)).ennreal_ofReal.indicator
        (measurableSet_Ici (a := a)))) aemeasurable_const
  rw [hprod]
  have htheta : (∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_one, Real.volume_Ioo]
    congr 1; ring
  -- Evaluate the radial lintegral ∫⁻ r in Ioi a, r * exp(-r^2) = ofReal (exp(-a^2) / 2)
  have hrad : (∫⁻ r in Set.Ioi (0 : ℝ), {r : ℝ | a ≤ r}.indicator
        (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) r) =
      ENNReal.ofReal (Real.exp (-a ^ 2) / 2) := by
    change (∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ici a).indicator
        (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) r) = _
    rw [setLIntegral_indicator measurableSet_Ici]
    have hinter : (Set.Ici a ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi a := by
      by_cases ha0 : a = 0
      · subst ha0
        have heq : (Set.Ici (0 : ℝ) ∩ Set.Ioi (0 : ℝ) : Set ℝ) = Set.Ioi 0 := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
          exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
        rw [heq]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have heq : (Set.Ici a ∩ Set.Ioi (0 : ℝ) : Set ℝ) = Set.Ici a := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
          exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le ha_pos h⟩⟩
        rw [heq]
        exact Ioi_ae_eq_Ici.symm
    rw [setLIntegral_congr hinter]
    -- Use integral_Ioi_of_hasDerivAt_of_nonneg' with antiderivative -exp(-r^2) / 2
    have hderiv (r : ℝ) (_ : r ∈ Set.Ici a) :
        HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2) / 2) (r * Real.exp (-r ^ 2)) r := by
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).neg
      have h2 := ((Real.hasDerivAt_exp (-r ^ 2)).comp r h1).neg.div_const 2
      convert h2 using 1; ring
    have htend : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2) / 2) atTop (nhds 0) := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      simpa using (hexp0.neg.div_const 2)
    have hint_eq := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r hr => mul_nonneg (ha.trans hr.le) (Real.exp_pos _).le) htend
    have hint_able : IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2)) (Set.Ioi a) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv
        (fun r hr => mul_nonneg (ha.trans hr.le) (Real.exp_pos _).le) htend
    rw [← ofReal_integral_eq_lintegral_ofReal hint_able
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
        mul_nonneg (ha.trans hr.le) (Real.exp_pos _).le)]
    rw [hint_eq]
    congr 1; ring
  rw [htheta, hrad, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact angular integral `∫ θ in (-π)..π, (a cos θ + b sin θ)^2 = π (a^2 + b^2)`. -/
private lemma intervalIntegral_lin_trig_sq (a b : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (a * Real.cos θ + b * Real.sin θ) ^ 2 = Real.pi * (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun θ =>
    ((a ^ 2 + b ^ 2) / 2) * θ + ((a ^ 2 - b ^ 2) / 4) * Real.sin (2 * θ) -
      (a * b / 2) * Real.cos (2 * θ)
  have hderiv (θ : ℝ) (_ : θ ∈ Set.uIcc (-Real.pi) Real.pi) :
      HasDerivAt F ((a * Real.cos θ + b * Real.sin θ) ^ 2) θ := by
    have h2θ : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2θ
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * θ) * 2) θ :=
      (Real.hasDerivAt_cos (2 * θ)).comp θ h2θ
    have hF := (((hasDerivAt_id θ).const_mul ((a ^ 2 + b ^ 2) / 2)).add
      (hsin.const_mul ((a ^ 2 - b ^ 2) / 4))).sub (hcos.const_mul (a * b / 2))
    convert hF using 1
    have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [hcos2, hsin2]
    nlinarith [hpyth]
  have hint : IntervalIntegrable (fun θ : ℝ => (a * Real.cos θ + b * Real.sin θ) ^ 2) volume
      (-Real.pi) Real.pi :=
    (((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [show 2 * (-Real.pi) = -(2 * Real.pi) by ring, Real.sin_neg, Real.cos_neg,
    Real.sin_two_pi, Real.cos_two_pi]
  ring

/-- **NEW Exact Symmetrized Ball-Averaging Lower Bound**:
    For every `y₀ : ℂ` with `R ≤ ‖y₀‖` (`0 ≤ R`),
    `π ((1 - e^{-1/4}) + R^2 (1 - (5/4) e^{-1/4})) * e^{-|y₀|^2} ≤ ∫⁻_{B(y₀, 1/2)} e^{-|w|^2}`. -/
private lemma lintegral_exp_neg_normSq_ball_ge {R : ℝ} (hR : 0 ≤ R) (y₀ : ℂ) (hy : R ≤ ‖y₀‖) :
    ENNReal.ofReal (Real.pi * ((1 - Real.exp (-1 / 4)) + R ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4))) *
        Real.exp (-Complex.normSq y₀)) ≤
      ∫⁻ w in Metric.ball y₀ (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq w)) := by
  -- Step 1: Translate ball y₀ (1/2) to ball 0 (1/2)
  have hshift : (∫⁻ w in Metric.ball y₀ (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq w))) =
      ∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ + v))) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_add_left_eq_self _ y₀]
    congr 1; ext v
    simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  -- Step 2: Negation symmetry on ball 0 (1/2)
  have hneg : (∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ + v)))) =
      ∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ - v))) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← lintegral_neg_eq_self]
    congr 1; ext v
    simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero, norm_neg]
    rw [sub_eq_add_neg]
  -- Step 3: Average + and -, apply cosh(2⟨y₀,v⟩) ≥ 1 + 2⟨y₀,v⟩²
  have hpt (v : ℂ) :
      ENNReal.ofReal (Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) *
          (1 + 2 * (y₀.re * v.re + y₀.im * v.im) ^ 2)) ≤
        (ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ + v))) +
          ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ - v)))) / 2 := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    let dot : ℝ := y₀.re * v.re + y₀.im * v.im
    have hplus : -Complex.normSq (y₀ + v) = -Complex.normSq y₀ + (-Complex.normSq v) + (-(2 * dot)) := by
      simp only [dot, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    have hminus : -Complex.normSq (y₀ - v) = -Complex.normSq y₀ + (-Complex.normSq v) + (2 * dot) := by
      simp only [dot, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [hplus, hminus, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    have hcosh := cosh_ge_one_add_half_sq (2 * dot)
    have h1 : (Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) * Real.exp (-(2 * dot)) +
        Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) * Real.exp (2 * dot)) / 2 =
        Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) *
          ((Real.exp (2 * dot) + Real.exp (-(2 * dot))) / 2) := by ring
    rw [h1]
    have h2 : 1 + 2 * dot ^ 2 = 1 + (2 * dot) ^ 2 / 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hcosh (by positivity)
  have hmeas_plus : Measurable (fun v : ℂ => ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ + v)))) :=
    (Real.continuous_exp.comp
      (Complex.continuous_normSq.comp (continuous_const.add continuous_id)).neg).measurable.ennreal_ofReal
  have hmeas_minus : Measurable (fun v : ℂ => ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ - v)))) :=
    (Real.continuous_exp.comp
      (Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).neg).measurable.ennreal_ofReal
  have havg : (∫⁻ v in Metric.ball (0 : ℂ) (1 / 2),
        ENNReal.ofReal (Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) *
          (1 + 2 * (y₀.re * v.re + y₀.im * v.im) ^ 2))) ≤
      ∫⁻ w in Metric.ball y₀ (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq w)) := by
    calc (∫⁻ v in Metric.ball (0 : ℂ) (1 / 2),
            ENNReal.ofReal (Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) *
              (1 + 2 * (y₀.re * v.re + y₀.im * v.im) ^ 2)))
        ≤ ∫⁻ v in Metric.ball (0 : ℂ) (1 / 2),
            (ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ + v))) +
              ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ - v)))) / 2 :=
          lintegral_mono hpt
      _ = ((∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ + v)))) +
            (∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq (y₀ - v))))) / 2 := by
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const _ (hmeas_plus.add hmeas_minus), lintegral_add_left hmeas_plus]
      _ = ∫⁻ w in Metric.ball y₀ (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq w)) := by
          rw [← hneg, ← hshift, ← two_mul, div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  -- Step 4: Evaluate the LHS in polar coordinates!
  let F_inner (v : ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-Complex.normSq v) * (1 + 2 * (y₀.re * v.re + y₀.im * v.im) ^ 2))
  have hlhs_fac : (∫⁻ v in Metric.ball (0 : ℂ) (1 / 2),
        ENNReal.ofReal (Real.exp (-Complex.normSq y₀) * Real.exp (-Complex.normSq v) *
          (1 + 2 * (y₀.re * v.re + y₀.im * v.im) ^ 2))) =
      ENNReal.ofReal (Real.exp (-Complex.normSq y₀)) *
        ∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), F_inner v := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    dsimp only [F_inner]
    rw [mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hpolar_val : (∫⁻ v in Metric.ball (0 : ℂ) (1 / 2), F_inner v) =
      ENNReal.ofReal (Real.pi * ((1 - Real.exp (-1 / 4)) +
        Complex.normSq y₀ * (1 - (5 / 4) * Real.exp (-1 / 4)))) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      ← Complex.lintegral_comp_polarCoord_symm]
    change (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) (1 / 2)).indicator F_inner (Complex.polarCoord.symm p)) = _
    have hfun : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 • ((Metric.ball (0 : ℂ) (1 / 2)).indicator F_inner (Complex.polarCoord.symm p)) =
        (Set.Iio (1 / 2 : ℝ)).indicator (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) p.1 *
          ENNReal.ofReal (1 + 2 * p.1 ^ 2 * (y₀.re * Real.cos p.2 + y₀.im * Real.sin p.2) ^ 2) := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      have hnsq : Complex.normSq (Complex.polarCoord.symm p) = p.1 ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]
      have hre : (Complex.polarCoord.symm p).re = p.1 * Real.cos p.2 := by
        simp [Complex.polarCoord_symm_apply, mul_add, -Complex.ofReal_cos, -Complex.ofReal_sin]
      have him : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
        simp [Complex.polarCoord_symm_apply, mul_add, -Complex.ofReal_cos, -Complex.ofReal_sin]
      have hdot : (y₀.re * (Complex.polarCoord.symm p).re + y₀.im * (Complex.polarCoord.symm p).im) ^ 2 =
          p.1 ^ 2 * (y₀.re * Real.cos p.2 + y₀.im * Real.sin p.2) ^ 2 := by
        rw [hre, him]; ring
      simp only [smul_eq_mul, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero,
        Set.mem_Iio, hnorm, F_inner, hnsq, hdot]
      split_ifs
      · rw [← ENNReal.ofReal_mul hp1.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · simp
    rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
        (Set.Iio (1 / 2 : ℝ)).indicator (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) p.1 *
          ENNReal.ofReal (1 + 2 * p.1 ^ 2 * (y₀.re * Real.cos p.2 + y₀.im * Real.sin p.2) ^ 2)) := by
      refine Measurable.mul ?_ ?_
      · exact ((measurable_id.mul (measurable_id.pow_const 2 |>.neg.exp)).ennreal_ofReal.indicator
          measurableSet_Iio).comp measurable_fst
      · have hc : Continuous (fun p : ℝ × ℝ =>
            1 + 2 * p.1 ^ 2 * (y₀.re * Real.cos p.2 + y₀.im * Real.sin p.2) ^ 2) :=
          continuous_const.add
            ((continuous_const.mul (continuous_fst.pow 2)).mul
              (((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).add
                (continuous_const.mul (Real.continuous_sin.comp continuous_snd))).pow 2))
        exact hc.measurable.ennreal_ofReal
    rw [lintegral_prod _ hmeas_2d.aemeasurable]
    -- Compute inner θ-integral for each r
    have hinner (r : ℝ) :
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          (Set.Iio (1 / 2 : ℝ)).indicator (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2))) r *
            ENNReal.ofReal (1 + 2 * r ^ 2 * (y₀.re * Real.cos θ + y₀.im * Real.sin θ) ^ 2)) =
        (Set.Iio (1 / 2 : ℝ)).indicator
          (fun r => ENNReal.ofReal (2 * Real.pi * r * Real.exp (-r ^ 2) *
            (1 + Complex.normSq y₀ * r ^ 2))) r := by
      by_cases hr : r < 1 / 2
      · simp only [Set.indicator, Set.mem_Iio, if_pos hr]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hcont_θ : Continuous (fun θ : ℝ =>
            1 + 2 * r ^ 2 * (y₀.re * Real.cos θ + y₀.im * Real.sin θ) ^ 2) :=
          continuous_const.add (continuous_const.mul
            (((continuous_const.mul Real.continuous_cos).add
              (continuous_const.mul Real.continuous_sin)).pow 2))
        have hint_θ : IntegrableOn (fun θ : ℝ =>
            1 + 2 * r ^ 2 * (y₀.re * Real.cos θ + y₀.im * Real.sin θ) ^ 2)
            (Set.Ioo (-Real.pi) Real.pi) volume :=
          (hcont_θ.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_θ
          (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ => by positivity)]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-Real.pi) Real.pi :=
          intervalIntegrable_const
        have hint2 : IntervalIntegrable (fun θ : ℝ =>
            2 * r ^ 2 * (y₀.re * Real.cos θ + y₀.im * Real.sin θ) ^ 2) volume (-Real.pi) Real.pi :=
          (continuous_const.mul (((continuous_const.mul Real.continuous_cos).add
            (continuous_const.mul Real.continuous_sin)).pow 2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
          intervalIntegral_lin_trig_sq, intervalIntegral.integral_const, smul_eq_mul]
        have hnsq_y : y₀.re ^ 2 + y₀.im ^ 2 = Complex.normSq y₀ := by rw [Complex.normSq_apply]; ring
        rw [hnsq_y]
        by_cases hr0 : 0 ≤ r
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · have hneg1 : r * Real.exp (-r ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr0) (Real.exp_pos _).le
          have hneg2 : 2 * Real.pi * r * Real.exp (-r ^ 2) * (1 + Complex.normSq y₀ * r ^ 2) ≤ 0 := by
            have h1 : 0 ≤ 2 * Real.pi * Real.exp (-r ^ 2) * (1 + Complex.normSq y₀ * r ^ 2) := by
              have := Complex.normSq_nonneg y₀; positivity
            nlinarith
          rw [ENNReal.ofReal_of_nonpos hneg1, ENNReal.ofReal_of_nonpos hneg2, zero_mul]
      · simp only [Set.indicator, Set.mem_Iio, if_neg hr, zero_mul, lintegral_zero]
    simp_rw [hinner]
    rw [setLIntegral_indicator measurableSet_Iio]
    have hinter : Set.Iio (1 / 2 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (1 / 2) := Set.inter_comm _ _
    rw [hinter]
    have hcont_r : Continuous (fun r : ℝ =>
        2 * Real.pi * r * Real.exp (-r ^ 2) * (1 + Complex.normSq y₀ * r ^ 2)) :=
      (((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
        (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))
    have hint_r : IntegrableOn (fun r : ℝ =>
        2 * Real.pi * r * Real.exp (-r ^ 2) * (1 + Complex.normSq y₀ * r ^ 2))
        (Set.Ioo (0 : ℝ) (1 / 2)) volume :=
      (hcont_r.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by
        have := Complex.normSq_nonneg y₀; have := hr.1; positivity)]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    -- FTC with antiderivative -π * (1 + |y₀|^2 * (r^2 + 1)) * exp(-r^2)
    let G : ℝ → ℝ := fun r => -Real.pi * (1 + Complex.normSq y₀ * (r ^ 2 + 1)) * Real.exp (-r ^ 2)
    have hG_deriv (r : ℝ) (_ : r ∈ Set.uIcc (0 : ℝ) (1 / 2)) :
        HasDerivAt G (2 * Real.pi * r * Real.exp (-r ^ 2) * (1 + Complex.normSq y₀ * r ^ 2)) r := by
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).neg
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-r ^ 2) * (-(2 * r))) r := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r ^ 2)).comp r h1
      have hpoly : HasDerivAt (fun x : ℝ => -Real.pi * (1 + Complex.normSq y₀ * (x ^ 2 + 1)))
          (-Real.pi * (Complex.normSq y₀ * (2 * r))) r := by
        have hp := (((hasDerivAt_pow 2 r).add_const 1).const_mul (Complex.normSq y₀)).const_add 1
        simpa using hp.const_mul (-Real.pi)
      convert hpoly.mul hexp using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_r.intervalIntegrable _ _)]
    congr 1
    dsimp only [G]
    norm_num
    ring
  -- Step 5: Monotonicity in R^2 ≤ |y₀|^2
  rw [hlhs_fac, hpolar_val, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at havg
  refine le_trans ?_ havg
  refine ENNReal.ofReal_le_ofReal ?_
  have hR_le : R ^ 2 ≤ Complex.normSq y₀ := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hR hy 2
  have hcoeff := one_sub_five_fourths_exp_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_pos : 0 < Real.exp (-Complex.normSq y₀) := Real.exp_pos _
  have hinner_le : (1 - Real.exp (-1 / 4)) + R ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) ≤
      (1 - Real.exp (-1 / 4)) + Complex.normSq y₀ * (1 - (5 / 4) * Real.exp (-1 / 4)) := by
    nlinarith
  calc Real.pi * ((1 - Real.exp (-1 / 4)) + R ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4))) *
          Real.exp (-Complex.normSq y₀)
      = Real.exp (-Complex.normSq y₀) *
          (Real.pi * ((1 - Real.exp (-1 / 4)) + R ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)))) := by ring
    _ ≤ Real.exp (-Complex.normSq y₀) *
          (Real.pi * ((1 - Real.exp (-1 / 4)) + Complex.normSq y₀ * (1 - (5 / 4) * Real.exp (-1 / 4)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner_le hpi.le) hexp_pos.le

/-- **NEW Level-1 Exact Symmetrized Disk-Averaging Gaussian Tail Theorem**:
    For ANY `n`, ANY `1`-separated points `y : Fin n → ℂ` (`∀ i ≠ j, 1 ≤ ‖y i - y j‖`),
    and ANY hole radius `R > 1 / 2` (`∀ j, R ≤ ‖y j‖`):
    `∑_j exp(-|y_j|^2) ≤ exp(-(R - 1/2)^2) / ((1 - e^{-1/4}) + R^2 (1 - (5/4) e^{-1/4}))`. -/
theorem separated_gaussian_sum_le_K1 {n : ℕ} {y : Fin n → ℂ} {R : ℝ}
    (hR : 1 / 2 < R) (hsep : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖y i - y j‖)
    (hhole : ∀ j : Fin n, R ≤ ‖y j‖) :
    (∑ j : Fin n, Real.exp (-Complex.normSq (y j))) ≤ gaussBoundK1 R := by
  have hR0 : 0 ≤ R := by linarith
  have hRa : 0 ≤ R - 1 / 2 := by linarith
  let denom : ℝ := (1 - Real.exp (-1 / 4)) + R ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4))
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    have h1 := one_sub_exp_neg_quarter_pos
    have h2 := one_sub_five_fourths_exp_pos
    nlinarith [sq_nonneg R]
  -- Disjoint balls B(y_j, 1/2) ⊆ {w | R - 1/2 ≤ ‖w‖}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) (fun j => Metric.ball (y j) (1 / 2)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    rw [Metric.mem_ball, dist_eq_norm] at hwi hwj
    have htri : ‖y i - y j‖ ≤ ‖w - y i‖ + ‖w - y j‖ := by
      calc ‖y i - y j‖ = ‖(w - y j) - (w - y i)‖ := by congr 1; ring
        _ ≤ ‖w - y j‖ + ‖w - y i‖ := norm_sub_le _ _
        _ = ‖w - y i‖ + ‖w - y j‖ := add_comm _ _
    linarith [hsep i j hij]
  have hsub : (⋃ j ∈ (Finset.univ : Finset (Fin n)), Metric.ball (y j) (1 / 2)) ⊆
      {w : ℂ | R - 1 / 2 ≤ ‖w‖} := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨j, _, hmem⟩
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have htri : ‖y j‖ ≤ ‖w‖ + ‖w - y j‖ := by
      calc ‖y j‖ = ‖w - (w - y j)‖ := by congr 1; ring
        _ ≤ ‖w‖ + ‖w - y j‖ := norm_sub_le _ _
    show R - 1 / 2 ≤ ‖w‖
    linarith [hhole j]
  have hsum_lint :
      ENNReal.ofReal (Real.pi * denom * ∑ j : Fin n, Real.exp (-Complex.normSq (y j))) ≤
        ENNReal.ofReal (Real.pi * Real.exp (-(R - 1 / 2) ^ 2)) := by
    calc ENNReal.ofReal (Real.pi * denom * ∑ j : Fin n, Real.exp (-Complex.normSq (y j)))
        = ∑ j : Fin n, ENNReal.ofReal (Real.pi * denom * Real.exp (-Complex.normSq (y j))) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      _ ≤ ∑ j : Fin n, ∫⁻ w in Metric.ball (y j) (1 / 2), ENNReal.ofReal (Real.exp (-Complex.normSq w)) :=
          Finset.sum_le_sum fun j _ => lintegral_exp_neg_normSq_ball_ge hR0 (y j) (hhole j)
      _ = ∫⁻ w in (⋃ j ∈ (Finset.univ : Finset (Fin n)), Metric.ball (y j) (1 / 2)),
            ENNReal.ofReal (Real.exp (-Complex.normSq w)) :=
          (lintegral_biUnion_finset hdisj (fun j _ => Metric.isOpen_ball.measurableSet) _).symm
      _ ≤ ∫⁻ w in {w : ℂ | R - 1 / 2 ≤ ‖w‖}, ENNReal.ofReal (Real.exp (-Complex.normSq w)) :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal (Real.pi * Real.exp (-(R - 1 / 2) ^ 2)) :=
          lintegral_exp_neg_normSq_outer hRa
  have hreal : Real.pi * denom * (∑ j : Fin n, Real.exp (-Complex.normSq (y j))) ≤
      Real.pi * Real.exp (-(R - 1 / 2) ^ 2) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_lint
  have hreal2 : denom * (∑ j : Fin n, Real.exp (-Complex.normSq (y j))) ≤ Real.exp (-(R - 1 / 2) ^ 2) :=
    le_of_mul_le_mul_left (by linarith) Real.pi_pos
  unfold gaussBoundK1
  exact (le_div_iff₀ hdenom_pos).mpr (by linarith)

/-- **NEW Level-0 (`cosh ≥ 1`) Symmetrized Disk-Averaging Gaussian Tail Bound**:
    `∑_j exp(-|y_j|^2) ≤ exp(-(R - 1/2)^2) / (1 - e^{-1/4})`. -/
theorem separated_gaussian_sum_le_K0 {n : ℕ} {y : Fin n → ℂ} {R : ℝ}
    (hR : 1 / 2 < R) (hsep : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖y i - y j‖)
    (hhole : ∀ j : Fin n, R ≤ ‖y j‖) :
    (∑ j : Fin n, Real.exp (-Complex.normSq (y j))) ≤ gaussBoundK0 R := by
  refine (separated_gaussian_sum_le_K1 hR hsep hhole).trans ?_
  unfold gaussBoundK1 gaussBoundK0
  have h1 := one_sub_exp_neg_quarter_pos
  have h2 := one_sub_five_fourths_exp_pos
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le h1 (by nlinarith [sq_nonneg R])

/-! ### 4. Master Microscopic Covering Theorem & Strictly Sharper Inner-Disk Bounds -/

/-- **General Master Microscopic Covering Criterion**:
    For ANY `n ≥ 3`, global mass-`n` maximizer `z`, center `u : ℂ`, and `R > 1 / 2`:
    if `gaussBoundK1 R + √(n(n-1)/2) * √τ + τ < 1` (where `τ = poissonTail n (((n-1)/2) |u|^2)`),
    then `∃ i : Fin n, ‖z i - u‖ < (2 * R) / √(n - 1)`. -/
theorem microscopic_covering_master {n : ℕ} (hn : 3 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (u : ℂ) {R : ℝ} (hR : 1 / 2 < R)
    (hcrit : gaussBoundK1 R +
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        Real.sqrt (poissonTail n ((((n : ℝ) - 1) / 2) * Complex.normSq u)) +
      poissonTail n ((((n : ℝ) - 1) / 2) * Complex.normSq u) < 1) :
    ∃ i : Fin n, ‖z i - u‖ < (2 * R) / Real.sqrt ((n : ℝ) - 1) := by
  by_contra hno
  push_neg at hno
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  let s : ℝ := Real.sqrt ((n : ℝ) - 1) / 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = ((n : ℝ) - 1) / 4 := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt hn1_pos.le]; ring
  let y : Fin n → ℂ := fun j => (s : ℂ) * (z j - u)
  have hy_norm (j : Fin n) : ‖y j‖ = s * ‖z j - u‖ := by
    dsimp only [y]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hy_normSq (j : Fin n) : Complex.normSq (y j) = (((n : ℝ) - 1) / 2) * Complex.normSq (z j - u) / 2 := by
    dsimp only [y]; rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hs_sq]; ring
  have hsep (i j : Fin n) (hij : i ≠ j) : 1 ≤ ‖y i - y j‖ := by
    have hd := min_distanceSq_of_maximizer (by omega : 2 < n) hn_pos hz hij
    have h4 : 4 / ((n : ℝ) - 1) < distanceSq z i j := by
      have heq : 4 * (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 4 / ((n : ℝ) - 1) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      linarith
    have hdiff : y i - y j = (s : ℂ) * (z i - z j) := by dsimp only [y]; ring
    have hnsq : Complex.normSq (y i - y j) = (((n : ℝ) - 1) / 4) * distanceSq z i j := by
      rw [hdiff, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hs_sq]; rfl
    have hgt1 : 1 < Complex.normSq (y i - y j) := by
      rw [hnsq]
      have hmul := mul_lt_mul_of_pos_left h4 (by positivity : (0 : ℝ) < ((n : ℝ) - 1) / 4)
      have heq : ((n : ℝ) - 1) / 4 * (4 / ((n : ℝ) - 1)) = 1 := by field_simp [hn1_pos.ne']
      linarith
    rw [Complex.normSq_eq_norm_sq] at hgt1
    nlinarith [norm_nonneg (y i - y j)]
  have hhole (j : Fin n) : R ≤ ‖y j‖ := by
    rw [hy_norm]
    have hj := hno j
    have hmul := mul_le_mul_of_nonneg_left hj hs_pos.le
    have heq : s * ((2 * R) / Real.sqrt ((n : ℝ) - 1)) = R := by
      dsimp only [s]; field_simp [hsq_pos.ne']
    linarith
  have hgauss := separated_gaussian_sum_le_K1 hR hsep hhole
  have hgauss' : (∑ j : Fin n, Real.exp (-(((n : ℝ) - 1) / 2) * Complex.normSq (z j - u) / 2)) ≤ gaussBoundK1 R := by
    convert hgauss using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy_normSq j]; congr 1; ring
  have hsamp := coherent_gaussian_sampling_sharp (by omega : 2 ≤ n) hz u
  dsimp only at hsamp
  linarith

/-! #### Elementary rational exponential certificates for sharp covering constants -/

private lemma exp_neg_quarter_le : Real.exp (-1 / 4) ≤ 6144 / 7889 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  have h1 : Real.exp (-1 / 4) = (Real.exp (1 / 4))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [h1, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

private lemma gaussBoundK1_17_10_le : gaussBoundK1 (17 / 10) ≤ 4 / 5 := by
  unfold gaussBoundK1
  have hden : (2977 / 10000 : ℝ) ≤
      (1 - Real.exp (-1 / 4)) + (17 / 10 : ℝ) ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) := by
    have h := exp_neg_quarter_le
    nlinarith
  have hexp : (422 / 100 : ℝ) ≤ Real.exp (((17 / 10 : ℝ) - 1 / 2) ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ ((17 / 10 : ℝ) - 1 / 2) ^ 2) 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hnum : Real.exp (-((17 / 10 : ℝ) - 1 / 2) ^ 2) ≤ 100 / 422 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  have hden_pos : (0 : ℝ) < (1 - Real.exp (-1 / 4)) +
      (17 / 10 : ℝ) ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

private lemma gaussBoundK1_9_5_le : gaussBoundK1 (9 / 5) ≤ 602 / 1000 := by
  unfold gaussBoundK1
  have hden : (307 / 1000 : ℝ) ≤
      (1 - Real.exp (-1 / 4)) + (9 / 5 : ℝ) ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) := by
    have h := exp_neg_quarter_le
    nlinarith
  have hexp : (5419 / 1000 : ℝ) ≤ Real.exp (((9 / 5 : ℝ) - 1 / 2) ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ ((9 / 5 : ℝ) - 1 / 2) ^ 2) 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hnum : Real.exp (-((9 / 5 : ℝ) - 1 / 2) ^ 2) ≤ 1000 / 5419 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  have hden_pos : (0 : ℝ) < (1 - Real.exp (-1 / 4)) +
      (9 / 5 : ℝ) ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

private lemma gaussBoundK1_2_le : gaussBoundK1 2 ≤ 1 / 3 := by
  unfold gaussBoundK1
  have hden : (327 / 1000 : ℝ) ≤
      (1 - Real.exp (-1 / 4)) + (2 : ℝ) ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) := by
    have h := exp_neg_quarter_le
    nlinarith
  have hexp : (948 / 100 : ℝ) ≤ Real.exp (((2 : ℝ) - 1 / 2) ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ ((2 : ℝ) - 1 / 2) ^ 2) 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hnum : Real.exp (-((2 : ℝ) - 1 / 2) ^ 2) ≤ 100 / 948 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  have hden_pos : (0 : ℝ) < (1 - Real.exp (-1 / 4)) +
      (2 : ℝ) ^ 2 * (1 - (5 / 4) * Real.exp (-1 / 4)) := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- Elementary Chernoff exponent lower bound: `-ε - log(1 - ε) ≥ ε^2 / 2 + ε^3 / 3` for `0 ≤ ε < 1`. -/
private lemma neg_sub_log_one_sub_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ε ^ 2 / 2 + ε ^ 3 / 3 ≤ -ε - Real.log (1 - ε) := by
  let g : ℝ → ℝ := fun t => -t - Real.log (1 - t) - t ^ 2 / 2 - t ^ 3 / 3
  have hderiv (t : ℝ) (ht : t ∈ Set.Ico 0 1) :
      HasDerivAt g (t ^ 3 / (1 - t)) t := by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1t
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1; ring
    have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).div_const 3
      convert h using 1; ring
    have hcomb := (((hasDerivAt_neg t).sub hlog).sub hp2).sub hp3
    convert hcomb using 1
    field_simp [h1t]
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Set.Ico 0 1 := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact div_nonneg (pow_nonneg ht'.1 3) (by linarith [ht'.2]))
  have hge := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨h0, h1⟩ h0
  dsimp only [g] at hge
  simp only [neg_zero, sub_zero, Real.log_one, zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0),
    zero_div] at hge
  linarith

/-- Monotonicity helper: if `0 < c` and `2 ≤ c * N0`, then for all `n ≥ N0`,
    `n * exp(-c * n / 2) ≤ N0 * exp(-c * N0 / 2)`. -/
private lemma nat_mul_exp_antitone {c : ℝ} (hc : 0 < c) {N0 n : ℕ}
    (hN0 : 2 ≤ c * (N0 : ℝ)) (hn : N0 ≤ n) :
    (n : ℝ) * Real.exp (-c * (n : ℝ) / 2) ≤ (N0 : ℝ) * Real.exp (-c * (N0 : ℝ) / 2) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk_ge : (2 : ℝ) ≤ c * (k : ℝ) := by
      have : (N0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hstep : ((k : ℝ) + 1) * Real.exp (-c / 2) ≤ (k : ℝ) := by
      have he : 1 + c / 2 ≤ Real.exp (c / 2) := by linarith [Real.add_one_le_exp (c / 2)]
      have hinv : Real.exp (-c / 2) = (Real.exp (c / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have hexp_eq : Real.exp (-c * ((k + 1 : ℕ) : ℝ) / 2) =
        Real.exp (-c / 2) * Real.exp (-c * (k : ℝ) / 2) := by
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring
    rw [hexp_eq, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le

/-- Universal inner-disk exponential decay criterion: if `|u|^2 ≤ 2 β` (`0 < β < 1`),
    `c ≤ -(1 - β) - log β` (`0 < c`), `2 ≤ c * N0`, and
    `(N0 / √2) * exp(-c * N0 / 2) + exp(-c * N0) < 1 - gaussBoundK1 R`,
    then EVERY mass-`n` maximizer (`n ≥ max 3 N0`) covers `u` within `(2 R) / √(n - 1)`. -/
private lemma inner_disk_covering_of_exp_decay {n N0 : ℕ} (hn3 : 3 ≤ n) (hn : N0 ≤ n)
    {z : Configuration n} (hz : IsMaximizer (n : ℝ) z)
    {u : ℂ} {β c R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hu : Complex.normSq u ≤ 2 * β)
    (hc_pos : 0 < c) (hc_le : c ≤ -(1 - β) - Real.log β) (hN0 : 2 ≤ c * (N0 : ℝ))
    (hR : 1 / 2 < R)
    (hcrit : gaussBoundK1 R + ((N0 : ℝ) / Real.sqrt 2) * Real.exp (-c * (N0 : ℝ) / 2) +
      Real.exp (-c * (N0 : ℝ)) < 1) :
    ∃ i : Fin n, ‖z i - u‖ < (2 * R) / Real.sqrt ((n : ℝ) - 1) := by
  refine microscopic_covering_master hn3 hz u hR ?_
  let s : ℝ := (((n : ℝ) - 1) / 2) * Complex.normSq u
  have hs0 : 0 ≤ s := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    exact mul_nonneg (by linarith) (Complex.normSq_nonneg u)
  have hs_le : s ≤ β * (n : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    dsimp only [s]
    nlinarith [Complex.normSq_nonneg u]
  have hsn : s ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hτ_le : poissonTail n s ≤ Real.exp (-c * (n : ℝ)) := by
    refine (poissonTail_exp_markov (by omega) hs0 hsn).trans ?_
    -- Show exp(n - s) * (s / n)^n ≤ exp(n - β n) * β^n = exp(n * (1 - β + log β)) ≤ exp(-c n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hmon : Real.exp ((n : ℝ) - s) * (s / (n : ℝ)) ^ n ≤
        Real.exp ((n : ℝ) - β * (n : ℝ)) * β ^ n := by
      -- f(t) = exp(n - t) * (t / n)^n is nondecreasing on [0, n]: f'(t) = exp(n-t) (t/n)^{n-1} (1 - t/n) ≥ 0
      by_cases hs_zero : s = 0
      · rw [hs_zero, zero_div, zero_pow (by omega), mul_zero]
        positivity
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        have hlog_le : ((n : ℝ) - s) + (n : ℝ) * Real.log (s / (n : ℝ)) ≤
            ((n : ℝ) - β * (n : ℝ)) + (n : ℝ) * Real.log β := by
          have h1 : Real.log ((s / (n : ℝ)) / β) ≤ (s / (n : ℝ)) / β - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (div_pos hs_pos hn_pos) hβ0)
          rw [Real.log_div (div_pos hs_pos hn_pos).ne' hβ0.ne'] at h1
          have h2 : (n : ℝ) * (Real.log (s / (n : ℝ)) - Real.log β) ≤ s / β - (n : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
            have heq : (n : ℝ) * (s / (n : ℝ) / β - 1) = s / β - (n : ℝ) := by
              field_simp [hn_pos.ne', hβ0.ne']
            linarith
          have h3 : s / β - (n : ℝ) ≤ s - β * (n : ℝ) := by
            have hdiff : (s - β * (n : ℝ)) - (s / β - (n : ℝ)) = (1 - β) * ((n : ℝ) - s / β) := by
              field_simp [hβ0.ne']; ring
            have hnsb : 0 ≤ (n : ℝ) - s / β := by
              rw [sub_nonneg, div_le_iff₀ hβ0]; linarith
            nlinarith [hdiff, hnsb, hβ1]
          linarith
        calc Real.exp ((n : ℝ) - s) * (s / (n : ℝ)) ^ n
            = Real.exp (((n : ℝ) - s) + (n : ℝ) * Real.log (s / (n : ℝ))) := by
              rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hs_pos hn_pos)]
          _ ≤ Real.exp (((n : ℝ) - β * (n : ℝ)) + (n : ℝ) * Real.log β) :=
              Real.exp_le_exp.mpr hlog_le
          _ = Real.exp ((n : ℝ) - β * (n : ℝ)) * β ^ n := by
              rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hβ0]
    refine hmon.trans ?_
    have heq : Real.exp ((n : ℝ) - β * (n : ℝ)) * β ^ n =
        Real.exp ((n : ℝ) * ((1 - β) + Real.log β)) := by
      rw [mul_add, Real.exp_add, show (n : ℝ) * (1 - β) = (n : ℝ) - β * (n : ℝ) by ring,
        Real.exp_nat_mul, Real.exp_log hβ0]
    rw [heq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsqrt_n : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ (n : ℝ) / Real.sqrt 2 := by
    have h1 : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    calc Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ≤ Real.sqrt ((n : ℝ) ^ 2 / 2) := Real.sqrt_le_sqrt h1
      _ = (n : ℝ) / Real.sqrt 2 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsqrt_τ : Real.sqrt (poissonTail n s) ≤ Real.exp (-c * (n : ℝ) / 2) := by
    calc Real.sqrt (poissonTail n s) ≤ Real.sqrt (Real.exp (-c * (n : ℝ))) := Real.sqrt_le_sqrt hτ_le
      _ = Real.exp (-c * (n : ℝ) / 2) := by
          have h1 : Real.exp (-c * (n : ℝ) / 2) ^ 2 = Real.exp (-c * (n : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [← h1, Real.sqrt_sq (Real.exp_pos _).le]
  have hterm1 : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.sqrt (poissonTail n s) ≤
      ((N0 : ℝ) / Real.sqrt 2) * Real.exp (-c * (N0 : ℝ) / 2) := by
    calc Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.sqrt (poissonTail n s)
        ≤ ((n : ℝ) / Real.sqrt 2) * Real.exp (-c * (n : ℝ) / 2) :=
          mul_le_mul hsqrt_n hsqrt_τ (Real.sqrt_nonneg _) (by positivity)
      _ = ((n : ℝ) * Real.exp (-c * (n : ℝ) / 2)) / Real.sqrt 2 := by ring
      _ ≤ ((N0 : ℝ) * Real.exp (-c * (N0 : ℝ) / 2)) / Real.sqrt 2 :=
          div_le_div_of_nonneg_right (nat_mul_exp_antitone hc_pos hN0 hn) (Real.sqrt_nonneg _)
      _ = ((N0 : ℝ) / Real.sqrt 2) * Real.exp (-c * (N0 : ℝ) / 2) := by ring
  have hterm2 : poissonTail n s ≤ Real.exp (-c * (N0 : ℝ)) := by
    refine hτ_le.trans (Real.exp_le_exp.mpr ?_)
    have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  linarith

private lemma sqrt_two_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
  have h : (1414 / 1000 : ℝ) ^ 2 < 2 := by norm_num
  calc (1414 / 1000 : ℝ) = Real.sqrt ((1414 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) h

/-- **NEW Sharpened Unit-Disk Microscopic Covering (`C = 17/5 = 3.4`, `n ≥ 55`)**:
    Strictly cuts `MICROSCOPIC_COVERING.md`'s `6 / √(n - 1)` (`n ≥ 64`) by **43.3%**,
    reducing the covering-radius to minimum-distance ratio from `< 3` to `< 1.7`. -/
theorem unit_disk_covering_sharp {n : ℕ} (hn : 55 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ∃ i : Fin n, ‖z i - u‖ < (17 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) := by
  have hu2 : Complex.normSq u ≤ 2 * (1 / 2 : ℝ) := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have hc_le : (1931 / 10000 : ℝ) ≤ -(1 - (1 / 2 : ℝ)) - Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_two_gt_d9]
  -- Lower bound exp(1931/10000 * 55 / 2) = exp(5.31025) = exp(1)^5 * exp(0.31025) > 201
  have hexp_half : (201 : ℝ) < Real.exp ((1931 / 10000 : ℝ) * (55 : ℝ) / 2) := by
    have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hrem : (1358 / 1000 : ℝ) < Real.exp (31025 / 100000) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 31025 / 100000) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hsplit : Real.exp ((1931 / 10000 : ℝ) * (55 : ℝ) / 2) =
        (Real.exp 1) ^ 5 * Real.exp (31025 / 100000) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hp5 : (271828 / 100000 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hmul := mul_lt_mul hp5 hrem.le (by norm_num) (pow_nonneg (Real.exp_pos 1).le 5)
    have hnum : (201 : ℝ) < (271828 / 100000 : ℝ) ^ 5 * (1358 / 1000) := by norm_num
    exact hnum.trans hmul
  have hexp_half_inv : Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ) / 2) < 1 / 201 := by
    rw [show -(1931 / 10000 : ℝ) * (55 : ℝ) / 2 = -((1931 / 10000 : ℝ) * (55 : ℝ) / 2) by ring,
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact hexp_half
  have hexp_full_inv : Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ)) < 1 / (201 * 201) := by
    have hsq : Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ)) =
        Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    nlinarith [hexp_half_inv, Real.exp_pos (-(1931 / 10000 : ℝ) * (55 : ℝ) / 2)]
  have hcrit : gaussBoundK1 (17 / 10) +
      ((55 : ℝ) / Real.sqrt 2) * Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ) / 2) +
      Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ)) < 1 := by
    have hg := gaussBoundK1_17_10_le
    have h1 : (55 : ℝ) / Real.sqrt 2 < 55 / (1414 / 1000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_two_gt
    have h2 : ((55 : ℝ) / Real.sqrt 2) * Real.exp (-(1931 / 10000 : ℝ) * (55 : ℝ) / 2) <
        (55 / (1414 / 1000)) * (1 / 201) :=
      mul_lt_mul'' h1 hexp_half_inv (by positivity) (Real.exp_pos _).le
    norm_num at h2 hexp_full_inv
    linarith
  have hres := inner_disk_covering_of_exp_decay (N0 := 55) (by omega) hn hz
    (β := 1 / 2) (c := 1931 / 10000) (R := 17 / 10)
    (by norm_num) (by norm_num) hu2 (by norm_num) hc_le (by norm_num) (by norm_num) hcrit
  simpa only [show (2 : ℝ) * (17 / 10) = 17 / 5 by norm_num] using hres

/-- **NEW Unit-Disk Covering at Small `n` (`C = 4`, ALL `n ≥ 39`)**:
    Covers the unit disk within `4 / √(n - 1)` (ratio to min distance `< 2`) for every `n ≥ 39`. -/
theorem unit_disk_covering_four {n : ℕ} (hn : 39 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ∃ i : Fin n, ‖z i - u‖ < 4 / Real.sqrt ((n : ℝ) - 1) := by
  have hu2 : Complex.normSq u ≤ 2 * (1 / 2 : ℝ) := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have hc_le : (1931 / 10000 : ℝ) ≤ -(1 - (1 / 2 : ℝ)) - Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_two_gt_d9]
  -- exp(1931/10000 * 39 / 2) = exp(3.76545) = exp(1)^3 * exp(0.76545) > 43
  have hexp_half : (43 : ℝ) < Real.exp ((1931 / 10000 : ℝ) * (39 : ℝ) / 2) := by
    have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hrem : (2145 / 1000 : ℝ) < Real.exp (76545 / 100000) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 76545 / 100000) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hsplit : Real.exp ((1931 / 10000 : ℝ) * (39 : ℝ) / 2) =
        (Real.exp 1) ^ 3 * Real.exp (76545 / 100000) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hp3 : (271828 / 100000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hmul := mul_lt_mul hp3 hrem.le (by norm_num) (pow_nonneg (Real.exp_pos 1).le 3)
    have hnum : (43 : ℝ) < (271828 / 100000 : ℝ) ^ 3 * (2145 / 1000) := by norm_num
    exact hnum.trans hmul
  have hexp_half_inv : Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ) / 2) < 1 / 43 := by
    rw [show -(1931 / 10000 : ℝ) * (39 : ℝ) / 2 = -((1931 / 10000 : ℝ) * (39 : ℝ) / 2) by ring,
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact hexp_half
  have hexp_full_inv : Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ)) < 1 / (43 * 43) := by
    have hsq : Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ)) =
        Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    nlinarith [hexp_half_inv, Real.exp_pos (-(1931 / 10000 : ℝ) * (39 : ℝ) / 2)]
  have hcrit : gaussBoundK1 2 +
      ((39 : ℝ) / Real.sqrt 2) * Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ) / 2) +
      Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ)) < 1 := by
    have hg := gaussBoundK1_2_le
    have h1 : (39 : ℝ) / Real.sqrt 2 < 39 / (1414 / 1000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_two_gt
    have h2 : ((39 : ℝ) / Real.sqrt 2) * Real.exp (-(1931 / 10000 : ℝ) * (39 : ℝ) / 2) <
        (39 / (1414 / 1000)) * (1 / 43) :=
      mul_lt_mul'' h1 hexp_half_inv (by positivity) (Real.exp_pos _).le
    norm_num at h2 hexp_full_inv
    linarith
  have hres := inner_disk_covering_of_exp_decay (N0 := 39) (by omega) hn hz
    (β := 1 / 2) (c := 1931 / 10000) (R := 2)
    (by norm_num) (by norm_num) hu2 (by norm_num) hc_le (by norm_num) (by norm_num) hcrit
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hres

/-- **NEW Sharpened Inner-Disk Covering on `|u|^2 ≤ 3 / 2` (`C = 18/5`, ALL `n ≥ 360`)**:
    Strictly improves `MICROSCOPIC_COVERING.md`'s `6 / √(n - 1)` for `n ≥ 512` on both radius and threshold. -/
theorem inner_disk_covering_three_halves {n : ℕ} (hn : 360 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : Complex.normSq u ≤ 3 / 2) :
    ∃ i : Fin n, ‖z i - u‖ < (18 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) := by
  have hc_le : (7 / 192 : ℝ) ≤ -(1 - (3 / 4 : ℝ)) - Real.log (3 / 4) := by
    have h := neg_sub_log_one_sub_ge (ε := 1 / 4) (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith
  -- exp((7/192) * 360 / 2) = exp(105 / 16) = exp(6 + 9/16) > 700
  have hexp_half : (700 : ℝ) < Real.exp ((7 / 192 : ℝ) * (360 : ℝ) / 2) := by
    have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hrem : (175 / 100 : ℝ) < Real.exp (9 / 16) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hsplit : Real.exp ((7 / 192 : ℝ) * (360 : ℝ) / 2) =
        (Real.exp 1) ^ 6 * Real.exp (9 / 16) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hp6 : (271828 / 100000 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hmul := mul_lt_mul hp6 hrem.le (by norm_num) (pow_nonneg (Real.exp_pos 1).le 6)
    have hnum : (700 : ℝ) < (271828 / 100000 : ℝ) ^ 6 * (175 / 100) := by norm_num
    exact hnum.trans hmul
  have hexp_half_inv : Real.exp (-(7 / 192 : ℝ) * (360 : ℝ) / 2) < 1 / 700 := by
    rw [show -(7 / 192 : ℝ) * (360 : ℝ) / 2 = -((7 / 192 : ℝ) * (360 : ℝ) / 2) by ring,
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact hexp_half
  have hexp_full_inv : Real.exp (-(7 / 192 : ℝ) * (360 : ℝ)) < 1 / (700 * 700) := by
    have hsq : Real.exp (-(7 / 192 : ℝ) * (360 : ℝ)) =
        Real.exp (-(7 / 192 : ℝ) * (360 : ℝ) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    nlinarith [hexp_half_inv, Real.exp_pos (-(7 / 192 : ℝ) * (360 : ℝ) / 2)]
  have hcrit : gaussBoundK1 (9 / 5) +
      ((360 : ℝ) / Real.sqrt 2) * Real.exp (-(7 / 192 : ℝ) * (360 : ℝ) / 2) +
      Real.exp (-(7 / 192 : ℝ) * (360 : ℝ)) < 1 := by
    have hg := gaussBoundK1_9_5_le
    have h1 : (360 : ℝ) / Real.sqrt 2 < 360 / (1414 / 1000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_two_gt
    have h2 : ((360 : ℝ) / Real.sqrt 2) * Real.exp (-(7 / 192 : ℝ) * (360 : ℝ) / 2) <
        (360 / (1414 / 1000)) * (1 / 700) :=
      mul_lt_mul'' h1 hexp_half_inv (by positivity) (Real.exp_pos _).le
    norm_num at h2 hexp_full_inv
    linarith
  have hu2 : Complex.normSq u ≤ 2 * (3 / 4 : ℝ) := by linarith
  have hres := inner_disk_covering_of_exp_decay (N0 := 360) (by omega) hn hz (u := u)
    (β := 3 / 4) (c := 7 / 192) (R := 9 / 5)
    (by norm_num) (by norm_num) hu2 (by norm_num) hc_le (by norm_num) (by norm_num) hcrit
  simpa only [show (2 : ℝ) * (9 / 5) = 18 / 5 by norm_num] using hres

/-- **NEW Sharpened Inner-Disk Covering on `|u|^2 ≤ 7 / 4` (`C = 18/5`, ALL `n ≥ 1950`)**:
    Strictly improves `MICROSCOPIC_COVERING.md`'s `6 / √(n - 1)` for `n ≥ 4096`
    (40% tighter radius AND more than 2× smaller starting threshold!). -/
theorem inner_disk_covering_seven_fourths {n : ℕ} (hn : 1950 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : Complex.normSq u ≤ 7 / 4) :
    ∃ i : Fin n, ‖z i - u‖ < (18 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) := by
  have hc_le : (13 / 1536 : ℝ) ≤ -(1 - (7 / 8 : ℝ)) - Real.log (7 / 8) := by
    have h := neg_sub_log_one_sub_ge (ε := 1 / 8) (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith
  -- exp((13/1536) * 1950 / 2) = exp(4225 / 512) = exp(8 + 129/512) > 3800
  have hexp_half : (3800 : ℝ) < Real.exp ((13 / 1536 : ℝ) * (1950 : ℝ) / 2) := by
    have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hrem : (128 / 100 : ℝ) < Real.exp (129 / 512) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 129 / 512) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hsplit : Real.exp ((13 / 1536 : ℝ) * (1950 : ℝ) / 2) =
        (Real.exp 1) ^ 8 * Real.exp (129 / 512) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hp8 : (271828 / 100000 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hmul := mul_lt_mul hp8 hrem.le (by norm_num) (pow_nonneg (Real.exp_pos 1).le 8)
    have hnum : (3800 : ℝ) < (271828 / 100000 : ℝ) ^ 8 * (128 / 100) := by norm_num
    exact hnum.trans hmul
  have hexp_half_inv : Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ) / 2) < 1 / 3800 := by
    rw [show -(13 / 1536 : ℝ) * (1950 : ℝ) / 2 = -((13 / 1536 : ℝ) * (1950 : ℝ) / 2) by ring,
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact hexp_half
  have hexp_full_inv : Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ)) < 1 / (3800 * 3800) := by
    have hsq : Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ)) =
        Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    nlinarith [hexp_half_inv, Real.exp_pos (-(13 / 1536 : ℝ) * (1950 : ℝ) / 2)]
  have hcrit : gaussBoundK1 (9 / 5) +
      ((1950 : ℝ) / Real.sqrt 2) * Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ) / 2) +
      Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ)) < 1 := by
    have hg := gaussBoundK1_9_5_le
    have h1 : (1950 : ℝ) / Real.sqrt 2 < 1950 / (1414 / 1000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_two_gt
    have h2 : ((1950 : ℝ) / Real.sqrt 2) * Real.exp (-(13 / 1536 : ℝ) * (1950 : ℝ) / 2) <
        (1950 / (1414 / 1000)) * (1 / 3800) :=
      mul_lt_mul'' h1 hexp_half_inv (by positivity) (Real.exp_pos _).le
    norm_num at h2 hexp_full_inv
    linarith
  have hu2 : Complex.normSq u ≤ 2 * (7 / 8 : ℝ) := by linarith
  have hres := inner_disk_covering_of_exp_decay (N0 := 1950) (by omega) hn hz (u := u)
    (β := 7 / 8) (c := 13 / 1536) (R := 9 / 5)
    (by norm_num) (by norm_num) hu2 (by norm_num) hc_le (by norm_num) (by norm_num) hcrit
  simpa only [show (2 : ℝ) * (9 / 5) = 18 / 5 by norm_num] using hres

/-- Original `MICROSCOPIC_COVERING.md` §1 unit-disk theorem (`6 / √(n - 1)` for `n ≥ 64`):
    immediate corollary of `unit_disk_covering_sharp`. -/
theorem unit_disk_covering_orig {n : ℕ} (hn : 64 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ∃ i : Fin n, ‖z i - u‖ < 6 / Real.sqrt ((n : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := unit_disk_covering_sharp (by omega) hz hu
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  exact ⟨i, hi.trans (div_lt_div_of_pos_right (by norm_num) hsq)⟩

/-! ### 5. NEW Sharpened Closed Background Disk Edge Covering (`EDGE_COVERING.md` strengthened) -/

/-- Auxiliary monotonicity: `2 * x < exp(x / 4)` for all real `x ≥ 14`. -/
private lemma two_mul_lt_exp_div_four {x : ℝ} (hx : 14 ≤ x) : 2 * x < Real.exp (x / 4) := by
  let g : ℝ → ℝ := fun t => Real.exp (t / 4) - 2 * t
  have hderiv (t : ℝ) : HasDerivAt g (Real.exp (t / 4) / 4 - 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s / 4)) (Real.exp (t / 4) * (1 / 4)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (t / 4)).comp t h1
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert h2.sub h3 using 1; ring
  have hexp14 : (30 : ℝ) < Real.exp (14 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 4) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hmono : MonotoneOn g (Set.Ici 14) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 14)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hderiv t).deriv]
        have hgt : (30 : ℝ) < Real.exp (t / 4) :=
          hexp14.trans (Real.exp_lt_exp.mpr (by linarith))
        linarith)
  have hg14 : 0 < g 14 := by dsimp only [g]; linarith
  have hgx := hmono Set.self_mem_Ici hx hx
  dsimp only [g] at hgx
  linarith

/-- **NEW Sharpened Full Closed Background Disk Covering Theorem**:
    For ALL `n ≥ 14` (vs `EDGE_COVERING.md`'s `n ≥ 64`), every global mass-`n` maximizer `z`,
    and EVERY point `u` in the closed background disk `‖u‖ ≤ √2`:
    with `ε_n = 2 √(log(2n) / n) ∈ (0, 1)`,
    `∃ i : Fin n, ‖z i - u‖ < (18 / 5) / √(n - 1) + √2 - √(2 (1 - ε_n))`. -/
theorem closed_background_disk_covering_sharp {n : ℕ} (hn : 14 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : ‖u‖ ≤ Real.sqrt 2) :
    let eps : ℝ := 2 * Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ))
    ∃ i : Fin n, ‖z i - u‖ <
      (18 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) + Real.sqrt 2 - Real.sqrt (2 * (1 - eps)) := by
  intro eps
  have hn14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (2 * (n : ℝ)) < (n : ℝ) / 4 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact two_mul_lt_exp_div_four hn14
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos))
  have heps_lt1 : eps < 1 := by
    dsimp only [eps]
    have h1 : Real.log (2 * (n : ℝ)) / (n : ℝ) < 1 / 4 := (div_lt_iff₀ hn_pos).mpr (by linarith)
    have h2 : Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ)) < 1 / 2 := by
      calc Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ))
          < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt (div_nonneg hlog_pos.le hn_pos.le) h1
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let Rn : ℝ := Real.sqrt (2 * (1 - eps))
  have hRn_pos : 0 < Rn := Real.sqrt_pos.mpr (by linarith)
  have hRn_le : Rn ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  -- Step 1: Every point v with ‖v‖ ≤ Rn is covered within (18 / 5) / √(n - 1)
  have hcover_inner (v : ℂ) (hv : ‖v‖ ≤ Rn) :
      ∃ i : Fin n, ‖z i - v‖ < (18 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) := by
    have hv2 : Complex.normSq v ≤ 2 * (1 - eps) := by
      rw [Complex.normSq_eq_norm_sq]
      calc ‖v‖ ^ 2 ≤ Rn ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
        _ = 2 * (1 - eps) := Real.sq_sqrt (by linarith)
    have hc_le : eps ^ 2 / 2 ≤ -eps - Real.log (1 - eps) := by
      have h := neg_sub_log_one_sub_ge heps_pos.le heps_lt1
      nlinarith [pow_nonneg heps_pos.le 3]
    have heps_sq : eps ^ 2 = 4 * (Real.log (2 * (n : ℝ)) / (n : ℝ)) := by
      dsimp only [eps]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]; ring
    -- Apply microscopic_covering_master directly using τ ≤ (2n)^{-2}
    rw [show (18 / 5 : ℝ) = 2 * (9 / 5) by norm_num]
    refine microscopic_covering_master (by omega) hz v (R := 9 / 5) (by norm_num) ?_
    let s : ℝ := (((n : ℝ) - 1) / 2) * Complex.normSq v
    have hs0 : 0 ≤ s := mul_nonneg (by linarith) (Complex.normSq_nonneg v)
    have hs_le : s ≤ (1 - eps) * (n : ℝ) := by dsimp only [s]; nlinarith [Complex.normSq_nonneg v]
    have hsn : s ≤ (n : ℝ) := by nlinarith
    have hτ_le : poissonTail n s ≤ 1 / (2 * (n : ℝ)) ^ 2 := by
      refine (poissonTail_exp_markov (by omega) hs0 hsn).trans ?_
      have hβ0 : 0 < 1 - eps := by linarith
      have hmon : Real.exp ((n : ℝ) - s) * (s / (n : ℝ)) ^ n ≤
          Real.exp ((n : ℝ) - (1 - eps) * (n : ℝ)) * (1 - eps) ^ n := by
        by_cases hs_zero : s = 0
        · rw [hs_zero, zero_div, zero_pow (by omega), mul_zero]; positivity
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
          have hlog_le : ((n : ℝ) - s) + (n : ℝ) * Real.log (s / (n : ℝ)) ≤
              ((n : ℝ) - (1 - eps) * (n : ℝ)) + (n : ℝ) * Real.log (1 - eps) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hs_pos hn_pos) hβ0)
            rw [Real.log_div (div_pos hs_pos hn_pos).ne' hβ0.ne'] at h1
            have h2 : (n : ℝ) * (Real.log (s / (n : ℝ)) - Real.log (1 - eps)) ≤
                s / (1 - eps) - (n : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
              have heq : (n : ℝ) * (s / (n : ℝ) / (1 - eps) - 1) = s / (1 - eps) - (n : ℝ) := by
                field_simp [hn_pos.ne', hβ0.ne']
              linarith
            have h3 : s / (1 - eps) - (n : ℝ) ≤ s - (1 - eps) * (n : ℝ) := by
              have hdiff : (s - (1 - eps) * (n : ℝ)) - (s / (1 - eps) - (n : ℝ)) =
                  eps * ((n : ℝ) - s / (1 - eps)) := by field_simp [hβ0.ne']; ring
              have hnsb : 0 ≤ (n : ℝ) - s / (1 - eps) := by
                rw [sub_nonneg, div_le_iff₀ hβ0]; linarith
              nlinarith
            linarith
          calc Real.exp ((n : ℝ) - s) * (s / (n : ℝ)) ^ n
              = Real.exp (((n : ℝ) - s) + (n : ℝ) * Real.log (s / (n : ℝ))) := by
                rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hs_pos hn_pos)]
            _ ≤ Real.exp (((n : ℝ) - (1 - eps) * (n : ℝ)) + (n : ℝ) * Real.log (1 - eps)) :=
                Real.exp_le_exp.mpr hlog_le
            _ = Real.exp ((n : ℝ) - (1 - eps) * (n : ℝ)) * (1 - eps) ^ n := by
                rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hβ0]
      refine hmon.trans ?_
      have heq : Real.exp ((n : ℝ) - (1 - eps) * (n : ℝ)) * (1 - eps) ^ n =
          Real.exp ((n : ℝ) * (eps + Real.log (1 - eps))) := by
        rw [mul_add, Real.exp_add, show (n : ℝ) * eps = (n : ℝ) - (1 - eps) * (n : ℝ) by ring,
          Real.exp_nat_mul, Real.exp_log hβ0]
      rw [heq]
      have hexp_le : (n : ℝ) * (eps + Real.log (1 - eps)) ≤ -(2 * Real.log (2 * (n : ℝ))) := by
        have h1 : (n : ℝ) * (eps ^ 2 / 2) = 2 * Real.log (2 * (n : ℝ)) := by
          rw [heps_sq]; field_simp [hn_pos.ne']; ring
        nlinarith [hc_le]
      calc Real.exp ((n : ℝ) * (eps + Real.log (1 - eps)))
          ≤ Real.exp (-(2 * Real.log (2 * (n : ℝ)))) := Real.exp_le_exp.mpr hexp_le
        _ = 1 / (2 * (n : ℝ)) ^ 2 := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log (2 * (n : ℝ)) =
                ((2 : ℕ) : ℝ) * Real.log (2 * (n : ℝ)) by norm_num,
              Real.exp_nat_mul, Real.exp_log (by linarith), one_div]
    have hsqrt_n : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ (n : ℝ) / Real.sqrt 2 := by
      calc Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ Real.sqrt ((n : ℝ) ^ 2 / 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) / Real.sqrt 2 := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn_pos.le]
    have hsqrt_τ : Real.sqrt (poissonTail n s) ≤ 1 / (2 * (n : ℝ)) := by
      calc Real.sqrt (poissonTail n s) ≤ Real.sqrt (1 / (2 * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hτ_le
        _ = 1 / (2 * (n : ℝ)) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
    have hterm1 : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.sqrt (poissonTail n s) <
        1 / (2 * (1414 / 1000)) := by
      have h1 : ((n : ℝ) / Real.sqrt 2) * (1 / (2 * (n : ℝ))) = 1 / (2 * Real.sqrt 2) := by
        field_simp [hn_pos.ne']
      calc Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.sqrt (poissonTail n s)
          ≤ ((n : ℝ) / Real.sqrt 2) * (1 / (2 * (n : ℝ))) :=
            mul_le_mul hsqrt_n hsqrt_τ (Real.sqrt_nonneg _) (by positivity)
        _ = 1 / (2 * Real.sqrt 2) := h1
        _ < 1 / (2 * (1414 / 1000)) :=
            div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith [sqrt_two_gt])
    have hterm2 : poissonTail n s ≤ 1 / 784 := by
      refine hτ_le.trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have hg := gaussBoundK1_9_5_le
    have hnum : (1 : ℝ) / (2 * (1414 / 1000)) = 250 / 707 := by norm_num
    rw [hnum] at hterm1
    linarith
  -- Step 2: Radially project u ∈ closedBall 0 √2 into closedBall 0 Rn
  by_cases hu_in : ‖u‖ ≤ Rn
  · obtain ⟨i, hi⟩ := hcover_inner u hu_in
    exact ⟨i, by linarith [hRn_le]⟩
  · have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hRn_pos (le_of_not_ge hu_in)
    let v : ℂ := ((Rn / ‖u‖ : ℝ) : ℂ) * u
    have hv_norm : ‖v‖ = Rn := by
      dsimp only [v]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hRn_pos.le hu_pos.le),
        div_mul_cancel₀ _ hu_pos.ne']
    have huv_dist : ‖v - u‖ ≤ Real.sqrt 2 - Rn := by
      have h1 : v - u = (((Rn / ‖u‖ - 1 : ℝ) : ℂ)) * u := by dsimp only [v]; push_cast; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hneg : Rn / ‖u‖ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hu_pos]; exact le_of_not_ge hu_in
      rw [abs_of_nonpos hneg]
      have heq : -(Rn / ‖u‖ - 1) * ‖u‖ = ‖u‖ - Rn := by field_simp [hu_pos.ne']; ring
      rw [heq]; linarith
    obtain ⟨i, hi⟩ := hcover_inner v hv_norm.le
    refine ⟨i, ?_⟩
    have htri : ‖z i - u‖ ≤ ‖z i - v‖ + ‖v - u‖ := by
      calc ‖z i - u‖ = ‖(z i - v) + (v - u)‖ := by congr 1; ring
        _ ≤ ‖z i - v‖ + ‖v - u‖ := norm_add_le _ _
    linarith

/-- **NEW Simplified Closed Background Disk Covering Bound** (ALL `n ≥ 14`, ALL `‖u‖ ≤ √2`):
    `∃ i, ‖z i - u‖ < (18 / 5) / √(n - 1) + 2 √(2 log(2n) / n)`. -/
theorem closed_background_disk_covering_simple {n : ℕ} (hn : 14 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : ‖u‖ ≤ Real.sqrt 2) :
    ∃ i : Fin n, ‖z i - u‖ <
      (18 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) + 2 * Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (n : ℝ)) := by
  obtain ⟨i, hi⟩ := closed_background_disk_covering_sharp hn hz hu
  refine ⟨i, hi.trans_le ?_⟩
  let eps : ℝ := 2 * Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ))
  have hn14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (2 * (n : ℝ)) < (n : ℝ) / 4 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact two_mul_lt_exp_div_four hn14
  have heps_nn : 0 ≤ eps := by positivity
  have heps_le1 : eps ≤ 1 := by
    dsimp only [eps]
    have h1 : Real.log (2 * (n : ℝ)) / (n : ℝ) ≤ 1 / 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2 : Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ)) ≤ 1 / 2 := by
      calc Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt h1
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  -- 1 - √(1 - eps) ≤ eps (since (1 - eps) ≤ √(1 - eps))
  have hsqrt_le : Real.sqrt 2 - Real.sqrt (2 * (1 - eps)) ≤ Real.sqrt 2 * eps := by
    rw [Real.sqrt_mul zero_le_two]
    have h1 : 1 - eps ≤ Real.sqrt (1 - eps) := by
      have hsq : (1 - eps) ^ 2 ≤ 1 - eps := by nlinarith
      calc 1 - eps = Real.sqrt ((1 - eps) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (1 - eps) := Real.sqrt_le_sqrt hsq
    nlinarith [Real.sqrt_nonneg 2]
  have hprod : Real.sqrt 2 * eps = 2 * Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (n : ℝ)) := by
    dsimp only [eps]
    rw [show Real.sqrt 2 * (2 * Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ))) =
        2 * (Real.sqrt 2 * Real.sqrt (Real.log (2 * (n : ℝ)) / (n : ℝ))) by ring,
      ← Real.sqrt_mul zero_le_two]
    congr 2; ring
  linarith

/-- Original `EDGE_COVERING.md` §1 theorem (`6 / √(n-1) + 2 √(2 log(8n)/n)` for `n ≥ 64`):
    immediate corollary of `closed_background_disk_covering_simple`. -/
theorem edge_covering_orig {n : ℕ} (hn : 64 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {u : ℂ} (hu : ‖u‖ ≤ Real.sqrt 2) :
    ∃ i : Fin n, ‖z i - u‖ <
      6 / Real.sqrt ((n : ℝ) - 1) + 2 * Real.sqrt (2 * Real.log (8 * (n : ℝ)) / (n : ℝ)) := by
  obtain ⟨i, hi⟩ := closed_background_disk_covering_simple (by omega) hz hu
  refine ⟨i, hi.trans_le ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have h1 : (18 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) ≤ 6 / Real.sqrt ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by norm_num) hsq.le
  have h2 : Real.log (2 * (n : ℝ)) ≤ Real.log (8 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (n : ℝ)) ≤
      Real.sqrt (2 * Real.log (8 * (n : ℝ)) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
  linarith

/-! ### 6. Microscopic Disk Population Upper & Lower Bounds (`MICROSCOPIC_COVERING.md` §6) -/

/-- **Microscopic Disk Population Upper Bound** (area packing of disjoint balls of radius `1 / √(n - 1)`):
    for EVERY `n ≥ 3`, global mass-`n` maximizer `z`, center `c : ℂ`, and radius `R ≥ 0`:
    `#{i | ‖z i - c‖ ≤ R} ≤ (1 + R √(n - 1))^2`. -/
theorem microscopic_disk_population_upper {n : ℕ} (hn : 3 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter (fun i : Fin n => ‖z i - c‖ ≤ R)).card : ℝ) ≤
      (1 + R * Real.sqrt ((n : ℝ) - 1)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let ρ : ℝ := 1 / Real.sqrt ((n : ℝ) - 1)
  have hρ_pos : 0 < ρ := by positivity
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ‖z i - c‖ ≤ R)
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) (fun i => Metric.ball (z i) ρ) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    rw [Metric.mem_ball, dist_eq_norm] at hwi hwj
    have hd := min_distanceSq_of_maximizer (by omega : 2 < n) hn_pos hz hij
    unfold distanceSq at hd
    have h4 : 4 / ((n : ℝ) - 1) < Complex.normSq (z i - z j) := by
      have heq : 4 * (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 4 / ((n : ℝ) - 1) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      linarith
    have hnorm_gt : 2 * ρ < ‖z i - z j‖ := by
      rw [Complex.normSq_eq_norm_sq] at h4
      have hsq : (2 * ρ) ^ 2 = 4 / ((n : ℝ) - 1) := by
        dsimp only [ρ]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn1_pos.le]; ring
      nlinarith [norm_nonneg (z i - z j)]
    have htri : ‖z i - z j‖ ≤ ‖w - z i‖ + ‖w - z j‖ := by
      calc ‖z i - z j‖ = ‖(w - z j) - (w - z i)‖ := by congr 1; ring
        _ ≤ ‖w - z j‖ + ‖w - z i‖ := norm_sub_le _ _
        _ = ‖w - z i‖ + ‖w - z j‖ := add_comm _ _
    linarith
  have hsub : (⋃ i ∈ S, Metric.ball (z i) ρ) ⊆ Metric.ball c (R + ρ) := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨i, hiS, hmem⟩
    have hiR : ‖z i - c‖ ≤ R := (Finset.mem_filter.mp hiS).2
    rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
    calc ‖w - c‖ = ‖(w - z i) + (z i - c)‖ := by congr 1; ring
      _ ≤ ‖w - z i‖ + ‖z i - c‖ := norm_add_le _ _
      _ < ρ + R := by linarith
      _ = R + ρ := add_comm _ _
  have hvol : (∑ i ∈ S, volume (Metric.ball (z i) ρ)) ≤ volume (Metric.ball c (R + ρ)) := by
    rw [← measure_biUnion_finset hdisj (fun i _ => Metric.isOpen_ball.measurableSet)]
    exact measure_mono hsub
  simp_rw [Complex.volume_ball] at hvol
  rw [Finset.sum_const, nsmul_eq_mul] at hvol
  have hvol_real : (S.card : ℝ) * (ρ ^ 2 * Real.pi) ≤ (R + ρ) ^ 2 * Real.pi := by
    have hpi_eq : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have h1 : ENNReal.ofReal ((S.card : ℝ) * (ρ ^ 2 * Real.pi)) ≤
        ENNReal.ofReal ((R + ρ) ^ 2 * Real.pi) := by
      have hl : ENNReal.ofReal ((S.card : ℝ) * (ρ ^ 2 * Real.pi)) =
          (S.card : ℝ≥0∞) * (ENNReal.ofReal ρ ^ 2 * (NNReal.pi : ℝ≥0∞)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hρ_pos.le, hpi_eq]
      have hr : ENNReal.ofReal ((R + ρ) ^ 2 * Real.pi) =
          ENNReal.ofReal (R + ρ) ^ 2 * (NNReal.pi : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by linarith), hpi_eq]
      rw [hl, hr]; exact hvol
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h2 : (S.card : ℝ) * ρ ^ 2 ≤ (R + ρ) ^ 2 := by
    nlinarith [Real.pi_pos]
  have h3 : (R + ρ) ^ 2 / ρ ^ 2 = (1 + R * Real.sqrt ((n : ℝ) - 1)) ^ 2 := by
    dsimp only [ρ]
    have hsq : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
    field_simp [hsq]; ring
  rw [← h3, le_div_iff₀ (sq_pos_of_pos hρ_pos)]
  exact h2

/-- **Microscopic Disk Population Lower Bound** (`MICROSCOPIC_COVERING.md` §6):
    if every point in `closedBall c (R - H)` lies within `< H` of some `z i` (`0 < H ≤ R`),
    then `(R / H - 1)^2 ≤ #{i | ‖z i - c‖ ≤ R}`. -/
theorem microscopic_disk_population_lower {n : ℕ} {z : Configuration n}
    (c : ℂ) {R H : ℝ} (hH : 0 < H) (hHR : H ≤ R)
    (hcov : ∀ u : ℂ, ‖u - c‖ ≤ R - H → ∃ i : Fin n, ‖z i - u‖ < H) :
    (R / H - 1) ^ 2 ≤ ((Finset.univ.filter (fun i : Fin n => ‖z i - c‖ ≤ R)).card : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ‖z i - c‖ ≤ R)
  have hsub : Metric.closedBall c (R - H) ⊆ ⋃ i ∈ S, Metric.ball (z i) H := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    obtain ⟨i, hi⟩ := hcov u hu
    refine Set.mem_iUnion₂.mpr ⟨i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      calc ‖z i - c‖ = ‖(z i - u) + (u - c)‖ := by congr 1; ring
        _ ≤ ‖z i - u‖ + ‖u - c‖ := norm_add_le _ _
        _ ≤ R := by linarith
    · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hi
  have hvol : volume (Metric.closedBall c (R - H)) ≤ ∑ i ∈ S, volume (Metric.ball (z i) H) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le S _)
  rw [Complex.volume_closedBall] at hvol
  simp_rw [Complex.volume_ball] at hvol
  rw [Finset.sum_const, nsmul_eq_mul] at hvol
  have hvol_real : (R - H) ^ 2 * Real.pi ≤ (S.card : ℝ) * (H ^ 2 * Real.pi) := by
    have hpi_eq : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have h1 : ENNReal.ofReal ((R - H) ^ 2 * Real.pi) ≤
        ENNReal.ofReal ((S.card : ℝ) * (H ^ 2 * Real.pi)) := by
      have hl : ENNReal.ofReal ((R - H) ^ 2 * Real.pi) =
          ENNReal.ofReal (R - H) ^ 2 * (NNReal.pi : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by linarith), hpi_eq]
      have hr : ENNReal.ofReal ((S.card : ℝ) * (H ^ 2 * Real.pi)) =
          (S.card : ℝ≥0∞) * (ENNReal.ofReal H ^ 2 * (NNReal.pi : ℝ≥0∞)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hH.le, hpi_eq]
      rw [hl, hr]; exact hvol
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h2 : (R - H) ^ 2 ≤ (S.card : ℝ) * H ^ 2 := by nlinarith [Real.pi_pos]
  have h3 : (R / H - 1) ^ 2 = (R - H) ^ 2 / H ^ 2 := by field_simp [hH.ne']
  rw [h3, div_le_iff₀ (sq_pos_of_pos hH)]
  exact h2

/-- **NEW Sharpened Unit-Disk Local Population Lower Bound** (`n ≥ 55`):
    For every disk `D(c, R) ⊆ D(0, 1)` (`‖c‖ + R ≤ 1`) with `R ≥ (17 / 5) / √(n - 1)`,
    `((5 / 17) * R * √(n - 1) - 1)^2 ≤ #{i | ‖z i - c‖ ≤ R}`
    (more than **3.11× stronger** asymptotic density lower bound than `MICROSCOPIC_COVERING.md`!). -/
theorem unit_disk_population_lower_sharp {n : ℕ} (hn : 55 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {c : ℂ} {R : ℝ}
    (hsub : ‖c‖ + R ≤ 1) (hR : (17 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1) ≤ R) :
    ((5 / 17 : ℝ) * R * Real.sqrt ((n : ℝ) - 1) - 1) ^ 2 ≤
      ((Finset.univ.filter (fun i : Fin n => ‖z i - c‖ ≤ R)).card : ℝ) := by
  have hn55 : (55 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let H : ℝ := (17 / 5 : ℝ) / Real.sqrt ((n : ℝ) - 1)
  have hH_pos : 0 < H := by positivity
  have hcov : ∀ u : ℂ, ‖u - c‖ ≤ R - H → ∃ i : Fin n, ‖z i - u‖ < H := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := by
      calc ‖u‖ = ‖(u - c) + c‖ := by congr 1; ring
        _ ≤ ‖u - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 1 := by linarith
    exact unit_disk_covering_sharp hn hz hu1
  have hlow := microscopic_disk_population_lower c hH_pos hR hcov
  have heq : R / H - 1 = (5 / 17 : ℝ) * R * Real.sqrt ((n : ℝ) - 1) - 1 := by
    dsimp only [H]
    field_simp [(Real.sqrt_pos.mpr hn1_pos).ne']
  rwa [heq] at hlow

end GeneralNCovering
end Mordell
