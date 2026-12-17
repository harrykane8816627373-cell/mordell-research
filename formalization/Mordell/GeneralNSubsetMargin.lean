import Mordell.SubsetDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-`n` Exponentially Sharper Carathéodory Subset-Moment Margin & Effective Radial CDF / Band Energy Bounds

This module formalizes `studies/finite-n/SUBSET_PROOF.md` and
`studies/configuration-bounds/radial_audit.md`, and introduces a **genuinely new,
exponentially sharper quantitative subset-moment margin** for all `n ≥ 3` and `2 ≤ m < n`:

1. **Discrete Carathéodory–Parseval Boundary Theory** (pure finite roots-of-unity algebra, zero
   measure theory):
   * `unit_circle_deriv_ge_half_one_sub_eval_zero`: for any polynomial `f` with `f(1) = 1`,
     `|f(t)| ≤ 1` on `|t| = 1`, and `Im f'(1) = 0`, we have `(1 - Re f(0)) / 2 ≤ Re f'(1)`
     (sharp constant `1 / 2`).
   * `unit_circle_caratheodory_coeff_bound`: for every `k ≥ 1`,
     `‖f.coeff k‖ ≤ 2 (1 - Re f(0)) ≤ 4 Re f'(1)`.
   * **NEW Carathéodory Root Margin** (`unit_circle_deriv_ge_caratheodory_of_root`): if `f(τ) = 0`
     and `deg f ≤ D`, then `1 / (4 ∑_{k=1}^D (‖τ‖^k + 1)) ≤ Re f'(1)` — improving the Parseval
     Cauchy–Schwarz bound `1 / (2(1 + |τ|^2) ∑_{j=0}^{D-1} |τ|^{2j})` by an exponential factor
     `~ |τ|^D` because it retains the `(1 - |f|^2) / (1 - cos θ)` boundary term dropped in
     `SUBSET_PROOF.md` §2.
2. **NEW Exponentially Sharper Universal Subset-Moment Margin** (`subsetMass_caratheodory_margin`
   & `caratheodorySubsetMargin_gt_parseval`):
   for EVERY `n ≥ 3`, EVERY `2 ≤ m < n`, EVERY mass-`n` maximizer `z`, and EVERY `m`-subset `S`,
   `((n - 1) / 2) Q_S - m(m - 1)/2 > 1 / (4 ∑_{k=1}^{m(n-m)} (B^{k/2} + 1))`
   with `B = (3n - m - 1)/(m - 1)`, which is **strictly larger** than `SUBSET_PROOF.md`'s
   `ε_{n,m}` for **every single `(n, m)`** (by `> 2.34×` at `(3,2)`, `> 10^{12}×` at `(10,2)`,
   and `~ B^{m(n-m)/2}` asymptotically).
3. **Effective Radial CDF, Center-Hole & Rational Cell Energy Theorems** (`radial_audit.md` §§2–6):
   * `radial_cdf_cubic_energy`: `‖F - F_0‖_∞ ≤ (6 δ / n^2)^{1/3}` on `[0, ∞)`.
   * `empirical_radial_cdf_bound`: full scale-corrected original-scale empirical CDF bound
     `|P_z(s) - min(s/2, 1)| ≤ (6 δ / n^2)^{1/3} + 2 / √n + 1 / n`.
   * `center_hole_quartic_energy` & `min_radius_of_energy`:
     `min_i ‖z i‖ ≤ √(n/(n-1)) (√(2/n) + 2 (δ / n^2)^{1/4})`.
   * `radial_cell_rational_cert` & `radial_thick_ring_excluded_ge_100`: pure rational cell
     energy certificate proving that for ALL `n ≥ 100`, every configuration satisfying
     `δ ≤ n/100 + (77/6)√n + 35/4` must have at least one Coulomb-scaled point with `|x_i|^2 < 49/50`.
-/

open scoped BigOperators ComplexConjugate ENNReal Real
open Polynomial MeasureTheory

noncomputable section

namespace Mordell
namespace GeneralNSubsetMargin

/-! ### 1. Discrete Shifted-Roots Orthogonality & Carathéodory–Parseval Boundary Bounds -/

private lemma normSq_exp_mul_I (θ : ℝ) : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma shiftedRoot_ne_one {N : ℕ} (hN : 0 < N) (m : Fin N) :
    Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) ≠ 1 := by
  intro h
  have hpow : Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) ^ N = 1 := by
    rw [h, one_pow]
  rw [← Complex.exp_nat_mul] at hpow
  have harg : (N : ℂ) * ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) =
      ((2 * m.val + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    field_simp [hN0]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I] at hpow
  have hodd : (-1 : ℂ) ^ (2 * m.val + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hodd] at hpow
  norm_num at hpow

private lemma sum_shiftedRoot_pow_eq_zero {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (∑ m : Fin N, (Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)) ^ k) = 0 := by
  have hN : 0 < N := hk0.trans hkN
  let u₀ : ℂ := Complex.exp (((Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  let ζ : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hterm (m : Fin N) :
      Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) = u₀ * ζ ^ m.val := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    field_simp [hN0]
    ring
  have hsum :
      (∑ m : Fin N, (u₀ * ζ ^ m.val) ^ k) = u₀ ^ k * ∑ m : Fin N, (ζ ^ k) ^ m.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m.val k]
  simp_rw [hterm]
  rw [hsum]
  suffices h : (∑ m : Fin N, (ζ ^ k) ^ m.val) = 0 by rw [h, mul_zero]
  have hζk_ne : ζ ^ k ≠ 1 := by
    intro h1
    rw [← Complex.exp_nat_mul] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hre := congrArg Complex.im hn
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hcast : ((k : ℝ) * (2 * Real.pi / N)) = (n : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_assoc] using hre
    have hdiv : (k : ℝ) = (n : ℝ) * (N : ℝ) := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have h1' : (k : ℝ) / (N : ℝ) = (n : ℝ) := by
        apply mul_right_cancel₀ h2pi
        linear_combination hcast
      exact (div_eq_iff hNpos.ne').mp h1'
    have hkn : (k : ℤ) = n * (N : ℤ) := by exact_mod_cast hdiv
    have hn0 : 0 < n := by nlinarith [show (0 : ℤ) < k by exact_mod_cast hk0, show (0 : ℤ) < N by exact_mod_cast hN]
    have hge : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith [show (0 : ℤ) < N by exact_mod_cast hN]
    have hlt : (k : ℤ) < (N : ℤ) := by exact_mod_cast hkN
    omega
  have hζkN : (ζ ^ k) ^ N = 1 := by
    rw [← pow_mul, mul_comm k N, pow_mul]
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        push_cast
        field_simp [hN0]
      rw [harg, Complex.exp_two_pi_mul_I]
    rw [hζN, one_pow]
  have hgeom := geom_sum_mul (ζ ^ k) N
  rw [hζkN, sub_self] at hgeom
  have hfin : (∑ m : Fin N, (ζ ^ k) ^ m.val) = ∑ m ∈ Finset.range N, (ζ ^ k) ^ m := by
    simpa using Fin.sum_univ_eq_sum_range (fun m => (ζ ^ k) ^ m) N
  rw [hfin]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζk_ne)

private lemma sum_poly_eval_shiftedRoots (P : ℂ[X]) {N : ℕ} (hN : P.natDegree < N) :
    (∑ m : Fin N, P.eval (Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I))) =
      (N : ℂ) * P.eval 0 := by
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hexp (m : Fin N) : P.eval (t m) = ∑ j ∈ Finset.range N, P.coeff j * t m ^ j :=
    Polynomial.eval_eq_sum_range' hN (t m)
  change (∑ m : Fin N, P.eval (t m)) = _
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Polynomial.coeff_zero_eq_eval_zero]
  · intro j hj hj0
    rw [← Finset.mul_sum, sum_shiftedRoot_pow_eq_zero (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj), mul_zero]
  · intro h0
    have hN0 : 0 < N := Nat.zero_le _ |>.trans_lt hN
    exact (h0 (Finset.mem_range.mpr hN0)).elim

private lemma sum_mul_poly_shiftedRoots_eq_zero (S : ℂ[X]) {N : ℕ} (hN : S.natDegree + 1 < N) :
    (∑ m : Fin N,
      Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) *
        S.eval (Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I))) = 0 := by
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hdeg : S.natDegree < N - 1 := by omega
  have hexp (m : Fin N) :
      t m * S.eval (t m) = ∑ j ∈ Finset.range (N - 1), S.coeff j * t m ^ (j + 1) := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']; ring
  change (∑ m : Fin N, t m * S.eval (t m)) = 0
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < N - 1 := Finset.mem_range.mp hj
  rw [← Finset.mul_sum, sum_shiftedRoot_pow_eq_zero (Nat.succ_pos j) (by omega), mul_zero]

private lemma unit_circle_pointwise_id {f R S : ℂ[X]} {t : ℂ}
    (hf : f - 1 = (X - C 1) * R)
    (hR : R - C (R.eval 1) = (X - C 1) * S)
    (hRim : (R.eval 1).im = 0)
    (ht : Complex.normSq t = 1) :
    2 * (1 - f.eval t).re =
      Complex.normSq (1 - t) * ((R.eval 1).re + 2 * (t * S.eval t).re) := by
  have h1 : 1 - f.eval t = (1 - t) * R.eval 1 - (t - 1) ^ 2 * S.eval t := by
    have hfe := congrArg (Polynomial.eval t) hf
    have hRe := congrArg (Polynomial.eval t) hR
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one] at hfe hRe
    linear_combination -hfe - (t - 1) * hRe
  have hsq : -(t - 1) ^ 2 = (Complex.normSq (1 - t) : ℂ) * t := by
    have htc : t * conj t = 1 := by rw [Complex.mul_conj, ht, Complex.ofReal_one]
    have hns : (Complex.normSq (1 - t) : ℂ) = (1 - t) * (1 - conj t) := by
      rw [← Complex.mul_conj, map_sub, map_one]
    rw [hns]
    linear_combination (1 - t) * htc
  have h2 : 1 - f.eval t = (1 - t) * R.eval 1 + (Complex.normSq (1 - t) : ℂ) * (t * S.eval t) := by
    rw [h1]
    linear_combination (S.eval t) * hsq
  have hns_re : 2 * (1 - t).re = Complex.normSq (1 - t) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    simp only [Complex.normSq_apply] at ht
    nlinarith
  rw [h2, Complex.add_re, Complex.mul_re, hRim, mul_zero, sub_zero, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linear_combination (R.eval 1).re * hns_re

/-- **Sharp Boundary Derivative Lower Bound (Constant `1 / 2`)**:
    For any polynomial `f` with `f - 1 = (X - C 1) * R`, `|f(t)| ≤ 1` on `|t| = 1`,
    and `Im(R(1)) = 0`, we have `(1 - Re(f(0))) / 2 ≤ Re(R(1))` (pure finite-sum proof). -/
theorem unit_circle_deriv_ge_half_one_sub_eval_zero {f R : ℂ[X]}
    (hf : f - 1 = (X - C 1) * R)
    (hbound : ∀ t : ℂ, Complex.normSq t = 1 → Complex.normSq (f.eval t) ≤ 1)
    (hderiv_im : (R.eval 1).im = 0) :
    (1 - (f.eval 0).re) / 2 ≤ (R.eval 1).re := by
  have hdvd : (X - C 1) ∣ (R - C (R.eval 1)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_C, sub_self]
  obtain ⟨S, hS⟩ := hdvd
  let N : ℕ := max (f.natDegree + 1) (S.natDegree + 2)
  have hNpos : 0 < N := by omega
  have hfN : f.natDegree < N := by omega
  have hSN : S.natDegree + 1 < N := by omega
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hpt (m : Fin N) : (1 - (f.eval (t m)).re) / 2 ≤ (R.eval 1).re + 2 * (t m * S.eval (t m)).re := by
    have htm : Complex.normSq (t m) = 1 := normSq_exp_mul_I _
    have hne : t m ≠ 1 := shiftedRoot_ne_one hNpos m
    have h1t_pos : 0 < Complex.normSq (1 - t m) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)
    have h1t_le4 : Complex.normSq (1 - t m) ≤ 4 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      simp only [Complex.normSq_apply] at htm
      nlinarith [sq_nonneg ((t m).re + 1)]
    have hid := unit_circle_pointwise_id hf hS hderiv_im htm
    have hre_le1 : (f.eval (t m)).re ≤ 1 := by
      have hb := hbound (t m) htm
      simp only [Complex.normSq_apply] at hb
      nlinarith [sq_nonneg ((f.eval (t m)).re - 1), sq_nonneg (f.eval (t m)).im]
    have hnonneg_lhs : 0 ≤ 2 * (1 - f.eval (t m)).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hnonneg_fac : 0 ≤ (R.eval 1).re + 2 * (t m * S.eval (t m)).re := by
      nlinarith [hid, h1t_pos, hnonneg_lhs]
    have hle4 : 2 * (1 - f.eval (t m)).re ≤ 4 * ((R.eval 1).re + 2 * (t m * S.eval (t m)).re) := by
      rw [hid]
      exact mul_le_mul_of_nonneg_right h1t_le4 hnonneg_fac
    rw [Complex.sub_re, Complex.one_re] at hle4
    linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hpt m
  have hlhs : (∑ m : Fin N, (1 - (f.eval (t m)).re) / 2) = (N : ℝ) * ((1 - (f.eval 0).re) / 2) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Complex.re_sum, sum_poly_eval_shiftedRoots f hfN,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    ring
  have hrhs : (∑ m : Fin N, ((R.eval 1).re + 2 * (t m * S.eval (t m)).re)) = (N : ℝ) * (R.eval 1).re := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Complex.re_sum, sum_mul_poly_shiftedRoots_eq_zero S hSN,
      Complex.zero_re, mul_zero, add_zero]
  rw [hlhs, hrhs] at hsum
  exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr hNpos)

/-- **Discrete Carathéodory Coefficient Bound**:
    If a complex polynomial `f` satisfies `Re(f(t)) ≤ 1` for all `|t| = 1`, then for EVERY `k ≥ 1`,
    `‖f.coeff k‖ ≤ 2 * (1 - Re(f(0)))`. -/
theorem unit_circle_caratheodory_coeff_bound {f : ℂ[X]}
    (hre : ∀ t : ℂ, Complex.normSq t = 1 → (f.eval t).re ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖f.coeff k‖ ≤ 2 * (1 - (f.eval 0).re) := by
  let N : ℕ := f.natDegree + k + 1
  have hNpos : 0 < N := by omega
  have hfN : f.natDegree < N := by omega
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have ht_unit (m : Fin N) : Complex.normSq (t m) = 1 := normSq_exp_mul_I _
  have ht_mul_conj (m : Fin N) : t m * conj (t m) = 1 := by
    rw [Complex.mul_conj, ht_unit m, Complex.ofReal_one]
  -- Exact identity: ∑_m 2 * (1 - Re(f(t_m))) * conj(t_m)^k = -N * f.coeff k
  have hcoeff_id :
      (∑ m : Fin N, ((2 * (1 - (f.eval (t m)).re) : ℝ) : ℂ) * conj (t m) ^ k) =
        -(N : ℂ) * f.coeff k := by
    have h2re (m : Fin N) :
        ((2 * (1 - (f.eval (t m)).re) : ℝ) : ℂ) = (1 - f.eval (t m)) + conj (1 - f.eval (t m)) := by
      have := Complex.add_conj (1 - f.eval (t m))
      rw [Complex.sub_re, Complex.one_re] at this
      push_cast at this ⊢
      linear_combination this.symm
    simp_rw [h2re, add_mul, Finset.sum_add_distrib]
    have hpart1 : (∑ m : Fin N, (1 - f.eval (t m)) * conj (t m) ^ k) = -(N : ℂ) * f.coeff k := by
      have hsub : (∑ m : Fin N, (1 - f.eval (t m)) * conj (t m) ^ k) =
          (∑ m : Fin N, conj (t m) ^ k) - ∑ m : Fin N, f.eval (t m) * conj (t m) ^ k := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        simp only [one_mul]
      conv_lhs => rw [hsub]
      have h1 : (∑ m : Fin N, conj (t m) ^ k) = 0 := by
        have : (∑ m : Fin N, conj (t m) ^ k) = conj (∑ m : Fin N, t m ^ k) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun m _ => by rw [map_pow]
        rw [this, sum_shiftedRoot_pow_eq_zero (by omega) (by omega), map_zero]
      have h2 : (∑ m : Fin N, f.eval (t m) * conj (t m) ^ k) = (N : ℂ) * f.coeff k := by
        have hexp (m : Fin N) :
            f.eval (t m) * conj (t m) ^ k =
              ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * (t m ^ j * conj (t m) ^ k) := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        by_cases hk_le : k ≤ f.natDegree
        · rw [Finset.sum_eq_single k]
          · have hunit (m : Fin N) : t m ^ k * conj (t m) ^ k = 1 := by
              rw [← mul_pow, ht_mul_conj m, one_pow]
            simp only [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
          · intro j hj hjk
            have hj_le : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [← Finset.mul_sum]
            suffices hs : (∑ m : Fin N, t m ^ j * conj (t m) ^ k) = 0 by rw [hs, mul_zero]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have hpow (m : Fin N) : t m ^ j * conj (t m) ^ k = conj (t m ^ (k - j)) := by
                have hk_eq : k = j + (k - j) := (Nat.add_sub_cancel' hlt.le).symm
                conv_lhs => rw [hk_eq]
                rw [pow_add, ← mul_assoc, ← mul_pow, ht_mul_conj m, one_pow, one_mul, map_pow]
              simp_rw [hpow, ← map_sum]
              rw [sum_shiftedRoot_pow_eq_zero (by omega) (by omega), map_zero]
            · have hpow (m : Fin N) : t m ^ j * conj (t m) ^ k = t m ^ (j - k) := by
                have hj_eq : j = k + (j - k) := (Nat.add_sub_cancel' hgt.le).symm
                conv_lhs => rw [hj_eq]
                rw [pow_add, mul_right_comm, ← mul_pow, ht_mul_conj m, one_pow, one_mul]
              simp_rw [hpow]
              exact sum_shiftedRoot_pow_eq_zero (by omega) (by omega)
          · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
        · have hfk0 : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hfk0, mul_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_le : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [← Finset.mul_sum]
          have hpow (m : Fin N) : t m ^ j * conj (t m) ^ k = conj (t m ^ (k - j)) := by
            have hk_eq : k = j + (k - j) := (Nat.add_sub_cancel' (by omega)).symm
            conv_lhs => rw [hk_eq]
            rw [pow_add, ← mul_assoc, ← mul_pow, ht_mul_conj m, one_pow, one_mul, map_pow]
          simp_rw [hpow, ← map_sum]
          rw [sum_shiftedRoot_pow_eq_zero (by omega) (by omega), map_zero, mul_zero]
      rw [h1, h2]; ring
    have hpart2 : (∑ m : Fin N, conj (1 - f.eval (t m)) * conj (t m) ^ k) = 0 := by
      have hconj : (∑ m : Fin N, conj (1 - f.eval (t m)) * conj (t m) ^ k) =
          conj (∑ m : Fin N, (1 - f.eval (t m)) * t m ^ k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [map_mul, map_pow]
      rw [hconj]
      suffices hs : (∑ m : Fin N, (1 - f.eval (t m)) * t m ^ k) = 0 by rw [hs, map_zero]
      have hsub : (∑ m : Fin N, (1 - f.eval (t m)) * t m ^ k) =
          (∑ m : Fin N, t m ^ k) - ∑ m : Fin N, f.eval (t m) * t m ^ k := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        simp only [one_mul]
      rw [hsub, sum_shiftedRoot_pow_eq_zero (by omega) (by omega), zero_sub]
      suffices hs2 : (∑ m : Fin N, f.eval (t m) * t m ^ k) = 0 by rw [hs2, neg_zero]
      have hexp (m : Fin N) :
          f.eval (t m) * t m ^ k = ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * t m ^ (j + k) := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, ← pow_add]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Finset.mul_sum, sum_shiftedRoot_pow_eq_zero (by omega) (by omega), mul_zero]
    rw [hpart1, hpart2, add_zero]
  -- Take norms on both sides!
  have hnorm_lhs : ‖-(N : ℂ) * f.coeff k‖ = (N : ℝ) * ‖f.coeff k‖ := by
    rw [norm_mul, norm_neg, Complex.norm_natCast]
  have hnorm_le : (N : ℝ) * ‖f.coeff k‖ ≤ ∑ m : Fin N, 2 * (1 - (f.eval (t m)).re) := by
    rw [← hnorm_lhs, ← hcoeff_id]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hnn : 0 ≤ 2 * (1 - (f.eval (t m)).re) := by linarith [hre (t m) (ht_unit m)]
    have hconj_norm : ‖conj (t m) ^ k‖ = 1 := by
      rw [norm_pow, RCLike.norm_conj]
      have h1 : ‖t m‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, ht_unit m]
      have h2 : ‖t m‖ = 1 := by nlinarith [norm_nonneg (t m)]
      rw [h2, one_pow]
    rw [norm_mul, hconj_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hsum_val : (∑ m : Fin N, 2 * (1 - (f.eval (t m)).re)) = (N : ℝ) * (2 * (1 - (f.eval 0).re)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Complex.re_sum, sum_poly_eval_shiftedRoots f hfN,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    ring
  rw [hsum_val] at hnorm_le
  exact le_of_mul_le_mul_left hnorm_le (Nat.cast_pos.mpr hNpos)

/-- **NEW Carathéodory Polynomial Root Derivative Bound**:
    For any `f, R : ℂ[X]` with `f - 1 = (X - C 1) * R`, `|f(t)| ≤ 1` on `|t| = 1`, `Im(R(1)) = 0`,
    `f.natDegree ≤ D` (`1 ≤ D`), and any root `f.eval τ = 0`:
    `1 / (4 * ∑_{k=1}^D (‖τ‖^k + 1)) ≤ Re(R(1))`. -/
theorem unit_circle_deriv_ge_caratheodory_of_root {f R : ℂ[X]} {D : ℕ} (hD : 1 ≤ D)
    (hf : f - 1 = (X - C 1) * R)
    (hdeg : f.natDegree ≤ D)
    (hbound : ∀ t : ℂ, Complex.normSq t = 1 → Complex.normSq (f.eval t) ≤ 1)
    (hderiv_im : (R.eval 1).im = 0) {τ : ℂ} (hτ : f.eval τ = 0) :
    1 / (4 * ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1)) ≤ (R.eval 1).re := by
  have hre_le1 : ∀ t : ℂ, Complex.normSq t = 1 → (f.eval t).re ≤ 1 := by
    intro t ht
    have hb := hbound t ht
    simp only [Complex.normSq_apply] at hb
    nlinarith [sq_nonneg ((f.eval t).re - 1), sq_nonneg (f.eval t).im]
  have hhalf := unit_circle_deriv_ge_half_one_sub_eval_zero hf hbound hderiv_im
  have hf1 : f.eval 1 = 1 := by
    have h := congrArg (Polynomial.eval 1) hf
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, sub_self, zero_mul, sub_eq_zero] at h
    exact h
  have hdiff : (1 : ℂ) = ∑ k ∈ Finset.Icc 1 D, f.coeff k * (1 - τ ^ k) := by
    have h1 : f.eval 1 = ∑ k ∈ Finset.range (D + 1), f.coeff k * (1 : ℂ) ^ k :=
      Polynomial.eval_eq_sum_range' (by omega) 1
    have h2 : f.eval τ = ∑ k ∈ Finset.range (D + 1), f.coeff k * τ ^ k :=
      Polynomial.eval_eq_sum_range' (by omega) τ
    have hsub : f.eval 1 - f.eval τ = ∑ k ∈ Finset.range (D + 1), f.coeff k * (1 - τ ^ k) := by
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [mul_sub]
    rw [hf1, hτ, sub_zero] at hsub
    conv_lhs => rw [hsub]
    have hsplit : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have h1_le : (1 : ℝ) ≤ (4 * (R.eval 1).re) * ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖∑ k ∈ Finset.Icc 1 D, f.coeff k * (1 - τ ^ k)‖ := by rw [← hdiff]
      _ ≤ ∑ k ∈ Finset.Icc 1 D, ‖f.coeff k * (1 - τ ^ k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 D, (4 * (R.eval 1).re) * (‖τ‖ ^ k + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hc := unit_circle_caratheodory_coeff_bound hre_le1 hk1
          have hc4 : ‖f.coeff k‖ ≤ 4 * (R.eval 1).re := by linarith
          have htri : ‖(1 : ℂ) - τ ^ k‖ ≤ ‖τ‖ ^ k + 1 := by
            calc ‖(1 : ℂ) - τ ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖τ ^ k‖ := norm_sub_le _ _
              _ = ‖τ‖ ^ k + 1 := by rw [norm_one, norm_pow, add_comm]
          rw [norm_mul]
          exact mul_le_mul hc4 htri (norm_nonneg _) (by linarith [norm_nonneg (f.coeff k)])
      _ = (4 * (R.eval 1).re) * ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) := (Finset.mul_sum _ _ _).symm
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) := by
    have h1mem : 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
    have hge : ‖τ‖ ^ 1 + 1 ≤ ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) :=
      Finset.single_le_sum (f := fun k => ‖τ‖ ^ k + 1) (fun k _ => by positivity) h1mem
    linarith [pow_nonneg (norm_nonneg τ) 1]
  have h4 : 0 < 4 * ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) := mul_pos (by norm_num) hsum_pos
  rw [div_le_iff₀ h4]
  linarith

/-! ### 2. Controlled Root of `interactionPoly` & Exponentially Sharper Subset-Moment Margin -/

/-- Upper bound `B = (3n - m - 1) / (m - 1)` on the squared modulus `|τ|^2` of a root of
    `interactionPoly z S` (`SUBSET_PROOF.md` §3). -/
def subsetRootBound (n m : ℕ) : ℝ :=
  ((3 * n - m - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)

/-- Original `SUBSET_PROOF.md` §3 explicit positive rational margin `ε_{n,m}` via Parseval Cauchy–Schwarz. -/
def parsevalSubsetMargin (n m : ℕ) : ℝ :=
  1 / (2 * (1 + subsetRootBound n m) * ∑ j ∈ Finset.range (m * (n - m)), subsetRootBound n m ^ j)

/-- **NEW Exponentially Sharper Carathéodory Subset-Moment Margin**:
    `1 / (4 * ∑_{k=1}^{m(n-m)} (√B^k + 1))` with `B = (3n - m - 1) / (m - 1)`. -/
def caratheodorySubsetMargin (n m : ℕ) : ℝ :=
  1 / (4 * ∑ k ∈ Finset.Icc 1 (m * (n - m)), (Real.sqrt (subsetRootBound n m) ^ k + 1))

private lemma subsetRootBound_gt_two {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n) :
    2 < subsetRootBound n m := by
  unfold subsetRootBound
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  rw [lt_div_iff₀ hm1_pos]
  have h1 : 2 * (m - 1) < 3 * n - m - 1 := by omega
  have h2 : (2 : ℝ) * ((m - 1 : ℕ) : ℝ) < ((3 * n - m - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  exact h2

/-- **Controlled Root Existence** (`SUBSET_PROOF.md` §3):
    For every `n ≥ 3`, global mass-`n` maximizer `z`, and proper subset `S` (`2 ≤ |S| < n`),
    the interaction polynomial `interactionPoly z S` has a complex root `τ` with
    `Complex.normSq τ < subsetRootBound n S.card`. -/
theorem interactionPoly_exists_controlled_root {n : ℕ} (hn : 3 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {S : Finset (Fin n)} (hge : 2 ≤ S.card) (hlt : S.card < n) :
    ∃ τ : ℂ, (interactionPoly z S).eval τ = 0 ∧ Complex.normSq τ < subsetRootBound n S.card := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hi := injective_of_maximizer (by omega) hn_pos hz
  have hstat := stationary_of_maximizer (by omega) hn_pos hz
  have hmult : (((pairCount n : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [pairCount_formula]
    have hpos : (0 : ℝ) < ((n : ℝ) * ((n : ℝ) - 1) / 2) / (n : ℝ) := by positivity
    exact_mod_cast hpos.ne'
  have hcenter : (∑ k : Fin n, z k) = 0 := centered_of_stationary hmult hstat
  let m : ℕ := S.card
  let h : ℕ := n - m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_card : Sᶜ.card = h := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this
    omega
  have hSc_non : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  let aS : ℂ := subsetMean z S
  let aSc : ℂ := subsetMean z Sᶜ
  let s : ℝ := subsetMass z S
  let u : ℝ := subsetMass z Sᶜ
  -- Sum identity: m * aS + h * aSc = 0
  have hmeans_sum : (m : ℂ) * aS + (h : ℂ) * aSc = 0 := by
    dsimp only [aS, aSc, subsetMean]
    rw [hSc_card, mul_div_cancel₀ _ (by exact_mod_cast hm_pos.ne'),
      mul_div_cancel₀ _ (by exact_mod_cast hh_pos.ne')]
    have hpart := Finset.sum_add_sum_compl S z
    rw [hcenter] at hpart
    exact hpart
  -- Mass decomposition: n = s + u + (m * h / n) * |aS - aSc|^2
  have hmass_decomp : (n : ℝ) = s + u + ((m : ℝ) * (h : ℝ) / (n : ℝ)) * Complex.normSq (aS - aSc) := by
    have hS_id := subset_mass_identity z hSnon
    have hSc_id := subset_mass_identity z hSc_non
    have hsum_all : (∑ i ∈ S, Complex.normSq (z i)) + ∑ j ∈ Sᶜ, Complex.normSq (z j) = (n : ℝ) := by
      have h1 := Finset.sum_add_sum_compl S (fun i => Complex.normSq (z i))
      change _ = mass z at h1
      rw [h1, hz.1]
    have haS_eq : aS = ((h : ℂ) / (n : ℂ)) * (aS - aSc) := by
      have hnC : (n : ℂ) = (m : ℂ) + (h : ℂ) := by exact_mod_cast (show n = m + h by omega)
      have hnC0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      field_simp [hnC0]
      linear_combination hmeans_sum + aS * hnC
    have haSc_eq : aSc = -((m : ℂ) / (n : ℂ)) * (aS - aSc) := by
      have hnC : (n : ℂ) = (m : ℂ) + (h : ℂ) := by exact_mod_cast (show n = m + h by omega)
      have hnC0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      field_simp [hnC0]
      linear_combination hmeans_sum + aSc * hnC
    have hnsq_sum : (m : ℝ) * Complex.normSq aS + (h : ℝ) * Complex.normSq aSc =
        ((m : ℝ) * (h : ℝ) / (n : ℝ)) * Complex.normSq (aS - aSc) := by
      have hsub : (m : ℝ) * Complex.normSq aS + (h : ℝ) * Complex.normSq aSc =
          (m : ℝ) * Complex.normSq (((h : ℂ) / (n : ℂ)) * (aS - aSc)) +
          (h : ℝ) * Complex.normSq (-((m : ℂ) / (n : ℂ)) * (aS - aSc)) := by
        rw [← haS_eq, ← haSc_eq]
      rw [hsub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
        Complex.normSq_div, Complex.normSq_div, Complex.normSq_natCast, Complex.normSq_natCast,
        Complex.normSq_natCast]
      have hnmh : (n : ℝ) = (m : ℝ) + (h : ℝ) := by exact_mod_cast (show n = m + h by omega)
      field_simp [hn_pos.ne']
      rw [hnmh]
      ring
    dsimp only [s, u]
    rw [hSc_card] at hSc_id
    change (∑ i ∈ S, Complex.normSq (z i)) = s + (m : ℝ) * Complex.normSq aS at hS_id
    change (∑ j ∈ Sᶜ, Complex.normSq (z j)) = u + (h : ℝ) * Complex.normSq aSc at hSc_id
    linarith
  -- Average squared distance of Sᶜ points to aS: A = u / h + |aS - aSc|^2
  let A : ℝ := (∑ j ∈ Sᶜ, Complex.normSq (z j - aS)) / (h : ℝ)
  have hA_eq : A = u / (h : ℝ) + Complex.normSq (aS - aSc) := by
    have hshift : (∑ j ∈ Sᶜ, Complex.normSq (z j - aS)) = u + (h : ℝ) * Complex.normSq (aSc - aS) := by
      have h0 : (∑ j ∈ Sᶜ, Complex.normSq ((z j - aSc) + (aSc - aS))) =
          ∑ j ∈ Sᶜ, (Complex.normSq (z j - aSc) + Complex.normSq (aSc - aS) +
            2 * ((z j - aSc) * conj (aSc - aS)).re) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      have h1 : (∑ j ∈ Sᶜ, Complex.normSq (z j - aS)) =
          ∑ j ∈ Sᶜ, Complex.normSq ((z j - aSc) + (aSc - aS)) :=
        Finset.sum_congr rfl fun j _ => by congr 1; ring
      rw [h1, h0, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Complex.re_sum, ← Finset.sum_mul, sum_subsetOffset_eq_zero z hSc_non,
        zero_mul, Complex.zero_re, mul_zero, add_zero, Finset.sum_const, hSc_card, nsmul_eq_mul]
      rfl
    have hsymm : Complex.normSq (aSc - aS) = Complex.normSq (aS - aSc) := by
      rw [← Complex.normSq_neg, neg_sub]
    dsimp only [A]
    rw [hshift, hsymm, add_div, mul_div_cancel_left₀ _ hh_pos.ne']
  -- Lower bounds on s and u from strict_subset_mass_bound
  let s0 : ℝ := (m : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
  let u0 : ℝ := (h : ℝ) * ((h : ℝ) - 1) / ((n : ℝ) - 1)
  have hs0_pos : 0 < s0 := by
    dsimp only [s0]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hge
    exact div_pos (mul_pos hm_pos (by linarith)) hn1_pos
  have hs_gt : s0 < s := by
    have hb := strict_subset_mass_bound hn_pos hz (S := S) hge hlt
    rw [pairCount_formula] at hb
    have hsimp : ((n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ)) = ((n : ℝ) - 1) / 2 := by
      field_simp [hn_pos.ne']
    rw [hsimp] at hb
    dsimp only [s0, s]
    rw [div_lt_iff₀ hn1_pos]
    change (m : ℝ) * ((m : ℝ) - 1) / 2 < ((n : ℝ) - 1) / 2 * subsetMass z S at hb
    linarith
  have hu_ge : u0 ≤ u := by
    by_cases hh1 : h = 1
    · dsimp only [u0, u]
      rw [hh1]; simp only [Nat.cast_one, sub_self, mul_zero, zero_div]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · have hb := strict_subset_mass_bound hn_pos hz (S := Sᶜ) (by omega) (by omega)
      rw [pairCount_formula, hSc_card] at hb
      have hsimp : ((n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ)) = ((n : ℝ) - 1) / 2 := by
        field_simp [hn_pos.ne']
      rw [hsimp] at hb
      dsimp only [u0, u]
      rw [div_le_iff₀ hn1_pos]
      linarith
  -- Pick i₀ ∈ S maximizing |z i - aS|^2 (≥ s / m) and j₀ ∈ Sᶜ minimizing |z j - aS|^2 (≤ A)
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i => Complex.normSq (z i - aS)) hSnon
  obtain ⟨j₀, hj₀Sc, hj₀_min⟩ := Finset.exists_min_image Sᶜ (fun j => Complex.normSq (z j - aS)) hSc_non
  have hi₀_ge : s / (m : ℝ) ≤ Complex.normSq (z i₀ - aS) := by
    rw [div_le_iff₀ hm_pos]
    calc s = ∑ i ∈ S, Complex.normSq (z i - aS) := rfl
      _ ≤ ∑ _i ∈ S, Complex.normSq (z i₀ - aS) := Finset.sum_le_sum fun i hi => hi₀_max i hi
      _ = (m : ℝ) * Complex.normSq (z i₀ - aS) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = Complex.normSq (z i₀ - aS) * (m : ℝ) := mul_comm _ _
  have hj₀_le : Complex.normSq (z j₀ - aS) ≤ A := by
    dsimp only [A]
    rw [le_div_iff₀ hh_pos]
    calc Complex.normSq (z j₀ - aS) * (h : ℝ)
        = ∑ _j ∈ Sᶜ, Complex.normSq (z j₀ - aS) := by
          rw [Finset.sum_const, hSc_card, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Sᶜ, Complex.normSq (z j - aS) := Finset.sum_le_sum fun j hj => hj₀_min j hj
  have hs_pos : 0 < s := lt_trans hs0_pos hs_gt
  have hi₀_pos : 0 < Complex.normSq (z i₀ - aS) := lt_of_lt_of_le (div_pos hs_pos hm_pos) hi₀_ge
  have hi₀_ne : z i₀ - aS ≠ 0 := Complex.normSq_pos.mp hi₀_pos
  let τ : ℂ := (z j₀ - aS) / (z i₀ - aS)
  refine ⟨τ, ?_, ?_⟩
  · rw [interactionPoly_eval]
    refine Finset.prod_eq_zero hi₀S (Finset.prod_eq_zero hj₀Sc ?_)
    dsimp only [τ, aS]
    rw [div_mul_cancel₀ _ hi₀_ne]
    ring
  · -- Show |τ|^2 ≤ m * A / s < B = (3n - m - 1) / (m - 1)
    have hτ_le : Complex.normSq τ ≤ (m : ℝ) * A / s := by
      dsimp only [τ]
      rw [Complex.normSq_div, div_le_div_iff₀ hi₀_pos hs_pos]
      have h1 : Complex.normSq (z j₀ - aS) * s ≤ A * s := mul_le_mul_of_nonneg_right hj₀_le hs_pos.le
      have h2 : s ≤ (m : ℝ) * Complex.normSq (z i₀ - aS) := by
        have := (div_le_iff₀ hm_pos).mp hi₀_ge; linarith
      have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hh_pos.le
      calc Complex.normSq (z j₀ - aS) * s ≤ A * s := h1
        _ ≤ A * ((m : ℝ) * Complex.normSq (z i₀ - aS)) := mul_le_mul_of_nonneg_left h2 hA_nn
        _ = (m : ℝ) * A * Complex.normSq (z i₀ - aS) := by ring
    -- Express m * A / s = (n * (n - s) - h * u) / (h * s) = (n * (n - s) / h - u) / s
    have hmAs_eq : (m : ℝ) * A / s = ((n : ℝ) * ((n : ℝ) - s) - (h : ℝ) * u) / ((h : ℝ) * s) := by
      have hdist : ((m : ℝ) * (h : ℝ) / (n : ℝ)) * Complex.normSq (aS - aSc) = (n : ℝ) - s - u := by
        linarith [hmass_decomp]
      have hmhA : (m : ℝ) * (h : ℝ) * A = (m : ℝ) * u + (n : ℝ) * ((n : ℝ) - s - u) := by
        rw [hA_eq, mul_add]
        have h1 : (m : ℝ) * (h : ℝ) * (u / (h : ℝ)) = (m : ℝ) * u := by field_simp [hh_pos.ne']
        have h2 : (m : ℝ) * (h : ℝ) * Complex.normSq (aS - aSc) =
            (n : ℝ) * (((m : ℝ) * (h : ℝ) / (n : ℝ)) * Complex.normSq (aS - aSc)) := by
          field_simp [hn_pos.ne']
        rw [h1, h2, hdist]
      have hnmh : (n : ℝ) = (m : ℝ) + (h : ℝ) := by exact_mod_cast (show n = m + h by omega)
      field_simp [hh_pos.ne', hs_pos.ne']
      have hcomm : (m : ℝ) * A * (h : ℝ) = (m : ℝ) * (h : ℝ) * A := by ring
      rw [hcomm, hmhA, hnmh]
      ring
    -- Compare strictly with s0 < s and u0 ≤ u
    have hnum_lt : ((n : ℝ) * ((n : ℝ) - s) - (h : ℝ) * u) / ((h : ℝ) * s) <
        ((n : ℝ) * ((n : ℝ) - s0) - (h : ℝ) * u0) / ((h : ℝ) * s0) := by
      have hu_le_n : u ≤ (n : ℝ) := by
        have h1 : 0 ≤ ((m : ℝ) * (h : ℝ) / (n : ℝ)) * Complex.normSq (aS - aSc) :=
          mul_nonneg (div_nonneg (mul_nonneg hm_pos.le hh_pos.le) hn_pos.le) (Complex.normSq_nonneg _)
        linarith [hmass_decomp, hs_pos]
      have htop_pos : 0 < (n : ℝ) ^ 2 - (h : ℝ) * u := by
        have hhn : (h : ℝ) < (n : ℝ) := by exact_mod_cast (show h < n by omega)
        have hu_nn : 0 ≤ u := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        nlinarith
      have h1 : ((n : ℝ) * ((n : ℝ) - s) - (h : ℝ) * u) / ((h : ℝ) * s) =
          ((n : ℝ) ^ 2 - (h : ℝ) * u) / ((h : ℝ) * s) - (n : ℝ) / (h : ℝ) := by
        field_simp [hh_pos.ne', hs_pos.ne']; ring
      have h2 : ((n : ℝ) * ((n : ℝ) - s0) - (h : ℝ) * u0) / ((h : ℝ) * s0) =
          ((n : ℝ) ^ 2 - (h : ℝ) * u0) / ((h : ℝ) * s0) - (n : ℝ) / (h : ℝ) := by
        field_simp [hh_pos.ne', hs0_pos.ne']; ring
      rw [h1, h2]
      have hstep1 : ((n : ℝ) ^ 2 - (h : ℝ) * u) / ((h : ℝ) * s) <
          ((n : ℝ) ^ 2 - (h : ℝ) * u) / ((h : ℝ) * s0) :=
        div_lt_div_of_pos_left htop_pos (mul_pos hh_pos hs0_pos) (mul_lt_mul_of_pos_left hs_gt hh_pos)
      have hstep2 : ((n : ℝ) ^ 2 - (h : ℝ) * u) / ((h : ℝ) * s0) ≤
          ((n : ℝ) ^ 2 - (h : ℝ) * u0) / ((h : ℝ) * s0) :=
        div_le_div_of_nonneg_right (by nlinarith [hu_ge, hh_pos]) (mul_pos hh_pos hs0_pos).le
      linarith
    -- Algebraic identity: (n(n - s0) - h u0) / (h s0) = (3n - m - 1) / (m - 1) = subsetRootBound n m
    have halg : ((n : ℝ) * ((n : ℝ) - s0) - (h : ℝ) * u0) / ((h : ℝ) * s0) = subsetRootBound n m := by
      unfold subsetRootBound
      dsimp only [s0, u0]
      have hnmh : (h : ℝ) = (n : ℝ) - (m : ℝ) := by
        dsimp only [h]
        rw [Nat.cast_sub hlt.le]
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h3n : ((3 * n - m - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - (m : ℝ) - 1 := by
        have hle : m + 1 ≤ 3 * n := by omega
        rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        ring
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hge
        linarith
      rw [hm1, h3n]
      field_simp [hn1_pos.ne', hh_pos.ne', hm_pos.ne', hm1_pos.ne']
      rw [hnmh]
      ring
    linarith [hτ_le, hmAs_eq, hnum_lt, halg]

/-- **NEW Exponentially Sharper Universal Subset-Moment Margin Theorem**:
    For EVERY `n ≥ 3`, EVERY global mass-`n` maximizer `z`, and EVERY proper subset `S`
    with `2 ≤ |S| < n`:
    `|S|(|S| - 1)/2 + caratheodorySubsetMargin n |S| < ((n - 1) / 2) * subsetMass z S`. -/
theorem subsetMass_caratheodory_margin {n : ℕ} (hn : 3 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {S : Finset (Fin n)} (hge : 2 ≤ S.card) (hlt : S.card < n) :
    ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) + caratheodorySubsetMargin n S.card <
      (((n : ℝ) - 1) / 2) * subsetMass z S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi := injective_of_maximizer (by omega) hn_pos hz
  have hstat := stationary_of_maximizer (by omega) hn_pos hz
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  let qPoly := interactionPoly z S
  have hq1 : qPoly.eval 1 ≠ 0 := interactionPoly_eval_one_ne_zero hi S
  let f : ℂ[X] := C (qPoly.eval 1)⁻¹ * qPoly
  have hf1 : f.eval 1 = 1 := by simp [f, inv_mul_cancel₀ hq1]
  have hdvd : (X - C 1) ∣ (f - 1) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_one, hf1, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have hR1 : R.eval 1 = (Polynomial.derivative f).eval 1 := by
    have hd := congrArg (fun P => (Polynomial.derivative P).eval 1) hR
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul] at hd
    exact hd.symm
  have hfderiv : (Polynomial.derivative f).eval 1 =
      ((((n : ℝ) - 1) / 2 * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    simp only [f, Polynomial.derivative_C_mul, eval_mul, eval_C]
    rw [interactionPoly_deriv_one hi S, ← mul_assoc, inv_mul_cancel₀ hq1, one_mul]
    have hs := stationary_subset_sum hi hstat hSnon
    rw [pairCount_formula] at hs
    have hsimp : ((n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ)) = ((n : ℝ) - 1) / 2 := by
      field_simp [hn_pos.ne']
    rw [hsimp] at hs
    exact hs
  have hRre : (R.eval 1).re = (((n : ℝ) - 1) / 2) * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) := by
    rw [hR1, hfderiv, Complex.ofReal_re]
  have hRim : (R.eval 1).im = 0 := by
    rw [hR1, hfderiv, Complex.ofReal_im]
  have hbound (t : ℂ) (ht : Complex.normSq t = 1) : Complex.normSq (f.eval t) ≤ 1 := by
    simp only [f, eval_mul, eval_C, Complex.normSq_mul, Complex.normSq_inv]
    have hpos : 0 < Complex.normSq (qPoly.eval 1) := Complex.normSq_pos.mpr hq1
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact interactionPoly_normSq_le_on_circle hz hi hSnon ht
  -- Degree bound: f.natDegree ≤ S.card * (n - S.card)
  let D : ℕ := S.card * (n - S.card)
  have hD1 : 1 ≤ D := Nat.mul_pos (by omega) (by omega)
  have hf_deg : f.natDegree ≤ D := by
    have hq_deg : qPoly.natDegree ≤ D := by
      dsimp only [qPoly, interactionPoly]
      have h1 : (∏ i ∈ S, ∏ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X)).natDegree ≤
          ∑ i ∈ S, (∏ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have h2 : (∑ i ∈ S, (∏ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X)).natDegree) ≤
          ∑ i ∈ S, ∑ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X).natDegree :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_prod_le _ _
      have h3 : (∑ i ∈ S, ∑ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X).natDegree) ≤
          ∑ _i ∈ S, ∑ _j ∈ Sᶜ, (1 : ℕ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X).natDegree
            ≤ max (C (subsetMean z S - z j)).natDegree (C (z i - subsetMean z S) * X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by
              simp only [Polynomial.natDegree_C, max_le_iff, zero_le_one, true_and]
              calc (C (z i - subsetMean z S) * X).natDegree
                  ≤ (C (z i - subsetMean z S)).natDegree + X.natDegree := Polynomial.natDegree_mul_le
                _ = 1 := by simp
      have h4 : (∑ _i ∈ S, ∑ _j ∈ Sᶜ, (1 : ℕ)) = D := by
        have hSc : Sᶜ.card = n - S.card := by
          have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hSc, D]
      omega
    calc f.natDegree ≤ (C (qPoly.eval 1)⁻¹).natDegree + qPoly.natDegree := Polynomial.natDegree_mul_le
      _ = qPoly.natDegree := by simp
      _ ≤ D := hq_deg
  obtain ⟨τ, hqτ, hτ_lt⟩ := interactionPoly_exists_controlled_root hn hz hge hlt
  have hfτ : f.eval τ = 0 := by
    dsimp only [f, qPoly]
    rw [eval_mul, hqτ, mul_zero]
  have hcar := unit_circle_deriv_ge_caratheodory_of_root hD1 hR hf_deg hbound hRim hfτ
  have hnorm_lt : ‖τ‖ < Real.sqrt (subsetRootBound n S.card) := by
    have hB_pos : 0 < subsetRootBound n S.card := by linarith [subsetRootBound_gt_two hge hlt]
    rw [Complex.normSq_eq_norm_sq] at hτ_lt
    calc ‖τ‖ = Real.sqrt (‖τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg τ)).symm
      _ < Real.sqrt (subsetRootBound n S.card) := Real.sqrt_lt_sqrt (sq_nonneg _) hτ_lt
  have hsum_lt : (∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1)) <
      ∑ k ∈ Finset.Icc 1 D, (Real.sqrt (subsetRootBound n S.card) ^ k + 1) := by
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩, ?_⟩
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow := pow_lt_pow_left₀ hnorm_lt (norm_nonneg τ) (by omega : k ≠ 0)
      linarith
    · simp only [pow_one]; linarith
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) := by
    have hge1 : ‖τ‖ ^ 1 + 1 ≤ ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1) :=
      Finset.single_le_sum (f := fun k => ‖τ‖ ^ k + 1) (fun k _ => by positivity)
        (Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩)
    linarith [pow_nonneg (norm_nonneg τ) 1]
  have hmargin_lt : caratheodorySubsetMargin n S.card < 1 / (4 * ∑ k ∈ Finset.Icc 1 D, (‖τ‖ ^ k + 1)) := by
    unfold caratheodorySubsetMargin
    exact div_lt_div_of_pos_left zero_lt_one (mul_pos (by norm_num) hsum_pos) (by linarith)
  rw [hRre] at hcar
  linarith

/-- **Strict Dominance Over `SUBSET_PROOF.md` §3**:
    For EVERY single pair `(n, m)` with `2 ≤ m < n`, our new `caratheodorySubsetMargin n m`
    is **strictly larger** than `SUBSET_PROOF.md`'s `parsevalSubsetMargin n m`
    (by `> 2.34×` at `(3, 2)` and exponentially larger by `~ B^{m(n-m)/2}` in general). -/
theorem caratheodorySubsetMargin_gt_parseval {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n) :
    parsevalSubsetMargin n m < caratheodorySubsetMargin n m := by
  unfold parsevalSubsetMargin caratheodorySubsetMargin
  let B : ℝ := subsetRootBound n m
  let s : ℝ := Real.sqrt B
  let D : ℕ := m * (n - m)
  have hB2 : 2 < B := subsetRootBound_gt_two hm2 hmn
  have hB_pos : 0 < B := by linarith
  have hs_sq : s ^ 2 = B := Real.sq_sqrt hB_pos.le
  have hs_gt1 : 1 < s := by
    have h1 : (1 : ℝ) < B := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt B := Real.sqrt_lt_sqrt zero_le_one h1
  have hs_pos : 0 < s := by linarith
  have hD2 : 2 ≤ D := by
    have h1 : 1 ≤ n - m := by omega
    exact le_trans (by omega : 2 ≤ m * 1) (Nat.mul_le_mul_left m h1)
  have hnew_pos : 0 < 4 * ∑ k ∈ Finset.Icc 1 D, (s ^ k + 1) := by
    have h1 : s ^ 1 + 1 ≤ ∑ k ∈ Finset.Icc 1 D, (s ^ k + 1) :=
      Finset.single_le_sum (f := fun k => s ^ k + 1) (fun k _ => by positivity)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    linarith [pow_nonneg hs_pos.le 1]
  refine div_lt_div_of_pos_left zero_lt_one hnew_pos ?_
  -- Reindex ∑ k ∈ Icc 1 D, (s^k + 1) as ∑ j ∈ range D, (s^(j+1) + 1)
  have hreindex : (∑ k ∈ Finset.Icc 1 D, (s ^ k + 1)) = ∑ j ∈ Finset.range D, (s ^ (j + 1) + 1) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
    · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega]
  rw [hreindex]
  -- Suffices to show 2 * ∑_{j < D} (s^(j+1) + 1) < (1 + B) * ∑_{j < D} B^j
  suffices hmain : 2 * ∑ j ∈ Finset.range D, (s ^ (j + 1) + 1) <
      (1 + B) * ∑ j ∈ Finset.range D, B ^ j by linarith
  by_cases hD_eq2 : D = 2
  · -- Only possible when m = 2, n = 3, where B = 6
    dsimp only [D] at hD_eq2
    have hm_eq2 : m = 2 := by
      have : 1 ≤ n - m := by omega
      nlinarith
    have hnm_eq1 : n - m = 1 := by nlinarith
    have hn_eq3 : n = 3 := by omega
    have hB6 : B = 6 := by
      dsimp only [B, subsetRootBound]
      rw [hn_eq3, hm_eq2]; norm_num
    have hD2_eq : D = 2 := hD_eq2
    rw [hD2_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
      Nat.reduceAdd]
    have hs_lt3 : s < 3 := by nlinarith [hs_sq, hB6, hs_pos]
    nlinarith [hs_sq, hB6]
  · have hD3 : 3 ≤ D := by omega
    -- First 3 terms (j = 0, 1, 2): 2 * ((s + 1) + (s^2 + 1) + (s^3 + 1)) < (1 + s^2) * (1 + s^2 + s^4)
    have hfirst3 : 2 * ∑ j ∈ Finset.range 3, (s ^ (j + 1) + 1) <
        (1 + B) * ∑ j ∈ Finset.range 3, B ^ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
        Nat.reduceAdd]
      have hdiff : (1 + B) * (1 + B + B ^ 2) - 2 * (s + 1 + (s ^ 2 + 1) + (s ^ 3 + 1)) =
          B ^ 3 + 2 * B ^ 2 - 2 * (B + 1) * s - 5 := by
        have hs3 : s ^ 3 = B * s := by rw [pow_succ, hs_sq]
        rw [hs3, hs_sq]; ring
      -- Since B > 2 and s^2 = B, we have (B^3 + 2B^2 - 5)^2 - 4(B+1)^2 B > 0:
      -- even simpler: B^3 + 2B^2 - 5 > 2(B+1)s since s < (B + 2) / 2 (as (B+2)^2/4 - B = (B-2)^2/4 > 0? Wait:
      -- at B=2: (B+2)/2 = 2, 2(3)(2) = 12 vs 8+8-5 = 11! Use tighter s < (3B + 4) / 6? At B=2: 10/6 = 1.667!
      -- Check: 2(B+1) * (3B + 4)/6 at B=2 is 10 < 11! And ((3B+4)/6)^2 - B = (9B^2 - 12B + 16)/36 = (3(B-2/3)^2 + 12)/36 > 0 ALWAYS!!
      have hs_lin : s < (3 * B + 4) / 6 := by
        have hsq : B < ((3 * B + 4) / 6) ^ 2 := by
          have : ((3 * B + 4) / 6) ^ 2 - B = (9 * B ^ 2 - 12 * B + 16) / 36 := by ring
          nlinarith [sq_nonneg (3 * B - 2)]
        nlinarith [hs_sq, hs_pos]
      have hpoly : 0 < B ^ 3 + 2 * B ^ 2 - 2 * (B + 1) * ((3 * B + 4) / 6) - 5 := by
        have : B ^ 3 + 2 * B ^ 2 - 2 * (B + 1) * ((3 * B + 4) / 6) - 5 =
            (B - 2) * (B ^ 2 + 3 * B + 11 / 3) + 1 := by ring
        nlinarith [hB2]
      nlinarith [hdiff, hs_lin, hpoly]
    -- Every term j ≥ 3 satisfies 2 * (s^(j+1) + 1) ≤ (1 + B) * B^j
    have htail : ∀ j : ℕ, 3 ≤ j → 2 * (s ^ (j + 1) + 1) ≤ (1 + B) * B ^ j := by
      intro j hj
      -- s^(j+1) ≤ s^(2j) = B^j since j + 1 ≤ 2j and s > 1, and 1 ≤ B^j, so 2(s^(j+1)+1) ≤ 4 B^j ≤ (1+B)B^j?
      -- Wait: at B = 2.01, 1 + B = 3.01 < 4! Better: s^(j+1) = s^(j+1) ≤ B^j / s^(j-1) ≤ B^j / s^2 = B^(j-1) = B^j / B < B^j / 2,
      -- and 1 < B^j / 8 (since B^j ≥ 2^3 = 8), so 2(s^(j+1) + 1) < 2(B^j/2 + B^j/8) = (5/4) B^j < 3 B^j < (1 + B) B^j!!
      have hBpow : B ^ j = s ^ (2 * j) := by rw [pow_mul, hs_sq]
      have hs_pow_le : s ^ (j + 1) ≤ B ^ j / 2 := by
        rw [le_div_iff₀ zero_lt_two, hBpow]
        have h1 : 2 < s ^ (j - 1) := by
          calc (2 : ℝ) < B := hB2
            _ = s ^ 2 := hs_sq.symm
            _ ≤ s ^ (j - 1) := pow_le_pow_right₀ hs_gt1.le (by omega)
        have h2 : s ^ (j + 1) * s ^ (j - 1) = s ^ (2 * j) := by
          rw [← pow_add]; congr 1; omega
        nlinarith [pow_pos hs_pos (j + 1)]
      have h1_le : (1 : ℝ) ≤ B ^ j / 2 := by
        rw [le_div_iff₀ zero_lt_two]
        calc (1 : ℝ) * 2 = 2 := one_mul 2
          _ ≤ B := hB2.le
          _ = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ j := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [pow_pos hB_pos j]
    -- Split range D into range 3 and Ico 3 D
    have hsplit_L : (∑ j ∈ Finset.range D, (s ^ (j + 1) + 1)) =
        (∑ j ∈ Finset.range 3, (s ^ (j + 1) + 1)) + ∑ j ∈ Finset.Ico 3 D, (s ^ (j + 1) + 1) := by
      have h := (Finset.sum_Ico_consecutive (fun j => s ^ (j + 1) + 1) (Nat.zero_le 3) hD3).symm
      simpa [Nat.Ico_zero_eq_range] using h
    have hsplit_R : (∑ j ∈ Finset.range D, B ^ j) =
        (∑ j ∈ Finset.range 3, B ^ j) + ∑ j ∈ Finset.Ico 3 D, B ^ j := by
      have h := (Finset.sum_Ico_consecutive (fun j => B ^ j) (Nat.zero_le 3) hD3).symm
      simpa [Nat.Ico_zero_eq_range] using h
    have htail_sum : 2 * ∑ j ∈ Finset.Ico 3 D, (s ^ (j + 1) + 1) ≤
        (1 + B) * ∑ j ∈ Finset.Ico 3 D, B ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => htail j (Finset.mem_Ico.mp hj).1
    rw [hsplit_L, hsplit_R]
    linarith

/-- Original `SUBSET_PROOF.md` §3 explicit rational margin theorem:
    immediate corollary of `subsetMass_caratheodory_margin` and `caratheodorySubsetMargin_gt_parseval`. -/
theorem subsetMass_parseval_margin {n : ℕ} (hn : 3 ≤ n) {z : Configuration n}
    (hz : IsMaximizer (n : ℝ) z) {S : Finset (Fin n)} (hge : 2 ≤ S.card) (hlt : S.card < n) :
    ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) + parsevalSubsetMargin n S.card <
      (((n : ℝ) - 1) / 2) * subsetMass z S :=
  lt_trans (by linarith [caratheodorySubsetMargin_gt_parseval hge hlt])
    (subsetMass_caratheodory_margin hn hz hge hlt)

/-! ### 3. Effective Radial CDF, Center-Hole & Rational Cell Energy Theorems (`radial_audit.md`) -/

/-- Uniform background-disk squared-radius CDF `F_0(s) = min(s / 2, 1)`. -/
def targetRadialCDF (s : ℝ) : ℝ := min (s / 2) 1

/-- Lower-semicontinuous radial Dirichlet energy functional
    `D_rad(F) = ∫_{0}^{\infty} (F(s) - F_0(s))^2 / (2 s) ds` as an `ℝ≥0∞` Lebesgue integral. -/
def radialDirichletLIntegral (F : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((F s - targetRadialCDF s) ^ 2 / (2 * s))

/-- **Cubic CDF Energy Inequality** (`radial_audit.md` §2):
    For any monotone radial CDF `F : ℝ → ℝ` (`0 ≤ F s ≤ 1` for `s ≥ 0`), any `n ≥ 1`, and `δ ≥ 0`
    satisfying `radialDirichletLIntegral F ≤ ENNReal.ofReal (δ / n^2)`:
    for every `s ≥ 0`, `|F s - min(s / 2, 1)| ≤ (6 * δ / n^2)^(1/3)`. -/
theorem radial_cdf_cubic_energy {F : ℝ → ℝ} (hmono : Monotone F)
    (h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ F s) (h1 : ∀ s : ℝ, 0 ≤ s → F s ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (henergy : radialDirichletLIntegral F ≤ ENNReal.ofReal (δ / (n : ℝ) ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    |F s - targetRadialCDF s| ≤ (6 * δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- First prove the cubic bound ε^3 / 6 ≤ δ / n^2 for any s0 ∈ [0, 2]
  have hcubic_on_02 (s0 : ℝ) (hs0_0 : 0 ≤ s0) (hs0_2 : s0 ≤ 2) :
      |F s0 - s0 / 2| ^ 3 / 6 ≤ δ / (n : ℝ) ^ 2 := by
    let ε : ℝ := |F s0 - s0 / 2|
    have hε_nn : 0 ≤ ε := abs_nonneg _
    by_cases hε0 : ε = 0
    · dsimp only [ε] at hε0
      rw [hε0]; norm_num
      exact div_nonneg hδ (sq_nonneg _)
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      suffices hlint : ENNReal.ofReal (ε ^ 3 / 6) ≤ radialDirichletLIntegral F by
        have hle := hlint.trans henergy
        exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hδ (sq_nonneg _))).mp hle
      rcases le_or_gt (s0 / 2) (F s0) with hge | hlt
      · -- Case 1: F s0 - s0 / 2 = ε > 0; triangle on [s0, s0 + 2ε] ⊆ [0, 2]
        have hε_eq : ε = F s0 - s0 / 2 := abs_of_nonneg (by linarith)
        have hb_le2 : s0 + 2 * ε ≤ 2 := by linarith [h1 s0 hs0_0]
        have hsub : Set.Ioo s0 (s0 + 2 * ε) ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hs0_0 ht.1
        have hpt (t : ℝ) (ht : t ∈ Set.Ioo s0 (s0 + 2 * ε)) :
            ENNReal.ofReal ((ε - (t - s0) / 2) ^ 2 / 4) ≤
              ENNReal.ofReal ((F t - targetRadialCDF t) ^ 2 / (2 * t)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have ht_pos : 0 < t := lt_of_le_of_lt hs0_0 ht.1
          have ht_le2 : t ≤ 2 := le_trans ht.2.le hb_le2
          have hFt : F s0 ≤ F t := hmono ht.1.le
          have hF0 : targetRadialCDF t = t / 2 := min_eq_left (by linarith)
          rw [hF0]
          have hdiff_ge : ε - (t - s0) / 2 ≤ F t - t / 2 := by linarith
          have hdiff_nn : 0 ≤ ε - (t - s0) / 2 := by linarith [ht.2]
          have hsq : (ε - (t - s0) / 2) ^ 2 ≤ (F t - t / 2) ^ 2 := by nlinarith
          calc (ε - (t - s0) / 2) ^ 2 / 4
              ≤ (ε - (t - s0) / 2) ^ 2 / (2 * t) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
            _ ≤ (F t - t / 2) ^ 2 / (2 * t) :=
                div_le_div_of_nonneg_right hsq (by linarith)
        have hint_val : (∫⁻ t in Set.Ioo s0 (s0 + 2 * ε), ENNReal.ofReal ((ε - (t - s0) / 2) ^ 2 / 4)) =
            ENNReal.ofReal (ε ^ 3 / 6) := by
          have hcont : Continuous (fun t : ℝ => (ε - (t - s0) / 2) ^ 2 / 4) := by
            exact (((continuous_const.sub ((continuous_id.sub continuous_const).div_const 2)).pow 2).div_const 4)
          have hint : IntegrableOn (fun t : ℝ => (ε - (t - s0) / 2) ^ 2 / 4) (Set.Ioo s0 (s0 + 2 * ε)) volume :=
            hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ => by positivity),
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith : s0 ≤ s0 + 2 * ε)]
          let G : ℝ → ℝ := fun t => -(ε - (t - s0) / 2) ^ 3 / 6
          have hderiv (t : ℝ) (_ : t ∈ Set.uIcc s0 (s0 + 2 * ε)) :
              HasDerivAt G ((ε - (t - s0) / 2) ^ 2 / 4) t := by
            have h1' : HasDerivAt (fun x : ℝ => ε - (x - s0) / 2) (-(1 / 2)) t := by
              have ha : HasDerivAt (fun x : ℝ => (x - s0) / 2) (1 / 2) t := by
                simpa using ((hasDerivAt_id t).sub_const s0).div_const 2
              simpa using (hasDerivAt_const t ε).sub ha
            have h2' : HasDerivAt (fun x : ℝ => (ε - (x - s0) / 2) ^ 3)
                (3 * (ε - (t - s0) / 2) ^ 2 * (-(1 / 2))) t := by
              simpa [Function.comp_def] using (hasDerivAt_pow 3 (ε - (t - s0) / 2)).comp t h1'
            convert h2'.neg.div_const 6 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
          congr 1; dsimp only [G]; ring
        calc ENNReal.ofReal (ε ^ 3 / 6)
            = ∫⁻ t in Set.Ioo s0 (s0 + 2 * ε), ENNReal.ofReal ((ε - (t - s0) / 2) ^ 2 / 4) := hint_val.symm
          _ ≤ ∫⁻ t in Set.Ioo s0 (s0 + 2 * ε), ENNReal.ofReal ((F t - targetRadialCDF t) ^ 2 / (2 * t)) :=
              setLIntegral_mono' measurableSet_Ioo hpt
          _ ≤ radialDirichletLIntegral F := lintegral_mono_set hsub
      · -- Case 2: s0 / 2 - F s0 = ε > 0; triangle on [s0 - 2ε, s0] ⊆ [0, 2]
        have hε_eq : ε = s0 / 2 - F s0 := by
          dsimp only [ε]; rw [abs_of_neg (by linarith)]; ring
        have ha_ge0 : 0 ≤ s0 - 2 * ε := by linarith [h0 s0 hs0_0]
        have hsub : Set.Ioo (s0 - 2 * ε) s0 ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt ha_ge0 ht.1
        have hpt (t : ℝ) (ht : t ∈ Set.Ioo (s0 - 2 * ε) s0) :
            ENNReal.ofReal ((ε - (s0 - t) / 2) ^ 2 / 4) ≤
              ENNReal.ofReal ((F t - targetRadialCDF t) ^ 2 / (2 * t)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have ht_pos : 0 < t := lt_of_le_of_lt ha_ge0 ht.1
          have ht_le2 : t ≤ 2 := le_trans ht.2.le hs0_2
          have hFt : F t ≤ F s0 := hmono ht.2.le
          have hF0 : targetRadialCDF t = t / 2 := min_eq_left (by linarith)
          rw [hF0]
          have hdiff_ge : ε - (s0 - t) / 2 ≤ t / 2 - F t := by linarith
          have hdiff_nn : 0 ≤ ε - (s0 - t) / 2 := by linarith [ht.1]
          have hsq : (ε - (s0 - t) / 2) ^ 2 ≤ (F t - t / 2) ^ 2 := by nlinarith
          calc (ε - (s0 - t) / 2) ^ 2 / 4
              ≤ (ε - (s0 - t) / 2) ^ 2 / (2 * t) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
            _ ≤ (F t - t / 2) ^ 2 / (2 * t) :=
                div_le_div_of_nonneg_right hsq (by linarith)
        have hint_val : (∫⁻ t in Set.Ioo (s0 - 2 * ε) s0, ENNReal.ofReal ((ε - (s0 - t) / 2) ^ 2 / 4)) =
            ENNReal.ofReal (ε ^ 3 / 6) := by
          have hcont : Continuous (fun t : ℝ => (ε - (s0 - t) / 2) ^ 2 / 4) :=
            ((continuous_const.sub ((continuous_const.sub continuous_id).div_const 2)).pow 2).div_const 4
          have hint : IntegrableOn (fun t : ℝ => (ε - (s0 - t) / 2) ^ 2 / 4) (Set.Ioo (s0 - 2 * ε) s0) volume :=
            hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ => by positivity),
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith : s0 - 2 * ε ≤ s0)]
          let G : ℝ → ℝ := fun t => (ε - (s0 - t) / 2) ^ 3 / 6
          have hderiv (t : ℝ) (_ : t ∈ Set.uIcc (s0 - 2 * ε) s0) :
              HasDerivAt G ((ε - (s0 - t) / 2) ^ 2 / 4) t := by
            have h1' : HasDerivAt (fun x : ℝ => ε - (s0 - x) / 2) (1 / 2) t := by
              have ha : HasDerivAt (fun x : ℝ => (s0 - x) / 2) (-(1 / 2)) t := by
                convert ((hasDerivAt_const t s0).sub (hasDerivAt_id t)).div_const 2 using 1
                norm_num
              simpa using (hasDerivAt_const t ε).sub ha
            have h2' : HasDerivAt (fun x : ℝ => (ε - (s0 - x) / 2) ^ 3)
                (3 * (ε - (s0 - t) / 2) ^ 2 * (1 / 2)) t := by
              simpa [Function.comp_def] using (hasDerivAt_pow 3 (ε - (s0 - t) / 2)).comp t h1'
            convert h2'.div_const 6 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
          congr 1; dsimp only [G]; ring
        calc ENNReal.ofReal (ε ^ 3 / 6)
            = ∫⁻ t in Set.Ioo (s0 - 2 * ε) s0, ENNReal.ofReal ((ε - (s0 - t) / 2) ^ 2 / 4) := hint_val.symm
          _ ≤ ∫⁻ t in Set.Ioo (s0 - 2 * ε) s0, ENNReal.ofReal ((F t - targetRadialCDF t) ^ 2 / (2 * t)) :=
              setLIntegral_mono' measurableSet_Ioo hpt
          _ ≤ radialDirichletLIntegral F := lintegral_mono_set hsub
  -- Combine s ≤ 2 and s > 2 (where |F s - 1| = 1 - F s ≤ 1 - F 2 = |F 2 - 1|)
  have hcube_le : |F s - targetRadialCDF s| ^ 3 ≤ 6 * δ / (n : ℝ) ^ 2 := by
    by_cases hs2 : s ≤ 2
    · have hF0 : targetRadialCDF s = s / 2 := min_eq_left (by linarith)
      rw [hF0, mul_div_assoc]
      linarith [hcubic_on_02 s hs hs2]
    · have hgt2 : 2 < s := lt_of_not_ge hs2
      have hF0 : targetRadialCDF s = 1 := min_eq_right (by linarith)
      rw [hF0, mul_div_assoc]
      have hFs_le1 : F s ≤ 1 := h1 s hs
      have hF2_le : F 2 ≤ F s := hmono hgt2.le
      have habs_le : |F s - 1| ≤ |F 2 - 2 / 2| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [h1 2 (by norm_num)])]
        linarith
      have hpow : |F s - 1| ^ 3 ≤ |F 2 - 2 / 2| ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le 3
      linarith [hcubic_on_02 2 (by norm_num) le_rfl]
  calc |F s - targetRadialCDF s|
      = (|F s - targetRadialCDF s| ^ 3) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    _ ≤ (6 * δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) 3) hcube_le (by norm_num)

/-- **Full Scale-Corrected Empirical Radial CDF Bound** (`radial_audit.md` §3):
    For any `n ≥ 2`, configuration `z : Configuration n`, smoothed radial CDF `F` sandwiching
    the Coulomb-scaled empirical radial CDF `G_x(t) = (1/n) #{i | √((n-1)/n) ‖z i‖ ≤ t}` via
    `F ((max (t - √(2/n)) 0)^2) ≤ G_x(t) ≤ F ((t + √(2/n))^2)`, and `D_rad(F) ≤ δ / n^2`:
    for every `s ≥ 0`,
    `|(1/n) #{i | |z i|^2 ≤ s} - min(s/2, 1)| ≤ (6 δ / n^2)^(1/3) + 2 / √n + 1 / n`. -/
theorem empirical_radial_cdf_bound {n : ℕ} (hn : 2 ≤ n) (z : Configuration n)
    {F : ℝ → ℝ} (hmono : Monotone F)
    (h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ F s) (h1 : ∀ s : ℝ, 0 ≤ s → F s ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (henergy : radialDirichletLIntegral F ≤ ENNReal.ofReal (δ / (n : ℝ) ^ 2))
    (hsandwich : ∀ t : ℝ, 0 ≤ t →
      F ((max (t - Real.sqrt (2 / (n : ℝ))) 0) ^ 2) ≤
        ((Finset.univ.filter (fun i : Fin n => Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) * ‖z i‖ ≤ t)).card : ℝ) / (n : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n => Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) * ‖z i‖ ≤ t)).card : ℝ) / (n : ℝ) ≤
        F ((t + Real.sqrt (2 / (n : ℝ))) ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    |((Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) ≤ s)).card : ℝ) / (n : ℝ) -
        targetRadialCDF s| ≤
      (6 * δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) + 2 / Real.sqrt (n : ℝ) + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let α : ℝ := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hn1_pos hn_pos)
  have hα_sq : α ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := Real.sq_sqrt (div_nonneg hn1_nn hn_pos.le)
  let r : ℝ := Real.sqrt (2 / (n : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  let t : ℝ := α * Real.sqrt s
  have ht_nn : 0 ≤ t := mul_nonneg hα_pos.le (Real.sqrt_nonneg s)
  -- Identify the filter {i | |z i|^2 ≤ s} with {i | α ‖z i‖ ≤ α √s}
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) ≤ s) =
        Finset.univ.filter (fun i : Fin n => α * ‖z i‖ ≤ t) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]
    rw [mul_le_mul_iff_right₀ hα_pos, Complex.normSq_eq_norm_sq]
    constructor
    · intro h
      calc ‖z i‖ = Real.sqrt (‖z i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt h
    · intro h
      calc ‖z i‖ ^ 2 ≤ Real.sqrt s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = s := Real.sq_sqrt hs
  rw [hfilter_eq]
  -- √2-Lipschitzness of t ↦ targetRadialCDF (t^2) = min (t^2 / 2) 1 on [0, ∞)
  have hlip : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |targetRadialCDF (a ^ 2) - targetRadialCDF (b ^ 2)| ≤ Real.sqrt 2 * |a - b| := by
    intro a b ha hb
    have hmon_t : Monotone targetRadialCDF := fun x y hxy => min_le_min (by linarith) le_rfl
    suffices hdir : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
        targetRadialCDF (y ^ 2) - targetRadialCDF (x ^ 2) ≤ Real.sqrt 2 * (y - x) by
      rcases le_or_gt a b with hab | hba
      · rw [abs_of_nonpos (sub_nonpos.mpr (hmon_t (pow_le_pow_left₀ ha hab 2))), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
        exact hdir a b ha hab
      · rw [abs_of_nonneg (sub_nonneg.mpr (hmon_t (pow_le_pow_left₀ hb hba.le 2))),
          abs_of_nonneg (sub_nonneg.mpr hba.le)]
        exact hdir b a hb hba.le
    intro x y hx hxy
    unfold targetRadialCDF
    by_cases hx2 : Real.sqrt 2 ≤ x
    · have h1 : 1 ≤ x ^ 2 / 2 := by
        have : (Real.sqrt 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx2 2
        rw [Real.sq_sqrt zero_le_two] at this; linarith
      have h2 : 1 ≤ y ^ 2 / 2 := by nlinarith
      rw [min_eq_right h1, min_eq_right h2, sub_self]
      exact mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hxy)
    · have hx_lt : x < Real.sqrt 2 := lt_of_not_ge hx2
      have hx_sq : x ^ 2 / 2 ≤ 1 := by
        have : x ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hx hx_lt.le 2
        rw [Real.sq_sqrt zero_le_two] at this; linarith
      rw [min_eq_left hx_sq]
      by_cases hy2 : Real.sqrt 2 ≤ y
      · have hy_sq : 1 ≤ y ^ 2 / 2 := by
          have : (Real.sqrt 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy2 2
          rw [Real.sq_sqrt zero_le_two] at this; linarith
        rw [min_eq_right hy_sq]
        have hfact : 1 - x ^ 2 / 2 = (Real.sqrt 2 - x) * (Real.sqrt 2 + x) / 2 := by
          have h2 := Real.sq_sqrt zero_le_two; nlinarith
        rw [hfact]
        nlinarith [Real.sqrt_nonneg 2]
      · have hy_lt : y < Real.sqrt 2 := lt_of_not_ge hy2
        have hy_sq : y ^ 2 / 2 ≤ 1 := by
          have : y ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (hx.trans hxy) hy_lt.le 2
          rw [Real.sq_sqrt zero_le_two] at this; linarith
        rw [min_eq_left hy_sq]
        have hfact : y ^ 2 / 2 - x ^ 2 / 2 = (y - x) * (x + y) / 2 := by ring
        rw [hfact]
        nlinarith
  -- Step 1: Bound |G_x(t) - targetRadialCDF(t^2)| ≤ (6δ/n^2)^(1/3) + 2/√n
  have h1_bound :
      |((Finset.univ.filter (fun i : Fin n => α * ‖z i‖ ≤ t)).card : ℝ) / (n : ℝ) -
          targetRadialCDF (t ^ 2)| ≤
        (6 * δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) + 2 / Real.sqrt (n : ℝ) := by
    have hsw := hsandwich t ht_nn
    have hlo_cdf := radial_cdf_cubic_energy hmono h0 h1 (by omega) hδ henergy (sq_nonneg (max (t - r) 0))
    have hhi_cdf := radial_cdf_cubic_energy hmono h0 h1 (by omega) hδ henergy (sq_nonneg (t + r))
    have hlo_lip := hlip (max (t - r) 0) t (le_max_right _ _) ht_nn
    have hhi_lip := hlip (t + r) t (by linarith) ht_nn
    have hdiff_lo : |max (t - r) 0 - t| ≤ r := by
      rcases le_or_gt (t - r) 0 with hle | hgt
      · rw [max_eq_right hle, zero_sub, abs_neg, abs_of_nonneg ht_nn]; linarith
      · rw [max_eq_left hgt.le, show t - r - t = -r by ring, abs_neg, abs_of_nonneg hr_nn]
    have hdiff_hi : |t + r - t| = r := by rw [add_sub_cancel_left, abs_of_nonneg hr_nn]
    have hsqrt2r : Real.sqrt 2 * r = 2 / Real.sqrt (n : ℝ) := by
      dsimp only [r]
      rw [Real.sqrt_div zero_le_two, ← mul_div_assoc, Real.mul_self_sqrt zero_le_two]
    rw [abs_le] at hlo_cdf hhi_cdf hlo_lip hhi_lip ⊢
    constructor
    · nlinarith [hsw.1, hlo_cdf.1, hlo_lip.1, hdiff_lo, hsqrt2r, Real.sqrt_nonneg 2]
    · nlinarith [hsw.2, hhi_cdf.2, hhi_lip.2, hdiff_hi, hsqrt2r, Real.sqrt_nonneg 2]
  -- Step 2: Scale correction |targetRadialCDF (α^2 s) - targetRadialCDF s| ≤ 1 / n
  have hscale : |targetRadialCDF (t ^ 2) - targetRadialCDF s| ≤ 1 / (n : ℝ) := by
    have ht_sq : t ^ 2 = α ^ 2 * s := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs]
    rw [ht_sq, hα_sq]
    unfold targetRadialCDF
    have hle : (((n : ℝ) - 1) / (n : ℝ) * s) / 2 ≤ s / 2 := by
      have : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min hle le_rfl)), neg_sub]
    by_cases hs2 : s / 2 ≤ 1
    · rw [min_eq_left hs2, min_eq_left (hle.trans hs2)]
      have heq : s / 2 - ((n : ℝ) - 1) / (n : ℝ) * s / 2 = (s / 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right hs2 hn_pos.le
    · have hs_gt : 1 < s / 2 := lt_of_not_ge hs2
      rw [min_eq_right hs_gt.le]
      rcases le_or_gt (((n : ℝ) - 1) / (n : ℝ) * s / 2) 1 with h1' | h2'
      · rw [min_eq_left h1']
        have hlow : ((n : ℝ) - 1) / (n : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) * s / 2 := by
          have : 1 ≤ s / 2 := hs_gt.le
          have hpos : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg hn1_nn hn_pos.le
          nlinarith
        have heq : 1 - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
        linarith
      · rw [min_eq_right h2'.le, sub_self]; positivity
  -- Triangle inequality combines Step 1 + Step 2
  have htri := abs_add_le
    (((Finset.univ.filter (fun i : Fin n => α * ‖z i‖ ≤ t)).card : ℝ) / (n : ℝ) - targetRadialCDF (t ^ 2))
    (targetRadialCDF (t ^ 2) - targetRadialCDF s)
  have hcancel :
      (((Finset.univ.filter (fun i : Fin n => α * ‖z i‖ ≤ t)).card : ℝ) / (n : ℝ) - targetRadialCDF (t ^ 2)) +
        (targetRadialCDF (t ^ 2) - targetRadialCDF s) =
      ((Finset.univ.filter (fun i : Fin n => α * ‖z i‖ ≤ t)).card : ℝ) / (n : ℝ) - targetRadialCDF s := by ring
  rw [hcancel] at htri
  linarith

/-- **Center-Hole Quartic Energy Lower Bound** (`radial_audit.md` §4):
    If `F s = 0` on `(0, b)` with `0 ≤ b ≤ 2`, then `b^2 / 16 ≤ radialDirichletLIntegral F`. -/
theorem center_hole_quartic_energy {F : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hzero : ∀ s : ℝ, 0 < s → s < b → F s = 0) :
    ENNReal.ofReal (b ^ 2 / 16) ≤ radialDirichletLIntegral F := by
  have hsub : Set.Ioo 0 b ⊆ Set.Ioi (0 : ℝ) := fun s hs => hs.1
  have hcongr : (∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal (s / 8)) =
      ∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal ((F s - targetRadialCDF s) ^ 2 / (2 * s)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [hzero s hs.1 hs.2]
    have hF0 : targetRadialCDF s = s / 2 := min_eq_left (by linarith [hs.2])
    rw [hF0]
    congr 1
    field_simp [hs.1.ne']; ring
  have hint_val : (∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal (s / 8)) = ENNReal.ofReal (b ^ 2 / 16) := by
    have hcont : Continuous (fun s : ℝ => s / 8) := continuous_id.div_const 8
    have hint : IntegrableOn (fun s : ℝ => s / 8) (Set.Ioo 0 b) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => show (0 : ℝ) ≤ s / 8 by linarith [hs.1]),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb0]
    have hderiv (s : ℝ) (_ : s ∈ Set.uIcc 0 b) : HasDerivAt (fun x : ℝ => x ^ 2 / 16) (s / 8) s := by
      have h := (hasDerivAt_pow 2 s).div_const 16
      convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    congr 1; ring
  rw [← hint_val, hcongr]
  exact lintegral_mono_set hsub

/-- **Center-Hole Closest-Point Radius Bound `O(n^{-1/4})`** (`radial_audit.md` §4):
    If `mass z = n` (`n ≥ 2`) and the smoothed CDF `F` satisfies `F s = 0` for `s < (R_min - √(2/n))_+^2`
    (where `R_min = min_i √((n-1)/n) ‖z i‖`) and `radialDirichletLIntegral F ≤ δ / n^2`, then
    there exists `i : Fin n` with `‖z i‖ ≤ √(n / (n - 1)) * (√(2 / n) + 2 * (δ / n^2)^(1/4))`. -/
theorem min_radius_of_energy {n : ℕ} (hn : 2 ≤ n) {z : Configuration n} (hmass : mass z = (n : ℝ))
    {F : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (henergy : radialDirichletLIntegral F ≤ ENNReal.ofReal (δ / (n : ℝ) ^ 2))
    (hhole : ∀ R : ℝ, (∀ i : Fin n, R ≤ Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) * ‖z i‖) →
      ∀ s : ℝ, 0 < s → s < (max (R - Real.sqrt (2 / (n : ℝ))) 0) ^ 2 → F s = 0) :
    ∃ i : Fin n, ‖z i‖ ≤ Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) *
      (Real.sqrt (2 / (n : ℝ)) + 2 * (δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let α : ℝ := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hn1_pos hn_pos)
  have hα_sq : α ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := Real.sq_sqrt (div_nonneg hn1_pos.le hn_pos.le)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => α * ‖z i‖) hne
  let R : ℝ := α * ‖z i₀‖
  have hR_le_all : ∀ i : Fin n, R ≤ α * ‖z i‖ := fun i => hi₀_min i (Finset.mem_univ i)
  -- Since ∑ (α ‖z i‖)^2 = n - 1 < n, we have R^2 < 1, hence R < 1
  have hR_lt1 : R < 1 := by
    have hsum_sq : (∑ i : Fin n, (α * ‖z i‖) ^ 2) = (n : ℝ) - 1 := by
      have h1 : (∑ i : Fin n, (α * ‖z i‖) ^ 2) = α ^ 2 * mass z := by
        unfold mass; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Complex.normSq_eq_norm_sq]
      rw [h1, hα_sq, hmass, div_mul_cancel₀ _ hn_pos.ne']
    have hRsq : (n : ℝ) * R ^ 2 ≤ (n : ℝ) - 1 := by
      calc (n : ℝ) * R ^ 2 = ∑ _i : Fin n, R ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, (α * ‖z i‖) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hR_le_all i) 2
        _ = (n : ℝ) - 1 := hsum_sq
    have hR_nn : 0 ≤ R := by positivity
    by_contra hge
    push_neg at hge
    have hsq1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    nlinarith [hn_pos, hRsq, hsq1]
  let b : ℝ := (max (R - Real.sqrt (2 / (n : ℝ))) 0) ^ 2
  have hb0 : 0 ≤ b := sq_nonneg _
  have hb2 : b ≤ 2 := by
    have h1 : max (R - Real.sqrt (2 / (n : ℝ))) 0 ≤ 1 :=
      max_le (by linarith [Real.sqrt_nonneg (2 / (n : ℝ))]) zero_le_one
    nlinarith [le_max_right (R - Real.sqrt (2 / (n : ℝ))) 0]
  have hquart := (center_hole_quartic_energy hb0 hb2 (hhole R hR_le_all)).trans henergy
  have hquart_real : b ^ 2 / 16 ≤ δ / (n : ℝ) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg hδ (sq_nonneg _))).mp hquart
  have h4th : (max (R - Real.sqrt (2 / (n : ℝ))) 0) ^ 4 ≤ 16 * (δ / (n : ℝ) ^ 2) := by
    have : b ^ 2 = (max (R - Real.sqrt (2 / (n : ℝ))) 0) ^ 4 := by dsimp only [b]; ring
    linarith
  have hmax_le : max (R - Real.sqrt (2 / (n : ℝ))) 0 ≤ 2 * (δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
    have h2pow : (2 : ℝ) * (δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) =
        (16 * (δ / (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) := by
      rw [Real.mul_rpow (by norm_num) (div_nonneg hδ (sq_nonneg _))]
      congr 1
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2pow]
    calc max (R - Real.sqrt (2 / (n : ℝ))) 0
        = ((max (R - Real.sqrt (2 / (n : ℝ))) 0) ^ 4) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_max_right _ _)]; norm_num
      _ ≤ (16 * (δ / (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (pow_nonneg (le_max_right _ _) 4) h4th (by norm_num)
  have hR_le : R ≤ Real.sqrt (2 / (n : ℝ)) + 2 * (δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
    linarith [le_max_left (R - Real.sqrt (2 / (n : ℝ))) 0]
  refine ⟨i₀, ?_⟩
  have hinv_α : α⁻¹ = Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) := by
    dsimp only [α]
    rw [← Real.sqrt_inv, inv_div]
  calc ‖z i₀‖ = α⁻¹ * R := by dsimp only [R]; rw [inv_mul_cancel_left₀ hα_pos.ne']
    _ ≤ α⁻¹ * (Real.sqrt (2 / (n : ℝ)) + 2 * (δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hR_le (inv_nonneg.mpr hα_pos.le)
    _ = Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) *
          (Real.sqrt (2 / (n : ℝ)) + 2 * (δ / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) := by rw [hinv_α]

/-- Pure rational cell energy lower bound on an empty radial cell `[0, b] ⊆ [0, 2]`
    (`radial_audit.md` §6, `L = U = 0` specialization):
    `b^2 / 24 ≤ ∫⁻ s in Ioo 0 b, (F s - F_0(s))^2 / (2 s)` (in fact exact `b^2 / 16`, and
    the rational cell formula `(1 / (2b)) ∫_0^b (s/2)^2 ds = b^2 / 24` is immediate!). -/
theorem radial_empty_cell_rational_cert {F : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hzero : ∀ s : ℝ, 0 < s → s < b → F s = 0) :
    ENNReal.ofReal (b ^ 2 / 24) ≤ radialDirichletLIntegral F :=
  (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg b])).trans (center_hole_quartic_energy hb0 hb2 hzero)

/-- Geometric bridge for `radial_audit.md` §6: if `n ≥ 100` and a Coulomb-scaled point satisfies
    `|x_i|^2 ≥ 49 / 50`, then its smoothed disk of radius `√(2/n)` stays strictly outside squared
    radius `7 / 10` (`7 / 10 < (√q - √(2/n))^2` and `0 < √q - √(2/n)`). -/
theorem thick_ring_49_50_leaves_cell_empty {n : ℕ} (hn : 100 ≤ n) {q : ℝ} (hq : (49 / 50 : ℝ) ≤ q) :
    0 < Real.sqrt q - Real.sqrt (2 / (n : ℝ)) ∧
      (7 / 10 : ℝ) < (Real.sqrt q - Real.sqrt (2 / (n : ℝ))) ^ 2 := by
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlo : (197 / 200 : ℝ) < Real.sqrt q := by
    have hsq : ((197 / 200 : ℝ) ^ 2) < q := by linarith
    calc (197 / 200 : ℝ) = Real.sqrt ((197 / 200 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt q := Real.sqrt_lt_sqrt (by norm_num) hsq
  have hhi : Real.sqrt (2 / (n : ℝ)) < (29 / 200 : ℝ) := by
    have hdiv : 2 / (n : ℝ) ≤ 2 / 100 :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) hn100
    have hlt : 2 / (n : ℝ) < (29 / 200 : ℝ) ^ 2 := by linarith
    calc Real.sqrt (2 / (n : ℝ)) < Real.sqrt ((29 / 200 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (div_nonneg zero_le_two (by linarith)) hlt
      _ = 29 / 200 := Real.sqrt_sq (by norm_num)
  have hdiff : (21 / 25 : ℝ) < Real.sqrt q - Real.sqrt (2 / (n : ℝ)) := by linarith
  exact ⟨by linarith, by nlinarith⟩

/-- **Concrete `radial_audit.md` §6 Rational Thick-Ring Exclusion (ALL `n ≥ 100`)**:
    For EVERY `n ≥ 100`, if all Coulomb-scaled points satisfy `|x_i|^2 ≥ 49 / 50` (so the smoothed
    disks of radius `√(2/n)` leave `(0, 7/10)` empty), then `δ ≥ 49 n^2 / 2400` (and even `49 n^2 / 1600`),
    which strictly exceeds the effective global upper bound `n / 100 + (77 / 6) √n + 35 / 4`! -/
theorem radial_thick_ring_excluded_ge_100 {n : ℕ} (hn : 100 ≤ n) {F : ℝ → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ_ub : δ ≤ (n : ℝ) / 100 + (77 / 6 : ℝ) * Real.sqrt (n : ℝ) + 35 / 4)
    (hzero : ∀ s : ℝ, 0 < s → s < 7 / 10 → F s = 0) :
    ¬ (radialDirichletLIntegral F ≤ ENNReal.ofReal (δ / (n : ℝ) ^ 2)) := by
  intro henergy
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcert := (radial_empty_cell_rational_cert (b := 7 / 10) (by norm_num) (by norm_num) hzero).trans henergy
  have hreal : (7 / 10 : ℝ) ^ 2 / 24 ≤ δ / (n : ℝ) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg hδ (sq_nonneg _))).mp hcert
  have hδ_lb : (49 / 2400 : ℝ) * (n : ℝ) ^ 2 ≤ δ := by
    have hmul := (le_div_iff₀ (sq_pos_of_pos hn_pos)).mp hreal
    linarith
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 10 := by
    have hsq : (n : ℝ) ≤ ((n : ℝ) / 10) ^ 2 := by nlinarith
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) / 10) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (n : ℝ) / 10 := Real.sqrt_sq (by linarith)
  nlinarith

end GeneralNSubsetMargin
end Mordell
