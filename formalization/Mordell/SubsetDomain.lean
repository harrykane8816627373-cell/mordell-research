import Mordell.Variational
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Strict proper subset moment bounds, minimum separation, and radius ceilings for global maximizers. -/

open scoped BigOperators ComplexConjugate
open Polynomial

noncomputable section

namespace Mordell

/-! ### Elementary Parseval boundary identity on the unit circle -/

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

private lemma poly_eval_eq_sum_range (P : ℂ[X]) {N : ℕ} (hN : P.natDegree < N) (t : ℂ) :
    P.eval t = ∑ j ∈ Finset.range N, P.coeff j * t ^ j := by
  rw [Polynomial.eval_eq_sum_range' hN]

private lemma sum_normSq_poly_roots (R : ℂ[X]) {N : ℕ} (hN : R.natDegree < N) :
    (∑ m : Fin N, Complex.normSq (R.eval (Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)))) =
      (N : ℝ) * ∑ j ∈ Finset.range N, Complex.normSq (R.coeff j) := by
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have ht (m : Fin N) : t m * conj (t m) = 1 := by
    rw [Complex.mul_conj, normSq_exp_mul_I, Complex.ofReal_one]
  have hpow (m : Fin N) (j k : ℕ) :
      t m ^ j * conj (t m ^ k) =
        if k ≤ j then t m ^ (j - k) else conj (t m ^ (k - j)) := by
    split_ifs with hkj
    · have hje : j = (j - k) + k := (Nat.sub_add_cancel hkj).symm
      conv_lhs => rw [hje]
      rw [pow_add, map_pow, mul_assoc, ← mul_pow, ht m, one_pow, mul_one]
    · have hjk : j ≤ k := Nat.le_of_not_ge hkj
      have hke : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
      conv_lhs => rw [hke]
      rw [pow_add, map_mul, map_pow, map_pow, ← mul_assoc, mul_comm (t m ^ j), mul_assoc,
        ← mul_pow, ht m, one_pow, mul_one, ← map_pow]
  have hcross (j k : ℕ) (hj : j ∈ Finset.range N) (hk : k ∈ Finset.range N) (hjk : j ≠ k) :
      (∑ m : Fin N, t m ^ j * conj (t m ^ k)) = 0 := by
    have hj' : j < N := Finset.mem_range.mp hj
    have hk' : k < N := Finset.mem_range.mp hk
    simp_rw [hpow]
    by_cases h : k ≤ j
    · simp only [if_pos h]
      exact sum_shiftedRoot_pow_eq_zero (by omega) (by omega)
    · simp only [if_neg h, ← map_sum]
      rw [sum_shiftedRoot_pow_eq_zero (by omega) (by omega), map_zero]
  have hcomplex :
      (∑ m : Fin N, R.eval (t m) * conj (R.eval (t m))) =
        (N : ℂ) * ∑ j ∈ Finset.range N, (Complex.normSq (R.coeff j) : ℂ) := by
    have hexpand (m : Fin N) :
        R.eval (t m) * conj (R.eval (t m)) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            R.coeff j * conj (R.coeff k) * (t m ^ j * conj (t m ^ k)) := by
      rw [poly_eval_eq_sum_range R hN, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ Finset.range N, ∑ m : Fin N, ∑ k ∈ Finset.range N,
          R.coeff j * conj (R.coeff k) * (t m ^ j * conj (t m ^ k)))
        = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            R.coeff j * conj (R.coeff k) * (∑ m : Fin N, t m ^ j * conj (t m ^ k)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range N, (N : ℂ) * (Complex.normSq (R.coeff j) : ℂ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_eq_single j]
          · have h1 (m : Fin N) : t m ^ j * conj (t m ^ j) = 1 := by
              rw [hpow, if_pos le_rfl, Nat.sub_self, pow_zero]
            simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, Complex.mul_conj]
            ring
          · intro k hk hkj
            rw [hcross j k hj hk hkj.symm, mul_zero]
          · intro hj'; exact (hj' hj).elim
      _ = _ := by rw [← Finset.mul_sum]
  have hre := congrArg Complex.re hcomplex
  have hsum_re : (∑ m : Fin N, R.eval (t m) * conj (R.eval (t m))).re =
      ∑ m : Fin N, Complex.normSq (R.eval (t m)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [hsum_re] at hre
  rw [hre]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma sum_mul_poly_roots_eq_zero (S : ℂ[X]) {N : ℕ} (hN : S.natDegree + 1 < N) :
    (∑ m : Fin N,
      Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I) *
        S.eval (Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I))) = 0 := by
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hdeg : S.natDegree < N - 1 := by omega
  have hexp (m : Fin N) :
      t m * S.eval (t m) = ∑ j ∈ Finset.range (N - 1), S.coeff j * t m ^ (j + 1) := by
    rw [poly_eval_eq_sum_range S hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring
  change (∑ m : Fin N, t m * S.eval (t m)) = 0
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < N - 1 := Finset.mem_range.mp hj
  rw [← Finset.mul_sum, sum_shiftedRoot_pow_eq_zero (Nat.succ_pos j) (by omega), mul_zero]

private lemma unit_circle_pointwise_identity {f R S : ℂ[X]} {t : ℂ}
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

/-- Elementary Parseval boundary inequality for a polynomial bounded by `1` on the unit circle. -/
theorem unit_circle_parseval_bound {f R : ℂ[X]}
    (hf : f - 1 = (X - C 1) * R)
    (hbound : ∀ t : ℂ, Complex.normSq t = 1 → Complex.normSq (f.eval t) ≤ 1)
    (hderiv_im : (R.eval 1).im = 0) :
    (∑ j ∈ Finset.range (R.natDegree + 1), Complex.normSq (R.coeff j)) ≤ (R.eval 1).re := by
  have hdvd : (X - C 1) ∣ (R - C (R.eval 1)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_C, sub_self]
  obtain ⟨S, hS⟩ := hdvd
  let N := R.natDegree + 2
  have hNpos : 0 < N := by omega
  have hRN : R.natDegree < N := by omega
  have hSN : S.natDegree + 1 < N := by
    by_cases hS0 : S = 0
    · simp [hS0, N]
    · have hX : (X - C (1 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      have hprod : ((X - C (1 : ℂ)) * S).natDegree = 1 + S.natDegree := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hS0, hX]
      have hle : (R - C (R.eval 1)).natDegree ≤ R.natDegree := by
        calc
          (R - C (R.eval 1)).natDegree ≤ max R.natDegree (C (R.eval 1)).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ = R.natDegree := by simp
      rw [hS, hprod] at hle
      omega
  let t (m : Fin N) : ℂ := Complex.exp ((((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hpt (m : Fin N) : Complex.normSq (R.eval (t m)) ≤ (R.eval 1).re + 2 * (t m * S.eval (t m)).re := by
    have htm : Complex.normSq (t m) = 1 := normSq_exp_mul_I _
    have hne : t m ≠ 1 := shiftedRoot_ne_one hNpos m
    have h1t : 0 < Complex.normSq (1 - t m) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hid := unit_circle_pointwise_identity hf hS hderiv_im htm
    have hfe : 1 - f.eval (t m) = (1 - t m) * R.eval (t m) := by
      have h := congrArg (Polynomial.eval (t m)) hf
      simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one] at h
      linear_combination -h
    have hsplit : Complex.normSq (1 - f.eval (t m)) + (1 - Complex.normSq (f.eval (t m))) =
        2 * (1 - f.eval (t m)).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    have hle1 : Complex.normSq (1 - f.eval (t m)) ≤ 2 * (1 - f.eval (t m)).re := by
      linarith [hbound (t m) htm]
    rw [hid, hfe, Complex.normSq_mul] at hle1
    exact le_of_mul_le_mul_left hle1 h1t
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hpt m
  rw [sum_normSq_poly_roots R hRN, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hzero : (∑ m : Fin N, (t m * S.eval (t m)).re) = 0 := by
    rw [← Complex.re_sum, sum_mul_poly_roots_eq_zero S hSN, Complex.zero_re]
  rw [hzero, mul_zero, add_zero] at hsum
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hle : (∑ j ∈ Finset.range N, Complex.normSq (R.coeff j)) ≤ (R.eval 1).re :=
    le_of_mul_le_mul_left hsum hNreal
  have hsub : (∑ j ∈ Finset.range (R.natDegree + 1), Complex.normSq (R.coeff j)) ≤
      ∑ j ∈ Finset.range N, Complex.normSq (R.coeff j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => Complex.normSq_nonneg _
  exact hsub.trans hle

/-- If `f` additionally has a root `τ ≠ 1`, then `R` is nonzero and `f'(1) > 0` strictly. -/
theorem unit_circle_deriv_pos_of_root {f R : ℂ[X]}
    (hf : f - 1 = (X - C 1) * R)
    (hbound : ∀ t : ℂ, Complex.normSq t = 1 → Complex.normSq (f.eval t) ≤ 1)
    (hderiv_im : (R.eval 1).im = 0) {τ : ℂ} (hτ : f.eval τ = 0) :
    0 < (R.eval 1).re := by
  have hRne : R ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval τ) hf
    simp [h0, hτ] at h1
  have hlead : R.coeff R.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hpos : 0 < Complex.normSq (R.coeff R.natDegree) := Complex.normSq_pos.mpr hlead
  have hle : Complex.normSq (R.coeff R.natDegree) ≤
      ∑ j ∈ Finset.range (R.natDegree + 1), Complex.normSq (R.coeff j) :=
    Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact hpos.trans_le (hle.trans (unit_circle_parseval_bound hf hbound hderiv_im))

/-! ### Subset barycenter decomposition and interaction polynomial -/

def subsetMean {n : ℕ} (z : Configuration n) (S : Finset (Fin n)) : ℂ :=
  (∑ i ∈ S, z i) / (S.card : ℂ)

def subsetMass {n : ℕ} (z : Configuration n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, Complex.normSq (z i - subsetMean z S)

lemma sum_subsetOffset_eq_zero {n : ℕ} (z : Configuration n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    (∑ i ∈ S, (z i - subsetMean z S)) = 0 := by
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, subsetMean,
    mul_div_cancel₀ _ hcard, sub_self]

lemma subset_mass_identity {n : ℕ} (z : Configuration n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    (∑ i ∈ S, Complex.normSq (z i)) =
      subsetMass z S + (S.card : ℝ) * Complex.normSq (subsetMean z S) := by
  let a := subsetMean z S
  have hzero : (∑ i ∈ S, (z i - a)) = 0 := sum_subsetOffset_eq_zero z hS
  have hcross : (∑ i ∈ S, realDot (z i - a) a) = 0 := by
    have h := congrArg Complex.re (show (∑ i ∈ S, (z i - a)) * conj a = 0 by rw [hzero, zero_mul])
    rw [Finset.sum_mul, Complex.re_sum] at h
    simpa [realDot] using h
  have hpt (i : Fin n) :
      Complex.normSq (z i) = Complex.normSq (z i - a) + 2 * realDot (z i - a) a + Complex.normSq a := by
    have he := Complex.normSq_add (z i - a) a
    rw [sub_add_cancel] at he
    rw [he]
    simp only [realDot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  calc
    (∑ i ∈ S, Complex.normSq (z i))
      = (∑ i ∈ S, Complex.normSq (z i - a)) + 2 * (∑ i ∈ S, realDot (z i - a) a) +
          (∑ _i ∈ S, Complex.normSq a) := by
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = subsetMass z S + (S.card : ℝ) * Complex.normSq a := by
        rw [hcross, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl

lemma subset_mass_scaled {n : ℕ} (z : Configuration n) {S : Finset (Fin n)} (hS : S.Nonempty)
    {t : ℂ} (ht : Complex.normSq t = 1) :
    mass (fun i => if i ∈ S then subsetMean z S + t * (z i - subsetMean z S) else z i) = mass z := by
  let a := subsetMean z S
  let w : Configuration n := fun i => if i ∈ S then a + t * (z i - a) else z i
  have hzero : (∑ i ∈ S, (z i - a)) = 0 := sum_subsetOffset_eq_zero z hS
  have hcross : (∑ i ∈ S, realDot (t * (z i - a)) a) = 0 := by
    have h := congrArg Complex.re (show t * (∑ i ∈ S, (z i - a)) * conj a = 0 by rw [hzero, mul_zero, zero_mul])
    rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum] at h
    simpa [realDot] using h
  have hsumS : (∑ i ∈ S, Complex.normSq (w i)) = ∑ i ∈ S, Complex.normSq (z i) := by
    have hpt (i : Fin n) (hi : i ∈ S) :
        Complex.normSq (w i) = Complex.normSq (z i - a) + 2 * realDot (t * (z i - a)) a + Complex.normSq a := by
      simp only [w, if_pos hi, add_comm a]
      rw [Complex.normSq_add, Complex.normSq_mul, ht, one_mul]
      simp only [realDot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    calc
      (∑ i ∈ S, Complex.normSq (w i))
        = (∑ i ∈ S, Complex.normSq (z i - a)) + 2 * (∑ i ∈ S, realDot (t * (z i - a)) a) +
            (∑ _i ∈ S, Complex.normSq a) := by
          rw [Finset.sum_congr rfl fun i hi => hpt i hi]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = subsetMass z S + (S.card : ℝ) * Complex.normSq a := by
          rw [hcross, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rfl
      _ = ∑ i ∈ S, Complex.normSq (z i) := (subset_mass_identity z hS).symm
  unfold mass
  rw [← Finset.sum_add_sum_compl S (fun i => Complex.normSq (w i)),
    ← Finset.sum_add_sum_compl S (fun i => Complex.normSq (z i)), hsumS]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [w, Finset.mem_compl.mp hi]

private def interactionPoly {n : ℕ} (z : Configuration n) (S : Finset (Fin n)) : ℂ[X] :=
  ∏ i ∈ S, ∏ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X)

private lemma interactionPoly_eval {n : ℕ} (z : Configuration n) (S : Finset (Fin n)) (t : ℂ) :
    (interactionPoly z S).eval t =
      ∏ i ∈ S, ∏ j ∈ Sᶜ, (subsetMean z S + t * (z i - subsetMean z S) - z j) := by
  simp only [interactionPoly, eval_prod, eval_add, eval_mul, eval_C, eval_X]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

private lemma interactionPoly_eval_one {n : ℕ} (z : Configuration n) (S : Finset (Fin n)) :
    (interactionPoly z S).eval 1 = ∏ i ∈ S, ∏ j ∈ Sᶜ, (z i - z j) := by
  rw [interactionPoly_eval]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

private lemma interactionPoly_eval_one_ne_zero {n : ℕ} {z : Configuration n}
    (hz : Function.Injective z) (S : Finset (Fin n)) :
    (interactionPoly z S).eval 1 ≠ 0 := by
  rw [interactionPoly_eval_one]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
  exact sub_ne_zero.mpr (hz.ne hij)

private lemma derivative_prod_eval_div {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) (x : ℂ)
    (h : ∀ i ∈ s, (g i).eval x ≠ 0) :
    (Polynomial.derivative (∏ i ∈ s, g i)).eval x =
      (∏ i ∈ s, (g i).eval x) * ∑ i ∈ s, ((Polynomial.derivative (g i)).eval x / (g i).eval x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : (g a).eval x ≠ 0 := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, (g i).eval x ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul,
      ih hs, Finset.prod_insert ha, Finset.sum_insert ha, eval_prod]
    have hprod_eq : (∏ i ∈ s, (g i).eval x) * (Polynomial.derivative (g a)).eval x =
        (g a).eval x * (∏ i ∈ s, (g i).eval x) * ((Polynomial.derivative (g a)).eval x / (g a).eval x) := by
      field_simp [ha0]
    linear_combination hprod_eq

private lemma interactionPoly_deriv_one {n : ℕ} {z : Configuration n}
    (hz : Function.Injective z) (S : Finset (Fin n)) :
    (Polynomial.derivative (interactionPoly z S)).eval 1 =
      (interactionPoly z S).eval 1 *
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - subsetMean z S) / (z i - z j) := by
  let g (i : Fin n) : ℂ[X] := ∏ j ∈ Sᶜ, (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X)
  have hfactor (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ Sᶜ) :
      (C (subsetMean z S - z j) + C (z i - subsetMean z S) * X).eval 1 ≠ 0 := by
    have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_one, sub_add_sub_cancel']
    exact sub_ne_zero.mpr (hz.ne hij)
  have hg0 (i : Fin n) (hi : i ∈ S) : (g i).eval 1 ≠ 0 := by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => hfactor i hi j hj
  have hgd (i : Fin n) (hi : i ∈ S) :
      (Polynomial.derivative (g i)).eval 1 =
        (g i).eval 1 * ∑ j ∈ Sᶜ, (z i - subsetMean z S) / (z i - z j) := by
    have h := derivative_prod_eval_div Sᶜ
      (fun j => C (subsetMean z S - z j) + C (z i - subsetMean z S) * X) 1 (hfactor i hi)
    rw [eval_prod]
    convert h using 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_add, zero_mul, mul_one, eval_C, eval_add, eval_mul, eval_X,
      sub_add_sub_cancel']
  change (Polynomial.derivative (∏ i ∈ S, g i)).eval 1 = _
  rw [derivative_prod_eval_div S g 1 hg0, interactionPoly, eval_prod]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hgd i hi, mul_div_cancel_left₀ _ (hg0 i hi)]

private lemma stationary_subset_sum {n : ℕ} {z : Configuration n} {μ : ℝ}
    (hz : Function.Injective z) (hs : Stationary (μ : ℂ) z)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - subsetMean z S) / (z i - z j)) =
      ((μ * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  let a := subsetMean z S
  let v : Fin n → ℂ := fun i => if i ∈ S then z i - a else 0
  have hpair := force_pairing z v
  have hlhs : 2 * (∑ i, v i * force z i) = ((2 * μ * subsetMass z S : ℝ) : ℂ) := by
    have hzero : (∑ i ∈ S, (z i - a)) = 0 := sum_subsetOffset_eq_zero z hS
    have hsum : (∑ i, v i * force z i) = (μ : ℂ) * (subsetMass z S : ℂ) := by
      have hv (i : Fin n) : v i * force z i = if i ∈ S then (μ : ℂ) * ((z i - a) * conj (z i)) else 0 := by
        by_cases hi : i ∈ S
        · simp only [v, if_pos hi, hs i]
          ring
        · simp [v, hi]
      simp_rw [hv, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      congr 1
      have hexp (i : Fin n) : (z i - a) * conj (z i) = (Complex.normSq (z i - a) : ℂ) + (z i - a) * conj a := by
        have h : z i = (z i - a) + a := by ring
        conv_lhs => rhs; rw [h]
        rw [map_add, mul_add, Complex.mul_conj]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero,
        subsetMass, Complex.ofReal_sum]
      rfl
    rw [hsum]
    push_cast
    ring
  have hrhs :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else (v i - v j) * (z i - z j)⁻¹) =
        ((S.card : ℂ) * ((S.card : ℂ) - 1)) +
          2 * (∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - a) / (z i - z j)) := by
    let F (i j : Fin n) : ℂ := if i = j then 0 else (v i - v j) * (z i - z j)⁻¹
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, F i j) =
        (∑ i ∈ S, ∑ j ∈ S, F i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, F i j) +
        (∑ i ∈ Sᶜ, ∑ j ∈ S, F i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, F i j) := by
      rw [← Finset.sum_add_sum_compl S (fun i => ∑ j : Fin n, F i j)]
      have h1 : (∑ i ∈ S, ∑ j : Fin n, F i j) = (∑ i ∈ S, ∑ j ∈ S, F i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, F i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S (F i)).symm
      have h2 : (∑ i ∈ Sᶜ, ∑ j : Fin n, F i j) = (∑ i ∈ Sᶜ, ∑ j ∈ S, F i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, F i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S (F i)).symm
      rw [h1, h2]
      ring
    have hSS : (∑ i ∈ S, ∑ j ∈ S, F i j) = (S.card : ℂ) * ((S.card : ℂ) - 1) := by
      have hterm (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) : F i j = if i = j then 0 else 1 := by
        by_cases hij : i = j
        · simp [F, hij]
        · simp only [F, v, if_neg hij, if_pos hi, if_pos hj, sub_sub_sub_cancel_right]
          exact mul_inv_cancel₀ (sub_ne_zero.mpr (hz.ne hij))
      have he : (∑ i ∈ S, ∑ j ∈ S, F i j) = ∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℂ) else 1) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i j hi hj
      rw [he]
      have hrow (i : Fin n) (hi : i ∈ S) : (∑ j ∈ S, (if i = j then (0 : ℂ) else 1)) = (S.card : ℂ) - 1 := by
        have h' (j : Fin n) : (if i = j then (0 : ℂ) else 1) = 1 - (if j = i then 1 else 0) := by
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        simp_rw [h', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_ite_eq', if_pos hi]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
    have hSSc : (∑ i ∈ S, ∑ j ∈ Sᶜ, F i j) = ∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - a) / (z i - z j) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      simp [F, v, hij, hi, Finset.mem_compl.mp hj, div_eq_mul_inv]
    have hScS : (∑ i ∈ Sᶜ, ∑ j ∈ S, F i j) = ∑ i ∈ S, ∑ j ∈ Sᶜ, (z i - a) / (z i - z j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h.symm ▸ hi)
      simp only [F, v, if_neg hji, if_neg (Finset.mem_compl.mp hj), if_pos hi, zero_sub, div_eq_mul_inv]
      rw [show z j - z i = -(z i - z j) by ring, inv_neg, neg_mul, mul_neg, neg_neg]
    have hScSc : (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, F i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      simp [F, v, Finset.mem_compl.mp hi, Finset.mem_compl.mp hj]
    change (∑ i : Fin n, ∑ j : Fin n, F i j) = _
    rw [hsplit, hSS, hSSc, hScS, hScSc]
    ring
  rw [hlhs, hrhs] at hpair
  push_cast at hpair ⊢
  linear_combination (hpair.symm) / 2

private lemma interactionPoly_normSq_le_on_circle {n : ℕ} {q : ℝ} {z : Configuration n}
    (hz : IsMaximizer q z) (hi : Function.Injective z)
    {S : Finset (Fin n)} (hS : S.Nonempty)
    {t : ℂ} (ht : Complex.normSq t = 1) :
    Complex.normSq ((interactionPoly z S).eval t) ≤ Complex.normSq ((interactionPoly z S).eval 1) := by
  let a := subsetMean z S
  let w : Configuration n := fun i => if i ∈ S then a + t * (z i - a) else z i
  have hmw : mass w = q := (subset_mass_scaled z hS ht).trans hz.1
  have hmax : distanceProduct w ≤ distanceProduct z := hz.2 w hmw
  let dist_same (x : Configuration n) (i j : Fin n) : ℝ :=
    if i < j ∧ (i ∈ S ↔ j ∈ S) then distanceSq x i j else 1
  let dist_cross (x : Configuration n) (i j : Fin n) : ℝ :=
    if i < j ∧ ¬ (i ∈ S ↔ j ∈ S) then distanceSq x i j else 1
  have hprod_split (x : Configuration n) :
      distanceProduct x = (∏ i, ∏ j, dist_same x i j) * (∏ i, ∏ j, dist_cross x i j) := by
    unfold distanceProduct
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hlt : i < j <;> by_cases hiff : (i ∈ S ↔ j ∈ S) <;>
      simp [dist_same, dist_cross, hlt, hiff]
  have hsame_eq : (∏ i, ∏ j, dist_same w i j) = ∏ i, ∏ j, dist_same z i j := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i < j ∧ (i ∈ S ↔ j ∈ S)
    · simp only [dist_same, if_pos h]
      by_cases hiS : i ∈ S
      · have hjS : j ∈ S := h.2.mp hiS
        simp only [distanceSq, w, if_pos hiS, if_pos hjS]
        rw [show a + t * (z i - a) - (a + t * (z j - a)) = t * (z i - z j) by ring,
          Complex.normSq_mul, ht, one_mul]
      · have hjS : j ∉ S := fun hj => hiS (h.2.mpr hj)
        simp only [distanceSq, w, if_neg hiS, if_neg hjS]
    · simp [dist_same, h]
  have hsame_pos : 0 < ∏ i, ∏ j, dist_same z i j := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    by_cases h : i < j ∧ (i ∈ S ↔ j ∈ S)
    · simp only [dist_same, if_pos h]
      exact distanceSq_pos hi h.1.ne
    · simp [dist_same, h]
  have hcross_eq (x : Configuration n) :
      (∏ i, ∏ j, dist_cross x i j) = ∏ i ∈ S, ∏ j ∈ Sᶜ, distanceSq x i j := by
    let g (i j : Fin n) : ℝ := if i ∈ S ∧ j ∉ S then distanceSq x i j else 1
    have h1 : (∏ i, ∏ j, dist_cross x i j) = ∏ i, ∏ j,
        (if i < j ∧ i ∈ S ∧ j ∉ S then distanceSq x i j else 1) *
        (if i < j ∧ i ∉ S ∧ j ∈ S then distanceSq x i j else 1) := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases hlt : i < j <;> by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
        simp [dist_cross, hlt, hiS, hjS]
    rw [h1]
    simp_rw [Finset.prod_mul_distrib]
    have hswap : (∏ i, ∏ j, if i < j ∧ i ∉ S ∧ j ∈ S then distanceSq x i j else 1) =
        ∏ i, ∏ j, if j < i ∧ i ∈ S ∧ j ∉ S then distanceSq x i j else 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases h : j < i ∧ j ∉ S ∧ i ∈ S
      · have h' : j < i ∧ i ∈ S ∧ j ∉ S := ⟨h.1, h.2.2, h.2.1⟩
        simp only [if_pos h, if_pos h', distanceSq_symm]
      · have h' : ¬ (j < i ∧ i ∈ S ∧ j ∉ S) := fun ⟨a, b, c⟩ => h ⟨a, c, b⟩
        simp [if_neg h, if_neg h']
    rw [hswap]
    simp_rw [← Finset.prod_mul_distrib]
    have hmerge : (∏ i : Fin n, ∏ j : Fin n,
        (if i < j ∧ i ∈ S ∧ j ∉ S then distanceSq x i j else 1) *
        (if j < i ∧ i ∈ S ∧ j ∉ S then distanceSq x i j else 1)) =
        ∏ i : Fin n, ∏ j : Fin n, g i j := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
      · simp [g, hiS, hjS]
      · have hne : i ≠ j := fun h => hjS (h ▸ hiS)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [g, hiS, hjS, hlt, hlt.not_gt]
        · simp [g, hiS, hjS, hgt, hgt.not_gt]
      · simp [g, hiS, hjS]
      · simp [g, hiS, hjS]
    rw [hmerge]
    have hfilt : (∏ i : Fin n, ∏ j : Fin n, g i j) = ∏ i ∈ S, ∏ j ∈ Sᶜ, distanceSq x i j := by
      have hinner (i : Fin n) : (∏ j : Fin n, g i j) = if i ∈ S then ∏ j ∈ Sᶜ, distanceSq x i j else 1 := by
        by_cases hiS : i ∈ S
        · simp only [g, hiS, true_and, if_true]
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext j; simp
        · simp [g, hiS]
      simp_rw [hinner, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i; simp
    exact hfilt
  have hcross_w : (∏ i ∈ S, ∏ j ∈ Sᶜ, distanceSq w i j) = Complex.normSq ((interactionPoly z S).eval t) := by
    rw [interactionPoly_eval, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [distanceSq, w, a, hi, Finset.mem_compl.mp hj]
  have hcross_z : (∏ i ∈ S, ∏ j ∈ Sᶜ, distanceSq z i j) = Complex.normSq ((interactionPoly z S).eval 1) := by
    rw [interactionPoly_eval_one, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [distanceSq]
  rw [hprod_split w, hprod_split z, hsame_eq, hcross_eq w, hcross_eq z, hcross_w, hcross_z] at hmax
  exact le_of_mul_le_mul_left hmax hsame_pos

/-- **Strict Proper Subset Moment Theorem**: for every global maximizer at positive mass `q`,
    every subset `S` with `2 ≤ |S| < n` strictly exceeds its proportional internal mass. -/
theorem strict_subset_mass_bound {n : ℕ} {q : ℝ} {z : Configuration n}
    (hq : 0 < q) (hz : IsMaximizer q z) {S : Finset (Fin n)}
    (hge : 2 ≤ S.card) (hlt : S.card < n) :
    ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) < ((pairCount n : ℝ) / q) * subsetMass z S := by
  have hn : 1 < n := by omega
  have hi := injective_of_maximizer hn hq hz
  have hstat := stationary_of_maximizer hn hq hz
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
      (((pairCount n : ℝ) / q * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    simp only [f, Polynomial.derivative_C_mul, eval_mul, eval_C]
    rw [interactionPoly_deriv_one hi S, ← mul_assoc, inv_mul_cancel₀ hq1, one_mul]
    exact stationary_subset_sum hi hstat hSnon
  have hRre : (R.eval 1).re = ((pairCount n : ℝ) / q) * subsetMass z S - ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) := by
    rw [hR1, hfderiv, Complex.ofReal_re]
  have hRim : (R.eval 1).im = 0 := by
    rw [hR1, hfderiv, Complex.ofReal_im]
  have hbound (t : ℂ) (ht : Complex.normSq t = 1) : Complex.normSq (f.eval t) ≤ 1 := by
    simp only [f, eval_mul, eval_C, Complex.normSq_mul, Complex.normSq_inv]
    have hpos : 0 < Complex.normSq (qPoly.eval 1) := Complex.normSq_pos.mpr hq1
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact interactionPoly_normSq_le_on_circle hz hi hSnon ht
  -- Find a root `τ` of `f` using `2 ≤ |S| < n` and injectivity of `z`.
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hoffset : ∃ i ∈ S, z i - subsetMean z S ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h1 := sub_eq_zero.mp (hall i₁ hi₁)
    have h2 := sub_eq_zero.mp (hall i₂ hi₂)
    exact hne (hi (h1.trans h2.symm))
  obtain ⟨i₀, hi₀, hy₀⟩ := hoffset
  have hSc : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcard : S.card = n := by
      have h := Finset.card_add_card_compl S
      rw [hempty, Finset.card_empty, add_zero, Fintype.card_fin] at h
      exact h
    omega
  obtain ⟨j₀, hj₀⟩ := hSc
  let τ : ℂ := (z j₀ - subsetMean z S) / (z i₀ - subsetMean z S)
  have hfτ : f.eval τ = 0 := by
    simp only [f, eval_mul, eval_C]
    suffices hqτ : qPoly.eval τ = 0 by rw [hqτ, mul_zero]
    rw [interactionPoly_eval]
    refine Finset.prod_eq_zero hi₀ (Finset.prod_eq_zero hj₀ ?_)
    dsimp [τ]
    rw [div_mul_cancel₀ _ hy₀]
    ring
  have hpos := unit_circle_deriv_pos_of_root hR hbound hRim hfτ
  rw [hRre] at hpos
  linarith

private lemma pairCount_formula (n : ℕ) : (pairCount n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := twice_pairSum (fun _ _ : Fin n => (1 : ℝ)) (fun _ _ => rfl)
  have hc : (pairCount n : ℝ) = pairSum (fun _ _ : Fin n => (1 : ℝ)) := by
    simp only [pairCount, pairSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> norm_num
  rw [← hc] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

/-- Minimum pairwise squared distance for every global maximizer (`n ≥ 3`). -/
theorem min_distanceSq_of_maximizer {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 2 < n) (hq : 0 < q) (hz : IsMaximizer q z) {i j : Fin n} (hij : i ≠ j) :
    4 * q / ((n : ℝ) * ((n : ℝ) - 1)) < distanceSq z i j := by
  let S : Finset (Fin n) := {i, j}
  have hcard : S.card = 2 := Finset.card_pair hij
  have hbound := strict_subset_mass_bound hq hz (S := S) (by omega) (by omega)
  have hmean : subsetMean z S = (z i + z j) / 2 := by
    simp [subsetMean, S, Finset.sum_pair hij, hcard]
  have hsub : subsetMass z S = distanceSq z i j / 2 := by
    rw [subsetMass, Finset.sum_pair hij, hmean, distanceSq]
    have h1 : z i - (z i + z j) / 2 = (z i - z j) / 2 := by ring
    have h2 : z j - (z i + z j) / 2 = -((z i - z j) / 2) := by ring
    rw [h1, h2, Complex.normSq_neg, Complex.normSq_div]
    norm_num
    ring
  rw [hcard, hsub, pairCount_formula] at hbound
  have hn1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  rw [div_lt_iff₀ hn1]
  have hq0 : (0 : ℝ) < q := hq
  have hmul := mul_lt_mul_of_pos_right hbound hq0
  have hsimp : ((n : ℝ) * ((n : ℝ) - 1) / 2 / q) * (distanceSq z i j / 2) * q =
      (n : ℝ) * ((n : ℝ) - 1) * distanceSq z i j / 4 := by
    field_simp [hq0.ne']
    ring
  rw [hsimp] at hmul
  norm_num at hmul
  linarith

/-- Maximum squared radius for every global maximizer (`n ≥ 3`). -/
theorem max_normSq_of_maximizer {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 2 < n) (hq : 0 < q) (hz : IsMaximizer q z) (i : Fin n) :
    Complex.normSq (z i) < 2 * ((n : ℝ) - 1) * q / ((n : ℝ) ^ 2) := by
  let S : Finset (Fin n) := Finset.univ.erase i
  have hcard : S.card = n - 1 := by simp [S]
  have hbound := strict_subset_mass_bound hq hz (S := S) (by omega) (by omega)
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hstat := stationary_of_maximizer (by omega) hq hz
  have hmult : (((pairCount n : ℝ) / q : ℝ) : ℂ) ≠ 0 := by
    rw [pairCount_formula]
    have hpos : 0 < ((n : ℝ) * ((n : ℝ) - 1) / 2) / q := by
      have hn2 : (2 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    exact_mod_cast hpos.ne'
  have hcenter : (∑ k : Fin n, z k) = 0 := centered_of_stationary hmult hstat
  have hsumS : (∑ k ∈ S, z k) = -z i := by
    have h := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
    linear_combination h + hcenter
  have hmean : subsetMean z S = -z i / ((n - 1 : ℕ) : ℂ) := by
    rw [subsetMean, hsumS, hcard]
  have hnormS : (∑ k ∈ S, Complex.normSq (z k)) = q - Complex.normSq (z i) := by
    have h := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (z k)) (Finset.mem_univ i)
    change Complex.normSq (z i) + ∑ k ∈ S, Complex.normSq (z k) = mass z at h
    linarith [hz.1]
  have hid := subset_mass_identity z hSnon
  rw [hnormS, hcard, hmean, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_natCast] at hid
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hid
  have hsub : subsetMass z S = q - (n : ℝ) / ((n : ℝ) - 1) * Complex.normSq (z i) := by
    have hdiv : ((n : ℝ) - 1) * (Complex.normSq (z i) / (((n : ℝ) - 1) * ((n : ℝ) - 1))) =
        Complex.normSq (z i) / ((n : ℝ) - 1) := by
      field_simp [hn1.ne']
    rw [hdiv] at hid
    have : Complex.normSq (z i) + Complex.normSq (z i) / ((n : ℝ) - 1) =
        (n : ℝ) / ((n : ℝ) - 1) * Complex.normSq (z i) := by
      field_simp [hn1.ne']
      ring
    linarith
  rw [hcard, hcast, hsub, pairCount_formula] at hbound
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hq0 : (0 : ℝ) < q := hq
  rw [lt_div_iff₀ (pow_pos hnpos 2)]
  have hmul := mul_lt_mul_of_pos_right hbound (mul_pos hq0 (by positivity : (0 : ℝ) < 2))
  have h1 : (((n : ℝ) - 1) * (((n : ℝ) - 1) - 1) / 2) * (q * 2) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * q := by ring
  have h2 : (((n : ℝ) * ((n : ℝ) - 1) / 2 / q) *
      (q - (n : ℝ) / ((n : ℝ) - 1) * Complex.normSq (z i))) * (q * 2) =
      (n : ℝ) * ((n : ℝ) - 1) * q - (n : ℝ) ^ 2 * Complex.normSq (z i) := by
    field_simp [hq0.ne', hn1.ne']
  rw [h1, h2] at hmul
  nlinarith

/-- Every mass-11 twelve-point global maximizer satisfies the sharp cover's minimum distance `d > 1/3`. -/
theorem twelve_min_distance {z : Configuration 12} (hz : IsMaximizer 11 z) {i j : Fin 12} (hij : i ≠ j) :
    (1 / 3 : ℝ) < distanceSq z i j := by
  have h := min_distanceSq_of_maximizer (by decide : 2 < 12) (by norm_num : (0 : ℝ) < 11) hz hij
  norm_num at h
  exact h

/-- Every mass-11 twelve-point global maximizer satisfies `|z_i|² < 121/72`. -/
theorem twelve_radius_upper {z : Configuration 12} (hz : IsMaximizer 11 z) (i : Fin 12) :
    Complex.normSq (z i) < 121 / 72 := by
  have h := max_normSq_of_maximizer (by decide : 2 < 12) (by norm_num : (0 : ℝ) < 11) hz i
  norm_num at h
  exact h

/-- Every mass-9 ten-point global maximizer satisfies the sharp cover's minimum distance `d > 2/5`. -/
theorem ten_min_distance {z : Configuration 10} (hz : IsMaximizer 9 z) {i j : Fin 10} (hij : i ≠ j) :
    (2 / 5 : ℝ) < distanceSq z i j := by
  have h := min_distanceSq_of_maximizer (by decide : 2 < 10) (by norm_num : (0 : ℝ) < 9) hz hij
  norm_num at h
  exact h

/-- Every mass-9 ten-point global maximizer satisfies `|z_i|² < 81/50`. -/
theorem ten_radius_upper {z : Configuration 10} (hz : IsMaximizer 9 z) (i : Fin 10) :
    Complex.normSq (z i) < 81 / 50 := by
  have h := max_normSq_of_maximizer (by decide : 2 < 10) (by norm_num : (0 : ℝ) < 9) hz i
  norm_num at h
  exact h

end Mordell
