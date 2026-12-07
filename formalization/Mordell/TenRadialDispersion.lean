import Mordell.Variational
import Mordell.Stationarity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-! # Ten-Point Outer Radial Dispersion (`studies/ten-point-radial-dispersion`)

Complete zero-external-input formalization of `studies/ten-point-radial-dispersion/README.md`
and `verify_all.py`:

For every injective mass-9 stationary 10-point configuration `z` (`Stationary 5 z`, `mass z = 9`,
including every mass-9 global maximizer `IsMaximizer 9 z`) whose two inner points `z i₀, z i₁`
satisfy `|z i₀ + z i₁|² < 1 / 10` (`4 * |(z i₀ + z i₁)/2|² < 1 / 10`) and
`41 / 100 < |z i₀ - z i₁|² < 11 / 20`, let `outer = (univ.erase i₀).erase i₁`,
`r i = |z i|²`, and `v = (∑ i ∈ outer, r i) / 8`. Then:
1. `1 / 25 < ∑ i ∈ outer, |r i - v|` (`ten_outer_abs_deviation_gt`),
2. `∃ i ∈ outer, 1 / 200 < |r i - v|` (`ten_outer_max_deviation_gt`),
3. `1 / 5000 < ∑ i ∈ outer, (r i - v) ^ 2` (`ten_outer_sq_deviation_gt`),
4. `∃ i ∈ outer, ∃ j ∈ outer, 1 / 100 < r i - r j` (`ten_outer_radius_span_gt`),
together with direct corollaries for every global maximizer `IsMaximizer 9 z`.
-/

open scoped BigOperators ComplexConjugate
open Polynomial

noncomputable section

namespace Mordell

namespace TenRadialDispersion

/-! ### Part 1: Exact Rational Constants & Kernel-Verified Inequalities -/

private def uLoQ : ℚ := 41 / 400
private def uHiQ : ℚ := 11 / 80
private def epsQ : ℚ := 1 / 25
private def d0Q : ℚ := 1 / 50
private def sQ : ℚ := 1 / 15
private def vHiQ : ℚ := 11 / 10
private def R0Q : ℚ := 53 / 50
private def vLoQ : ℚ := (9 - 2 * uHiQ - sQ ^ 2 / 2) / 8
private def THiQ : ℚ := uHiQ + sQ ^ 2 / 4
private def TLoQ : ℚ := uLoQ - sQ ^ 2 / 4
private def pUpperQ : ℚ := R0Q ^ 2 + sQ * R0Q + THiQ

private def U8Q : ℚ := 1
private def U7Q : ℚ := sQ
private def E7Q : ℚ := 10 * epsQ * pUpperQ * U8Q
private def U6Q : ℚ := sQ * U7Q + (8 * 4 : ℚ) / 12 * THiQ * U8Q + E7Q / 12
private def E6Q : ℚ := 10 * epsQ * pUpperQ * (U7Q + U8Q * R0Q)
private def U5Q : ℚ := sQ * U6Q + (7 * 5 : ℚ) / 15 * THiQ * U7Q + E6Q / 15
private def E5Q : ℚ := 10 * epsQ * pUpperQ * (U6Q + U7Q * R0Q + U8Q * R0Q ^ 2)
private def U4Q : ℚ := sQ * U5Q + (6 * 6 : ℚ) / 16 * THiQ * U6Q + E5Q / 16
private def E4Q : ℚ := 10 * epsQ * pUpperQ * (U5Q + U6Q * R0Q + U7Q * R0Q ^ 2 + U8Q * R0Q ^ 3)
private def U3Q : ℚ := sQ * U4Q + (5 * 7 : ℚ) / 15 * THiQ * U5Q + E4Q / 15
private def E3Q : ℚ := 10 * epsQ * pUpperQ *
  (U4Q + U5Q * R0Q + U6Q * R0Q ^ 2 + U7Q * R0Q ^ 3 + U8Q * R0Q ^ 4)
private def U2Q : ℚ := sQ * U3Q + (4 * 8 : ℚ) / 12 * THiQ * U4Q + E3Q / 12

private def L6Q : ℚ :=
  8 * (10 * vLoQ - 7) / (2 * (17 - 10 * vLoQ)) * TLoQ - sQ ^ 2 - E7Q / 12

private def linErrQ : ℚ := epsQ * (sQ * R0Q + R0Q ^ 2) / vLoQ ^ 3
private def quadErrQ : ℚ := (15 / 4 : ℚ) * R0Q ^ 2 * epsQ ^ 2 / (vLoQ - d0Q) ^ 4
private def lowerRatioQ : ℚ := L6Q / vHiQ ^ 2 - linErrQ - quadErrQ
private def recipQ : ℚ := (vLoQ - d0Q) ^ 4 * lowerRatioQ

private theorem rational_checks :
    0 < TLoQ ∧ 0 < L6Q ∧ 0 < lowerRatioQ ∧
      U2Q < 171 / 1000 ∧ (173 / 1000 : ℚ) < recipQ := by
  decide +kernel

private theorem U2_lt_recip : (U2Q : ℝ) < (recipQ : ℝ) := by
  have hq : U2Q < recipQ :=
    rational_checks.2.2.2.1.trans ((by norm_num : (171 / 1000 : ℚ) < 173 / 1000).trans
      rational_checks.2.2.2.2)
  exact_mod_cast hq

/-! ### Part 2: Elementary Symmetric Coefficient & Synthetic Division Lemmas -/

private lemma coeff_mul_one_sub_C_X (c : ℂ) (P : ℂ[X]) (k : ℕ) :
    ((1 - C c * X) * P).coeff k =
      P.coeff k - (if 0 < k then c * P.coeff (k - 1) else 0) := by
  rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => simp

private lemma prod_one_sub_C_X_deg_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, (1 - C (a i) * X)).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hdeg1 : (1 - C (a x) * X).natDegree ≤ 1 := by
      calc
        (1 - C (a x) * X).natDegree ≤ max (1 : ℂ[X]).natDegree (C (a x) * X).natDegree :=
          Polynomial.natDegree_sub_le _ _
        _ ≤ max 0 ((C (a x)).natDegree + X.natDegree) :=
          max_le_max (by simp) (Polynomial.natDegree_mul_le)
        _ ≤ 1 := by simp
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma prod_X_sub_C_coeff_rev {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    ∀ k ≤ s.card,
      (∏ i ∈ s, (X - C (w i))).coeff (s.card - k) =
        (∏ i ∈ s, (1 - C (w i) * X)).coeff k := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k hk
    rw [Finset.card_empty] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | insert a s ha ih =>
    intro k hk
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      simp only [Nat.sub_zero, coeff_mul_one_sub_C_X, lt_self_iff_false, ite_false, sub_zero]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hdegA : (∏ i ∈ s, (X - C (w i))).natDegree ≤ s.card := by
        calc
          (∏ i ∈ s, (X - C (w i))).natDegree ≤ ∑ i ∈ s, (X - C (w i)).natDegree :=
            Polynomial.natDegree_prod_le _ _
          _ = s.card := by simp
      have hzero : (∏ i ∈ s, (X - C (w i))).coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, mul_zero, sub_zero]
      simpa using ih 0 (Nat.zero_le _)
    | succ k' =>
      have hk' : k' ≤ s.card := by rw [Finset.card_insert_of_notMem ha] at hk; omega
      simp only [Nat.succ_sub_succ_eq_sub, coeff_mul_one_sub_C_X, Nat.succ_pos, ite_true,
        Nat.sub_zero]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkm : k' = s.card
      · subst hkm
        simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub]
        have hdegB := prod_one_sub_C_X_deg_le s w
        have hB0 : (∏ i ∈ s, (1 - C (w i) * X)).coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hB0, zero_sub]
        have hih := ih s.card le_rfl
        rw [Nat.sub_self] at hih
        rw [hih]
      · have hlt : k' < s.card := lt_of_le_of_ne hk' hkm
        have hsub : s.card - k' = (s.card - (k' + 1)) + 1 := by omega
        have hX : (X * ∏ i ∈ s, (X - C (w i))).coeff (s.card - k') =
            (∏ i ∈ s, (X - C (w i))).coeff (s.card - (k' + 1)) := by
          rw [hsub, Polynomial.coeff_X_mul]
        rw [hX, ih (k' + 1) (by omega), ih k' hk']

private lemma prod_one_sub_C_X_coeffs {n : ℕ} (s : Finset (Fin n)) (a : Fin n → ℂ) :
    (∏ i ∈ s, (1 - C (a i) * X)).coeff 0 = 1 ∧
    (∏ i ∈ s, (1 - C (a i) * X)).coeff 1 = -(∑ i ∈ s, a i) ∧
    (∏ i ∈ s, (1 - C (a i) * X)).coeff 2 =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then a i * a j else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.coeff_one]
  | insert x s hx ih =>
    rcases ih with ⟨h0, h1, h2⟩
    rw [Finset.prod_insert hx]
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_mul_one_sub_C_X]; simp [h0]
    · rw [coeff_mul_one_sub_C_X]; simp [h0, h1, Finset.sum_insert hx]; ring
    · rw [coeff_mul_one_sub_C_X]
      simp only [Nat.ofNat_pos, ite_true, show (2 : ℕ) - 1 = 1 by rfl, h2, h1, mul_neg, sub_neg_eq_add]
      rw [Finset.sum_insert hx]
      have hrow (i : Fin n) (hi : i ∈ s) :
          (∑ j ∈ insert x s, if i < j then a i * a j else 0) =
            (if i < x then a i * a x else 0) + ∑ j ∈ s, if i < j then a i * a j else 0 :=
        Finset.sum_insert hx
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_insert hx, if_neg (lt_irrefl x)]
      rw [zero_add]
      have hmerge : (∑ j ∈ s, if x < j then a x * a j else 0) +
          (∑ i ∈ s, if i < x then a i * a x else 0) = a x * ∑ i ∈ s, a i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : x ≠ i := fun h => hx (h ▸ hi)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, hlt.not_gt]
        · simp [hgt, hgt.not_gt]; ring
      linear_combination -hmerge

private lemma prod_X_sub_C_deriv_at_root {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℂ)
    {i : Fin n} (hi : i ∈ s) :
    let Q : ℂ[X] := ∏ j ∈ s, (X - C (z j))
    let Qdiv : ℂ[X] := ∏ j ∈ s.erase i, (X - C (z j))
    Q = (X - C (z i)) * Qdiv ∧
      (Polynomial.derivative Q).eval (z i) = Qdiv.eval (z i) ∧
      (Polynomial.derivative (Polynomial.derivative Q)).eval (z i) =
        2 * (Polynomial.derivative Qdiv).eval (z i) := by
  intro Q Qdiv
  have hQ : Q = (X - C (z i)) * Qdiv := (Finset.mul_prod_erase s (fun j => X - C (z j)) hi).symm
  have hd1 : Polynomial.derivative Q = Qdiv + (X - C (z i)) * Polynomial.derivative Qdiv := by
    rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hd2 : Polynomial.derivative (Polynomial.derivative Q) =
      C 2 * Polynomial.derivative Qdiv + (X - C (z i)) * Polynomial.derivative (Polynomial.derivative Qdiv) := by
    rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    rw [show C (2 : ℂ) * Polynomial.derivative Qdiv =
      Polynomial.derivative Qdiv + Polynomial.derivative Qdiv by rw [map_ofNat]; ring]
    ring
  refine ⟨hQ, ?_, ?_⟩
  · rw [hd1]; simp
  · rw [hd2]; simp

private lemma prod_X_sub_C_deriv_div {ι : Type*} (s : Finset ι) (z : ι → ℂ) (w : ℂ)
    (hw : ∀ j ∈ s, w ≠ z j) :
    (Polynomial.derivative (∏ j ∈ s, (X - C (z j)))).eval w =
      (∏ j ∈ s, (X - C (z j))).eval w * ∑ j ∈ s, (w - z j)⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hwa : w - z a ≠ 0 := sub_ne_zero.mpr (hw a (Finset.mem_insert_self a s))
    have hws : ∀ j ∈ s, w ≠ z j := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, ih hws, Finset.sum_insert ha, mul_add]
    have hcancel : (w - z a) * (∏ j ∈ s, (X - C (z j))).eval w * (w - z a)⁻¹ =
        (∏ j ∈ s, (X - C (z j))).eval w := by
      rw [mul_comm (w - z a), mul_assoc, mul_inv_cancel₀ hwa, mul_one]
    linear_combination -hcancel

private lemma synthetic_div_coeff (Q Qdiv : ℂ[X]) (w : ℂ)
    (hfac : Q = (X - C w) * Qdiv) (hdeg : Qdiv.natDegree ≤ 7) :
    ∀ j ≤ 7, Qdiv.coeff j = ∑ k ∈ Finset.Ico (j + 1) 9, Q.coeff k * w ^ (k - j - 1) := by
  have hrec (k : ℕ) : Qdiv.coeff k = Q.coeff (k + 1) + w * Qdiv.coeff (k + 1) := by
    have h := congrArg (fun p : ℂ[X] => p.coeff (k + 1)) hfac
    dsimp only at h
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at h
    linear_combination -h
  have h8 : Qdiv.coeff 8 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Downward induction on `d = 7 - j`.
  suffices hdown : ∀ d ≤ 7,
      Qdiv.coeff (7 - d) = ∑ k ∈ Finset.Ico (7 - d + 1) 9, Q.coeff k * w ^ (k - (7 - d) - 1) by
    intro j hj
    have := hdown (7 - j) (by omega)
    rwa [show 7 - (7 - j) = j by omega] at this
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [hrec 7, h8, mul_zero, add_zero]
    have hIco : Finset.Ico 8 9 = {8} := by decide
    rw [hIco, Finset.sum_singleton]
    simp
  | succ d ih =>
    have ih' := ih (by omega)
    have hstep : 7 - (d + 1) + 1 = 7 - d := by omega
    rw [hrec (7 - (d + 1)), hstep, ih', Finset.mul_sum]
    have hsplit : Finset.Ico (7 - d) 9 = insert (7 - d) (Finset.Ico (7 - d + 1) 9) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hexp0 : 7 - d - (7 - (d + 1)) - 1 = 0 := by omega
    rw [hexp0, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_Ico.mp hk).1
    have hexp : k - (7 - (d + 1)) - 1 = (k - (7 - d) - 1) + 1 := by omega
    rw [hexp, pow_succ]
    ring

/-! ### Part 3: Exact Polynomial Coefficient Formula for `L_poly` -/

private lemma L_poly_coeff_formula (Q : ℂ[X]) (S T : ℂ) (v : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    let P : ℂ[X] := X ^ 2 - C S * X + C T
    let L : ℂ[X] :=
      X * P * Polynomial.derivative (Polynomial.derivative Q) +
        (C 2 * X * Polynomial.derivative P - C (10 * (v : ℂ)) * P) * Polynomial.derivative Q -
        (C (88 - 80 * (v : ℂ)) * X + C (90 * ((v : ℂ) - 1) * S)) * Q
    L.coeff j =
      ((j : ℂ) - 9) * ((j : ℂ) + 10 - 10 * (v : ℂ)) * (Q.coeff (j - 1) - S * Q.coeff j) +
        ((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ)) * T * Q.coeff (j + 1) := by
  intro P L
  have hP' : Polynomial.derivative P = C 2 * X - C S := by
    simp [P, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C]
  have hQ' (k : ℕ) : (Polynomial.derivative Q).coeff k = ((k : ℂ) + 1) * Q.coeff (k + 1) := by
    rw [Polynomial.coeff_derivative]; ring
  have hQ'' (k : ℕ) :
      (Polynomial.derivative (Polynomial.derivative Q)).coeff k =
        ((k : ℂ) + 2) * ((k : ℂ) + 1) * Q.coeff (k + 2) := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]; push_cast; ring
  have hXP : X * P = X ^ 3 - C S * X ^ 2 + C T * X := by
    dsimp [P]; ring
  have hmid : C 2 * X * Polynomial.derivative P - C (10 * (v : ℂ)) * P =
      C (4 - 10 * (v : ℂ)) * X ^ 2 + C ((10 * (v : ℂ) - 2) * S) * X - C (10 * (v : ℂ) * T) := by
    rw [hP']; dsimp [P]
    simp only [map_sub, map_mul, map_ofNat]
    ring
  have hL_rew : L =
      (X ^ 3 * Polynomial.derivative (Polynomial.derivative Q) -
        C S * (X ^ 2 * Polynomial.derivative (Polynomial.derivative Q)) +
        C T * (X * Polynomial.derivative (Polynomial.derivative Q))) +
      (C (4 - 10 * (v : ℂ)) * (X ^ 2 * Polynomial.derivative Q) +
        C ((10 * (v : ℂ) - 2) * S) * (X * Polynomial.derivative Q) -
        C (10 * (v : ℂ) * T) * Polynomial.derivative Q) -
      (C (88 - 80 * (v : ℂ)) * (X * Q) + C (90 * ((v : ℂ) - 1) * S) * Q) := by
    dsimp [L]
    rw [hXP, hmid]
    ring
  rw [hL_rew]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have hX1 (F : ℂ[X]) : (X * F).coeff j = F.coeff (j - 1) := by
    have h := Polynomial.coeff_X_mul F (j - 1)
    rwa [Nat.sub_add_cancel hj] at h
  have hX2 (F : ℂ[X]) : (X ^ 2 * F).coeff j = if 2 ≤ j then F.coeff (j - 2) else 0 := by
    rw [Polynomial.coeff_X_pow_mul']
  have hX3 (F : ℂ[X]) : (X ^ 3 * F).coeff j = if 3 ≤ j then F.coeff (j - 3) else 0 := by
    rw [Polynomial.coeff_X_pow_mul']
  rw [hX3, hX2, hX1, hX2, hX1, hX1]
  -- Case split on `j = 1`, `j = 2`, and `3 ≤ j`.
  by_cases hj1 : j = 1
  · subst hj1
    simp only [show ¬(3 ≤ (1 : ℕ)) by omega, show ¬(2 ≤ (1 : ℕ)) by omega, ite_false,
      Nat.sub_self, hQ'', hQ']
    push_cast
    ring
  · by_cases hj2 : j = 2
    · subst hj2
      simp only [show ¬(3 ≤ (2 : ℕ)) by omega, show (2 : ℕ) ≤ 2 by omega, ite_false, ite_true,
        Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, hQ'', hQ']
      push_cast
      ring
    · have hj3 : 3 ≤ j := by omega
      have hj2' : 2 ≤ j := by omega
      simp only [hj3, hj2', ite_true, hQ'', hQ']
      have hc3 : j - 3 + 2 = j - 1 := by omega
      have hc2 : j - 2 + 2 = j := by omega
      have hc1 : j - 1 + 2 = j + 1 := by omega
      have hd2 : j - 2 + 1 = j - 1 := by omega
      have hd1 : j - 1 + 1 = j := by omega
      rw [hc3, hc2, hc1, hd2, hd1]
      have hcast3 : ((j - 3 : ℕ) : ℂ) = (j : ℂ) - 3 := by rw [Nat.cast_sub hj3]; push_cast; rfl
      have hcast2 : ((j - 2 : ℕ) : ℂ) = (j : ℂ) - 2 := by rw [Nat.cast_sub hj2']; push_cast; rfl
      have hcast1 : ((j - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by rw [Nat.cast_sub hj]; push_cast; rfl
      rw [hcast3, hcast2, hcast1]
      ring

/-! ### Part 4: Algebraic 2nd-Order Reciprocal Identity & Error Bounds -/

private lemma reciprocal_second_order_err {v e₁ e₂ d₀ : ℝ}
    (hv : 0 < v - d₀) (hd₀ : 0 ≤ d₀) (he₁ : |e₁| ≤ d₀) (he₂ : |e₂| ≤ d₀) :
    |1 / ((v + e₁) * (v + e₂)) - 1 / v ^ 2 + (e₁ + e₂) / v ^ 3| ≤
      (e₁ ^ 2 + |e₁ * e₂| + e₂ ^ 2) / (v - d₀) ^ 4 := by
  have hv_le : v - d₀ ≤ v := by linarith
  have hv_pos : 0 < v := hv.trans_le hv_le
  have h1_le : v - d₀ ≤ v + e₁ := by linarith [(abs_le.mp he₁).1]
  have h2_le : v - d₀ ≤ v + e₂ := by linarith [(abs_le.mp he₂).1]
  have h1_pos : 0 < v + e₁ := hv.trans_le h1_le
  have h2_pos : 0 < v + e₂ := hv.trans_le h2_le
  have hid : 1 / ((v + e₁) * (v + e₂)) - 1 / v ^ 2 + (e₁ + e₂) / v ^ 3 =
      e₁ ^ 2 / (v ^ 3 * (v + e₁)) + e₁ * e₂ / (v ^ 2 * (v + e₁) * (v + e₂)) +
        e₂ ^ 2 / (v ^ 3 * (v + e₂)) := by
    field_simp [hv_pos.ne', h1_pos.ne', h2_pos.ne']
    ring
  rw [hid]
  have ht1 : |e₁ ^ 2 / (v ^ 3 * (v + e₁))| ≤ e₁ ^ 2 / (v - d₀) ^ 4 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg e₁) (by positivity))]
    refine div_le_div_of_nonneg_left (sq_nonneg e₁) (pow_pos hv 4) ?_
    have hpow : (v - d₀) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hv.le hv_le 3
    calc
      (v - d₀) ^ 4 = (v - d₀) ^ 3 * (v - d₀) := by ring
      _ ≤ v ^ 3 * (v + e₁) := mul_le_mul hpow h1_le hv.le (by positivity)
  have ht2 : |e₁ * e₂ / (v ^ 2 * (v + e₁) * (v + e₂))| ≤ |e₁ * e₂| / (v - d₀) ^ 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * (v + e₁) * (v + e₂))]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hv 4) ?_
    have hpow : (v - d₀) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hv.le hv_le 2
    calc
      (v - d₀) ^ 4 = ((v - d₀) ^ 2 * (v - d₀)) * (v - d₀) := by ring
      _ ≤ (v ^ 2 * (v + e₁)) * (v + e₂) :=
        mul_le_mul (mul_le_mul hpow h1_le hv.le (by positivity)) h2_le hv.le (by positivity)
  have ht3 : |e₂ ^ 2 / (v ^ 3 * (v + e₂))| ≤ e₂ ^ 2 / (v - d₀) ^ 4 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg e₂) (by positivity))]
    refine div_le_div_of_nonneg_left (sq_nonneg e₂) (pow_pos hv 4) ?_
    have hpow : (v - d₀) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hv.le hv_le 3
    calc
      (v - d₀) ^ 4 = (v - d₀) ^ 3 * (v - d₀) := by ring
      _ ≤ v ^ 3 * (v + e₂) := mul_le_mul hpow h2_le hv.le (by positivity)
  have htri : |e₁ ^ 2 / (v ^ 3 * (v + e₁)) + e₁ * e₂ / (v ^ 2 * (v + e₁) * (v + e₂)) +
      e₂ ^ 2 / (v ^ 3 * (v + e₂))| ≤
      |e₁ ^ 2 / (v ^ 3 * (v + e₁))| + |e₁ * e₂ / (v ^ 2 * (v + e₁) * (v + e₂))| +
        |e₂ ^ 2 / (v ^ 3 * (v + e₂))| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hsum : e₁ ^ 2 / (v - d₀) ^ 4 + |e₁ * e₂| / (v - d₀) ^ 4 + e₂ ^ 2 / (v - d₀) ^ 4 =
      (e₁ ^ 2 + |e₁ * e₂| + e₂ ^ 2) / (v - d₀) ^ 4 := by ring
  linarith

private lemma pair_sum_quad_err {n : ℕ} (s : Finset (Fin n)) (hcard : s.card = 8)
    (e : Fin n → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, if i < j then e i ^ 2 + |e i * e j| + e j ^ 2 else 0) =
      (13 / 2 : ℝ) * (∑ i ∈ s, e i ^ 2) + (1 / 2 : ℝ) * (∑ i ∈ s, |e i|) ^ 2 := by
  have hsym (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
      2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) =
        (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i := by
    have hswap : (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < i <;> simp [h, hf]
    have hadd : 2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      simp_rw [← Finset.sum_add_distrib]
    rw [hadd]
    have hdiag : (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i =
        ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else f i j) := by
      have h1 (i : Fin n) (hi : i ∈ s) :
          (∑ j ∈ s, if i = j then 0 else f i j) = (∑ j ∈ s, f i j) - f i i := by
        have hpt (j : Fin n) : (if i = j then 0 else f i j) = f i j - (if j = i then f i j else 0) := by
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    rw [hdiag]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [h, hlt, hlt.not_gt]
      · simp [h, hgt, hgt.not_gt]
  have h2 := hsym (fun i j => e i ^ 2 + |e i * e j| + e j ^ 2)
    (fun i j => by dsimp only; rw [mul_comm (e i)]; ring)
  have hfull : (∑ i ∈ s, ∑ j ∈ s, (e i ^ 2 + |e i * e j| + e j ^ 2)) =
      16 * (∑ i ∈ s, e i ^ 2) + (∑ i ∈ s, |e i|) ^ 2 := by
    have h1 : (∑ i ∈ s, ∑ j ∈ s, (e i ^ 2 + |e i * e j| + e j ^ 2)) =
        (∑ i ∈ s, ∑ _j ∈ s, e i ^ 2) + (∑ i ∈ s, ∑ j ∈ s, |e i| * |e j|) +
          (∑ _i ∈ s, ∑ j ∈ s, e j ^ 2) := by
      simp_rw [abs_mul, Finset.sum_add_distrib]
    rw [h1]
    have ha : (∑ i ∈ s, ∑ _j ∈ s, e i ^ 2) = 8 * ∑ i ∈ s, e i ^ 2 := by
      simp [Finset.sum_const, hcard, Finset.mul_sum, mul_comm]
    have hc : (∑ _i ∈ s, ∑ j ∈ s, e j ^ 2) = 8 * ∑ j ∈ s, e j ^ 2 := by
      simp [Finset.sum_const, hcard]
    have hb : (∑ i ∈ s, ∑ j ∈ s, |e i| * |e j|) = (∑ i ∈ s, |e i|) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    rw [ha, hb, hc]; ring
  have hdiag : (∑ i ∈ s, (e i ^ 2 + |e i * e i| + e i ^ 2)) = 3 * ∑ i ∈ s, e i ^ 2 := by
    have hpt (i : Fin n) : e i ^ 2 + |e i * e i| + e i ^ 2 = 3 * e i ^ 2 := by
      rw [← pow_two, abs_of_nonneg (sq_nonneg _)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hfull, hdiag] at h2
  linarith

private lemma pair_sum_linear_err {n : ℕ} (s : Finset (Fin n)) (e : Fin n → ℝ) (w : Fin n → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, if i < j then ((e i + e j : ℝ) : ℂ) * w i * w j else 0) =
      (∑ i ∈ s, (e i : ℂ) * w i) * (∑ j ∈ s, w j) - ∑ i ∈ s, (e i : ℂ) * w i ^ 2 := by
  have hsym (f : Fin n → Fin n → ℂ) (hf : ∀ i j, f i j = f j i) :
      2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) =
        (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i := by
    have hswap : (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < i <;> simp [h, hf]
    have hadd : 2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      simp_rw [← Finset.sum_add_distrib]
    rw [hadd]
    have hdiag : (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i =
        ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else f i j) := by
      have h1 (i : Fin n) (hi : i ∈ s) :
          (∑ j ∈ s, if i = j then 0 else f i j) = (∑ j ∈ s, f i j) - f i i := by
        have hpt (j : Fin n) : (if i = j then 0 else f i j) = f i j - (if j = i then f i j else 0) := by
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    rw [hdiag]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [h, hlt, hlt.not_gt]
      · simp [h, hgt, hgt.not_gt]
  have h2 := hsym (fun i j => ((e i + e j : ℝ) : ℂ) * w i * w j) (fun i j => by push_cast; ring)
  have hfull : (∑ i ∈ s, ∑ j ∈ s, ((e i + e j : ℝ) : ℂ) * w i * w j) =
      2 * ((∑ i ∈ s, (e i : ℂ) * w i) * (∑ j ∈ s, w j)) := by
    have hpt (i j : Fin n) : ((e i + e j : ℝ) : ℂ) * w i * w j =
        ((e i : ℂ) * w i) * w j + w i * ((e j : ℂ) * w j) := by push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ s, ∑ j ∈ s, ((e i : ℂ) * w i) * w j) =
        (∑ i ∈ s, (e i : ℂ) * w i) * (∑ j ∈ s, w j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2' : (∑ i ∈ s, ∑ j ∈ s, w i * ((e j : ℂ) * w j)) =
        (∑ i ∈ s, (e i : ℂ) * w i) * (∑ j ∈ s, w j) := by
      rw [Finset.sum_comm]
      simp_rw [mul_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2']; ring
  have hdiag : (∑ i ∈ s, ((e i + e i : ℝ) : ℂ) * w i * w i) =
      2 * ∑ i ∈ s, (e i : ℂ) * w i ^ 2 := by
    have hpt (i : Fin n) : ((e i + e i : ℝ) : ℂ) * w i * w i = 2 * ((e i : ℂ) * w i ^ 2) := by
      push_cast; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hfull, hdiag] at h2
  linear_combination h2 / 2

/-! ### Part 5: Core Contradiction Under Real-Axis Gauge `a = (x - y) / 2 > 0` -/

private def outerSet (i₀ i₁ : Fin 10) : Finset (Fin 10) :=
  (Finset.univ.erase i₀).erase i₁

private noncomputable def outerMean (z : Configuration 10) (i₀ i₁ : Fin 10) : ℝ :=
  (∑ i ∈ outerSet i₀ i₁, Complex.normSq (z i)) / 8

private noncomputable def outerPoly (z : Configuration 10) (outer : Finset (Fin 10)) : ℂ[X] :=
  ∏ i ∈ outer, (X - C (z i))

private noncomputable def lhsPoly (Q : ℂ[X]) (S T : ℂ) (v : ℝ) : ℂ[X] :=
  let P : ℂ[X] := X ^ 2 - C S * X + C T
  X * P * Polynomial.derivative (Polynomial.derivative Q) +
    (C 2 * X * Polynomial.derivative P - C (10 * (v : ℂ)) * P) * Polynomial.derivative Q -
    (C (88 - 80 * (v : ℂ)) * X + C (90 * ((v : ℂ) - 1) * S)) * Q

private noncomputable def rhsPoly (z : Configuration 10) (outer : Finset (Fin 10))
    (S T : ℂ) (v : ℝ) : ℂ[X] :=
  let P : ℂ[X] := X ^ 2 - C S * X + C T
  ∑ i ∈ outer,
    C (10 * ((Complex.normSq (z i) - v : ℝ) : ℂ) * P.eval (z i)) *
      (∏ j ∈ outer.erase i, (X - C (z j)))

private lemma outerSet_card {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁) :
    (outerSet i₀ i₁).card = 8 := by
  have hi1_mem : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
  simp only [outerSet, Finset.card_erase_of_mem hi1_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

/-- Scalar and norm bounds deduced from the small-deviation assumption `E ≤ 1 / 25` under the
    real-axis gauge `(z i₀ - z i₁) / 2 = a > 0`. -/
private lemma gauge_bounds {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20)
    {a : ℝ} (_ha_pos : 0 < a) (ha_eq : (z i₀ - z i₁) / 2 = (a : ℂ))
    (hE : (∑ i ∈ outerSet i₀ i₁, |Complex.normSq (z i) - outerMean z i₀ i₁|) ≤ 1 / 25) :
    let outer := outerSet i₀ i₁
    let v := outerMean z i₀ i₁
    (∀ i ∈ outer, |Complex.normSq (z i) - v| ≤ 1 / 50) ∧
    (∀ i ∈ outer, ‖z i‖ < 53 / 50) ∧
    (∀ i ∈ outer, z i ≠ 0) ∧
    ((∑ i ∈ outer, z i) = -(z i₀ + z i₁)) ∧
    (‖z i₀ + z i₁‖ < 1 / 15) ∧
    ((vLoQ : ℝ) < v) ∧
    (v < 11 / 10) ∧
    ((TLoQ : ℝ) < ‖z i₀ * z i₁‖) ∧
    (‖z i₀ * z i₁‖ < (THiQ : ℝ)) := by
  intro outer v
  have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
  have houter_card : outer.card = 8 := outerSet_card hi01
  let r (i : Fin 10) : ℝ := Complex.normSq (z i)
  let e (i : Fin 10) : ℝ := r i - v
  let E : ℝ := ∑ i ∈ outer, |e i|
  have hE' : E ≤ 1 / 25 := hE
  -- Zero-sum & individual deviation ceiling `|e i| ≤ 1 / 50`.
  have he_sum : (∑ i ∈ outer, e i) = 0 := by
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, houter_card, nsmul_eq_mul, v,
      outerMean, r, outer]
    ring
  have he_le (i : Fin 10) (hi_mem : i ∈ outer) : |e i| ≤ 1 / 50 := by
    have hsplit_e := Finset.add_sum_erase outer e hi_mem
    have hsplit_abs := Finset.add_sum_erase outer (fun j => |e j|) hi_mem
    have hneg : e i = -(∑ j ∈ outer.erase i, e j) := by linarith only [hsplit_e, he_sum]
    have habs : |e i| ≤ ∑ j ∈ outer.erase i, |e j| := by
      rw [hneg, abs_neg]
      exact Finset.abs_sum_le_sum_abs e (outer.erase i)
    have h2 : 2 * |e i| ≤ E := by linarith only [hsplit_abs, habs]
    linarith only [h2, hE']
  -- Inner pair parameters `S = x + y`, `T = x * y`, `u = a^2`.
  let x : ℂ := z i₀
  let y : ℂ := z i₁
  let S : ℂ := x + y
  let T : ℂ := x * y
  let u : ℝ := a ^ 2
  have hx_eq : x = S / 2 + (a : ℂ) := by
    have h : x - y = 2 * (a : ℂ) := by linear_combination 2 * ha_eq
    dsimp [S]; linear_combination h / 2
  have hy_eq : y = S / 2 - (a : ℂ) := by
    have h : x - y = 2 * (a : ℂ) := by linear_combination 2 * ha_eq
    dsimp [S]; linear_combination -h / 2
  have hdist_u : distanceSq z i₀ i₁ = 4 * u := by
    have h : x - y = 2 * (a : ℂ) := by linear_combination 2 * ha_eq
    change Complex.normSq (x - y) = 4 * u
    rw [h, Complex.normSq_mul, Complex.normSq_ofReal]
    have h2ns : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    rw [h2ns]; dsimp [u]; ring
  have hu_lo : 41 / 400 < u := by linarith only [hdist_lo, hdist_u]
  have hu_hi : u < 11 / 80 := by linarith only [hdist_hi, hdist_u]
  have hT_eq : T = S ^ 2 / 4 - (u : ℂ) := by
    dsimp [T, u]; rw [hx_eq, hy_eq]; push_cast; ring
  have hr_inner_sum : r i₀ + r i₁ = Complex.normSq S / 2 + 2 * u := by
    change Complex.normSq x + Complex.normSq y = Complex.normSq S / 2 + 2 * u
    rw [hx_eq, hy_eq]
    simp only [u, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hr_inner_diff : r i₀ - r i₁ = 2 * a * S.re := by
    change Complex.normSq x - Complex.normSq y = 2 * a * S.re
    rw [hx_eq, hy_eq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  -- Mass identity `8 * v + 2 * u + |S|² / 2 = 9`.
  have hmass_split : r i₀ + r i₁ + ∑ i ∈ outer, r i = 9 := by
    have h1 : r i₀ + ∑ i ∈ Finset.univ.erase i₀, r i = 9 := by
      rw [Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)]
      exact hmass
    have h2 : r i₁ + ∑ i ∈ outer, r i = ∑ i ∈ Finset.univ.erase i₀, r i :=
      Finset.add_sum_erase (Finset.univ.erase i₀) r hi1_mem
    linarith only [h1, h2]
  have hmass_v : 8 * v + 2 * u + Complex.normSq S / 2 = 9 := by
    have hv8 : (∑ i ∈ outer, r i) = 8 * v := by dsimp [v, outerMean, r, outer]; ring
    linarith only [hmass_split, hr_inner_sum, hv8]
  have hS_ns_lt : Complex.normSq S < 1 / 10 := hmid
  have hS_ns_nn : 0 ≤ Complex.normSq S := Complex.normSq_nonneg S
  have hv_coarse_lo : (347 / 320 : ℝ) < v := by linarith only [hmass_v, hu_hi, hS_ns_lt]
  have hv_hi : v < 11 / 10 := by linarith only [hmass_v, hu_lo, hS_ns_nn]
  have hw_norm_lt (i : Fin 10) (hi_mem : i ∈ outer) : ‖z i‖ < 53 / 50 := by
    have hri : r i < (53 / 50 : ℝ) ^ 2 := by
      have h1 := (abs_le.mp (he_le i hi_mem)).2
      dsimp [e] at h1
      linarith only [h1, hv_hi]
    have hns : ‖z i‖ ^ 2 < (53 / 50 : ℝ) ^ 2 := by
      rwa [← Complex.normSq_eq_norm_sq]
    nlinarith only [hns, norm_nonneg (z i)]
  have hw_ne_zero (i : Fin 10) (hi_mem : i ∈ outer) : z i ≠ 0 := by
    have h1 := (abs_le.mp (he_le i hi_mem)).1
    dsimp [e] at h1
    have hpos : 0 < Complex.normSq (z i) := by change 0 < r i; linarith only [h1, hv_coarse_lo]
    exact Complex.normSq_pos.mp hpos
  -- Centroid & 1st Ward moment → `‖S‖ < 1 / 15`.
  have hcenter : (∑ i : Fin 10, z i) = 0 :=
    centered_of_stationary (by norm_num : (5 : ℂ) ≠ 0) hstat
  have houter_sum : (∑ i ∈ outer, z i) = -S := by
    have h1 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀)
    have h2 : z i₁ + ∑ i ∈ outer, z i = ∑ i ∈ Finset.univ.erase i₀, z i :=
      Finset.add_sum_erase (Finset.univ.erase i₀) z hi1_mem
    dsimp [S, x, y]; linear_combination h1 + h2 + hcenter
  have hward1 : (∑ i : Fin 10, (r i : ℂ) * z i) = 0 := by
    have hw := ward_identity hi hstat 1
    have hp1 : powerMoment z 1 = 0 := by simpa [powerMoment] using hcenter
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
      hp1, mul_zero, zero_mul, sub_self, add_zero, pow_one] at hw
    have h10 : (2 : ℂ) * 5 ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hw).resolve_left h10
  have hward_outer :
      ((v - (r i₀ + r i₁) / 2 : ℝ) : ℂ) * S - ((r i₀ - r i₁ : ℝ) : ℂ) * (a : ℂ) =
        ∑ i ∈ outer, (e i : ℂ) * z i := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i => (r i : ℂ) * z i) (Finset.mem_univ i₀)
    have h2 : (r i₁ : ℂ) * z i₁ + ∑ i ∈ outer, (r i : ℂ) * z i =
        ∑ i ∈ Finset.univ.erase i₀, (r i : ℂ) * z i :=
      Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => (r i : ℂ) * z i) hi1_mem
    have h3 : (∑ i ∈ outer, (r i : ℂ) * z i) = -((r i₀ : ℂ) * x + (r i₁ : ℂ) * y) := by
      dsimp [x, y]; linear_combination h1 + h2 + hward1
    have h4 : (∑ i ∈ outer, (e i : ℂ) * z i) =
        (∑ i ∈ outer, (r i : ℂ) * z i) - (v : ℂ) * (∑ i ∈ outer, z i) := by
      simp only [e, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h4, h3, houter_sum, hx_eq, hy_eq]
    push_cast
    ring
  have hS_norm_lt : ‖S‖ < 1 / 15 := by
    let lhs : ℂ := ((v - (r i₀ + r i₁) / 2 : ℝ) : ℂ) * S - ((r i₀ - r i₁ : ℝ) : ℂ) * (a : ℂ)
    let c1 : ℝ := v - 3 * u - Complex.normSq S / 4
    let c2 : ℝ := v - u - Complex.normSq S / 4
    have hlhs_re : lhs.re = c1 * S.re := by
      simp only [lhs, c1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hr_inner_sum, hr_inner_diff]
      dsimp [u]; ring
    have hlhs_im : lhs.im = c2 * S.im := by
      simp only [lhs, c2, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hr_inner_sum, hr_inner_diff]
      ring
    have hc1_pos : (3 / 5 : ℝ) * (53 / 50) < c1 := by
      dsimp [c1]; linarith only [hv_coarse_lo, hu_hi, hS_ns_lt]
    have hc1_le_c2 : c1 ≤ c2 := by dsimp [c1, c2]; linarith only [hu_lo]
    have hlhs_ns : c1 ^ 2 * Complex.normSq S ≤ Complex.normSq lhs := by
      have hsq_le : c1 ^ 2 ≤ c2 ^ 2 := by nlinarith only [hc1_pos, hc1_le_c2]
      have hns_lhs : Complex.normSq lhs = c1 ^ 2 * S.re ^ 2 + c2 ^ 2 * S.im ^ 2 := by
        rw [Complex.normSq_apply, hlhs_re, hlhs_im]; ring
      have hns_S : Complex.normSq S = S.re ^ 2 + S.im ^ 2 := by
        rw [Complex.normSq_apply]; ring
      rw [hns_lhs, hns_S]
      nlinarith only [hsq_le, sq_nonneg S.re, sq_nonneg S.im]
    have hlhs_norm_ge : c1 * ‖S‖ ≤ ‖lhs‖ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlhs_ns
      by_contra hlt
      push_neg at hlt
      have h1 : ‖lhs‖ ^ 2 < (c1 * ‖S‖) ^ 2 := by nlinarith only [hlt, norm_nonneg lhs]
      rw [mul_pow] at h1
      linarith only [hlhs_ns, h1]
    have hlhs_norm_le : ‖lhs‖ ≤ E * (53 / 50) := by
      change ‖((v - (r i₀ + r i₁) / 2 : ℝ) : ℂ) * S - ((r i₀ - r i₁ : ℝ) : ℂ) * (a : ℂ)‖ ≤ _
      rw [hward_outer]
      calc
        ‖∑ i ∈ outer, (e i : ℂ) * z i‖ ≤ ∑ i ∈ outer, ‖(e i : ℂ) * z i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ outer, |e i| * (53 / 50) := by
          refine Finset.sum_le_sum fun i hi_mem => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hw_norm_lt i hi_mem).le (abs_nonneg _)
        _ = E * (53 / 50) := by rw [← Finset.sum_mul]
    have hE_bound : E * (53 / 50) ≤ (1 / 25 : ℝ) * (53 / 50) := by linarith only [hE']
    by_cases hS0 : ‖S‖ = 0
    · linarith only [hS0]
    · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)
      have hstrict : (3 / 5 : ℝ) * (53 / 50) * ‖S‖ < c1 * ‖S‖ :=
        mul_lt_mul_of_pos_right hc1_pos hSpos
      linarith only [hstrict, hlhs_norm_ge, hlhs_norm_le, hE_bound]
  -- Improved `v` and `T` bounds.
  have hS_ns_imp : Complex.normSq S < (1 / 15 : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [norm_nonneg S, hS_norm_lt]
  have hv_lo : (vLoQ : ℝ) < v := by
    have hv_val : (vLoQ : ℝ) = (9 - 2 * (11 / 80 : ℝ) - (1 / 15 : ℝ) ^ 2 / 2) / 8 := by
      unfold vLoQ uHiQ sQ; push_cast; ring
    linarith only [hmass_v, hu_hi, hS_ns_imp, hv_val]
  have hT_hi : ‖T‖ < (THiQ : ℝ) := by
    have hTHi_val : (THiQ : ℝ) = 11 / 80 + (1 / 15 : ℝ) ^ 2 / 4 := by
      unfold THiQ uHiQ sQ; push_cast; ring
    have htri : ‖T‖ ≤ ‖S ^ 2 / 4‖ + ‖(u : ℂ)‖ := by
      rw [hT_eq]; exact norm_sub_le _ _
    have h1 : ‖S ^ 2 / 4‖ = ‖S‖ ^ 2 / 4 := by rw [norm_div, norm_pow]; norm_num
    have h2 : ‖(u : ℂ)‖ = u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hu_lo])]
    rw [h1, h2] at htri
    nlinarith only [htri, hu_hi, hS_norm_lt, norm_nonneg S, hTHi_val]
  have hT_lo : (TLoQ : ℝ) < ‖T‖ := by
    have hTLo_val : (TLoQ : ℝ) = 41 / 400 - (1 / 15 : ℝ) ^ 2 / 4 := by
      unfold TLoQ uLoQ sQ; push_cast; ring
    have htri : ‖(u : ℂ)‖ - ‖S ^ 2 / 4‖ ≤ ‖T‖ := by
      have h := norm_sub_norm_le (u : ℂ) (S ^ 2 / 4)
      have hneg : ‖(u : ℂ) - S ^ 2 / 4‖ = ‖T‖ := by
        rw [hT_eq, ← norm_neg]; congr 1; ring
      linarith only [h, hneg]
    have h1 : ‖S ^ 2 / 4‖ = ‖S‖ ^ 2 / 4 := by rw [norm_div, norm_pow]; norm_num
    have h2 : ‖(u : ℂ)‖ = u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hu_lo])]
    rw [h1, h2] at htri
    nlinarith only [htri, hu_lo, hS_norm_lt, norm_nonneg S, hTLo_val]
  exact ⟨he_le, hw_norm_lt, hw_ne_zero, houter_sum, hS_norm_lt, hv_lo, hv_hi, hT_lo, hT_hi⟩

/-- Polynomial interpolation identity `lhsPoly Q S T v = rhsPoly z outer S T v` and top coefficients
    of `Q = ∏_{i ∈ outer} (X - z_i)`. -/
private lemma gauge_poly_eq {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (houter_sum : (∑ i ∈ outerSet i₀ i₁, z i) = -(z i₀ + z i₁)) :
    let outer := outerSet i₀ i₁
    let v := outerMean z i₀ i₁
    let S := z i₀ + z i₁
    let T := z i₀ * z i₁
    let Q := outerPoly z outer
    lhsPoly Q S T v = rhsPoly z outer S T v ∧
    Q.coeff 8 = 1 ∧
    Q.coeff 7 = S ∧
    Q.coeff 6 = ∑ i ∈ outer, ∑ j ∈ outer, if i < j then z i * z j else 0 := by
  intro outer v S T Q
  have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
  have houter_card : outer.card = 8 := outerSet_card hi01
  let x : ℂ := z i₀
  let y : ℂ := z i₁
  let P : ℂ[X] := X ^ 2 - C S * X + C T
  let Q_div (i : Fin 10) : ℂ[X] := ∏ j ∈ outer.erase i, (X - C (z j))
  have hP_fac : P = (X - C x) * (X - C y) := by
    dsimp [P, S, T, x, y]; simp only [map_add, map_mul]; ring
  have hQ_deg : Q.natDegree ≤ 8 := by
    dsimp only [Q, outerPoly]
    calc
      (∏ i ∈ outer, (X - C (z i))).natDegree ≤ ∑ i ∈ outer, (X - C (z i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ = 8 := by simp [houter_card]
  have hQ_gt8 (k : ℕ) (hk : 9 ≤ k) : Q.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ_rev := prod_X_sub_C_coeff_rev outer z
  have hQ_sym := prod_one_sub_C_X_coeffs outer z
  have hq8 : Q.coeff 8 = 1 := by
    have := hQ_rev 0 (by omega)
    rw [houter_card] at this
    simpa [Q, outerPoly] using this.trans hQ_sym.1
  have hq7 : Q.coeff 7 = S := by
    have := hQ_rev 1 (by omega)
    rw [houter_card] at this
    have h1 : Q.coeff 7 = -(∑ i ∈ outer, z i) := this.trans hQ_sym.2.1
    rw [h1, houter_sum, neg_neg]
  have hq6_sym : Q.coeff 6 = ∑ i ∈ outer, ∑ j ∈ outer, if i < j then z i * z j else 0 := by
    have := hQ_rev 2 (by omega)
    rw [houter_card] at this
    exact this.trans hQ_sym.2.2
  have hQ_div_deg (i : Fin 10) (hi_mem : i ∈ outer) : (Q_div i).natDegree ≤ 7 := by
    calc
      (Q_div i).natDegree ≤ ∑ j ∈ outer.erase i, (X - C (z j)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ = 7 := by simp [Finset.card_erase_of_mem hi_mem, houter_card]
  have hL_ge8 (j : ℕ) (hj : 8 ≤ j) : (lhsPoly Q S T v).coeff j = 0 := by
    dsimp only [lhsPoly]
    rw [L_poly_coeff_formula Q S T v j (by omega)]
    by_cases hj8 : j = 8
    · subst hj8
      rw [show (8 : ℕ) - 1 = 7 by rfl, hq7, hq8, hQ_gt8 9 le_rfl]
      ring
    · by_cases hj9 : j = 9
      · subst hj9
        rw [hQ_gt8 10 (by omega)]
        norm_num
      · rw [hQ_gt8 (j - 1) (by omega), hQ_gt8 j (by omega), hQ_gt8 (j + 1) (by omega)]
        ring
  have hR_ge8 (j : ℕ) (hj : 8 ≤ j) : (rhsPoly z outer S T v).coeff j = 0 := by
    dsimp only [rhsPoly]
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun i hi_mem => ?_
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQ_div_deg i hi_mem) (by omega)),
      mul_zero]
  have heval_eq (i : Fin 10) (hi_mem : i ∈ outer) :
      (lhsPoly Q S T v).eval (z i) = (rhsPoly z outer S T v).eval (z i) := by
    have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi_mem).2).1
    have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi_mem).1
    obtain ⟨hQfac, hQd1, hQd2⟩ := prod_X_sub_C_deriv_at_root outer z hi_mem
    have hQ0 : Q.eval (z i) = 0 := by change (∏ j ∈ outer, (X - C (z j))).eval (z i) = 0; rw [hQfac]; simp
    have hQdiv_d : (Polynomial.derivative (Q_div i)).eval (z i) =
        (Q_div i).eval (z i) * ∑ j ∈ outer.erase i, (z i - z j)⁻¹ := by
      refine prod_X_sub_C_deriv_div (outer.erase i) z (z i) fun j hj => ?_
      exact hi.ne (Finset.mem_erase.mp hj).1.symm
    have hforce_split :
        force z i = (z i - x)⁻¹ + (z i - y)⁻¹ + ∑ j ∈ outer.erase i, (z i - z j)⁻¹ := by
      unfold force
      have h1 := Finset.add_sum_erase Finset.univ (fun j => if i = j then (0 : ℂ) else (z i - z j)⁻¹)
        (Finset.mem_univ i₀)
      have h2 : (if i = i₁ then (0 : ℂ) else (z i - z i₁)⁻¹) +
          ∑ j ∈ outer, (if i = j then (0 : ℂ) else (z i - z j)⁻¹) =
          ∑ j ∈ Finset.univ.erase i₀, (if i = j then (0 : ℂ) else (z i - z j)⁻¹) :=
        Finset.add_sum_erase (Finset.univ.erase i₀)
          (fun j => if i = j then (0 : ℂ) else (z i - z j)⁻¹) hi1_mem
      have h3 := Finset.add_sum_erase outer
        (fun j => if i = j then (0 : ℂ) else (z i - z j)⁻¹) hi_mem
      simp only [if_neg hne0, if_neg hne1, if_true, zero_add] at h1 h2 h3
      have h4 : (∑ j ∈ outer.erase i, if i = j then (0 : ℂ) else (z i - z j)⁻¹) =
          ∑ j ∈ outer.erase i, (z i - z j)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_erase.mp hj).1.symm]
      dsimp [x, y]; linear_combination -h1 - h2 - h3 + h4
    have hstat_i := hstat i
    rw [hforce_split] at hstat_i
    have hP_eval : P.eval (z i) = (z i - x) * (z i - y) := by rw [hP_fac]; simp
    have hP'_eval : (Polynomial.derivative P).eval (z i) = (z i - y) + (z i - x) := by
      rw [hP_fac, Polynomial.derivative_mul]; simp
    have hP_force : P.eval (z i) * ((z i - x)⁻¹ + (z i - y)⁻¹) =
        (Polynomial.derivative P).eval (z i) := by
      have hx_ne : z i - x ≠ 0 := sub_ne_zero.mpr (hi.ne hne0)
      have hy_ne : z i - y ≠ 0 := sub_ne_zero.mpr (hi.ne hne1)
      rw [hP_eval, hP'_eval]
      field_simp [hx_ne, hy_ne]
    have hL_eval : (lhsPoly Q S T v).eval (z i) =
        z i * P.eval (z i) * (Polynomial.derivative (Polynomial.derivative Q)).eval (z i) +
          (2 * z i * (Polynomial.derivative P).eval (z i) - 10 * (v : ℂ) * P.eval (z i)) *
            (Polynomial.derivative Q).eval (z i) := by
      simp [lhsPoly, P, hQ0]
    have hLHS : (lhsPoly Q S T v).eval (z i) =
        10 * ((Complex.normSq (z i) - v : ℝ) : ℂ) * P.eval (z i) * (Q_div i).eval (z i) := by
      rw [hL_eval]
      change z i * P.eval (z i) * (Polynomial.derivative (Polynomial.derivative (∏ j ∈ outer, (X - C (z j))))).eval (z i) +
        (2 * z i * (Polynomial.derivative P).eval (z i) - 10 * (v : ℂ) * P.eval (z i)) *
          (Polynomial.derivative (∏ j ∈ outer, (X - C (z j)))).eval (z i) = _
      rw [hQd1, hQd2, hQdiv_d]
      have hmul := congrArg (fun w : ℂ => 2 * z i * P.eval (z i) * (Q_div i).eval (z i) * w) hstat_i
      dsimp only at hmul
      have hzc : z i * conj (z i) = (Complex.normSq (z i) : ℂ) := by
        rw [Complex.mul_conj]
      have hre : 10 * ((Complex.normSq (z i) - v : ℝ) : ℂ) =
          10 * (Complex.normSq (z i) : ℂ) - 10 * (v : ℂ) := by
        push_cast; ring
      linear_combination hmul +
        2 * z i * (Q_div i).eval (z i) * hP_force.symm +
        10 * P.eval (z i) * (Q_div i).eval (z i) * hzc +
        P.eval (z i) * (Q_div i).eval (z i) * hre.symm
    have hRHS : (rhsPoly z outer S T v).eval (z i) =
        10 * ((Complex.normSq (z i) - v : ℝ) : ℂ) * P.eval (z i) * (Q_div i).eval (z i) := by
      dsimp only [rhsPoly]
      rw [Polynomial.eval_finset_sum, Finset.sum_eq_single i]
      · simp [P, Q_div]
      · intro j hj hji
        simp only [eval_mul, eval_C]
        have hzero : (Q_div j).eval (z i) = 0 := by
          dsimp [Q_div]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi_mem⟩) (by simp)
        rw [hzero, mul_zero]
      · intro hnot; exact (hnot hi_mem).elim
    exact hLHS.trans hRHS.symm
  have hLR : lhsPoly Q S T v = rhsPoly z outer S T v := by
    by_contra hne
    let D : ℂ[X] := lhsPoly Q S T v - rhsPoly z outer S T v
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    have hD_deg : D.natDegree < 8 := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hD_ne]
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      simp [D, hL_ge8 j hj, hR_ge8 j hj]
    have hsub : outer.image z ⊆ D.roots.toFinset := by
      intro w hw
      obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne]
      simp [D, heval_eq i hi_mem]
    have hcard_img : (outer.image z).card = 8 := by
      rw [Finset.card_image_of_injective _ hi, houter_card]
    have hcard_le : (outer.image z).card ≤ D.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
    omega
  exact ⟨hLR, hq8, hq7, hq6_sym⟩

/-- Downward coefficient recurrence `j = 7, 6, 5, 4, 3` giving `‖Q.coeff 2‖ ≤ U2Q` and
    `L6Q ≤ ‖Q.coeff 6‖`. -/
private lemma gauge_coeff_bounds {z : Configuration 10}
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hE : (∑ i ∈ outerSet i₀ i₁, |Complex.normSq (z i) - outerMean z i₀ i₁|) ≤ 1 / 25)
    (hw_norm_lt : ∀ i ∈ outerSet i₀ i₁, ‖z i‖ < 53 / 50)
    (hS_norm_lt : ‖z i₀ + z i₁‖ < 1 / 15)
    (hv_lo : (vLoQ : ℝ) < outerMean z i₀ i₁)
    (hv_hi : outerMean z i₀ i₁ < 11 / 10)
    (hT_lo : (TLoQ : ℝ) < ‖z i₀ * z i₁‖)
    (hT_hi : ‖z i₀ * z i₁‖ < (THiQ : ℝ))
    (hLR : lhsPoly (outerPoly z (outerSet i₀ i₁)) (z i₀ + z i₁) (z i₀ * z i₁) (outerMean z i₀ i₁) =
      rhsPoly z (outerSet i₀ i₁) (z i₀ + z i₁) (z i₀ * z i₁) (outerMean z i₀ i₁))
    (hq8 : (outerPoly z (outerSet i₀ i₁)).coeff 8 = 1)
    (hq7 : (outerPoly z (outerSet i₀ i₁)).coeff 7 = z i₀ + z i₁) :
    ‖(outerPoly z (outerSet i₀ i₁)).coeff 2‖ ≤ (U2Q : ℝ) ∧
    (L6Q : ℝ) ≤ ‖(outerPoly z (outerSet i₀ i₁)).coeff 6‖ := by
  let outer := outerSet i₀ i₁
  let v := outerMean z i₀ i₁
  let S := z i₀ + z i₁
  let T := z i₀ * z i₁
  let Q := outerPoly z outer
  let P : ℂ[X] := X ^ 2 - C S * X + C T
  let Q_div (i : Fin 10) : ℂ[X] := ∏ j ∈ outer.erase i, (X - C (z j))
  let e (i : Fin 10) : ℝ := Complex.normSq (z i) - v
  let E : ℝ := ∑ i ∈ outer, |e i|
  have houter_card : outer.card = 8 := outerSet_card hi01
  have hE' : E ≤ 1 / 25 := hE
  have hv_gt1 : (1 : ℝ) < v := by
    have hvLo_gt1 : (1 : ℝ) < (vLoQ : ℝ) := by unfold vLoQ uHiQ sQ; norm_num
    linarith only [hvLo_gt1, hv_lo]
  have hQ_div_deg (i : Fin 10) (hi_mem : i ∈ outer) : (Q_div i).natDegree ≤ 7 := by
    calc
      (Q_div i).natDegree ≤ ∑ j ∈ outer.erase i, (X - C (z j)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ = 7 := by simp [Finset.card_erase_of_mem hi_mem, houter_card]
  have hP_bound (i : Fin 10) (hi_mem : i ∈ outer) : ‖P.eval (z i)‖ ≤ (pUpperQ : ℝ) := by
    have hpu : (pUpperQ : ℝ) = (53 / 50 : ℝ) ^ 2 + (1 / 15 : ℝ) * (53 / 50 : ℝ) + (THiQ : ℝ) := by
      unfold pUpperQ R0Q sQ; push_cast; ring
    have hev : P.eval (z i) = z i ^ 2 - S * z i + T := by simp [P]
    rw [hev]
    have htri : ‖z i ^ 2 - S * z i + T‖ ≤ ‖z i‖ ^ 2 + ‖S‖ * ‖z i‖ + ‖T‖ := by
      calc
        ‖z i ^ 2 - S * z i + T‖ ≤ ‖z i ^ 2 - S * z i‖ + ‖T‖ := norm_add_le _ _
        _ ≤ (‖z i ^ 2‖ + ‖S * z i‖) + ‖T‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖z i‖ ^ 2 + ‖S‖ * ‖z i‖ + ‖T‖ := by rw [norm_pow, norm_mul]
    have hw := (hw_norm_lt i hi_mem).le
    have h1 : ‖z i‖ ^ 2 ≤ (53 / 50 : ℝ) ^ 2 := by nlinarith only [hw, norm_nonneg (z i)]
    have h2 : ‖S‖ * ‖z i‖ ≤ (1 / 15 : ℝ) * (53 / 50 : ℝ) :=
      mul_le_mul hS_norm_lt.le hw (norm_nonneg _) (by norm_num)
    linarith only [htri, h1, h2, hT_hi, hpu]
  have hR_bound (j : ℕ) (hj : j ≤ 7) (B : ℕ → ℝ) (hB : ∀ k ∈ Finset.Ico (j + 1) 9, ‖Q.coeff k‖ ≤ B k) :
      ‖(rhsPoly z outer S T v).coeff j‖ ≤
        10 * (1 / 25 : ℝ) * (pUpperQ : ℝ) *
          ∑ k ∈ Finset.Ico (j + 1) 9, B k * (53 / 50 : ℝ) ^ (k - j - 1) := by
    dsimp only [rhsPoly]
    rw [Polynomial.finset_sum_coeff]
    have hqdiv_b (i : Fin 10) (hi_mem : i ∈ outer) :
        ‖(Q_div i).coeff j‖ ≤ ∑ k ∈ Finset.Ico (j + 1) 9, B k * (53 / 50 : ℝ) ^ (k - j - 1) := by
      have hfac := (prod_X_sub_C_deriv_at_root outer z hi_mem).1
      rw [synthetic_div_coeff Q (Q_div i) (z i) hfac (hQ_div_deg i hi_mem) j hj]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hB k hk)
        (pow_le_pow_left₀ (norm_nonneg _) (hw_norm_lt i hi_mem).le _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB k hk))
    have hpu_nn : (0 : ℝ) ≤ (pUpperQ : ℝ) := by simp only [pUpperQ, R0Q, THiQ, uHiQ, sQ]; norm_num
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (j + 1) 9, B k * (53 / 50 : ℝ) ^ (k - j - 1) :=
      Finset.sum_nonneg fun k hk => mul_nonneg ((norm_nonneg _).trans (hB k hk)) (by positivity)
    calc
      ‖∑ i ∈ outer, (C (10 * (e i : ℂ) * P.eval (z i)) * Q_div i).coeff j‖
        ≤ ∑ i ∈ outer, ‖(C (10 * (e i : ℂ) * P.eval (z i)) * Q_div i).coeff j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ outer, |e i| * (10 * (pUpperQ : ℝ) *
            ∑ k ∈ Finset.Ico (j + 1) 9, B k * (53 / 50 : ℝ) ^ (k - j - 1)) := by
          refine Finset.sum_le_sum fun i hi_mem => ?_
          rw [Polynomial.coeff_C_mul, norm_mul, norm_mul, norm_mul,
            show ‖(10 : ℂ)‖ = 10 by norm_num, Complex.norm_real, Real.norm_eq_abs]
          have h1 : 10 * |e i| * ‖P.eval (z i)‖ * ‖(Q_div i).coeff j‖ =
              |e i| * (10 * (‖P.eval (z i)‖ * ‖(Q_div i).coeff j‖)) := by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [mul_assoc (10 : ℝ)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 10)
          exact mul_le_mul (hP_bound i hi_mem) (hqdiv_b i hi_mem) (norm_nonneg _) hpu_nn
      _ = E * (10 * (pUpperQ : ℝ) *
            ∑ k ∈ Finset.Ico (j + 1) 9, B k * (53 / 50 : ℝ) ^ (k - j - 1)) := by
          rw [← Finset.sum_mul]
      _ ≤ (1 / 25 : ℝ) * (10 * (pUpperQ : ℝ) *
            ∑ k ∈ Finset.Ico (j + 1) 9, B k * (53 / 50 : ℝ) ^ (k - j - 1)) := by
          exact mul_le_mul_of_nonneg_right hE' (mul_nonneg (by positivity) hsum_nn)
      _ = _ := by ring
  have hrec_step (j : ℕ) (hj3 : 3 ≤ j) (hj7 : j ≤ 7) (Uj Ujp1 Ej : ℝ)
      (hUj : ‖Q.coeff j‖ ≤ Uj) (hUjp1 : ‖Q.coeff (j + 1)‖ ≤ Ujp1)
      (hEj : ‖(rhsPoly z outer S T v).coeff j‖ ≤ Ej) :
      ‖Q.coeff (j - 1)‖ ≤
        (1 / 15 : ℝ) * Uj +
          (((j : ℝ) + 1) * (11 - (j : ℝ)) / ((9 - (j : ℝ)) * ((j : ℝ) - 1))) * (THiQ : ℝ) * Ujp1 +
          Ej / ((9 - (j : ℝ)) * ((j : ℝ) - 1)) := by
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff j) hLR
    dsimp only [lhsPoly] at hcoeff
    rw [L_poly_coeff_formula Q S T v j (by omega)] at hcoeff
    let A : ℝ := ((j : ℝ) - 9) * ((j : ℝ) + 10 - 10 * v)
    have hAC : (((j : ℂ) - 9) * ((j : ℂ) + 10 - 10 * (v : ℂ))) = (A : ℂ) := by
      dsimp [A]; push_cast; ring
    have hjR3 : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    have hjR7 : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
    have hden_pos : 0 < (9 - (j : ℝ)) * ((j : ℝ) - 1) := by nlinarith only [hjR3, hjR7]
    have hA_neg : A < -((9 - (j : ℝ)) * ((j : ℝ) - 1)) := by
      dsimp [A]; nlinarith only [hv_hi, hjR3, hjR7]
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hA_neg, hden_pos])
    have hA_abs : (9 - (j : ℝ)) * ((j : ℝ) - 1) < |A| := by
      rw [abs_of_neg (by linarith only [hA_neg, hden_pos])]; linarith only [hA_neg]
    have hsolve : Q.coeff (j - 1) =
        S * Q.coeff j +
          ((A : ℂ)⁻¹ * (-(((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ)) * T * Q.coeff (j + 1)) +
            (rhsPoly z outer S T v).coeff j)) := by
      rw [hAC] at hcoeff
      have h1 : (A : ℂ) * (Q.coeff (j - 1) - S * Q.coeff j) =
          -(((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ)) * T * Q.coeff (j + 1)) +
            (rhsPoly z outer S T v).coeff j := by
        linear_combination hcoeff
      have h2 := congrArg (fun w : ℂ => (A : ℂ)⁻¹ * w) h1
      dsimp only at h2
      rw [← mul_assoc, inv_mul_cancel₀ hA_ne, one_mul] at h2
      linear_combination h2
    have htri : ‖Q.coeff (j - 1)‖ ≤
        ‖S‖ * ‖Q.coeff j‖ +
          (|((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| * ‖T‖ * ‖Q.coeff (j + 1)‖ +
            ‖(rhsPoly z outer S T v).coeff j‖) / |A| := by
      rw [hsolve]
      have h1 := norm_add_le (S * Q.coeff j)
        ((A : ℂ)⁻¹ * (-(((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ)) * T * Q.coeff (j + 1)) +
          (rhsPoly z outer S T v).coeff j))
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := norm_add_le (-(((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ)) * T * Q.coeff (j + 1)))
        ((rhsPoly z outer S T v).coeff j)
      rw [norm_neg, norm_mul, norm_mul] at h2
      have h3 : ‖((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ))‖ = |((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| := by
        have hcast : ((j : ℂ) + 1) * ((j : ℂ) - 10 * (v : ℂ)) =
            ((((j : ℝ) + 1) * ((j : ℝ) - 10 * v) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      rw [h3] at h2
      have hinv_le := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (abs_nonneg A))
      have hdiv : |A|⁻¹ * (|((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| * ‖T‖ * ‖Q.coeff (j + 1)‖ +
          ‖(rhsPoly z outer S T v).coeff j‖) =
          (|((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| * ‖T‖ * ‖Q.coeff (j + 1)‖ +
            ‖(rhsPoly z outer S T v).coeff j‖) / |A| := by
        rw [div_eq_inv_mul]
      linarith only [h1, hinv_le, hdiv]
    have hnum_le : |((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| ≤ ((j : ℝ) + 1) * (11 - (j : ℝ)) := by
      have hneg : ((j : ℝ) + 1) * ((j : ℝ) - 10 * v) < 0 := by nlinarith only [hv_gt1, hjR3, hjR7]
      rw [abs_of_neg hneg]; nlinarith only [hv_hi, hjR3, hjR7]
    have hS_term : ‖S‖ * ‖Q.coeff j‖ ≤ (1 / 15 : ℝ) * Uj :=
      mul_le_mul hS_norm_lt.le hUj (norm_nonneg _) (by norm_num)
    have hT_nn : (0 : ℝ) ≤ (THiQ : ℝ) := by unfold THiQ uHiQ sQ; norm_num
    have hUjp1_nn : 0 ≤ Ujp1 := (norm_nonneg _).trans hUjp1
    have hEj_nn : 0 ≤ Ej := (norm_nonneg _).trans hEj
    have hnum_pos : 0 ≤ ((j : ℝ) + 1) * (11 - (j : ℝ)) := by nlinarith only [hjR3, hjR7]
    have hT_term : |((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| * ‖T‖ * ‖Q.coeff (j + 1)‖ ≤
        ((j : ℝ) + 1) * (11 - (j : ℝ)) * (THiQ : ℝ) * Ujp1 := by
      have h1 := mul_le_mul hnum_le hT_hi.le (norm_nonneg T) hnum_pos
      exact mul_le_mul h1 hUjp1 (norm_nonneg _) (mul_nonneg hnum_pos hT_nn)
    have hdiv_le :
        (|((j : ℝ) + 1) * ((j : ℝ) - 10 * v)| * ‖T‖ * ‖Q.coeff (j + 1)‖ +
          ‖(rhsPoly z outer S T v).coeff j‖) / |A| ≤
        (((j : ℝ) + 1) * (11 - (j : ℝ)) * (THiQ : ℝ) * Ujp1 + Ej) / ((9 - (j : ℝ)) * ((j : ℝ) - 1)) := by
      exact div_le_div₀ (add_nonneg (mul_nonneg (mul_nonneg hnum_pos hT_nn) hUjp1_nn) hEj_nn)
        (add_le_add hT_term hEj) hden_pos hA_abs.le
    have hrew :
        (((j : ℝ) + 1) * (11 - (j : ℝ)) * (THiQ : ℝ) * Ujp1 + Ej) / ((9 - (j : ℝ)) * ((j : ℝ) - 1)) =
        (((j : ℝ) + 1) * (11 - (j : ℝ)) / ((9 - (j : ℝ)) * ((j : ℝ) - 1))) * (THiQ : ℝ) * Ujp1 +
          Ej / ((9 - (j : ℝ)) * ((j : ℝ) - 1)) := by
      field_simp [hden_pos.ne']
    linarith only [htri, hS_term, hdiv_le, hrew]
  -- Run recurrence `j = 7, 6, 5, 4, 3` to get `‖Q.coeff 2‖ ≤ U2Q` and `L6Q ≤ ‖Q.coeff 6‖`.
  have hB8 : ‖Q.coeff 8‖ ≤ (U8Q : ℝ) := by rw [hq8]; simp [U8Q]
  have hB7 : ‖Q.coeff 7‖ ≤ (U7Q : ℝ) := by
    rw [hq7]; simpa [U7Q, sQ] using hS_norm_lt.le
  have hE7 : ‖(rhsPoly z outer S T v).coeff 7‖ ≤ (E7Q : ℝ) := by
    have h := hR_bound 7 le_rfl (fun _ => (U8Q : ℝ)) (fun k hk => by
      have hk8 : k = 8 := by simp only [Finset.mem_Ico] at hk; omega
      subst hk8; exact hB8)
    have hIco : Finset.Ico 8 9 = {8} := by decide
    rw [hIco, Finset.sum_singleton] at h
    have hEq : (E7Q : ℝ) = 10 * (1 / 25 : ℝ) * (pUpperQ : ℝ) * ((U8Q : ℝ) * (53 / 50 : ℝ) ^ (8 - 7 - 1)) := by
      unfold E7Q epsQ; push_cast; ring
    linarith only [h, hEq]
  have hB6 : ‖Q.coeff 6‖ ≤ (U6Q : ℝ) := by
    have h := hrec_step 7 (by omega) le_rfl (U7Q : ℝ) (U8Q : ℝ) (E7Q : ℝ) hB7 hB8 hE7
    have hU6 : (U6Q : ℝ) = (1 / 15 : ℝ) * (U7Q : ℝ) +
        (((7 : ℝ) + 1) * (11 - (7 : ℝ)) / ((9 - (7 : ℝ)) * ((7 : ℝ) - 1))) * (THiQ : ℝ) * (U8Q : ℝ) +
        (E7Q : ℝ) / ((9 - (7 : ℝ)) * ((7 : ℝ) - 1)) := by
      unfold U6Q sQ; push_cast; ring
    simpa [hU6] using h
  have hE6 : ‖(rhsPoly z outer S T v).coeff 6‖ ≤ (E6Q : ℝ) := by
    have h := hR_bound 6 (by omega) (fun k => if k = 7 then (U7Q : ℝ) else (U8Q : ℝ)) (fun k hk => by
      simp only [Finset.mem_Ico] at hk
      have : k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl <;> simp [hB7, hB8])
    have hIco : Finset.Ico 7 9 = {7, 8} := by decide
    rw [hIco, Finset.sum_pair (by decide)] at h
    simp only [ite_true, show (8 : ℕ) ≠ 7 by decide, ite_false] at h
    have hEq : (E6Q : ℝ) = 10 * (1 / 25 : ℝ) * (pUpperQ : ℝ) *
        ((U7Q : ℝ) * (53 / 50 : ℝ) ^ (7 - 6 - 1) + (U8Q : ℝ) * (53 / 50 : ℝ) ^ (8 - 6 - 1)) := by
      unfold E6Q epsQ R0Q; push_cast; ring
    linarith only [h, hEq]
  have hB5 : ‖Q.coeff 5‖ ≤ (U5Q : ℝ) := by
    have h := hrec_step 6 (by omega) (by omega) (U6Q : ℝ) (U7Q : ℝ) (E6Q : ℝ) hB6 hB7 hE6
    have hU5 : (U5Q : ℝ) = (1 / 15 : ℝ) * (U6Q : ℝ) +
        (((6 : ℝ) + 1) * (11 - (6 : ℝ)) / ((9 - (6 : ℝ)) * ((6 : ℝ) - 1))) * (THiQ : ℝ) * (U7Q : ℝ) +
        (E6Q : ℝ) / ((9 - (6 : ℝ)) * ((6 : ℝ) - 1)) := by
      unfold U5Q sQ; push_cast; ring
    simpa [hU5] using h
  have hE5 : ‖(rhsPoly z outer S T v).coeff 5‖ ≤ (E5Q : ℝ) := by
    let B5 : ℕ → ℝ := fun k => match k with | 6 => (U6Q : ℝ) | 7 => (U7Q : ℝ) | _ => (U8Q : ℝ)
    have h := hR_bound 5 (by omega) B5 (fun k hk => by
      simp only [Finset.mem_Ico] at hk
      have : k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl | rfl <;> simp [B5, hB6, hB7, hB8])
    have hIco : Finset.Ico 6 9 = {6, 7, 8} := by decide
    rw [hIco] at h
    simp only [Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 8), B5] at h
    have hEq : (E5Q : ℝ) = 10 * (1 / 25 : ℝ) * (pUpperQ : ℝ) *
        ((U6Q : ℝ) * (53 / 50 : ℝ) ^ (6 - 5 - 1) +
          ((U7Q : ℝ) * (53 / 50 : ℝ) ^ (7 - 5 - 1) + (U8Q : ℝ) * (53 / 50 : ℝ) ^ (8 - 5 - 1))) := by
      unfold E5Q epsQ R0Q; push_cast; ring
    linarith only [h, hEq]
  have hB4 : ‖Q.coeff 4‖ ≤ (U4Q : ℝ) := by
    have h := hrec_step 5 (by omega) (by omega) (U5Q : ℝ) (U6Q : ℝ) (E5Q : ℝ) hB5 hB6 hE5
    have hU4 : (U4Q : ℝ) = (1 / 15 : ℝ) * (U5Q : ℝ) +
        (((5 : ℝ) + 1) * (11 - (5 : ℝ)) / ((9 - (5 : ℝ)) * ((5 : ℝ) - 1))) * (THiQ : ℝ) * (U6Q : ℝ) +
        (E5Q : ℝ) / ((9 - (5 : ℝ)) * ((5 : ℝ) - 1)) := by
      unfold U4Q sQ; push_cast; ring
    simpa [hU4] using h
  have hE4 : ‖(rhsPoly z outer S T v).coeff 4‖ ≤ (E4Q : ℝ) := by
    let B4 : ℕ → ℝ := fun k => match k with
      | 5 => (U5Q : ℝ) | 6 => (U6Q : ℝ) | 7 => (U7Q : ℝ) | _ => (U8Q : ℝ)
    have h := hR_bound 4 (by omega) B4 (fun k hk => by
      simp only [Finset.mem_Ico] at hk
      have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [B4, hB5, hB6, hB7, hB8])
    have hIco : Finset.Ico 5 9 = {5, 6, 7, 8} := by decide
    rw [hIco] at h
    simp only [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 8), B4] at h
    have hEq : (E4Q : ℝ) = 10 * (1 / 25 : ℝ) * (pUpperQ : ℝ) *
        ((U5Q : ℝ) * (53 / 50 : ℝ) ^ (5 - 4 - 1) +
          ((U6Q : ℝ) * (53 / 50 : ℝ) ^ (6 - 4 - 1) +
            ((U7Q : ℝ) * (53 / 50 : ℝ) ^ (7 - 4 - 1) + (U8Q : ℝ) * (53 / 50 : ℝ) ^ (8 - 4 - 1)))) := by
      unfold E4Q epsQ R0Q; push_cast; ring
    linarith only [h, hEq]
  have hB3 : ‖Q.coeff 3‖ ≤ (U3Q : ℝ) := by
    have h := hrec_step 4 (by omega) (by omega) (U4Q : ℝ) (U5Q : ℝ) (E4Q : ℝ) hB4 hB5 hE4
    have hU3 : (U3Q : ℝ) = (1 / 15 : ℝ) * (U4Q : ℝ) +
        (((4 : ℝ) + 1) * (11 - (4 : ℝ)) / ((9 - (4 : ℝ)) * ((4 : ℝ) - 1))) * (THiQ : ℝ) * (U5Q : ℝ) +
        (E4Q : ℝ) / ((9 - (4 : ℝ)) * ((4 : ℝ) - 1)) := by
      unfold U3Q sQ; push_cast; ring
    simpa [hU3] using h
  have hE3 : ‖(rhsPoly z outer S T v).coeff 3‖ ≤ (E3Q : ℝ) := by
    let B3 : ℕ → ℝ := fun k => match k with
      | 4 => (U4Q : ℝ) | 5 => (U5Q : ℝ) | 6 => (U6Q : ℝ) | 7 => (U7Q : ℝ) | _ => (U8Q : ℝ)
    have h := hR_bound 3 (by omega) B3 (fun k hk => by
      simp only [Finset.mem_Ico] at hk
      have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [B3, hB4, hB5, hB6, hB7, hB8])
    have hIco : Finset.Ico 4 9 = {4, 5, 6, 7, 8} := by decide
    rw [hIco] at h
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 8), B3] at h
    have hEq : (E3Q : ℝ) = 10 * (1 / 25 : ℝ) * (pUpperQ : ℝ) *
        ((U4Q : ℝ) * (53 / 50 : ℝ) ^ (4 - 3 - 1) +
          ((U5Q : ℝ) * (53 / 50 : ℝ) ^ (5 - 3 - 1) +
            ((U6Q : ℝ) * (53 / 50 : ℝ) ^ (6 - 3 - 1) +
              ((U7Q : ℝ) * (53 / 50 : ℝ) ^ (7 - 3 - 1) + (U8Q : ℝ) * (53 / 50 : ℝ) ^ (8 - 3 - 1))))) := by
      unfold E3Q epsQ R0Q; push_cast; ring
    linarith only [h, hEq]
  have hB2 : ‖Q.coeff 2‖ ≤ (U2Q : ℝ) := by
    have h := hrec_step 3 le_rfl (by omega) (U3Q : ℝ) (U4Q : ℝ) (E3Q : ℝ) hB3 hB4 hE3
    have hU2 : (U2Q : ℝ) = (1 / 15 : ℝ) * (U3Q : ℝ) +
        (((3 : ℝ) + 1) * (11 - (3 : ℝ)) / ((9 - (3 : ℝ)) * ((3 : ℝ) - 1))) * (THiQ : ℝ) * (U4Q : ℝ) +
        (E3Q : ℝ) / ((9 - (3 : ℝ)) * ((3 : ℝ) - 1)) := by
      unfold U2Q sQ; push_cast; ring
    simpa [hU2] using h
  -- Lower bound `(L6Q : ℝ) ≤ ‖Q.coeff 6‖` from the `j = 7` recurrence.
  have hq6_lo : (L6Q : ℝ) ≤ ‖Q.coeff 6‖ := by
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff 7) hLR
    dsimp only [lhsPoly] at hcoeff
    rw [L_poly_coeff_formula Q S T v 7 (by omega), show (7 : ℕ) - 1 = 6 by rfl, hq7, hq8] at hcoeff
    let A7 : ℝ := 2 * (17 - 10 * v)
    have hA7_gt12 : (12 : ℝ) < A7 := by dsimp [A7]; linarith only [hv_hi]
    have hA7_ne : (A7 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hA7_gt12])
    have hsolve : Q.coeff 6 =
        S ^ 2 - ((((8 * (10 * v - 7)) / A7 : ℝ) : ℂ) * T) -
          (A7 : ℂ)⁻¹ * (rhsPoly z outer S T v).coeff 7 := by
      have h1 : -((A7 : ℂ) * (Q.coeff 6 - S ^ 2)) - ((8 * (10 * v - 7) : ℝ) : ℂ) * T =
          (rhsPoly z outer S T v).coeff 7 := by
        convert hcoeff using 1
        dsimp [A7]; push_cast; ring
      have h2 : (A7 : ℂ) * (Q.coeff 6 - S ^ 2) =
          -((8 * (10 * v - 7) : ℝ) : ℂ) * T - (rhsPoly z outer S T v).coeff 7 := by
        linear_combination -h1
      have h3 := congrArg (fun w : ℂ => (A7 : ℂ)⁻¹ * w) h2
      dsimp only at h3
      rw [← mul_assoc, inv_mul_cancel₀ hA7_ne, one_mul] at h3
      have hdivC : (A7 : ℂ)⁻¹ * ((8 * (10 * v - 7) : ℝ) : ℂ) = (((8 * (10 * v - 7)) / A7 : ℝ) : ℂ) := by
        push_cast; rw [div_eq_inv_mul]
      linear_combination h3 - T * hdivC
    have hrearr : -((((8 * (10 * v - 7)) / A7 : ℝ) : ℂ) * T) =
        Q.coeff 6 - S ^ 2 + (A7 : ℂ)⁻¹ * (rhsPoly z outer S T v).coeff 7 := by
      linear_combination -hsolve
    have htri : ‖((((8 * (10 * v - 7)) / A7 : ℝ) : ℂ) * T)‖ ≤
        ‖Q.coeff 6‖ + ‖S‖ ^ 2 + ‖(rhsPoly z outer S T v).coeff 7‖ / A7 := by
      have h1 := congrArg norm hrearr
      rw [norm_neg] at h1
      rw [h1]
      calc
        ‖Q.coeff 6 - S ^ 2 + (A7 : ℂ)⁻¹ * (rhsPoly z outer S T v).coeff 7‖
          ≤ ‖Q.coeff 6 - S ^ 2‖ + ‖(A7 : ℂ)⁻¹ * (rhsPoly z outer S T v).coeff 7‖ := norm_add_le _ _
        _ ≤ (‖Q.coeff 6‖ + ‖S ^ 2‖) + ‖(A7 : ℂ)⁻¹‖ * ‖(rhsPoly z outer S T v).coeff 7‖ := by
          rw [norm_mul]; exact add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖Q.coeff 6‖ + ‖S‖ ^ 2 + ‖(rhsPoly z outer S T v).coeff 7‖ / A7 := by
          rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith only [hA7_gt12]), div_eq_inv_mul]
    have hratio_ge : 8 * (10 * (vLoQ : ℝ) - 7) / (2 * (17 - 10 * (vLoQ : ℝ))) ≤
        8 * (10 * v - 7) / A7 := by
      have hnum_lo : 0 < 8 * (10 * (vLoQ : ℝ) - 7) := by
        unfold vLoQ uHiQ sQ; norm_num
      have hA7_le : A7 ≤ 2 * (17 - 10 * (vLoQ : ℝ)) := by dsimp [A7]; linarith only [hv_lo]
      exact div_le_div₀ (by linarith only [hnum_lo, hv_lo]) (by linarith only [hv_lo])
        (by linarith only [hA7_gt12]) hA7_le
    have hratio_pos : 0 < 8 * (10 * v - 7) / A7 :=
      div_pos (by linarith only [hv_gt1]) (by linarith only [hA7_gt12])
    have hLHS_ge : 8 * (10 * (vLoQ : ℝ) - 7) / (2 * (17 - 10 * (vLoQ : ℝ))) * (TLoQ : ℝ) ≤
        ‖((((8 * (10 * v - 7)) / A7 : ℝ) : ℂ) * T)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hratio_pos]
      have hTLo_pos : (0 : ℝ) < (TLoQ : ℝ) := by exact_mod_cast rational_checks.1
      exact mul_le_mul hratio_ge hT_lo.le hTLo_pos.le hratio_pos.le
    have hS2 : ‖S‖ ^ 2 ≤ (1 / 15 : ℝ) ^ 2 := by nlinarith only [norm_nonneg S, hS_norm_lt]
    have hE7_div : ‖(rhsPoly z outer S T v).coeff 7‖ / A7 ≤ (E7Q : ℝ) / 12 := by
      have hE7_nn : 0 ≤ (E7Q : ℝ) := (norm_nonneg _).trans hE7
      exact div_le_div₀ hE7_nn hE7 (by norm_num) hA7_gt12.le
    have hL6_val : (L6Q : ℝ) =
        8 * (10 * (vLoQ : ℝ) - 7) / (2 * (17 - 10 * (vLoQ : ℝ))) * (TLoQ : ℝ) -
          (1 / 15 : ℝ) ^ 2 - (E7Q : ℝ) / 12 := by
      unfold L6Q sQ; push_cast; ring
    linarith only [hLHS_ge, htri, hS2, hE7_div, hL6_val]
  exact ⟨hB2, hq6_lo⟩

private theorem abs_deviation_gt_gauge {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20)
    {a : ℝ} (ha_pos : 0 < a) (ha_eq : (z i₀ - z i₁) / 2 = (a : ℂ)) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    (1 / 25 : ℝ) < ∑ i ∈ outer, |Complex.normSq (z i) - v| := by
  intro outer v
  by_contra hE_le
  push_neg at hE_le
  obtain ⟨he_le, hw_norm_lt, hw_ne_zero, houter_sum, hS_norm_lt, hv_lo, hv_hi, hT_lo, hT_hi⟩ :=
    gauge_bounds hi hstat hmass hi01 hmid hdist_lo hdist_hi ha_pos ha_eq hE_le
  obtain ⟨hLR, hq8, hq7, hq6_sym⟩ := gauge_poly_eq hi hstat hi01 houter_sum
  obtain ⟨hB2, hq6_lo⟩ :=
    gauge_coeff_bounds hi01 hE_le hw_norm_lt hS_norm_lt hv_lo hv_hi hT_lo hT_hi hLR hq8 hq7
  have houter_card : outer.card = 8 := outerSet_card hi01
  let e (i : Fin 10) : ℝ := Complex.normSq (z i) - v
  let E : ℝ := ∑ i ∈ outer, |e i|
  let S : ℂ := z i₀ + z i₁
  let Q : ℂ[X] := outerPoly z outer
  have hE : E ≤ 1 / 25 := hE_le
  change ∀ i ∈ outer, |Complex.normSq (z i) - v| ≤ 1 / 50 at he_le
  change ∀ i ∈ outer, ‖z i‖ < 53 / 50 at hw_norm_lt
  change ∀ i ∈ outer, z i ≠ 0 at hw_ne_zero
  change (∑ i ∈ outer, z i) = -S at houter_sum
  change ‖S‖ < 1 / 15 at hS_norm_lt
  change (vLoQ : ℝ) < v at hv_lo
  change v < 11 / 10 at hv_hi
  change Q.coeff 6 = ∑ i ∈ outer, ∑ j ∈ outer, if i < j then z i * z j else 0 at hq6_sym
  change ‖Q.coeff 2‖ ≤ (U2Q : ℝ) at hB2
  change (L6Q : ℝ) ≤ ‖Q.coeff 6‖ at hq6_lo
  -- Reciprocal relation `q 2 / q 0 = ∑_{i < j ∈ outer} 1 / (z i * z j)`.
  have hq0_eq : Q.coeff 0 = ∏ i ∈ outer, z i := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [Q, outerPoly]
    rw [Polynomial.eval_prod]
    have hpt (i : Fin 10) : (X - C (z i)).eval 0 = (-1 : ℂ) * z i := by simp
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, houter_card]
    norm_num
  have hq0_ne : Q.coeff 0 ≠ 0 := by
    rw [hq0_eq]
    exact Finset.prod_ne_zero_iff.mpr fun i hi_mem => hw_ne_zero i hi_mem
  have hq2_eq : Q.coeff 2 =
      Q.coeff 0 * ∑ i ∈ outer, ∑ j ∈ outer, if i < j then (z i * z j)⁻¹ else 0 := by
    have hQ_rev2 : Q = C (Q.coeff 0) * ∏ i ∈ outer, (1 - C (z i)⁻¹ * X) := by
      rw [hq0_eq, map_prod, ← Finset.prod_mul_distrib]
      have hneg : Q = ∏ i ∈ outer, (C (z i) - X) := by
        dsimp [Q, outerPoly]
        have h1 : (∏ i ∈ outer, (C (z i) - X)) = ∏ i ∈ outer, (C (-1 : ℂ) * (X - C (z i))) := by
          refine Finset.prod_congr rfl fun i _ => by simp
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, houter_card]
        norm_num
      rw [hneg]
      refine Finset.prod_congr rfl fun i hi_mem => ?_
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hw_ne_zero i hi_mem), map_one, one_mul]
    conv_lhs => rw [hQ_rev2]
    rw [Polynomial.coeff_C_mul, (prod_one_sub_C_X_coeffs outer (fun i => (z i)⁻¹)).2.2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_inv_rev, mul_comm]
    · rfl
  -- Lower bound `‖Q.coeff 0‖ ≥ (vLoQ - d0Q)^4`.
  have hv_sub_d0_pos : (0 : ℝ) < (vLoQ : ℝ) - (d0Q : ℝ) := by
    unfold vLoQ uHiQ sQ d0Q; norm_num
  have hvLo_pos : (0 : ℝ) < (vLoQ : ℝ) := by unfold vLoQ uHiQ sQ; norm_num
  have hv_pos : 0 < v := by linarith only [hvLo_pos, hv_lo]
  have hq0_norm_ge : ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 4 ≤ ‖Q.coeff 0‖ := by
    have hns_ge : ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 8 ≤ Complex.normSq (Q.coeff 0) := by
      rw [hq0_eq, map_prod]
      have hpt (i : Fin 10) (hi_mem : i ∈ outer) : (vLoQ : ℝ) - (d0Q : ℝ) ≤ Complex.normSq (z i) := by
        have h1 := (abs_le.mp (he_le i hi_mem)).1
        have hd : (d0Q : ℝ) = 1 / 50 := by unfold d0Q; norm_num
        linarith only [h1, hv_lo, hd]
      calc
        ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 8 = ∏ _i ∈ outer, ((vLoQ : ℝ) - (d0Q : ℝ)) := by
          rw [Finset.prod_const, houter_card]
        _ ≤ ∏ i ∈ outer, Complex.normSq (z i) :=
          Finset.prod_le_prod (fun _ _ => hv_sub_d0_pos.le) hpt
    rw [Complex.normSq_eq_norm_sq] at hns_ge
    have hsq : (((vLoQ : ℝ) - (d0Q : ℝ)) ^ 4) ^ 2 ≤ ‖Q.coeff 0‖ ^ 2 := by
      rw [← pow_mul]; exact hns_ge
    nlinarith only [hsq, norm_nonneg (Q.coeff 0), pow_nonneg hv_sub_d0_pos.le 4]
  -- Approximate reciprocal sum: `‖q 2 / q 0‖ ≥ lowerRatioQ`.
  have hratio_lo : (lowerRatioQ : ℝ) ≤ ‖Q.coeff 2 / Q.coeff 0‖ := by
    have hdiv_eq : Q.coeff 2 / Q.coeff 0 =
        ∑ i ∈ outer, ∑ j ∈ outer, if i < j then (z i * z j)⁻¹ else 0 := by
      rw [hq2_eq, mul_div_cancel_left₀ _ hq0_ne]
    let cTerm (i j : Fin 10) : ℂ :=
      (((1 / ((v + e i) * (v + e j)) - 1 / v ^ 2 + (e i + e j) / v ^ 3 : ℝ) : ℂ)) *
        conj (z i) * conj (z j)
    let mainTerm : ℂ := ((1 / v ^ 2 : ℝ) : ℂ) * conj (Q.coeff 6)
    let linTerm : ℂ :=
      ((1 / v ^ 3 : ℝ) : ℂ) *
        (∑ i ∈ outer, ∑ j ∈ outer, if i < j then ((e i + e j : ℝ) : ℂ) * conj (z i) * conj (z j) else 0)
    let quadTerm : ℂ := ∑ i ∈ outer, ∑ j ∈ outer, if i < j then cTerm i j else 0
    have hdecomp : Q.coeff 2 / Q.coeff 0 = mainTerm - linTerm + quadTerm := by
      rw [hdiv_eq]
      have hmain : mainTerm =
          ∑ i ∈ outer, ∑ j ∈ outer,
            if i < j then ((1 / v ^ 2 : ℝ) : ℂ) * conj (z i) * conj (z j) else 0 := by
        dsimp [mainTerm]
        rw [hq6_sym, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [map_mul]; push_cast; ring
        · simp
      have hlin : linTerm =
          ∑ i ∈ outer, ∑ j ∈ outer,
            if i < j then (((e i + e j) / v ^ 3 : ℝ) : ℂ) * conj (z i) * conj (z j) else 0 := by
        dsimp [linTerm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · push_cast; ring
        · simp
      rw [hmain, hlin]
      dsimp [quadTerm]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi_mem => Finset.sum_congr rfl fun j hj_mem => ?_
      split_ifs
      · have hinv (k : Fin 10) (_hk : k ∈ outer) :
            (z k)⁻¹ = conj (z k) / ((v + e k : ℝ) : ℂ) := by
          rw [Complex.inv_def]
          have hve : v + e k = Complex.normSq (z k) := by dsimp [e]; ring
          rw [hve, div_eq_mul_inv, Complex.ofReal_inv]
        rw [mul_inv, hinv i hi_mem, hinv j hj_mem, div_mul_div_comm]
        dsimp [cTerm]
        have hreal : (1 / ((v + e i) * (v + e j)) : ℝ) =
            1 / v ^ 2 - (e i + e j) / v ^ 3 +
              (1 / ((v + e i) * (v + e j)) - 1 / v ^ 2 + (e i + e j) / v ^ 3) := by ring
        have hC : ((1 / ((v + e i) * (v + e j)) : ℝ) : ℂ) =
            ((1 / v ^ 2 : ℝ) : ℂ) - (((e i + e j) / v ^ 3 : ℝ) : ℂ) +
              ((1 / ((v + e i) * (v + e j)) - 1 / v ^ 2 + (e i + e j) / v ^ 3 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sub, ← Complex.ofReal_add, ← hreal]
        have hL : ((1 / ((v + e i) * (v + e j)) : ℝ) : ℂ) =
            1 / (((v + e i : ℝ) : ℂ) * ((v + e j : ℝ) : ℂ)) := by
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
        linear_combination conj (z i) * conj (z j) * (hL.symm.trans hC)
      · ring
    -- Bound `‖mainTerm‖ ≥ L6Q / vHiQ^2`.
    have hmain_ge : (L6Q : ℝ) / (vHiQ : ℝ) ^ 2 ≤ ‖mainTerm‖ := by
      dsimp [mainTerm]
      have hv2_pos : 0 < v ^ 2 := pow_pos hv_pos 2
      have hvHi_val : (vHiQ : ℝ) = 11 / 10 := by unfold vHiQ; norm_num
      have h1 : ‖((1 / v ^ 2 : ℝ) : ℂ) * conj (Q.coeff 6)‖ = ‖Q.coeff 6‖ / v ^ 2 := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hv2_pos), one_div_mul_eq_div]
      rw [h1]
      have hv2_le : v ^ 2 ≤ (vHiQ : ℝ) ^ 2 := by nlinarith only [hv_pos, hv_hi, hvHi_val]
      exact div_le_div₀ (norm_nonneg (Q.coeff 6)) hq6_lo hv2_pos hv2_le
    -- Bound `‖linTerm‖ ≤ linErrQ`.
    have hlin_le : ‖linTerm‖ ≤ (linErrQ : ℝ) := by
      dsimp [linTerm]
      rw [pair_sum_linear_err outer e (fun k => conj (z k))]
      have hsum_conj : (∑ j ∈ outer, conj (z j)) = -conj S := by
        rw [← map_sum, houter_sum, map_neg]
      rw [hsum_conj]
      have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv3_pos),
        one_div_mul_eq_div]
      have hnum : ‖(∑ i ∈ outer, (e i : ℂ) * conj (z i)) * (-conj S) -
          ∑ i ∈ outer, (e i : ℂ) * conj (z i) ^ 2‖ ≤
          (1 / 25 : ℝ) * ((1 / 15 : ℝ) * (53 / 50 : ℝ) + (53 / 50 : ℝ) ^ 2) := by
        have htri := norm_sub_le ((∑ i ∈ outer, (e i : ℂ) * conj (z i)) * (-conj S))
          (∑ i ∈ outer, (e i : ℂ) * conj (z i) ^ 2)
        have h1 : ‖(∑ i ∈ outer, (e i : ℂ) * conj (z i)) * (-conj S)‖ ≤
            E * (53 / 50 : ℝ) * (1 / 15 : ℝ) := by
          rw [norm_mul, norm_neg, Complex.norm_conj]
          have hs1 : ‖∑ i ∈ outer, (e i : ℂ) * conj (z i)‖ ≤ E * (53 / 50 : ℝ) := by
            calc
              ‖∑ i ∈ outer, (e i : ℂ) * conj (z i)‖ ≤ ∑ i ∈ outer, ‖(e i : ℂ) * conj (z i)‖ :=
                norm_sum_le _ _
              _ ≤ ∑ i ∈ outer, |e i| * (53 / 50 : ℝ) := by
                refine Finset.sum_le_sum fun i hi_mem => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left (hw_norm_lt i hi_mem).le (abs_nonneg _)
              _ = E * (53 / 50 : ℝ) := by rw [← Finset.sum_mul]
          exact mul_le_mul hs1 hS_norm_lt.le (norm_nonneg _)
            (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
        have h2 : ‖∑ i ∈ outer, (e i : ℂ) * conj (z i) ^ 2‖ ≤ E * (53 / 50 : ℝ) ^ 2 := by
          calc
            ‖∑ i ∈ outer, (e i : ℂ) * conj (z i) ^ 2‖ ≤ ∑ i ∈ outer, ‖(e i : ℂ) * conj (z i) ^ 2‖ :=
              norm_sum_le _ _
            _ ≤ ∑ i ∈ outer, |e i| * (53 / 50 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i hi_mem => ?_
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              nlinarith only [norm_nonneg (z i), hw_norm_lt i hi_mem]
            _ = E * (53 / 50 : ℝ) ^ 2 := by rw [← Finset.sum_mul]
        linarith only [htri, h1, h2, hE]
      have hv3_ge : (vLoQ : ℝ) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hvLo_pos.le hv_lo.le 3
      have hlin_val : (linErrQ : ℝ) =
          (1 / 25 : ℝ) * ((1 / 15 : ℝ) * (53 / 50 : ℝ) + (53 / 50 : ℝ) ^ 2) / (vLoQ : ℝ) ^ 3 := by
        unfold linErrQ epsQ sQ R0Q; push_cast; ring
      rw [hlin_val]
      exact div_le_div₀ (by positivity) hnum (pow_pos hvLo_pos 3) hv3_ge
    -- Bound `‖quadTerm‖ ≤ quadErrQ`.
    have hquad_le : ‖quadTerm‖ ≤ (quadErrQ : ℝ) := by
      dsimp [quadTerm]
      have hvd0_le : (vLoQ : ℝ) - (d0Q : ℝ) < v - 1 / 50 := by
        have hd : (d0Q : ℝ) = 1 / 50 := by unfold d0Q; norm_num
        linarith only [hv_lo, hd]
      have hvd0_pos : 0 < v - 1 / 50 := by linarith only [hv_sub_d0_pos, hvd0_le]
      have hpt (i j : Fin 10) (hi_mem : i ∈ outer) (hj_mem : j ∈ outer) :
          ‖if i < j then cTerm i j else 0‖ ≤
            (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 *
              (if i < j then e i ^ 2 + |e i * e j| + e j ^ 2 else 0) := by
        split_ifs
        · dsimp [cTerm]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
            Complex.norm_conj]
          have herr := reciprocal_second_order_err hvd0_pos (by norm_num) (he_le i hi_mem) (he_le j hj_mem)
          have h1 := mul_le_mul herr (hw_norm_lt i hi_mem).le (norm_nonneg _)
            (div_nonneg (by positivity) (by positivity))
          have h2 := mul_le_mul h1 (hw_norm_lt j hj_mem).le (norm_nonneg _)
            (mul_nonneg (div_nonneg (by positivity) (by positivity)) (by norm_num))
          calc
            |1 / ((v + e i) * (v + e j)) - 1 / v ^ 2 + (e i + e j) / v ^ 3| * ‖z i‖ * ‖z j‖
              ≤ (e i ^ 2 + |e i * e j| + e j ^ 2) / (v - 1 / 50) ^ 4 * (53 / 50 : ℝ) * (53 / 50 : ℝ) := h2
            _ = (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 * (e i ^ 2 + |e i * e j| + e j ^ 2) := by ring
        · simp
      have hsum_le : ‖∑ i ∈ outer, ∑ j ∈ outer, if i < j then cTerm i j else 0‖ ≤
          (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 *
            ∑ i ∈ outer, ∑ j ∈ outer, if i < j then e i ^ 2 + |e i * e j| + e j ^ 2 else 0 := by
        calc
          ‖∑ i ∈ outer, ∑ j ∈ outer, if i < j then cTerm i j else 0‖
            ≤ ∑ i ∈ outer, ‖∑ j ∈ outer, if i < j then cTerm i j else 0‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ outer, ∑ j ∈ outer, ‖if i < j then cTerm i j else 0‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
          _ ≤ ∑ i ∈ outer, ∑ j ∈ outer,
                (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 *
                  (if i < j then e i ^ 2 + |e i * e j| + e j ^ 2 else 0) :=
              Finset.sum_le_sum fun i hi_mem => Finset.sum_le_sum fun j hj_mem => hpt i j hi_mem hj_mem
          _ = _ := by simp_rw [← Finset.mul_sum]
      rw [pair_sum_quad_err outer houter_card e] at hsum_le
      have hsq_le : (∑ i ∈ outer, e i ^ 2) ≤ (1 / 50 : ℝ) * E := by
        calc
          (∑ i ∈ outer, e i ^ 2) = ∑ i ∈ outer, |e i| * |e i| := by
            refine Finset.sum_congr rfl fun i _ => by rw [← sq_abs, pow_two]
          _ ≤ ∑ i ∈ outer, (1 / 50 : ℝ) * |e i| :=
            Finset.sum_le_sum fun i hi_mem => mul_le_mul_of_nonneg_right (he_le i hi_mem) (abs_nonneg _)
          _ = (1 / 50 : ℝ) * E := by rw [← Finset.mul_sum]
      have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hquad_num : (13 / 2 : ℝ) * (∑ i ∈ outer, e i ^ 2) + (1 / 2 : ℝ) * E ^ 2 ≤
          (15 / 4 : ℝ) * (1 / 25 : ℝ) ^ 2 := by
        nlinarith only [hsq_le, hE, hE_nn]
      have hden_ge : ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 4 ≤ (v - 1 / 50) ^ 4 :=
        pow_le_pow_left₀ hv_sub_d0_pos.le hvd0_le.le 4
      have hstep : (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 *
          ((13 / 2 : ℝ) * (∑ i ∈ outer, e i ^ 2) + (1 / 2 : ℝ) * E ^ 2) ≤
          (15 / 4 : ℝ) * (53 / 50 : ℝ) ^ 2 * (1 / 25 : ℝ) ^ 2 / ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 4 := by
        have hfac_nn : 0 ≤ (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 :=
          div_nonneg (by norm_num) (pow_pos hvd0_pos 4).le
        have h1 := mul_le_mul_of_nonneg_left hquad_num hfac_nn
        have h2 : (53 / 50 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 * ((15 / 4 : ℝ) * (1 / 25 : ℝ) ^ 2) =
            (15 / 4 : ℝ) * (53 / 50 : ℝ) ^ 2 * (1 / 25 : ℝ) ^ 2 / (v - 1 / 50) ^ 4 := by ring
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hv_sub_d0_pos 4) hden_ge)
      have hq_val : (quadErrQ : ℝ) =
          (15 / 4 : ℝ) * (53 / 50 : ℝ) ^ 2 * (1 / 25 : ℝ) ^ 2 / ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 4 := by
        unfold quadErrQ R0Q epsQ; push_cast; ring
      linarith only [hsum_le, hstep, hq_val]
    -- Reverse triangle inequality: `‖main - lin + quad‖ ≥ ‖main‖ - ‖lin‖ - ‖quad‖`.
    have hrev_tri : ‖mainTerm‖ - ‖linTerm‖ - ‖quadTerm‖ ≤ ‖Q.coeff 2 / Q.coeff 0‖ := by
      rw [hdecomp]
      have h1 : ‖mainTerm‖ ≤ ‖mainTerm - linTerm + quadTerm‖ + ‖linTerm‖ + ‖quadTerm‖ := by
        have ha : mainTerm = (mainTerm - linTerm + quadTerm) + linTerm - quadTerm := by ring
        calc
          ‖mainTerm‖ = ‖(mainTerm - linTerm + quadTerm) + linTerm - quadTerm‖ := by rw [← ha]
          _ ≤ ‖(mainTerm - linTerm + quadTerm) + linTerm‖ + ‖quadTerm‖ := norm_sub_le _ _
          _ ≤ (‖mainTerm - linTerm + quadTerm‖ + ‖linTerm‖) + ‖quadTerm‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      linarith only [h1]
    have hlr_val : (lowerRatioQ : ℝ) = (L6Q : ℝ) / (vHiQ : ℝ) ^ 2 - (linErrQ : ℝ) - (quadErrQ : ℝ) := by
      unfold lowerRatioQ; push_cast; ring
    linarith only [hrev_tri, hmain_ge, hlin_le, hquad_le, hlr_val]
  -- Multiply by `‖Q.coeff 0‖ ≥ (vLoQ - d0Q)^4` to obtain `recipQ ≤ ‖Q.coeff 2‖ ≤ U2Q`, contradiction!
  have hlr_pos : (0 : ℝ) < (lowerRatioQ : ℝ) := by exact_mod_cast rational_checks.2.2.1
  have hq2_lo : (recipQ : ℝ) ≤ ‖Q.coeff 2‖ := by
    have hmul := mul_le_mul hq0_norm_ge hratio_lo hlr_pos.le (norm_nonneg _)
    rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hq0_ne)] at hmul
    have hrec_val : (recipQ : ℝ) = ((vLoQ : ℝ) - (d0Q : ℝ)) ^ 4 * (lowerRatioQ : ℝ) := by
      unfold recipQ; push_cast; ring
    linarith only [hmul, hrec_val]
  linarith only [U2_lt_recip, hB2, hq2_lo]

end TenRadialDispersion

/-! ### Part 6: Public Theorems (Rotation-Invariant Stationary & Maximizer Forms) -/

/-- **Ten-Point Outer Radial Dispersion (L¹ Deviation Bound)**:
    for every injective mass-9 stationary 10-point configuration (`Stationary 5 z`, `mass z = 9`)
    with two inner points `i₀ ≠ i₁` satisfying `|z i₀ + z i₁|² < 1 / 10` and
    `41 / 100 < |z i₀ - z i₁|² < 11 / 20`, the eight outer squared radii satisfy
    `∑ i ∈ outer, |r i - v| > 1 / 25`. -/
theorem ten_outer_abs_deviation_gt {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    (1 / 25 : ℝ) < ∑ i ∈ outer, |Complex.normSq (z i) - v| := by
  -- Rotate by a unit complex number `ζ` so `(z' i₀ - z' i₁) / 2` is strictly positive real.
  let a₀ : ℂ := (z i₀ - z i₁) / 2
  have ha0_ne : a₀ ≠ 0 := by
    dsimp [a₀]
    exact div_ne_zero (sub_ne_zero.mpr (hi.ne hi01)) (by norm_num)
  have ha_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha0_ne
  let ζ : ℂ := conj a₀ / (‖a₀‖ : ℂ)
  have hζ_ns : Complex.normSq ζ = 1 := by
    dsimp [ζ]
    rw [Complex.normSq_div, Complex.normSq_conj, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      ← pow_two, div_self (pow_ne_zero 2 ha_pos.ne')]
  have hζ_ne : ζ ≠ 0 := Complex.normSq_pos.mp (by rw [hζ_ns]; norm_num)
  let z' : Configuration 10 := scale ζ z
  have hi' : Function.Injective z' := fun i j hij => hi (mul_left_cancel₀ hζ_ne hij)
  have hstat' : Stationary (5 : ℂ) z' := by
    have h := hstat.scale ζ
    rwa [hζ_ns, Complex.ofReal_one, div_one] at h
  have hmass' : mass z' = 9 := by rw [mass_scale, hζ_ns, one_mul, hmass]
  have hmid' : Complex.normSq (z' i₀ + z' i₁) < 1 / 10 := by
    change Complex.normSq (ζ * z i₀ + ζ * z i₁) < 1 / 10
    rw [← mul_add, Complex.normSq_mul, hζ_ns, one_mul]
    exact hmid
  have hdist_eq : distanceSq z' i₀ i₁ = distanceSq z i₀ i₁ := by
    simp [distanceSq, z', scale, ← mul_sub, Complex.normSq_mul, hζ_ns]
  have ha_eq : (z' i₀ - z' i₁) / 2 = (‖a₀‖ : ℂ) := by
    have h1 : (z' i₀ - z' i₁) / 2 = ζ * a₀ := by dsimp [z', scale, a₀]; ring
    rw [h1]
    dsimp [ζ]
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    have hne : (‖a₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    field_simp [hne]
  have hres := TenRadialDispersion.abs_deviation_gt_gauge hi' hstat' hmass' hi01 hmid'
    (hdist_eq.symm ▸ hdist_lo) (hdist_eq.symm ▸ hdist_hi) ha_pos ha_eq
  have hnorm_eq (i : Fin 10) : Complex.normSq (z' i) = Complex.normSq (z i) := by
    simp [z', scale, Complex.normSq_mul, hζ_ns]
  simpa only [hnorm_eq] using hres

/-- **Ten-Point Outer Radial Dispersion (L∞ Deviation Bound)**:
    at least one outer squared radius differs from the outer mean `v` by more than `1 / 200`. -/
theorem ten_outer_max_deviation_gt {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    ∃ i ∈ outer, (1 / 200 : ℝ) < |Complex.normSq (z i) - v| := by
  intro outer v
  have hL1 := ten_outer_abs_deviation_gt hi hstat hmass hi01 hmid hdist_lo hdist_hi
  by_contra hall
  push_neg at hall
  have hcard : outer.card = 8 := by
    have hj : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  have hle : (∑ i ∈ outer, |Complex.normSq (z i) - v|) ≤ ∑ _i ∈ outer, (1 / 200 : ℝ) :=
    Finset.sum_le_sum fun i hi_mem => hall i hi_mem
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
  linarith

/-- **Ten-Point Outer Radial Dispersion (L² Variance Bound)**:
    the sum of squared deviations of the eight outer squared radii exceeds `1 / 5000`. -/
theorem ten_outer_sq_deviation_gt {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    (1 / 5000 : ℝ) < ∑ i ∈ outer, (Complex.normSq (z i) - v) ^ 2 := by
  intro outer v
  have hL1 := ten_outer_abs_deviation_gt hi hstat hmass hi01 hmid hdist_lo hdist_hi
  have hcard : outer.card = 8 := by
    have hj : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  let a (i : Fin 10) : ℝ := |Complex.normSq (z i) - v|
  have hcs : (∑ i ∈ outer, a i) ^ 2 ≤ 8 * ∑ i ∈ outer, a i ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ outer, ∑ j ∈ outer, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ i ∈ outer, ∑ j ∈ outer, (a i - a j) ^ 2) =
        16 * (∑ i ∈ outer, a i ^ 2) - 2 * (∑ i ∈ outer, a i) ^ 2 := by
      have hpt (i j : Fin 10) : (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i ∈ outer, ∑ _j ∈ outer, a i ^ 2) = 8 * ∑ i ∈ outer, a i ^ 2 := by
        simp [Finset.sum_const, hcard, Finset.mul_sum]
      have h2 : (∑ _i ∈ outer, ∑ j ∈ outer, a j ^ 2) = 8 * ∑ j ∈ outer, a j ^ 2 := by
        simp [Finset.sum_const, hcard]
      have h3 : (∑ i ∈ outer, ∑ j ∈ outer, 2 * (a i * a j)) = 2 * (∑ i ∈ outer, a i) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      rw [h1, h2, h3]; ring
    linarith
  have hsq_eq : (∑ i ∈ outer, a i ^ 2) = ∑ i ∈ outer, (Complex.normSq (z i) - v) ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs _
  rw [hsq_eq] at hcs
  have hL1' : (1 / 25 : ℝ) < ∑ i ∈ outer, a i := hL1
  nlinarith

/-- **Ten-Point Outer Radial Dispersion (Span Bound)**:
    the maximum minus minimum outer squared radius strictly exceeds `1 / 100`. -/
theorem ten_outer_radius_span_gt {z : Configuration 10}
    (hi : Function.Injective z) (hstat : Stationary (5 : ℂ) z) (hmass : mass z = 9)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    ∃ i ∈ outer, ∃ j ∈ outer, (1 / 100 : ℝ) < Complex.normSq (z i) - Complex.normSq (z j) := by
  intro outer
  let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
  let e (i : Fin 10) : ℝ := Complex.normSq (z i) - v
  have hL1 : (1 / 25 : ℝ) < ∑ i ∈ outer, |e i| :=
    ten_outer_abs_deviation_gt hi hstat hmass hi01 hmid hdist_lo hdist_hi
  have hcard : outer.card = 8 := by
    have hj : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  have he_sum : (∑ i ∈ outer, e i) = 0 := by
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, v]; ring
  let P : Finset (Fin 10) := outer.filter (fun i => 0 < e i)
  let N : Finset (Fin 10) := outer.filter (fun i => ¬ (0 < e i))
  have hPN_card : P.card + N.card = 8 := by
    rw [Finset.card_filter_add_card_filter_not, hcard]
  have hsum_split : (∑ i ∈ P, e i) + (∑ i ∈ N, e i) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, he_sum]
  have habs_split : (∑ i ∈ P, e i) - (∑ i ∈ N, e i) = ∑ i ∈ outer, |e i| := by
    have hP : (∑ i ∈ P, e i) = ∑ i ∈ P, |e i| :=
      Finset.sum_congr rfl fun i hi_mem => (abs_of_pos (Finset.mem_filter.mp hi_mem).2).symm
    have hN : -(∑ i ∈ N, e i) = ∑ i ∈ N, |e i| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi_mem => ?_
      exact (abs_of_nonpos (le_of_not_gt (Finset.mem_filter.mp hi_mem).2)).symm
    rw [sub_eq_add_neg, hP, hN, Finset.sum_filter_add_sum_filter_not]
  have hP_gt : (1 / 50 : ℝ) < ∑ i ∈ P, e i := by linarith
  have hN_gt : (1 / 50 : ℝ) < ∑ i ∈ N, (-e i) := by rw [Finset.sum_neg_distrib]; linarith
  have hP_nonempty : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.sum_empty] at hP_gt; linarith
  have hN_nonempty : N.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.sum_empty] at hN_gt; linarith
  obtain ⟨i, hiP, hi_max⟩ := Finset.exists_max_image P e hP_nonempty
  obtain ⟨j, hjN, hj_max⟩ := Finset.exists_max_image N (fun k => -e k) hN_nonempty
  have hP_le : (∑ k ∈ P, e k) ≤ (P.card : ℝ) * e i := by
    calc
      (∑ k ∈ P, e k) ≤ ∑ _k ∈ P, e i := Finset.sum_le_sum fun k hk => hi_max k hk
      _ = (P.card : ℝ) * e i := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN_le : (∑ k ∈ N, (-e k)) ≤ (N.card : ℝ) * (-e j) := by
    calc
      (∑ k ∈ N, (-e k)) ≤ ∑ _k ∈ N, (-e j) := Finset.sum_le_sum fun k hk => hj_max k hk
      _ = (N.card : ℝ) * (-e j) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hk_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_nonempty.card_pos
  have hl_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_nonempty.card_pos
  have hk_add_l : (P.card : ℝ) + (N.card : ℝ) = 8 := by exact_mod_cast hPN_card
  have hkl_le : (P.card : ℝ) * (N.card : ℝ) ≤ 16 := by nlinarith [sq_nonneg ((P.card : ℝ) - 4)]
  have hei_gt : (1 / 50 : ℝ) / (P.card : ℝ) < e i := (div_lt_iff₀ hk_pos).mpr (by linarith)
  have hej_gt : (1 / 50 : ℝ) / (N.card : ℝ) < -e j := (div_lt_iff₀ hl_pos).mpr (by linarith)
  have hinv_ge : (1 / 2 : ℝ) ≤ 1 / (P.card : ℝ) + 1 / (N.card : ℝ) := by
    have hcomb : 1 / (P.card : ℝ) + 1 / (N.card : ℝ) = 8 / ((P.card : ℝ) * (N.card : ℝ)) := by
      field_simp [hk_pos.ne', hl_pos.ne']; linarith
    rw [hcomb, le_div_iff₀ (mul_pos hk_pos hl_pos)]
    linarith
  have hdiff : Complex.normSq (z i) - Complex.normSq (z j) = e i - e j := by dsimp [e]; ring
  refine ⟨i, (Finset.mem_filter.mp hiP).1, j, (Finset.mem_filter.mp hjN).1, ?_⟩
  rw [hdiff]
  have hsum_gt : (1 / 50 : ℝ) * (1 / (P.card : ℝ) + 1 / (N.card : ℝ)) < e i - e j := by
    have h1 : (1 / 50 : ℝ) * (1 / (P.card : ℝ) + 1 / (N.card : ℝ)) =
        (1 / 50 : ℝ) / (P.card : ℝ) + (1 / 50 : ℝ) / (N.card : ℝ) := by ring
    linarith
  linarith

/-! ### Direct Corollaries for Every Mass-9 Global Maximizer `IsMaximizer 9 z` -/

private lemma ten_maximizer_stationary_and_inj {z : Configuration 10} (hz : IsMaximizer 9 z) :
    Function.Injective z ∧ Stationary (5 : ℂ) z := by
  have hi := injective_of_maximizer (by decide : 1 < 10) (by norm_num : (0 : ℝ) < 9) hz
  have hm : IsMaximizer ((10 : ℝ) - 1) z := by norm_num; exact hz
  have hs : Stationary (5 : ℂ) z := by
    convert stationary_at_mass_n_sub_one (by decide : 1 < 10) hm using 1
    norm_num
  exact ⟨hi, hs⟩

theorem ten_maximizer_outer_abs_deviation_gt {z : Configuration 10} (hz : IsMaximizer 9 z)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    (1 / 25 : ℝ) < ∑ i ∈ outer, |Complex.normSq (z i) - v| :=
  let ⟨hi, hs⟩ := ten_maximizer_stationary_and_inj hz
  ten_outer_abs_deviation_gt hi hs hz.1 hi01 hmid hdist_lo hdist_hi

theorem ten_maximizer_outer_max_deviation_gt {z : Configuration 10} (hz : IsMaximizer 9 z)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    ∃ i ∈ outer, (1 / 200 : ℝ) < |Complex.normSq (z i) - v| :=
  let ⟨hi, hs⟩ := ten_maximizer_stationary_and_inj hz
  ten_outer_max_deviation_gt hi hs hz.1 hi01 hmid hdist_lo hdist_hi

theorem ten_maximizer_outer_sq_deviation_gt {z : Configuration 10} (hz : IsMaximizer 9 z)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    let v : ℝ := (∑ i ∈ outer, Complex.normSq (z i)) / 8
    (1 / 5000 : ℝ) < ∑ i ∈ outer, (Complex.normSq (z i) - v) ^ 2 :=
  let ⟨hi, hs⟩ := ten_maximizer_stationary_and_inj hz
  ten_outer_sq_deviation_gt hi hs hz.1 hi01 hmid hdist_lo hdist_hi

theorem ten_maximizer_outer_radius_span_gt {z : Configuration 10} (hz : IsMaximizer 9 z)
    {i₀ i₁ : Fin 10} (hi01 : i₀ ≠ i₁)
    (hmid : Complex.normSq (z i₀ + z i₁) < 1 / 10)
    (hdist_lo : 41 / 100 < distanceSq z i₀ i₁)
    (hdist_hi : distanceSq z i₀ i₁ < 11 / 20) :
    let outer : Finset (Fin 10) := (Finset.univ.erase i₀).erase i₁
    ∃ i ∈ outer, ∃ j ∈ outer, (1 / 100 : ℝ) < Complex.normSq (z i) - Complex.normSq (z j) :=
  let ⟨hi, hs⟩ := ten_maximizer_stationary_and_inj hz
  ten_outer_radius_span_gt hi hs hz.1 hi01 hmid hdist_lo hdist_hi

end Mordell
