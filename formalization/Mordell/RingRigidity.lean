import Mordell.Variational
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Concentric regular-ring rigidity, four-ring population obstructions, and the
    general-`n` full-Hessian rotational-order bound.

    Formalizes the core theorems of `studies/ring-rigidity/THEOREMS.md` and
    `studies/four-ring-rigidity/THEOREMS.md`:
    1. Regular-ring root polynomial factorization, self-force identity, Euler-operator
       divisibility criterion, and residue-class remainder characterization.
    2. Multi-ring population rigidity (Theorem A: unequal stationary multi-ring
       configurations have at least 3 rings strictly smaller than `m_max`;
       Theorem 1: every 3-ring stationary configuration has equal populations).
    3. Three-Vector Lemma, four-ring balance boundary `m < a + b + c` (Theorem B),
       distinct-subset-sum obstruction (Theorem C), `(a, s, s, 2s)` exclusion
       (Theorem D), and `(s, s, s, m)` doubling rule `m = 2s` (Theorem E).
    4. Exact Fourier eigenvalue formula `c_k = (k - 2)(k - m) / 2` and general-`n`
       full-Hessian bound `⌊m² / 4⌋ ≤ 2 (n - 1 + h)` (Theorem 2), with corollaries
       including Gueron–Shafrir instability of centered regular `m`-gons for all
       `m ≥ 10` (`n ≥ 11`) and the three-ring maximizer bound `m ≤ 23` / `24`. -/

open scoped BigOperators ComplexConjugate
open Polynomial

noncomputable section

namespace Mordell
namespace RingRigidity

/-! ### Section 1: Primitive Roots of Unity and Regular-Ring Polynomial Identities -/

/-- Primitive `m`-th root of unity `ω_m = exp(2πi / m)`. -/
def omega (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

lemma omega_pow (m k : ℕ) :
    omega m ^ k = Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / (m : ℂ)) := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  congr 1; ring

lemma omega_pow_self {m : ℕ} (hm : 0 < m) : omega m ^ m = 1 := by
  rw [omega_pow]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show 2 * Real.pi * (m : ℂ) * Complex.I / (m : ℂ) = 2 * Real.pi * Complex.I by
    field_simp [hm']]
  exact Complex.exp_two_pi_mul_I

lemma omega_ne_zero (m : ℕ) : omega m ≠ 0 := Complex.exp_ne_zero _

lemma omega_normSq (m : ℕ) : Complex.normSq (omega m) = 1 := by
  unfold omega
  have h : 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

lemma omega_pow_normSq (m k : ℕ) : Complex.normSq (omega m ^ k) = 1 := by
  rw [map_pow, omega_normSq, one_pow]

lemma omega_pow_eq_one_iff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    omega m ^ k = 1 ↔ m ∣ k := by
  rw [omega_pow, Complex.exp_eq_one_iff]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have heq : (k : ℂ) / (m : ℂ) = (n : ℂ) := by
      have h1 : ((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          ((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * (k : ℂ) * Complex.I / (m : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      exact mul_right_cancel₀ hpi h1
    have hkm : (k : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hm').mp heq
    have hkmZ : (k : ℤ) = n * (m : ℤ) := by exact_mod_cast hkm
    have hn0 : 0 ≤ n := by
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      nlinarith [Int.natCast_nonneg k]
    refine ⟨n.toNat, ?_⟩
    have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
    have hkmN : (k : ℤ) = (m : ℤ) * (n.toNat : ℤ) := by rw [hto, mul_comm]; exact hkmZ
    exact_mod_cast hkmN
  · rintro ⟨q, rfl⟩
    refine ⟨(q : ℤ), ?_⟩
    push_cast
    field_simp [hm']

lemma omega_pow_ne_one_of_pos_lt {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    omega m ^ k ≠ 1 := by
  intro h
  have hd := (omega_pow_eq_one_iff (lt_trans hk0 hkm) k).mp h
  exact absurd (Nat.le_of_dvd hk0 hd) (not_le.mpr hkm)

lemma omega_pow_inj {m : ℕ} {i j : Fin m} (h : omega m ^ i.val = omega m ^ j.val) : i = j := by
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exfalso
    have hpow : omega m ^ (j.val - i.val) = 1 := by
      have h1 : omega m ^ i.val * omega m ^ (j.val - i.val) = omega m ^ i.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, h]
      exact mul_left_cancel₀ (pow_ne_zero _ (omega_ne_zero m)) h1
    exact omega_pow_ne_one_of_pos_lt (Nat.sub_pos_of_lt hij) (by omega) hpow
  · exact Fin.ext hij
  · exfalso
    have hpow : omega m ^ (i.val - j.val) = 1 := by
      have h1 : omega m ^ j.val * omega m ^ (i.val - j.val) = omega m ^ j.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, h]
      exact mul_left_cancel₀ (pow_ne_zero _ (omega_ne_zero m)) h1
    exact omega_pow_ne_one_of_pos_lt (Nat.sub_pos_of_lt hij) (by omega) hpow

lemma sum_omega_pow_eq_zero {m : ℕ} (hm : 0 < m) {k : ℕ} (hnd : ¬ m ∣ k) :
    (∑ j : Fin m, (omega m ^ k) ^ j.val) = 0 := by
  have hne : omega m ^ k ≠ 1 := mt (omega_pow_eq_one_iff hm k).mp hnd
  have hgeom : (∑ j ∈ Finset.range m, (omega m ^ k) ^ j) * (omega m ^ k - 1) =
      (omega m ^ k) ^ m - 1 := geom_sum_mul (omega m ^ k) m
  have h1 : (omega m ^ k) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omega_pow_self hm, one_pow]
  rw [h1, sub_self] at hgeom
  have h0 : ∑ j ∈ Finset.range m, (omega m ^ k) ^ j = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  simpa [Fin.sum_univ_eq_sum_range] using h0

/-- If `f` is injective on `S` and every `f x` (`x ∈ S`) is a root of `P`, then
    `∏_{x ∈ S} (X - C (f x))` divides `P`. -/
lemma prod_X_sub_C_dvd_of_isRoot {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ)
    (hinj : Set.InjOn f S) {P : Polynomial ℂ} (hroot : ∀ x ∈ S, P.eval (f x) = 0) :
    (∏ x ∈ S, (X - C (f x))) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    have hPa : (X - C (f a)) ∣ P := Polynomial.dvd_iff_isRoot.mpr (hroot a (Finset.mem_insert_self a s))
    obtain ⟨Q, rfl⟩ := hPa
    rw [Finset.prod_insert ha]
    refine mul_dvd_mul_left (X - C (f a)) (ih (hinj.mono (Finset.subset_insert a s)) ?_)
    intro x hx
    have hxmem : x ∈ insert a s := Finset.mem_insert_of_mem hx
    have hfx : ((X - C (f a)) * Q).eval (f x) = 0 := hroot x hxmem
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hfx
    have hne : f x - f a ≠ 0 := by
      refine sub_ne_zero.mpr fun h => ha ?_
      have := hinj hxmem (Finset.mem_insert_self a s) h
      rwa [← this]
    exact (mul_eq_zero.mp hfx).resolve_left hne

private lemma natDegree_prod_monic {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → Polynomial ℂ) (hmon : ∀ i ∈ S, (f i).Monic) :
    (∏ i ∈ S, f i).natDegree = ∑ i ∈ S, (f i).natDegree := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hma := hmon a (Finset.mem_insert_self a s)
    have hms : (∏ i ∈ s, f i).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.natDegree_mul hma.ne_zero hms.ne_zero, ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))]

private lemma natDegree_sum_lt {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → Polynomial ℂ) {m : ℕ} (hm : 0 < m) (hdeg : ∀ i ∈ S, (f i).natDegree < m) :
    (∑ i ∈ S, f i).natDegree < m := by
  induction S using Finset.induction_on with
  | empty => simpa using hm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (hdeg a (Finset.mem_insert_self a s)) (ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))))

/-- Exact factorization `X^m - C (w₀^m) = ∏_{j : Fin m} (X - C (w₀ ω_m^j))`. -/
theorem ring_poly_eq_prod {m : ℕ} (hm : 0 < m) {w₀ : ℂ} (hw : w₀ ≠ 0) :
    X ^ m - C (w₀ ^ m) = ∏ j : Fin m, (X - C (w₀ * omega m ^ j.val)) := by
  let P : Polynomial ℂ := X ^ m - C (w₀ ^ m)
  let Q : Polynomial ℂ := ∏ j : Fin m, (X - C (w₀ * omega m ^ j.val))
  have hinj : Set.InjOn (fun j : Fin m => w₀ * omega m ^ j.val) (Finset.univ : Finset (Fin m)) := by
    intro a _ b _ h
    exact omega_pow_inj (mul_left_cancel₀ hw h)
  have hroot : ∀ j ∈ (Finset.univ : Finset (Fin m)), P.eval (w₀ * omega m ^ j.val) = 0 := by
    intro j _
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      mul_pow, ← pow_mul]
    rw [mul_comm j.val m, pow_mul, omega_pow_self hm, one_pow, mul_one, sub_self]
  have hdvd : Q ∣ P := prod_X_sub_C_dvd_of_isRoot Finset.univ _ hinj hroot
  have hPmonic : P.Monic := Polynomial.monic_X_pow_sub_C (w₀ ^ m) hm.ne'
  have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hPdeg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hQdeg : Q.natDegree = m := by
    rw [natDegree_prod_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  obtain ⟨R, hR⟩ := hdvd
  have hQne : Q ≠ 0 := hQmonic.ne_zero
  have hRne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hPmonic.ne_zero hR
  have hRdeg : R.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hQne hRne
    rw [← hR, hPdeg, hQdeg] at hdeg
    omega
  have hRlc : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hPmonic.leadingCoeff, hQmonic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hReq : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hRdeg]
    have : R.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hRdeg] using hRlc
    rw [this, map_one]
  change P = Q
  rw [hR, hReq, mul_one]

/-- Logarithmic derivative of a split monic polynomial `∏_{i ∈ S} (X - C (a i))`. -/
lemma prod_X_sub_C_logDeriv {α : Type*} [DecidableEq α] (S : Finset α) (a : α → ℂ)
    {z : ℂ} (hz : ∀ i ∈ S, z ≠ a i) :
    (∏ i ∈ S, (X - C (a i))).derivative.eval z / (∏ i ∈ S, (X - C (a i))).eval z =
      ∑ i ∈ S, (z - a i)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hzx : z - a x ≠ 0 := sub_ne_zero.mpr (hz x (Finset.mem_insert_self x s))
    have hzs : ∀ i ∈ s, z ≠ a i := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hPne : (∏ i ∈ s, (X - C (a i))).eval z ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => by
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
          sub_ne_zero.mpr (hzs i hi)
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← ih hzs]
    field_simp [hzx, hPne]

/-- **Regular-Ring Self-Force Identity**: on a regular `m`-ring `z_j = w₀ ω_m^j`
    (`m ≥ 2`, `w₀ ≠ 0`), the internal repulsive force at `z_k` equals `((m - 1) / 2) / z_k`. -/
theorem regularRing_selfForce {m : ℕ} (hm : 2 ≤ m) {w₀ : ℂ} (hw : w₀ ≠ 0) (k : Fin m) :
    (∑ j : Fin m, if k = j then (0 : ℂ) else (w₀ * omega m ^ k.val - w₀ * omega m ^ j.val)⁻¹) =
      (((m : ℂ) - 1) / 2) / (w₀ * omega m ^ k.val) := by
  let z (j : Fin m) : ℂ := w₀ * omega m ^ j.val
  let P : Polynomial ℂ := X ^ m - C (w₀ ^ m)
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase k, (X - C (z j))
  have hPfac : P = (X - C (z k)) * Q := by
    rw [show P = ∏ j : Fin m, (X - C (z j)) from ring_poly_eq_prod (by omega) hw]
    exact (Finset.mul_prod_erase Finset.univ (fun j => X - C (z j)) (Finset.mem_univ k)).symm
  have hz_ne : ∀ j ∈ Finset.univ.erase k, z k ≠ z j := by
    intro j hj heq
    have hkj : k = j := omega_pow_inj (mul_left_cancel₀ hw heq)
    exact (Finset.mem_erase.mp hj).1 hkj.symm
  have hsum_erase : (∑ j : Fin m, if k = j then (0 : ℂ) else (z k - z j)⁻¹) =
      ∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [if_true, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
  rw [hsum_erase, ← prod_X_sub_C_logDeriv (Finset.univ.erase k) z hz_ne]
  have hd1 : P.derivative = Q + (X - C (z k)) * Q.derivative := by
    rw [hPfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hd2 : P.derivative.derivative = 2 * Q.derivative + (X - C (z k)) * Q.derivative.derivative := by
    rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    ring
  have hev1 : P.derivative.eval (z k) = Q.eval (z k) := by
    rw [hd1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hev2 : P.derivative.derivative.eval (z k) = 2 * Q.derivative.eval (z k) := by
    rw [hd2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hPd1 : P.derivative = C (m : ℂ) * X ^ (m - 1) := by
    simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero]
  have hPd2 : P.derivative.derivative = C ((m : ℂ) * ((m : ℂ) - 1)) * X ^ (m - 2) := by
    rw [hPd1, Polynomial.derivative_C_mul_X_pow]
    have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hm1, map_mul, show m - 1 - 1 = m - 2 by omega]
  have hzk_ne : z k ≠ 0 := mul_ne_zero hw (pow_ne_zero _ (omega_ne_zero m))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQne : Q.eval (z k) ≠ 0 := by
    rw [← hev1, hPd1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero hm_ne (pow_ne_zero _ hzk_ne)
  have h1 : Q.eval (z k) = (m : ℂ) * z k ^ (m - 1) := by
    rw [← hev1, hPd1]; simp
  have h2 : 2 * Q.derivative.eval (z k) = (m : ℂ) * ((m : ℂ) - 1) * z k ^ (m - 2) := by
    rw [← hev2, hPd2]; simp
  have hpow : z k ^ (m - 1) = z k ^ (m - 2) * z k := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  change Q.derivative.eval (z k) / Q.eval (z k) = (((m : ℂ) - 1) / 2) / z k
  rw [div_eq_iff hQne]
  have hdiv : (((m : ℂ) - 1) / 2) / z k * Q.eval (z k) =
      (m : ℂ) * ((m : ℂ) - 1) * z k ^ (m - 2) / 2 := by
    rw [h1, hpow]
    field_simp [hzk_ne]
  linear_combination h2 / 2 - hdiv

/-- The Euler differential operator `P ↦ X P' + c P`. -/
def eulerOp (c : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  X * P.derivative + C c * P

lemma eulerOp_coeff (c : ℂ) (P : Polynomial ℂ) (e : ℕ) :
    (eulerOp c P).coeff e = ((e : ℂ) + c) * P.coeff e := by
  unfold eulerOp
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases e with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast; ring

lemma eulerOp_eval (c : ℂ) (P : Polynomial ℂ) (z : ℂ) :
    (eulerOp c P).eval z = z * P.derivative.eval z + c * P.eval z := by
  simp [eulerOp]

/-- Exact polynomial-divisibility equivalence for force balance on a regular `m`-ring
    `z_k = w₀ ω_m^k` (`w₀^m = D`, `|w₀|² = r²`) in the field of external points with
    root polynomial `P₀` (having no roots on the ring) and `h` origin points. -/
theorem regularRing_force_iff_dvd {m : ℕ} (hm : 2 ≤ m) {w₀ : ℂ} (hw : w₀ ≠ 0)
    (P₀ : Polynomial ℂ) (hP₀_ne : ∀ k : Fin m, P₀.eval (w₀ * omega m ^ k.val) ≠ 0)
    (h : ℕ) (κ : ℝ) :
    (∀ k : Fin m,
      (((m : ℂ) - 1) / 2) / (w₀ * omega m ^ k.val) +
        (h : ℂ) / (w₀ * omega m ^ k.val) +
        P₀.derivative.eval (w₀ * omega m ^ k.val) / P₀.eval (w₀ * omega m ^ k.val) =
      (κ : ℂ) * conj (w₀ * omega m ^ k.val)) ↔
    (X ^ m - C (w₀ ^ m)) ∣
      eulerOp ((((m : ℂ) - 1) / 2) + (h : ℂ) - (κ : ℂ) * (Complex.normSq w₀ : ℂ)) P₀ := by
  let c : ℂ := (((m : ℂ) - 1) / 2) + (h : ℂ) - (κ : ℂ) * (Complex.normSq w₀ : ℂ)
  have hpoint (k : Fin m) :
      ((((m : ℂ) - 1) / 2) / (w₀ * omega m ^ k.val) +
        (h : ℂ) / (w₀ * omega m ^ k.val) +
        P₀.derivative.eval (w₀ * omega m ^ k.val) / P₀.eval (w₀ * omega m ^ k.val) =
        (κ : ℂ) * conj (w₀ * omega m ^ k.val)) ↔
      (eulerOp c P₀).eval (w₀ * omega m ^ k.val) = 0 := by
    set zk := w₀ * omega m ^ k.val
    have hzk : zk ≠ 0 := mul_ne_zero hw (pow_ne_zero _ (omega_ne_zero m))
    have hPk : P₀.eval zk ≠ 0 := hP₀_ne k
    have hnorm : zk * conj zk = (Complex.normSq w₀ : ℂ) := by
      rw [Complex.mul_conj]
      simp only [zk, Complex.normSq_mul, omega_pow_normSq, mul_one]
    rw [eulerOp_eval]
    constructor
    · intro hbal
      have hmul := congrArg (fun t => zk * P₀.eval zk * t) hbal
      dsimp only at hmul
      have hlhs : zk * P₀.eval zk *
          ((((m : ℂ) - 1) / 2) / zk + (h : ℂ) / zk + P₀.derivative.eval zk / P₀.eval zk) =
          (((m : ℂ) - 1) / 2 + (h : ℂ)) * P₀.eval zk + zk * P₀.derivative.eval zk := by
        field_simp [hzk, hPk]
      have hrhs : zk * P₀.eval zk * ((κ : ℂ) * conj zk) =
          (κ : ℂ) * (Complex.normSq w₀ : ℂ) * P₀.eval zk := by
        linear_combination (κ : ℂ) * P₀.eval zk * hnorm
      rw [hlhs, hrhs] at hmul
      simp only [c]
      linear_combination hmul
    · intro hev
      have hmul : zk * P₀.eval zk *
          ((((m : ℂ) - 1) / 2) / zk + (h : ℂ) / zk + P₀.derivative.eval zk / P₀.eval zk -
            (κ : ℂ) * conj zk) = 0 := by
        have hlhs : zk * P₀.eval zk *
            ((((m : ℂ) - 1) / 2) / zk + (h : ℂ) / zk + P₀.derivative.eval zk / P₀.eval zk) =
            (((m : ℂ) - 1) / 2 + (h : ℂ)) * P₀.eval zk + zk * P₀.derivative.eval zk := by
          field_simp [hzk, hPk]
        have hrhs : zk * P₀.eval zk * ((κ : ℂ) * conj zk) =
            (κ : ℂ) * (Complex.normSq w₀ : ℂ) * P₀.eval zk := by
          linear_combination (κ : ℂ) * P₀.eval zk * hnorm
        rw [mul_sub, hlhs, hrhs]
        simp only [c] at hev
        linear_combination hev
      have hsub := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hzk hPk)
      exact sub_eq_zero.mp hsub
  simp_rw [hpoint]
  rw [ring_poly_eq_prod (by omega) hw]
  constructor
  · intro hall
    have hinj : Set.InjOn (fun k : Fin m => w₀ * omega m ^ k.val) (Finset.univ : Finset (Fin m)) := by
      intro a _ b _ h
      exact omega_pow_inj (mul_left_cancel₀ hw h)
    exact prod_X_sub_C_dvd_of_isRoot Finset.univ _ hinj (fun k _ => hall k)
  · rintro ⟨Q, hQ⟩ k
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod]
    have h0 : (∏ j : Fin m, (X - C (w₀ * omega m ^ j.val)).eval (w₀ * omega m ^ k.val)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [h0, zero_mul]

/-- Exact residue-class characterization of divisibility by `X^m - C D`:
    `(X^m - C D) ∣ Q` iff for every residue `r < m`,
    `∑_q Q.coeff (q * m + r) * D ^ q = 0`. -/
theorem dvd_X_pow_sub_C_iff_residue_sum_zero {m : ℕ} (hm : 0 < m) (D : ℂ) (Q : Polynomial ℂ) :
    (X ^ m - C D) ∣ Q ↔
      ∀ r < m, (∑ q ∈ Finset.range (Q.natDegree / m + 1), Q.coeff (q * m + r) * D ^ q) = 0 := by
  let K : ℕ := Q.natDegree / m + 1
  let rem : Polynomial ℂ :=
    ∑ r ∈ Finset.range m,
      C (∑ q ∈ Finset.range K, Q.coeff (q * m + r) * D ^ q) * X ^ r
  have hQ_decomp : Q = ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range K,
      C (Q.coeff (q * m + r)) * X ^ (q * m + r) := by
    ext e
    rw [Polynomial.finset_sum_coeff]
    simp_rw [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases he : e ≤ Q.natDegree
    · have hr_mem : e % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt e hm)
      have hq_mem : e / m ∈ Finset.range K := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right he))
      rw [Finset.sum_eq_single (e % m)]
      · rw [Finset.sum_eq_single (e / m)]
        · have hdiv : e / m * m + e % m = e := by rw [mul_comm]; exact Nat.div_add_mod e m
          simp [hdiv]
        · intro q _ hq
          rw [if_neg]
          intro heq
          apply hq
          have hdiv_eq : (q * m + e % m) / m = q := by
            rw [mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt e hm), add_zero]
          rw [← hdiv_eq, ← heq]
        · intro h; exact absurd hq_mem h
      · intro r hr hne
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hrlt : r < m := Finset.mem_range.mp hr
        have hmod_eq : (q * m + r) % m = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
        rw [← hmod_eq, ← heq]
      · intro h; exact absurd hr_mem h
    · have h0 : Q.coeff e = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp he)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
      split_ifs with h
      · rw [← h, h0]
      · rfl
  have hdvd_diff : (X ^ m - C D) ∣ (Q - rem) := by
    have hdiff : Q - rem =
        ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range K,
          C (Q.coeff (q * m + r)) * X ^ r * ((X ^ m) ^ q - (C D) ^ q) := by
      conv_lhs => rw [hQ_decomp]
      simp only [rem, ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, map_pow, pow_add, ← pow_mul, mul_comm m q]
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun r _ => Finset.dvd_sum fun q _ => ?_
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ m) (C D) q) _
  have hrem_coeff (r : ℕ) (hr : r < m) :
      rem.coeff r = ∑ q ∈ Finset.range K, Q.coeff (q * m + r) * D ^ q := by
    simp only [rem, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hne; rw [if_neg hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  have hrem_deg : rem.natDegree < m := by
    refine natDegree_sum_lt (Finset.range m) _ hm fun r hr => ?_
    have h1 : (C (∑ q ∈ Finset.range K, Q.coeff (q * m + r) * D ^ q) * X ^ r).natDegree ≤ r := by
      calc
        (C (∑ q ∈ Finset.range K, Q.coeff (q * m + r) * D ^ q) * X ^ r).natDegree
            ≤ (C (∑ q ∈ Finset.range K, Q.coeff (q * m + r) * D ^ q)).natDegree +
                (X ^ r : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
        _ = r := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
    exact h1.trans_lt (Finset.mem_range.mp hr)
  constructor
  · intro hdvd
    have hdvd_rem : (X ^ m - C D) ∣ rem := by
      have : rem = Q - (Q - rem) := by ring
      rw [this]
      exact dvd_sub hdvd hdvd_diff
    have hrem0 : rem = 0 := by
      by_contra hne0
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne0
      rw [Polynomial.natDegree_X_pow_sub_C] at hle
      exact not_le.mpr hrem_deg hle
    intro r hr
    rw [← hrem_coeff r hr, hrem0, Polynomial.coeff_zero]
  · intro hall
    have hrem0 : rem = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [hall r (Finset.mem_range.mp hr), map_zero, zero_mul]
    simpa [hrem0] using hdvd_diff

/-- Corollary for `eulerOp c P`: `(X^m - C D) ∣ eulerOp c P` iff every residue sum
    `∑_q ((q * m + r) + c) * P.coeff (q * m + r) * D ^ q` vanishes. -/
theorem dvd_eulerOp_iff {m : ℕ} (hm : 0 < m) (D c : ℂ) (P : Polynomial ℂ) :
    (X ^ m - C D) ∣ eulerOp c P ↔
      ∀ r < m,
        (∑ q ∈ Finset.range (P.natDegree / m + 1),
          (((q * m + r : ℕ) : ℂ) + c) * P.coeff (q * m + r) * D ^ q) = 0 := by
  rw [dvd_X_pow_sub_C_iff_residue_sum_zero hm D (eulerOp c P)]
  have hdeg : (eulerOp c P).natDegree ≤ P.natDegree := by
    unfold eulerOp
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases hP : P.derivative = 0
      · simp [hP]
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_X]
        have := Polynomial.natDegree_derivative_le (p := P)
        cases hd : P.natDegree with
        | zero =>
          exfalso; apply hP
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]
        | succ k => omega
    · exact Polynomial.natDegree_C_mul_le c P
  have hsum_eq (r : ℕ) :
      (∑ q ∈ Finset.range ((eulerOp c P).natDegree / m + 1), (eulerOp c P).coeff (q * m + r) * D ^ q) =
      (∑ q ∈ Finset.range (P.natDegree / m + 1),
        (((q * m + r : ℕ) : ℂ) + c) * P.coeff (q * m + r) * D ^ q) := by
    simp_rw [eulerOp_coeff]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right hdeg))) ?_
    intro q hq hnot
    have hgt : (eulerOp c P).natDegree < q * m + r := by
      have h1 : (eulerOp c P).natDegree / m + 1 ≤ q := by
        simpa [Finset.mem_range] using hnot
      have h2 := Nat.div_add_mod (eulerOp c P).natDegree m
      have h3 := Nat.mod_lt (eulerOp c P).natDegree hm
      nlinarith
    have h0 : (eulerOp c P).coeff (q * m + r) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    rw [eulerOp_coeff] at h0
    rw [h0, zero_mul]
  constructor
  · intro h r hr; rw [← hsum_eq r]; exact h r hr
  · intro h r hr; rw [hsum_eq r]; exact h r hr

/-- Absorbing another same-population `m`-ring `X^m - C Y` (`Y ≠ D`) into the Euler
    parameter `c ↦ c + m * D / (D - Y)`. -/
theorem absorb_same_pop_ring {m : ℕ} (hm : 0 < m) {D Y : ℂ} (hDY : D ≠ Y)
    (c : ℂ) (P₁ : Polynomial ℂ) :
    (X ^ m - C D) ∣ eulerOp c ((X ^ m - C Y) * P₁) ↔
      (X ^ m - C D) ∣ eulerOp (c + (m : ℂ) * D / (D - Y)) P₁ := by
  have hne : D - Y ≠ 0 := sub_ne_zero.mpr hDY
  have hid : eulerOp c ((X ^ m - C Y) * P₁) -
      C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁ =
      (X ^ m - C D) * (eulerOp c P₁ + C (m : ℂ) * P₁) := by
    unfold eulerOp
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero]
    have hX : X * (C (m : ℂ) * X ^ (m - 1)) = C (m : ℂ) * X ^ m := by
      rw [show X * (C (m : ℂ) * X ^ (m - 1)) = C (m : ℂ) * (X ^ (m - 1) * X) by ring,
        ← pow_succ, Nat.sub_add_cancel hm]
    have hC : C (D - Y) * C (c + (m : ℂ) * D / (D - Y)) = C ((D - Y) * c + (m : ℂ) * D) := by
      rw [← map_mul]; congr 1; field_simp [hne]
    have hCsub : C (D - Y) = C D - C Y := map_sub C D Y
    have hCadd : C ((D - Y) * c + (m : ℂ) * D) = (C D - C Y) * C c + C (m : ℂ) * C D := by
      simp [map_add, map_sub, map_mul]
    calc
      X * (C (m : ℂ) * X ^ (m - 1) * P₁ + (X ^ m - C Y) * P₁.derivative) +
          C c * ((X ^ m - C Y) * P₁) -
          C (D - Y) * (X * P₁.derivative + C (c + (m : ℂ) * D / (D - Y)) * P₁)
          = (X * (C (m : ℂ) * X ^ (m - 1))) * P₁ + (X ^ m - C Y) * (X * P₁.derivative) +
            C c * (X ^ m - C Y) * P₁ -
            C (D - Y) * (X * P₁.derivative) - (C (D - Y) * C (c + (m : ℂ) * D / (D - Y))) * P₁ := by
              ring
      _ = C (m : ℂ) * X ^ m * P₁ + (X ^ m - C Y) * (X * P₁.derivative) +
            C c * (X ^ m - C Y) * P₁ -
            (C D - C Y) * (X * P₁.derivative) - ((C D - C Y) * C c + C (m : ℂ) * C D) * P₁ := by
              rw [hX, hC, hCsub, hCadd]
      _ = (X ^ m - C D) * (X * P₁.derivative + C c * P₁ + C (m : ℂ) * P₁) := by ring
  have hdvd_diff : (X ^ m - C D) ∣
      (eulerOp c ((X ^ m - C Y) * P₁) - C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁) :=
    ⟨_, hid⟩
  constructor
  · intro h
    have h1 : (X ^ m - C D) ∣ C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁ := by
      have : C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁ =
          eulerOp c ((X ^ m - C Y) * P₁) -
            (eulerOp c ((X ^ m - C Y) * P₁) - C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁) := by
        ring
      rw [this]; exact dvd_sub h hdvd_diff
    obtain ⟨Q, hQ⟩ := h1
    refine ⟨C (D - Y)⁻¹ * Q, ?_⟩
    have := congrArg (fun p => C (D - Y)⁻¹ * p) hQ
    dsimp only at this
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at this
    rw [this]; ring
  · intro h
    have h1 : (X ^ m - C D) ∣ C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁ :=
      dvd_mul_of_dvd_right h _
    have : eulerOp c ((X ^ m - C Y) * P₁) =
        C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁ +
          (eulerOp c ((X ^ m - C Y) * P₁) - C (D - Y) * eulerOp (c + (m : ℂ) * D / (D - Y)) P₁) := by
      ring
    rw [this]; exact dvd_add h1 hdvd_diff

/-- Inductive absorption of an arbitrary finset of same-population `m`-rings into `c`. -/
lemma absorb_same_pop_finset {ι : Type*} [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    (D : ℂ) (Y : ι → ℂ) (S : Finset ι) (hDY : ∀ i ∈ S, D ≠ Y i)
    (c : ℂ) (P₁ : Polynomial ℂ) :
    (X ^ m - C D) ∣ eulerOp c ((∏ i ∈ S, (X ^ m - C (Y i))) * P₁) →
      ∃ c' : ℂ, (X ^ m - C D) ∣ eulerOp c' P₁ := by
  induction S using Finset.induction_on generalizing c with
  | empty => intro h; exact ⟨c, by simpa using h⟩
  | @insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h1 := (absorb_same_pop_ring hm (hDY a (Finset.mem_insert_self a s)) c _).mp h
    exact ih (fun i hi => hDY i (Finset.mem_insert_of_mem hi)) _ h1

/-! ### Section 2: Multi-Ring & Three-Ring Population Rigidity (Theorems A & 1) -/

/-- Specification of a single concentric regular ring: population `m ≥ 2` and nonzero root
    constant `D = (r α)^m`, encoding both radius and continuous phase. -/
structure RingSpec where
  pop : ℕ
  rootConst : ℂ
  pop_ge : 2 ≤ pop
  rootConst_ne : rootConst ≠ 0

/-- Squared radius `r² = ‖D‖^(2/m)` of a regular ring. -/
def RingSpec.radiusSq (R : RingSpec) : ℝ :=
  ‖R.rootConst‖ ^ ((2 : ℝ) / (R.pop : ℝ))

lemma RingSpec.radiusSq_pos (R : RingSpec) : 0 < R.radiusSq :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr R.rootConst_ne) _

lemma RingSpec.radiusSq_pow_pop (R : RingSpec) :
    R.radiusSq ^ R.pop = ‖R.rootConst‖ ^ 2 := by
  unfold RingSpec.radiusSq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have hm : (R.pop : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := R.pop_ge; omega)
  rw [div_mul_cancel₀ _ hm, Real.rpow_two]

lemma RingSpec.norm_ne_of_radiusSq_ne {R₁ R₂ : RingSpec} (hpop : R₁.pop = R₂.pop)
    (hr : R₁.radiusSq ≠ R₂.radiusSq) : ‖R₁.rootConst‖ ≠ ‖R₂.rootConst‖ := by
  intro heq
  apply hr
  unfold RingSpec.radiusSq
  rw [heq, hpop]

lemma RingSpec.add_rootConst_ne_zero_of_radiusSq_ne {R₁ R₂ : RingSpec} (hpop : R₁.pop = R₂.pop)
    (hr : R₁.radiusSq ≠ R₂.radiusSq) : R₁.rootConst + R₂.rootConst ≠ 0 := by
  intro hadd
  have h1 : R₁.rootConst = -R₂.rootConst := eq_neg_of_add_eq_zero_left hadd
  have hnorm : ‖R₁.rootConst‖ = ‖R₂.rootConst‖ := by rw [h1, norm_neg]
  exact RingSpec.norm_ne_of_radiusSq_ne hpop hr hnorm

/-- Root polynomial `X^m - C D` of a regular ring. -/
def RingSpec.poly (R : RingSpec) : Polynomial ℂ :=
  X ^ R.pop - C R.rootConst

/-- External ring polynomial `P₀` seen by ring `i`. -/
def extPoly {K : ℕ} (rings : Fin K → RingSpec) (i : Fin K) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (rings j).poly

/-- A concentric multi-ring stationary configuration with distinct positive radii,
    optional single origin point `h ∈ {0, 1}`, pointwise force balance on every ring,
    and the global virial identity `κ Q = n (n - 1) / 2`. -/
structure MultiRingStationary (K : ℕ) where
  rings : Fin K → RingSpec
  h : ℕ
  κ : ℝ
  h_le : h ≤ 1
  κ_pos : 0 < κ
  distinct_radii : Function.Injective (fun i => (rings i).radiusSq)
  balanced : ∀ i : Fin K,
    (rings i).poly ∣
      eulerOp ((((rings i).pop : ℂ) - 1) / 2 + (h : ℂ) - (κ : ℂ) * ((rings i).radiusSq : ℂ))
        (extPoly rings i)
  virial :
    let n : ℕ := h + ∑ i : Fin K, (rings i).pop
    let Q : ℝ := ∑ i : Fin K, ((rings i).pop : ℝ) * (rings i).radiusSq
    κ * Q = (n : ℝ) * ((n : ℝ) - 1) / 2

private lemma single_smaller_ring_impossible {m a : ℕ} (ha0 : 0 < a) (ham : a < m)
    {D A : ℂ} (hA : A ≠ 0) (c : ℂ) :
    ¬ ((X ^ m - C D) ∣ eulerOp c (X ^ a - C A)) := by
  intro hdvd
  have hm : 0 < m := lt_trans ha0 ham
  have hres := (dvd_eulerOp_iff hm D c (X ^ a - C A)).mp hdvd
  have hdeg : (X ^ a - C A).natDegree = a := Polynomial.natDegree_X_pow_sub_C
  have hK : (X ^ a - C A).natDegree / m + 1 = 1 := by
    rw [hdeg, Nat.div_eq_of_lt ham]
  have h0 := hres 0 hm
  have ha := hres a ham
  rw [hK, Finset.sum_range_one] at h0 ha
  simp only [zero_mul, zero_add, pow_zero, mul_one, Nat.cast_zero,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
    if_neg ha0.ne'.symm, zero_sub, mul_neg] at h0
  have hc0 : c = 0 := by
    have : c * A = 0 := neg_eq_zero.mp h0
    exact (mul_eq_zero.mp this).resolve_right hA
  simp only [zero_mul, zero_add, pow_zero, mul_one, hc0, add_zero,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_true, Polynomial.coeff_C,
    if_neg ha0.ne', sub_zero, mul_one] at ha
  exact (Nat.cast_ne_zero.mpr ha0.ne') ha

private lemma two_smaller_rings_params {m a b : ℕ} (ha0 : 0 < a) (hab : a ≤ b) (hbm : b < m)
    {D A B : ℂ} (hD : D ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : a = b → A + B ≠ 0) (c : ℂ)
    (hdvd : (X ^ m - C D) ∣ eulerOp c ((X ^ a - C A) * (X ^ b - C B))) :
    a = b ∧ m = 2 * a ∧ c = -(a : ℂ) ∧ D = A * B := by
  have hm : 0 < m := lt_trans (lt_of_lt_of_le ha0 hab) hbm
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  let P : Polynomial ℂ := (X ^ a - C A) * (X ^ b - C B)
  have hP_exp : P = X ^ (a + b) - C B * X ^ a - C A * X ^ b + C (A * B) := by
    simp only [P, map_mul]; ring
  have hP_coeff (e : ℕ) :
      P.coeff e = (if e = a + b then (1 : ℂ) else 0) -
        (if e = a then B else 0) - (if e = b then A else 0) +
        (if e = 0 then A * B else 0) := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  have hP_deg : P.natDegree = a + b := by
    have h1 : (X ^ a - C A : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C A ha0.ne').ne_zero
    have h2 : (X ^ b - C B : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C B hb0.ne').ne_zero
    rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_X_pow_sub_C]
  have hres := (dvd_eulerOp_iff hm D c P).mp hdvd
  by_cases hsum_eq : a + b = m
  · have hK : P.natDegree / m + 1 = 2 := by
      rw [hP_deg, hsum_eq, Nat.div_self hm]
    by_cases heq : a = b
    · subst heq
      have ha_res := hres a (by omega)
      have h0_res := hres 0 hm
      rw [hK, Finset.sum_range_succ, Finset.sum_range_one] at ha_res h0_res
      have hca1 : P.coeff a = -(A + B) := by
        rw [hP_coeff]; simp only [show a ≠ a + a by omega, if_false, if_true,
          show a ≠ 0 by omega]; ring
      have hca2 : P.coeff (m + a) = 0 := by
        rw [hP_coeff]; simp only [show m + a ≠ a + a by omega, show m + a ≠ a by omega,
          show m + a ≠ 0 by omega, if_false]; ring
      have hc01 : P.coeff 0 = A * B := by
        rw [hP_coeff]; simp only [show (0 : ℕ) ≠ a + a by omega, show (0 : ℕ) ≠ a by omega,
          if_false, if_true]; ring
      have hc02 : P.coeff m = 1 := by
        rw [hP_coeff, if_pos hsum_eq.symm, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
      simp only [zero_mul, one_mul, zero_add, add_zero, pow_zero, pow_one, mul_one,
        hca1, hca2, mul_zero, zero_mul, add_zero] at ha_res
      have hc_eq : c = -(a : ℂ) := by
        have h1 : ((a : ℂ) + c) * (A + B) = 0 := by linear_combination -ha_res
        have h2 := (mul_eq_zero.mp h1).resolve_right (hAB rfl)
        linear_combination h2
      simp only [zero_mul, one_mul, zero_add, add_zero, pow_zero, pow_one, mul_one,
        Nat.cast_zero, hc01, hc02, hc_eq] at h0_res
      have hm2a : (m : ℂ) = 2 * (a : ℂ) := by
        have : m = 2 * a := by omega
        exact_mod_cast this
      have hD_eq : D = A * B := by
        have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha0.ne'
        have h1 : (a : ℂ) * (D - A * B) = 0 := by
          rw [hm2a] at h0_res; linear_combination h0_res
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha_ne)
      exact ⟨rfl, by omega, hc_eq, hD_eq⟩
    · exfalso
      have ha_res := hres a (by omega)
      have hb_res := hres b (by omega)
      rw [hK, Finset.sum_range_succ, Finset.sum_range_one] at ha_res hb_res
      have hca1 : P.coeff a = -B := by
        rw [hP_coeff]; simp only [show a ≠ a + b by omega, if_false, if_true, heq,
          show a ≠ 0 by omega]; ring
      have hca2 : P.coeff (m + a) = 0 := by
        rw [hP_coeff]; simp only [show m + a ≠ a + b by omega, show m + a ≠ a by omega,
          show m + a ≠ b by omega, show m + a ≠ 0 by omega, if_false]; ring
      have hcb1 : P.coeff b = -A := by
        rw [hP_coeff]; simp only [show b ≠ a + b by omega, Ne.symm heq, if_false, if_true,
          show b ≠ 0 by omega]; ring
      have hcb2 : P.coeff (m + b) = 0 := by
        rw [hP_coeff]; simp only [show m + b ≠ a + b by omega, show m + b ≠ a by omega,
          show m + b ≠ b by omega, show m + b ≠ 0 by omega, if_false]; ring
      simp only [zero_mul, one_mul, zero_add, pow_zero, mul_one, hca1, hca2,
        mul_zero, zero_mul, add_zero] at ha_res
      simp only [zero_mul, one_mul, zero_add, pow_zero, mul_one, hcb1, hcb2,
        mul_zero, zero_mul, add_zero] at hb_res
      have hca_eq : (a : ℂ) + c = 0 :=
        (mul_eq_zero.mp (by linear_combination -ha_res : ((a : ℂ) + c) * B = 0)).resolve_right hB
      have hcb_eq : (b : ℂ) + c = 0 :=
        (mul_eq_zero.mp (by linear_combination -hb_res : ((b : ℂ) + c) * A = 0)).resolve_right hA
      have hab_eq : (a : ℂ) = (b : ℂ) := by linear_combination hca_eq - hcb_eq
      exact heq (by exact_mod_cast hab_eq)
  · exfalso
    have h0_res := hres 0 hm
    have h0_single : ∀ q ∈ Finset.range (P.natDegree / m + 1), q ≠ 0 →
        (((q * m + 0 : ℕ) : ℂ) + c) * P.coeff (q * m + 0) * D ^ q = 0 := by
      intro q hq hq0
      have hqlt : q ≤ 1 := by
        have h1 : q ≤ (a + b) / m := by rw [hP_deg] at hq; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have h2 : (a + b) / m ≤ 1 := by
          have : a + b < 2 * m := by omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr (by omega))
        omega
      have hq1 : q = 1 := by omega
      subst hq1
      have hcm : P.coeff m = 0 := by
        rw [hP_coeff]; simp only [Ne.symm hsum_eq, show m ≠ a by omega, show m ≠ b by omega,
          show m ≠ 0 by omega, if_false]; ring
      simp [hcm]
    rw [Finset.sum_eq_single 0 h0_single (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)] at h0_res
    have hc0_val : P.coeff 0 = A * B := by
      rw [hP_coeff]; simp only [show (0 : ℕ) ≠ a + b by omega, show (0 : ℕ) ≠ a by omega,
        show (0 : ℕ) ≠ b by omega, if_false, if_true]; ring
    simp only [zero_mul, zero_add, pow_zero, mul_one, Nat.cast_zero, hc0_val] at h0_res
    have hc0 : c = 0 := (mul_eq_zero.mp h0_res).resolve_right (mul_ne_zero hA hB)
    let r_top := (a + b) % m
    let q_top := (a + b) / m
    have hr_lt : r_top < m := Nat.mod_lt _ hm
    have hr_pos : 0 < r_top := by
      by_contra h0
      have hmod0 : (a + b) % m = 0 := by omega
      have hdvd_m : m ∣ (a + b) := Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨k, hk⟩ := hdvd_m
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      exact hsum_eq hk
    have hq_mem : q_top ∈ Finset.range (P.natDegree / m + 1) := by
      rw [hP_deg]; exact Finset.mem_range.mpr (Nat.lt_succ_self _)
    have htop_res := hres r_top hr_lt
    have htop_single : ∀ q ∈ Finset.range (P.natDegree / m + 1), q ≠ q_top →
        (((q * m + r_top : ℕ) : ℂ) + c) * P.coeff (q * m + r_top) * D ^ q = 0 := by
      intro q hq hne
      have hqle : q ≤ 1 := by
        have h1 : q ≤ (a + b) / m := by rw [hP_deg] at hq; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have h2 : (a + b) / m ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr (by omega))
        omega
      have hneq_ab : q * m + r_top ≠ a + b := by
        intro heq
        apply hne
        have hdiv : (q * m + r_top) / m = q := by
          rw [mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr_lt, add_zero]
        rw [← hdiv, heq]
      have hneq_a : q * m + r_top ≠ a := by
        intro heq
        have h1 : r_top = a := by
          have hmod1 : (q * m + r_top) % m = r_top := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hmod2 : a % m = a := Nat.mod_eq_of_lt (by omega)
          rw [← hmod1, heq, hmod2]
        have h2 : (a + b) % m = a := h1
        have h3 : m ∣ b := by
          have : b % m = 0 := by
            have hadd := Nat.add_mod a b m
            have hamod : a % m = a := Nat.mod_eq_of_lt (by omega)
            have hbmod : b % m = b := Nat.mod_eq_of_lt hbm
            rw [h2, hamod, hbmod] at hadd
            by_cases hlt : a + b < m
            · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
            · have : (a + b) % m = a + b - m := by
                conv_lhs => rw [show a + b = m + (a + b - m) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              omega
          exact Nat.dvd_of_mod_eq_zero this
        exact absurd (Nat.le_of_dvd hb0 h3) (not_le.mpr hbm)
      have hneq_b : q * m + r_top ≠ b := by
        intro heq
        have h1 : r_top = b := by
          have hmod1 : (q * m + r_top) % m = r_top := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hmod2 : b % m = b := Nat.mod_eq_of_lt hbm
          rw [← hmod1, heq, hmod2]
        have h2 : (a + b) % m = b := h1
        have h3 : m ∣ a := by
          have : a % m = 0 := by
            have hadd := Nat.add_mod a b m
            have hamod : a % m = a := Nat.mod_eq_of_lt (by omega)
            have hbmod : b % m = b := Nat.mod_eq_of_lt hbm
            rw [h2, hamod, hbmod] at hadd
            by_cases hlt : a + b < m
            · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
            · have : (a + b) % m = a + b - m := by
                conv_lhs => rw [show a + b = m + (a + b - m) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              omega
          exact Nat.dvd_of_mod_eq_zero this
        exact absurd (Nat.le_of_dvd ha0 h3) (not_le.mpr (by omega))
      have hcoeff0 : P.coeff (q * m + r_top) = 0 := by
        rw [hP_coeff]
        simp only [hneq_ab, hneq_a, hneq_b, show q * m + r_top ≠ 0 by omega, if_false]; ring
      simp [hcoeff0]
    rw [Finset.sum_eq_single q_top htop_single (fun h => absurd hq_mem h)] at htop_res
    have hqr_eq : q_top * m + r_top = a + b := by
      simp only [q_top, r_top]; rw [mul_comm]; exact Nat.div_add_mod (a + b) m
    have hcab : P.coeff (a + b) = 1 := by
      rw [hP_coeff]
      simp only [if_true, show a + b ≠ a by omega, show a + b ≠ b by omega,
        show a + b ≠ 0 by omega, if_false]; ring
    rw [hqr_eq, hcab, hc0, add_zero, mul_one] at htop_res
    have hne1 : ((a + b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_ne_zero hne1 (pow_ne_zero _ hD)) htop_res

/-- **Theorem A** (`four-ring-rigidity/THEOREMS.md`): in any stationary concentric
    multi-ring configuration with distinct radii whose populations are not all equal,
    strictly fewer than the maximum population must appear on at least 3 rings. -/
theorem multi_ring_at_least_three_smaller {K : ℕ} (M : MultiRingStationary K)
    (huneq : ∃ i j : Fin K, (M.rings i).pop ≠ (M.rings j).pop) :
    let mMax := Finset.univ.sup (fun i : Fin K => (M.rings i).pop)
    3 ≤ (Finset.univ.filter (fun i : Fin K => (M.rings i).pop < mMax)).card := by
  dsimp only
  set mMax := Finset.univ.sup (fun i : Fin K => (M.rings i).pop)
  set small := Finset.univ.filter (fun i : Fin K => (M.rings i).pop < mMax)
  have hKpos : 0 < K := by rcases huneq with ⟨i, _, _⟩; exact Fin.pos i
  haveI : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  obtain ⟨iMax, _, hiMax_eq⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i : Fin K => (M.rings i).pop)
  have hmMax_ge : 2 ≤ mMax := by
    have : mMax = (M.rings iMax).pop := hiMax_eq
    rw [this]; exact (M.rings iMax).pop_ge
  have hle_max (i : Fin K) : (M.rings i).pop ≤ mMax :=
    Finset.le_sup (f := fun i : Fin K => (M.rings i).pop) (Finset.mem_univ i)
  have hsmall_pos : 0 < small.card := by
    rcases huneq with ⟨i, j, hij⟩
    have : (M.rings i).pop < mMax ∨ (M.rings j).pop < mMax := by
      have hi := hle_max i; have hj := hle_max j; omega
    rcases this with h | h
    · exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hpart (idx : Fin K) (hidx : (M.rings idx).pop = mMax) :
      extPoly M.rings idx =
        (∏ j ∈ (Finset.univ.erase idx).filter (fun j => (M.rings j).pop = mMax),
          (X ^ mMax - C (M.rings j).rootConst)) *
        (∏ j ∈ small, (M.rings j).poly) := by
    unfold extPoly
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase idx)
      (fun j => (M.rings j).pop = mMax)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hpop := (Finset.mem_filter.mp hj).2
      simp [RingSpec.poly, hpop]
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, small]
      constructor
      · rintro ⟨_, hne⟩; have := hle_max j; omega
      · intro hlt; refine ⟨⟨fun h => by subst h; omega, trivial⟩, hlt.ne⟩
  have habsorb (idx : Fin K) (hidx : (M.rings idx).pop = mMax) :
      ∃ c' : ℂ, (X ^ mMax - C (M.rings idx).rootConst) ∣
        eulerOp c' (∏ j ∈ small, (M.rings j).poly) := by
    have hbal := M.balanced idx
    simp only [RingSpec.poly, hidx] at hbal
    rw [hpart idx hidx] at hbal
    refine absorb_same_pop_finset (by omega) (M.rings idx).rootConst
      (fun j => (M.rings j).rootConst)
      ((Finset.univ.erase idx).filter (fun j => (M.rings j).pop = mMax))
      (fun j hj => ?_) _ _ hbal
    obtain ⟨hmem, hpopj⟩ := Finset.mem_filter.mp hj
    have hne_idx : j ≠ idx := (Finset.mem_erase.mp hmem).1
    intro heq
    have hrad := M.distinct_radii.ne hne_idx.symm
    exact RingSpec.norm_ne_of_radiusSq_ne (hidx.trans hpopj.symm) hrad (congrArg norm heq)
  by_contra hlt3
  have hcard12 : small.card = 1 ∨ small.card = 2 := by omega
  rcases hcard12 with h1 | h2
  · obtain ⟨aIdx, ha_eq⟩ := Finset.card_eq_one.mp h1
    have ha_lt : (M.rings aIdx).pop < mMax := by
      have : aIdx ∈ small := by rw [ha_eq]; exact Finset.mem_singleton_self aIdx
      exact (Finset.mem_filter.mp this).2
    obtain ⟨c', hc'⟩ := habsorb iMax hiMax_eq.symm
    rw [ha_eq, Finset.prod_singleton] at hc'
    exact single_smaller_ring_impossible (by have := (M.rings aIdx).pop_ge; omega) ha_lt
      (M.rings aIdx).rootConst_ne c' hc'
  · obtain ⟨i₁, i₂, h12, hsmall_eq⟩ := Finset.card_eq_two.mp h2
    have h1_lt : (M.rings i₁).pop < mMax := by
      have hmem : i₁ ∈ small := by rw [hsmall_eq]; exact Finset.mem_insert_self i₁ {i₂}
      exact (Finset.mem_filter.mp hmem).2
    have h2_lt : (M.rings i₂).pop < mMax := by
      have hmem : i₂ ∈ small := by
        rw [hsmall_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      exact (Finset.mem_filter.mp hmem).2
    -- Order `aIdx, bIdx` so `pop aIdx ≤ pop bIdx`.
    obtain ⟨aIdx, bIdx, hab_ne, hsmall_ab, hab_le, ha_lt, hb_lt⟩ :
        ∃ aIdx bIdx : Fin K, aIdx ≠ bIdx ∧ small = {aIdx, bIdx} ∧
          (M.rings aIdx).pop ≤ (M.rings bIdx).pop ∧
          (M.rings aIdx).pop < mMax ∧ (M.rings bIdx).pop < mMax := by
      by_cases hle : (M.rings i₁).pop ≤ (M.rings i₂).pop
      · exact ⟨i₁, i₂, h12, hsmall_eq, hle, h1_lt, h2_lt⟩
      · exact ⟨i₂, i₁, h12.symm, by rw [hsmall_eq, Finset.pair_comm], le_of_not_ge hle, h2_lt, h1_lt⟩
    have hprod_ab : (∏ j ∈ small, (M.rings j).poly) =
        (X ^ (M.rings aIdx).pop - C (M.rings aIdx).rootConst) *
          (X ^ (M.rings bIdx).pop - C (M.rings bIdx).rootConst) := by
      rw [hsmall_ab, Finset.prod_pair hab_ne]; rfl
    have hAB_ne : (M.rings aIdx).pop = (M.rings bIdx).pop →
        (M.rings aIdx).rootConst + (M.rings bIdx).rootConst ≠ 0 :=
      fun hpop => RingSpec.add_rootConst_ne_zero_of_radiusSq_ne hpop (M.distinct_radii.ne hab_ne)
    set maxSet := Finset.univ.filter (fun i : Fin K => (M.rings i).pop = mMax)
    have hcard_part : maxSet.card + small.card = K := by
      have hcompl : small = Finset.univ.filter (fun i : Fin K => ¬ (M.rings i).pop = mMax) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, small]
        have := hle_max i; omega
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hiMax_mem : iMax ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiMax_eq.symm⟩
    by_cases hmax2 : 2 ≤ maxSet.card
    · obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < maxSet.card)
      have hj₁_eq := (Finset.mem_filter.mp hj₁).2
      have hj₂_eq := (Finset.mem_filter.mp hj₂).2
      obtain ⟨c₁, hc₁⟩ := habsorb j₁ hj₁_eq
      obtain ⟨c₂, hc₂⟩ := habsorb j₂ hj₂_eq
      rw [hprod_ab] at hc₁ hc₂
      obtain ⟨_, _, _, hD₁⟩ := two_smaller_rings_params (by have := (M.rings aIdx).pop_ge; omega)
        hab_le hb_lt (M.rings j₁).rootConst_ne (M.rings aIdx).rootConst_ne
        (M.rings bIdx).rootConst_ne hAB_ne c₁ hc₁
      obtain ⟨_, _, _, hD₂⟩ := two_smaller_rings_params (by have := (M.rings aIdx).pop_ge; omega)
        hab_le hb_lt (M.rings j₂).rootConst_ne (M.rings aIdx).rootConst_ne
        (M.rings bIdx).rootConst_ne hAB_ne c₂ hc₂
      have hD_eq : (M.rings j₁).rootConst = (M.rings j₂).rootConst := hD₁.trans hD₂.symm
      exact RingSpec.norm_ne_of_radiusSq_ne (hj₁_eq.trans hj₂_eq.symm)
        (M.distinct_radii.ne hj12) (congrArg norm hD_eq)
    · -- Unique max ring: `K = 3`, pattern `(s, s, 2s)`.
      have hmax1 : maxSet = {iMax} := by
        have hc1 : maxSet.card = 1 := by
          have := Finset.card_pos.mpr ⟨iMax, hiMax_mem⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
        have : iMax = x := Finset.mem_singleton.mp (hx ▸ hiMax_mem)
        subst this; exact hx
      have herase_eq : Finset.univ.erase iMax = small := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, small, Finset.mem_filter, true_and]
        constructor
        · intro hne
          by_contra hge
          have hjeq : (M.rings j).pop = mMax := by have := hle_max j; omega
          have hjmem : j ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq⟩
          rw [hmax1, Finset.mem_singleton] at hjmem
          exact hne hjmem
        · intro hlt heq; subst heq; omega
      have hiMax_mMax : (M.rings iMax).pop = mMax := hiMax_eq.symm
      have hbal := M.balanced iMax
      rw [extPoly, herase_eq, hprod_ab] at hbal
      simp only [RingSpec.poly, hiMax_mMax] at hbal
      obtain ⟨hs_eq, hm2s, hc_eq, hD_eq⟩ := two_smaller_rings_params
        (by have := (M.rings aIdx).pop_ge; omega) hab_le hb_lt
        (M.rings iMax).rootConst_ne (M.rings aIdx).rootConst_ne (M.rings bIdx).rootConst_ne
        hAB_ne _ hbal
      set s : ℕ := (M.rings aIdx).pop
      set u : ℝ := (M.rings aIdx).radiusSq
      set v : ℝ := (M.rings bIdx).radiusSq
      set w : ℝ := (M.rings iMax).radiusSq
      have hu_pos : 0 < u := (M.rings aIdx).radiusSq_pos
      have hv_pos : 0 < v := (M.rings bIdx).radiusSq_pos
      have hw_pos : 0 < w := (M.rings iMax).radiusSq_pos
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (M.rings aIdx).pop_ge; omega)
      -- From `D = A * B`, taking `‖·‖^2` gives `w^{2s} = u^s * v^s`, so `w^2 = u * v`.
      have hw2_eq_uv : w ^ 2 = u * v := by
        have hnorm : ‖(M.rings iMax).rootConst‖ ^ 2 =
            ‖(M.rings aIdx).rootConst‖ ^ 2 * ‖(M.rings bIdx).rootConst‖ ^ 2 := by
          rw [hD_eq, norm_mul, mul_pow]
        have h1 : w ^ (2 * s) = u ^ s * v ^ s := by
          have hwi := (M.rings iMax).radiusSq_pow_pop
          have hua := (M.rings aIdx).radiusSq_pow_pop
          have hvb := (M.rings bIdx).radiusSq_pow_pop
          change w ^ (M.rings iMax).pop = _ at hwi
          change u ^ s = _ at hua
          change v ^ (M.rings bIdx).pop = _ at hvb
          rw [hiMax_mMax, hm2s] at hwi
          rw [← hs_eq] at hvb
          rw [hwi, hnorm, ← hua, ← hvb]
        have h2 : (w ^ 2) ^ s = (u * v) ^ s := by
          rw [← pow_mul, mul_pow]; exact h1
        exact (pow_left_inj₀ (sq_nonneg w) (mul_nonneg hu_pos.le hv_pos.le)
          (by have := (M.rings aIdx).pop_ge; omega)).mp h2
      -- From `c = -s`, we get `2 * κ * w = 4 * s - 1 + 2 * h`.
      have hkw : 2 * M.κ * w = 4 * (s : ℝ) - 1 + 2 * (M.h : ℝ) := by
        have hre := congrArg Complex.re hc_eq
        simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re,
          Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, Complex.neg_re] at hre
        have hm2sR : ((mMax : ℕ) : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hm2s
        rw [hm2sR] at hre
        linarith
      -- Virial identity gives `κ * s * (u + v + 2w) = (4s + h)(4s + h - 1) / 2`.
      have hsum_pop : (∑ i : Fin K, (M.rings i).pop) = 4 * s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iMax), herase_eq, hsmall_ab,
          Finset.sum_pair hab_ne, hiMax_mMax, hm2s, ← hs_eq]
        omega
      have hsum_Q : (∑ i : Fin K, ((M.rings i).pop : ℝ) * (M.rings i).radiusSq) =
          (s : ℝ) * (u + v + 2 * w) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iMax), herase_eq, hsmall_ab,
          Finset.sum_pair hab_ne, hiMax_mMax, hm2s, ← hs_eq]
        push_cast; ring
      have hvir := M.virial
      dsimp only at hvir
      rw [hsum_pop, hsum_Q] at hvir
      have hvir_id : (((M.h + 4 * s : ℕ) : ℝ)) * (((M.h + 4 * s : ℕ) : ℝ) - 1) =
          4 * (s : ℝ) * (4 * (s : ℝ) - 1 + 2 * (M.h : ℝ)) := by
        have hh : M.h = 0 ∨ M.h = 1 := by have := M.h_le; omega
        rcases hh with h0 | h1
        · rw [h0]; push_cast; ring
        · rw [h1]; push_cast; ring
      have huv_eq : u + v = 2 * w := by
        have h1 : M.κ * (s : ℝ) * (u + v + 2 * w) = 2 * (s : ℝ) * (2 * M.κ * w) := by
          rw [hkw]; linarith [hvir, hvir_id]
        have hks_ne : M.κ * (s : ℝ) ≠ 0 := mul_ne_zero M.κ_pos.ne' hs_pos.ne'
        have h2 : M.κ * (s : ℝ) * (u + v - 2 * w) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hks_ne)
      have huv : u = v := by nlinarith [sq_nonneg (u - v)]
      exact M.distinct_radii.ne hab_ne huv

/-- **Theorem 1** (`ring-rigidity/THEOREMS.md`): every stationary configuration of three
    distinct-radius concentric regular rings (with optional origin point and arbitrary
    continuous phases) has all three populations equal. -/
theorem three_ring_equal_populations (M : MultiRingStationary 3) :
    (M.rings 0).pop = (M.rings 1).pop ∧ (M.rings 1).pop = (M.rings 2).pop := by
  by_contra h
  have huneq : ∃ i j : Fin 3, (M.rings i).pop ≠ (M.rings j).pop := by
    by_cases h01 : (M.rings 0).pop = (M.rings 1).pop
    · exact ⟨1, 2, fun h12 => h ⟨h01, h12⟩⟩
    · exact ⟨0, 1, h01⟩
  have hge3 := multi_ring_at_least_three_smaller M huneq
  dsimp only at hge3
  set mMax := Finset.univ.sup (fun i : Fin 3 => (M.rings i).pop)
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α := Fin 3))
      (fun i : Fin 3 => (M.rings i).pop)
  have hiMax' : mMax = (M.rings iMax).pop := hiMax
  have hnot : iMax ∉ Finset.univ.filter (fun i : Fin 3 => (M.rings i).pop < mMax) := by
    simp [hiMax']
  have hlt3 : (Finset.univ.filter (fun i : Fin 3 => (M.rings i).pop < mMax)).card < 3 := by
    have hsub : Finset.univ.filter (fun i : Fin 3 => (M.rings i).pop < mMax) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
        fun heq => hnot (by rw [heq]; exact Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card hsub
  omega

/-- Corollary of Theorem A: an unequal-population stationary 4-ring configuration must have
    a unique maximum-population ring. -/
theorem four_ring_unique_max_of_unequal (M : MultiRingStationary 4)
    (huneq : ∃ i j : Fin 4, (M.rings i).pop ≠ (M.rings j).pop) :
    ∃! iMax : Fin 4, ∀ j : Fin 4, j ≠ iMax → (M.rings j).pop < (M.rings iMax).pop := by
  have hge3 := multi_ring_at_least_three_smaller M huneq
  dsimp only at hge3
  set mMax := Finset.univ.sup (fun i : Fin 4 => (M.rings i).pop)
  set small := Finset.univ.filter (fun i : Fin 4 => (M.rings i).pop < mMax)
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α := Fin 4))
      (fun i : Fin 4 => (M.rings i).pop)
  have hiMax' : mMax = (M.rings iMax).pop := hiMax
  have hnot : iMax ∉ small := by simp [small, hiMax']
  have hle3 : small.card ≤ 3 := by
    have hsub : small ⊆ Finset.univ.erase iMax := fun j hj =>
      Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hj), Finset.mem_univ j⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsmall_eq : small = Finset.univ.erase iMax := by
    refine Finset.eq_of_subset_of_card_le (fun j hj =>
      Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hj), Finset.mem_univ j⟩) ?_
    simp; omega
  refine ⟨iMax, ?_, ?_⟩
  · intro j hj
    have hjmem : j ∈ small := by rw [hsmall_eq]; exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hlt : (M.rings j).pop < mMax := (Finset.mem_filter.mp hjmem).2
    rwa [hiMax'] at hlt
  · intro j hj
    by_contra hne
    have hne' : iMax ≠ j := fun h => hne h.symm
    have hlt := hj iMax hne'
    have hle : (M.rings j).pop ≤ mMax :=
      Finset.le_sup (f := fun i : Fin 4 => (M.rings i).pop) (Finset.mem_univ j)
    omega

/-! ### Section 3: Three-Vector Lemma, Balance Boundary, and Additive Resonance Obstructions -/

private lemma rpow_superadditive {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    a ^ (p + 1) + b ^ (p + 1) < (a + b) ^ (p + 1) := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 : a ^ p < (a + b) ^ p := Real.rpow_lt_rpow ha.le (by linarith) hp
  have h2 : b ^ p < (a + b) ^ p := Real.rpow_lt_rpow hb.le (by linarith) hp
  rw [Real.rpow_add ha, Real.rpow_one, Real.rpow_add hb, Real.rpow_one,
    Real.rpow_add hab, Real.rpow_one]
  nlinarith

/-- **Three-Vector Lemma** (`four-ring-rigidity/THEOREMS.md` §3): if three nonzero complex
    numbers `x, y, z` satisfy `x + y + z = 0` and `‖x‖^p x + ‖y‖^p y + ‖z‖^p z = 0` for
    some `p > 0`, then `‖x‖ = ‖y‖ = ‖z‖`. -/
theorem three_vectors_equal_norm_of_power_sum {x y z : ℂ} {p : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hp : 0 < p)
    (h1 : x + y + z = 0)
    (h2 : ((‖x‖ ^ p : ℝ) : ℂ) * x + ((‖y‖ ^ p : ℝ) : ℂ) * y + ((‖z‖ ^ p : ℝ) : ℂ) * z = 0) :
    ‖x‖ = ‖y‖ ∧ ‖y‖ = ‖z‖ := by
  have hz_eq : z = -(x + y) := by linear_combination h1
  have hcomb : (((‖x‖ ^ p - ‖z‖ ^ p : ℝ) : ℂ)) * x + (((‖y‖ ^ p - ‖z‖ ^ p : ℝ) : ℂ)) * y = 0 := by
    push_cast
    linear_combination h2 - ((‖z‖ ^ p : ℝ) : ℂ) * h1
  by_cases hcol : (x * conj y).im ≠ 0
  · have him := congrArg Complex.im (congrArg (fun w => w * conj y) hcomb)
    have hynorm : (y * conj y).im = 0 := by rw [Complex.mul_conj]; simp
    simp only [zero_mul, Complex.zero_im, add_mul, mul_assoc, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hynorm,
      mul_zero] at him
    have hxz_p : ‖x‖ ^ p = ‖z‖ ^ p := sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hcol)
    have hxz : ‖x‖ = ‖z‖ := by
      have h := congrArg (fun t : ℝ => t ^ p⁻¹) hxz_p
      dsimp only at h
      rwa [← Real.rpow_mul (norm_nonneg x), ← Real.rpow_mul (norm_nonneg z),
        mul_inv_cancel₀ hp.ne', Real.rpow_one, Real.rpow_one] at h
    rw [hxz_p, sub_self, Complex.ofReal_zero, zero_mul, zero_add] at hcomb
    have hyz_p : ‖y‖ ^ p = ‖z‖ ^ p := by
      have h0 := (mul_eq_zero.mp hcomb).resolve_right hy
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
    have hyz : ‖y‖ = ‖z‖ := by
      have h := congrArg (fun t : ℝ => t ^ p⁻¹) hyz_p
      dsimp only at h
      rwa [← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul (norm_nonneg z),
        mul_inv_cancel₀ hp.ne', Real.rpow_one, Real.rpow_one] at h
    exact ⟨hxz.trans hyz.symm, hyz⟩
  · -- Collinear case: `x = t * y`, `z = -(t + 1) * y` for real `t ≠ 0, -1`.
    exfalso
    push_neg at hcol
    let t : ℝ := (x / y).re
    have hdiv_im : (x / y).im = 0 := by
      rw [Complex.div_im, ← sub_div]
      have hmul_im : (x * conj y).im = x.im * y.re - x.re * y.im := by
        simp [Complex.mul_im]; ring
      rw [← hmul_im, hcol, zero_div]
    have hxy : x = (t : ℂ) * y := by
      have hdiv : x / y = (t : ℂ) := Complex.ext rfl (by simpa using hdiv_im)
      exact (div_eq_iff hy).mp hdiv
    have hzy : z = (-(t + 1) : ℂ) * y := by rw [hz_eq, hxy]; ring
    have ht0 : t ≠ 0 := fun h0 => hx (by simp [hxy, h0])
    have ht1 : t + 1 ≠ 0 := by
      intro h0
      apply hz
      have h0C : (t : ℂ) + 1 = 0 := by exact_mod_cast h0
      rw [hzy, h0C, neg_zero, zero_mul]
    have hreal_eq : |t| ^ p * t + 1 - |t + 1| ^ p * (t + 1) = 0 := by
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hfac : (((|t| ^ p * t + 1 - |t + 1| ^ p * (t + 1) : ℝ) : ℂ)) *
          (((‖y‖ ^ p : ℝ) : ℂ) * y) = 0 := by
        have hnx : ‖x‖ ^ p = |t| ^ p * ‖y‖ ^ p := by
          rw [hxy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Real.mul_rpow (abs_nonneg t) (norm_nonneg y)]
        have hnz : ‖z‖ ^ p = |t + 1| ^ p * ‖y‖ ^ p := by
          rw [hzy, norm_mul, show (-(t + 1) : ℂ) = ((-(t + 1) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_neg,
            Real.mul_rpow (abs_nonneg _) (norm_nonneg y)]
        rw [hnx, hnz, hxy, hzy] at h2
        push_cast at h2 ⊢
        linear_combination h2
      have hne : ((‖y‖ ^ p : ℝ) : ℂ) * y ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hny p).ne') hy
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · rcases lt_or_gt_of_ne ht1 with htlt | htgt
      · -- `t < -1`: let `a = -(t + 1) > 0`, `b = 1 > 0`, `a + b = -t`.
        have ha : 0 < -(t + 1) := by linarith
        have hsup := rpow_superadditive ha zero_lt_one hp
        have h1 : |t| = -(t + 1) + 1 := by rw [abs_of_neg htneg]; ring
        have h2 : |t + 1| = -(t + 1) := abs_of_neg htlt
        rw [h1, h2] at hreal_eq
        rw [Real.rpow_add ha, Real.rpow_one, Real.one_rpow,
          Real.rpow_add (by linarith : 0 < -(t + 1) + 1), Real.rpow_one] at hsup
        nlinarith
      · -- `-1 < t < 0`: let `a = -t > 0`, `b = t + 1 > 0`, `a + b = 1`.
        have ha : 0 < -t := by linarith
        have hb : 0 < t + 1 := htgt
        have hsup := rpow_superadditive ha hb hp
        rw [abs_of_neg htneg, abs_of_pos hb] at hreal_eq
        rw [show -t + (t + 1) = 1 by ring, Real.one_rpow,
          Real.rpow_add ha, Real.rpow_one, Real.rpow_add hb, Real.rpow_one] at hsup
        nlinarith
    · -- `t > 0`: `a = t > 0`, `b = 1 > 0`.
      have hsup := rpow_superadditive htpos zero_lt_one hp
      rw [abs_of_pos htpos, abs_of_pos (by linarith : 0 < t + 1)] at hreal_eq
      rw [Real.rpow_add htpos, Real.rpow_one, Real.one_rpow,
        Real.rpow_add (by linarith : 0 < t + 1), Real.rpow_one] at hsup
      nlinarith

private lemma am_gm_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (u * v * w) ^ ((1 : ℝ) / 3) ≤ (u + v + w) / 3 := by
  let a : ℝ := u ^ ((1 : ℝ) / 3)
  let b : ℝ := v ^ ((1 : ℝ) / 3)
  let c : ℝ := w ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have hb : 0 ≤ b := Real.rpow_nonneg hv _
  have hc : 0 ≤ c := Real.rpow_nonneg hw _
  have ha3 : a ^ 3 = u := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hb3 : b ^ 3 = v := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
  have hc3 : c ^ 3 = w := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; norm_num
  have habc : (u * v * w) ^ ((1 : ℝ) / 3) = a * b * c := by
    rw [Real.mul_rpow (mul_nonneg hu hv) hw, Real.mul_rpow hu hv]
  rw [habc, ← ha3, ← hb3, ← hc3]
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  nlinarith [mul_nonneg (show 0 ≤ a + b + c by linarith)
    (show 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)])]

private lemma cubic_two_roots_same_norm {A B E : ℂ}
    (h1 : A + B + E = 0) (h2 : A * B + A * E + B * E = 0) :
    ‖A‖ = ‖B‖ ∧ ‖B‖ = ‖E‖ := by
  have hA3 : A ^ 3 = A * B * E := by linear_combination (A ^ 2) * h1 - A * h2
  have hB3 : B ^ 3 = A * B * E := by linear_combination (B ^ 2) * h1 - B * h2
  have hE3 : E ^ 3 = A * B * E := by linear_combination (E ^ 2) * h1 - E * h2
  have hAB : ‖A‖ ^ 3 = ‖B‖ ^ 3 := by
    rw [← norm_pow, ← norm_pow, hA3, hB3]
  have hBE : ‖B‖ ^ 3 = ‖E‖ ^ 3 := by
    rw [← norm_pow, ← norm_pow, hB3, hE3]
  exact ⟨(pow_left_inj₀ (norm_nonneg A) (norm_nonneg B) (by norm_num)).mp hAB,
    (pow_left_inj₀ (norm_nonneg B) (norm_nonneg E) (by norm_num)).mp hBE⟩

/-- **Theorem B** (`four-ring-rigidity/THEOREMS.md`): in any stationary four-ring
    configuration with distinct positive radii, unique maximum population `m`, and
    smaller populations `a ≤ b ≤ c < m` (with the `s`-th Ward moment vanishing on the
    `S₁ = 0` symmetric `(s, s, s, 3s)` branch), necessarily `m < a + b + c`. -/
theorem four_ring_sum_gt_max (M : MultiRingStationary 4)
    (hord : (M.rings 0).pop ≤ (M.rings 1).pop ∧
            (M.rings 1).pop ≤ (M.rings 2).pop ∧
            (M.rings 2).pop < (M.rings 3).pop)
    (hward_sss :
      (M.rings 0).pop = (M.rings 1).pop →
      (M.rings 1).pop = (M.rings 2).pop →
      (M.rings 3).pop = 3 * (M.rings 0).pop →
      (M.rings 0).rootConst + (M.rings 1).rootConst + (M.rings 2).rootConst = 0 →
      ((M.rings 0).radiusSq : ℂ) * (M.rings 0).rootConst +
        ((M.rings 1).radiusSq : ℂ) * (M.rings 1).rootConst +
        ((M.rings 2).radiusSq : ℂ) * (M.rings 2).rootConst = 0) :
    (M.rings 3).pop < (M.rings 0).pop + (M.rings 1).pop + (M.rings 2).pop := by
  set a := (M.rings 0).pop
  set b := (M.rings 1).pop
  set c := (M.rings 2).pop
  set m := (M.rings 3).pop
  set A := (M.rings 0).rootConst
  set B := (M.rings 1).rootConst
  set E := (M.rings 2).rootConst
  set D := (M.rings 3).rootConst
  have ha2 : 2 ≤ a := (M.rings 0).pop_ge
  have hab : a ≤ b := hord.1
  have hbc : b ≤ c := hord.2.1
  have hcm : c < m := hord.2.2
  have hA : A ≠ 0 := (M.rings 0).rootConst_ne
  have hB : B ≠ 0 := (M.rings 1).rootConst_ne
  have hE : E ≠ 0 := (M.rings 2).rootConst_ne
  have hD : D ≠ 0 := (M.rings 3).rootConst_ne
  have hm_pos : 0 < m := by omega
  let P₀ : Polynomial ℂ := (X ^ a - C A) * (X ^ b - C B) * (X ^ c - C E)
  have hext3 : extPoly M.rings 3 = P₀ := by
    unfold extPoly
    have hset : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [RingSpec.poly, P₀, a, b, c, A, B, E]
    ring
  have hbal3 := M.balanced 3
  rw [hext3] at hbal3
  set ceff : ℂ := (((m : ℂ) - 1) / 2) + (M.h : ℂ) - (M.κ : ℂ) * ((M.rings 3).radiusSq : ℂ)
  have hP0_deg : P₀.natDegree = a + b + c := by
    have h1 : (X ^ a - C A : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C A (by omega)).ne_zero
    have h2 : (X ^ b - C B : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C B (by omega)).ne_zero
    have h3 : (X ^ c - C E : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C E (by omega)).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero h1 h2) h3, Polynomial.natDegree_mul h1 h2,
      Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_X_pow_sub_C]
  -- First rule out `a + b + c < m` directly by degree.
  by_contra hle
  push_neg at hle
  rcases lt_or_eq_of_le hle with hlt | heq_sum
  · have hres := (dvd_eulerOp_iff hm_pos D ceff P₀).mp hbal3
    have hK : P₀.natDegree / m + 1 = 1 := by rw [hP0_deg, Nat.div_eq_of_lt hlt]
    have h0 := hres 0 hm_pos
    have htop := hres (a + b + c) hlt
    rw [hK, Finset.sum_range_one] at h0 htop
    have hc0 : P₀.coeff 0 = -(A * B * E) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [P₀, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, zero_pow (by omega : a ≠ 0),
        zero_pow (by omega : b ≠ 0), zero_pow (by omega : c ≠ 0)]
      ring
    have hctop : P₀.coeff (a + b + c) = 1 := by
      rw [← hP0_deg]
      have hmon : P₀.Monic := ((Polynomial.monic_X_pow_sub_C A (by omega)).mul
        (Polynomial.monic_X_pow_sub_C B (by omega))).mul (Polynomial.monic_X_pow_sub_C E (by omega))
      exact hmon.leadingCoeff
    simp only [zero_mul, zero_add, pow_zero, mul_one, Nat.cast_zero, hc0] at h0
    have hceff0 : ceff = 0 :=
      (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA hB) hE))
    simp only [zero_mul, zero_add, pow_zero, mul_one, hctop, hceff0, add_zero] at htop
    exact (Nat.cast_ne_zero.mpr (by omega : a + b + c ≠ 0)) htop
  · -- Boundary case `a + b + c = m`.
    have hres := (dvd_eulerOp_iff hm_pos D ceff P₀).mp hbal3
    have hK : P₀.natDegree / m + 1 = 2 := by rw [hP0_deg, heq_sum, Nat.div_self hm_pos]
    have hmid (r : ℕ) (hr0 : 0 < r) (hrm : r < m) :
        ((r : ℂ) + ceff) * P₀.coeff r = 0 := by
      have hr := hres r hrm
      rw [hK, Finset.sum_range_succ, Finset.sum_range_one] at hr
      have hbig : P₀.coeff (1 * m + r) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP0_deg, heq_sum]; omega)
      simp only [zero_mul, zero_add, pow_zero, mul_one, hbig, mul_zero, zero_mul, add_zero] at hr
      exact hr
    have hP0_exp : P₀ = X ^ (a + b + c) - C E * X ^ (a + b) - C B * X ^ (a + c) -
        C A * X ^ (b + c) + C (B * E) * X ^ a + C (A * E) * X ^ b + C (A * B) * X ^ c -
        C (A * B * E) := by
      simp only [P₀, map_mul]; ring
    have hP0_coeff (e : ℕ) :
        P₀.coeff e =
          (if e = a + b + c then (1 : ℂ) else 0) -
          (if e = a + b then E else 0) - (if e = a + c then B else 0) -
          (if e = b + c then A else 0) + (if e = a then B * E else 0) +
          (if e = b then A * E else 0) + (if e = c then A * B else 0) -
          (if e = 0 then A * B * E else 0) := by
      rw [hP0_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    by_cases hab_lt : a < b
    · -- `a < b`: coefficients at `a` and `b + c = m - a` are `B * E ≠ 0` and `-A ≠ 0`.
      have hca : P₀.coeff a = B * E := by
        rw [hP0_coeff]
        simp only [show a ≠ a + b + c by omega, show a ≠ a + b by omega, show a ≠ a + c by omega,
          show a ≠ b + c by omega, if_true, show a ≠ b by omega, show a ≠ c by omega,
          show a ≠ 0 by omega, if_false]; ring
      have hcbc : P₀.coeff (b + c) = -A := by
        rw [hP0_coeff]
        simp only [show b + c ≠ a + b + c by omega, show b + c ≠ a + b by omega,
          show b + c ≠ a + c by omega, if_true, show b + c ≠ a by omega, show b + c ≠ b by omega,
          show b + c ≠ c by omega, show b + c ≠ 0 by omega, if_false]; ring
      have h1 := hmid a (by omega) (by omega)
      have h2 := hmid (b + c) (by omega) (by omega)
      rw [hca] at h1; rw [hcbc] at h2
      have hce1 : (a : ℂ) + ceff = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hB hE)
      have hce2 : ((b + c : ℕ) : ℂ) + ceff = 0 := (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hA)
      have heq : (a : ℂ) = ((b + c : ℕ) : ℂ) := by linear_combination hce1 - hce2
      have : a = b + c := by exact_mod_cast heq
      omega
    · have hab_eq : a = b := by omega
      by_cases hbc_lt : b < c
      · -- `a = b < c`: coefficients at `a` and `b + c` are `E * (A + B) ≠ 0` and `-(A + B) ≠ 0`.
        have hAB_ne : A + B ≠ 0 :=
          RingSpec.add_rootConst_ne_zero_of_radiusSq_ne hab_eq (M.distinct_radii.ne (by decide : (0 : Fin 4) ≠ 1))
        have hca : P₀.coeff a = E * (A + B) := by
          rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos rfl, if_pos hab_eq, if_neg (by omega), if_neg (by omega)]
          ring
        have hcbc : P₀.coeff (b + c) = -(A + B) := by
          rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
        have h1 := hmid a (by omega) (by omega)
        have h2 := hmid (b + c) (by omega) (by omega)
        rw [hca] at h1; rw [hcbc] at h2
        have hce1 : (a : ℂ) + ceff = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hE hAB_ne)
        have hce2 : ((b + c : ℕ) : ℂ) + ceff = 0 :=
          (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hAB_ne)
        have heq : (a : ℂ) = ((b + c : ℕ) : ℂ) := by linear_combination hce1 - hce2
        have : a = b + c := by exact_mod_cast heq
        omega
      · -- Remaining symmetric branch: `a = b = c = s`, `m = 3s`.
        have hbc_eq : b = c := by omega
        have hac_eq : a = c := hab_eq.trans hbc_eq
        have hm3a : m = 3 * a := by omega
        let S₁ : ℂ := A + B + E
        let S₂ : ℂ := A * B + A * E + B * E
        let S₃ : ℂ := A * B * E
        have hca : P₀.coeff a = S₂ := by
          rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos rfl, if_pos hab_eq, if_pos hac_eq, if_neg (by omega)]
          dsimp only [S₂]; ring
        have hc2a : P₀.coeff (2 * a) = -S₁ := by
          rw [hP0_coeff, if_neg (by omega), if_pos (by omega), if_pos (by omega),
            if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          dsimp only [S₁]; ring
        have h1 := hmid a (by omega) (by omega)
        have h2 := hmid (2 * a) (by omega) (by omega)
        rw [hca] at h1; rw [hc2a] at h2
        by_cases hS1 : S₁ = 0
        · -- Branch 1: `S₁ = A + B + E = 0` → Three-Vector Lemma forces equal radii.
          have hward := hward_sss hab_eq hbc_eq hm3a hS1
          have h0_rad : (M.rings 0).radiusSq = ‖A‖ ^ ((2 : ℝ) / (a : ℝ)) := rfl
          have h1_rad : (M.rings 1).radiusSq = ‖B‖ ^ ((2 : ℝ) / (a : ℝ)) := by
            change ‖B‖ ^ ((2 : ℝ) / (b : ℝ)) = _; rw [← hab_eq]
          have h2_rad : (M.rings 2).radiusSq = ‖E‖ ^ ((2 : ℝ) / (a : ℝ)) := by
            change ‖E‖ ^ ((2 : ℝ) / (c : ℝ)) = _; rw [← hac_eq]
          rw [h0_rad, h1_rad, h2_rad] at hward
          have hnorm_eq := three_vectors_equal_norm_of_power_sum hA hB hE
            (div_pos two_pos (Nat.cast_pos.mpr (by omega))) hS1 hward
          exact RingSpec.norm_ne_of_radiusSq_ne hab_eq
            (M.distinct_radii.ne (by decide : (0 : Fin 4) ≠ 1)) hnorm_eq.1
        · -- Branch 2: `S₁ ≠ 0` ⇒ `ceff = -2a`, `S₂ = 0`, `D = -2 S₃`, AM-GM vs `11/15`.
          have hceff_eq : ceff = -((2 * a : ℕ) : ℂ) := by
            have h := (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hS1)
            linear_combination h
          have h0_res := hres 0 hm_pos
          rw [hK, Finset.sum_range_succ, Finset.sum_range_one] at h0_res
          have hc0 : P₀.coeff 0 = -S₃ := by
            rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos rfl]
            dsimp only [S₃]; ring
          have hcm_val : P₀.coeff m = 1 := by
            rw [hP0_coeff, if_pos heq_sum.symm, if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega)]
            ring
          simp only [zero_mul, one_mul, zero_add, add_zero, pow_zero, pow_one, mul_one,
            Nat.cast_zero, hc0, hcm_val, hceff_eq] at h0_res
          have hD_eq : D = -2 * S₃ := by
            have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hm3aC : (m : ℂ) = 3 * (a : ℂ) := by exact_mod_cast hm3a
            have hfac : (a : ℂ) * (D + 2 * S₃) = 0 := by
              rw [hm3aC] at h0_res; push_cast at h0_res; linear_combination h0_res
            linear_combination (mul_eq_zero.mp hfac).resolve_left ha_ne
          set u := (M.rings 0).radiusSq
          set v := (M.rings 1).radiusSq
          set w := (M.rings 2).radiusSq
          set R := (M.rings 3).radiusSq
          have hu : 0 < u := (M.rings 0).radiusSq_pos
          have hv : 0 < v := (M.rings 1).radiusSq_pos
          have hw : 0 < w := (M.rings 2).radiusSq_pos
          have hR : 0 < R := (M.rings 3).radiusSq_pos
          have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
          -- `2 * κ * R = 7a - 1 + 2h`
          have hkR : 2 * M.κ * R = 7 * (a : ℝ) - 1 + 2 * (M.h : ℝ) := by
            have hre := congrArg Complex.re hceff_eq
            simp only [ceff, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re,
              Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
              sub_zero, Complex.neg_re] at hre
            have hm3aR : (m : ℝ) = 3 * (a : ℝ) := by exact_mod_cast hm3a
            push_cast at hre
            rw [hm3aR] at hre
            linarith
          -- Virial identity gives `(u + v + w) / (3 R) = (5a - 1 + 2h) / (7a - 1 + 2h) ≤ 11 / 15`.
          have hsum_pop : (∑ i : Fin 4, (M.rings i).pop) = 6 * a := by
            simp only [Fin.sum_univ_four]
            change a + b + c + m = 6 * a; omega
          have hsum_Q : (∑ i : Fin 4, ((M.rings i).pop : ℝ) * (M.rings i).radiusSq) =
              (a : ℝ) * (u + v + w + 3 * R) := by
            simp only [Fin.sum_univ_four]
            change (a : ℝ) * u + (b : ℝ) * v + (c : ℝ) * w + (m : ℝ) * R = _
            have hbR : (b : ℝ) = (a : ℝ) := by exact_mod_cast hab_eq.symm
            have hcR : (c : ℝ) = (a : ℝ) := by exact_mod_cast hac_eq.symm
            have hmR : (m : ℝ) = 3 * (a : ℝ) := by exact_mod_cast hm3a
            rw [hbR, hcR, hmR]; ring
          have hvir := M.virial
          dsimp only at hvir
          rw [hsum_pop, hsum_Q] at hvir
          have hvir_id : (((M.h + 6 * a : ℕ) : ℝ)) * (((M.h + 6 * a : ℕ) : ℝ) - 1) =
              6 * (a : ℝ) * (6 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) := by
            have hh : M.h = 0 ∨ M.h = 1 := by have := M.h_le; omega
            rcases hh with h0 | h1
            · rw [h0]; push_cast; ring
            · rw [h1]; push_cast; ring
          have hratio_upper : (u + v + w) / (3 * R) ≤ 11 / 15 := by
            have hlin : (7 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) * (u + v + w) =
                3 * R * (5 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) := by
              have h1 : 2 * M.κ * R * (u + v + w + 3 * R) =
                  6 * R * (6 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) := by
                have h2 : M.κ * (u + v + w + 3 * R) = 3 * (6 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) := by
                  have h3 : (a : ℝ) * (M.κ * (u + v + w + 3 * R) -
                      3 * (6 * (a : ℝ) - 1 + 2 * (M.h : ℝ))) = 0 := by
                    linarith [hvir, hvir_id]
                  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha_posR.ne')
                linarith [congrArg (fun t => 2 * R * t) h2]
              rw [hkR] at h1
              linarith
            have hden_pos : 0 < 7 * (a : ℝ) - 1 + 2 * (M.h : ℝ) := by
              have ha2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
              have hh0 : (0 : ℝ) ≤ (M.h : ℝ) := Nat.cast_nonneg _
              linarith
            have hfrac_le : (5 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) / (7 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) ≤
                11 / 15 := by
              rw [div_le_iff₀ hden_pos]
              have ha2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
              have hh1 : (M.h : ℝ) ≤ 1 := by exact_mod_cast M.h_le
              linarith
            rw [div_le_iff₀ (by linarith)]
            have hmul := mul_le_mul_of_nonneg_left hfrac_le (show 0 ≤ 3 * R by linarith)
            have heq_uvw : u + v + w =
                3 * R * ((5 * (a : ℝ) - 1 + 2 * (M.h : ℝ)) / (7 * (a : ℝ) - 1 + 2 * (M.h : ℝ))) := by
              rw [← mul_div_assoc, eq_div_iff hden_pos.ne']
              linarith
            linarith
          -- From `D = -2 S₃`, `R^{3a} = 4 * (u v w)^a`, so `(u v w)^3 ≥ (1/2) * R^9` (since `a ≥ 2`).
          have hnormD : R ^ (3 * a) = 4 * (u * v * w) ^ a := by
            have h1 : ‖D‖ ^ 2 = 4 * (‖A‖ ^ 2 * ‖B‖ ^ 2 * ‖E‖ ^ 2) := by
              rw [hD_eq, show -2 * S₃ = (-2 : ℂ) * A * B * E by simp [S₃]; ring]
              simp only [norm_mul, norm_neg, Complex.norm_ofNat]
              ring
            have hRpow := (M.rings 3).radiusSq_pow_pop
            have hupow := (M.rings 0).radiusSq_pow_pop
            have hvpow := (M.rings 1).radiusSq_pow_pop
            have hwpow := (M.rings 2).radiusSq_pow_pop
            change R ^ m = ‖D‖ ^ 2 at hRpow
            change u ^ a = ‖A‖ ^ 2 at hupow
            change v ^ b = ‖B‖ ^ 2 at hvpow
            change w ^ c = ‖E‖ ^ 2 at hwpow
            rw [hm3a] at hRpow; rw [← hab_eq] at hvpow; rw [← hac_eq] at hwpow
            rw [hRpow, h1, ← hupow, ← hvpow, ← hwpow, mul_pow, mul_pow]
          have ham := am_gm_three hu.le hv.le hw.le
          have ham_cube : u * v * w ≤ ((u + v + w) / 3) ^ 3 := by
            have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg hu.le hv.le) hw.le) _)
              ham 3
            rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (mul_nonneg hu.le hv.le) hw.le)] at h1
            norm_num at h1
            exact h1
          have hcube_bound : u * v * w ≤ (11 / 15 : ℝ) ^ 3 * R ^ 3 := by
            have h1 : (u + v + w) / 3 ≤ (11 / 15 : ℝ) * R := by
              rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * R)] at hratio_upper
              linarith
            have h2 := pow_le_pow_left₀ (by linarith) h1 3
            calc
              u * v * w ≤ ((u + v + w) / 3) ^ 3 := ham_cube
              _ ≤ ((11 / 15 : ℝ) * R) ^ 3 := h2
              _ = (11 / 15 : ℝ) ^ 3 * R ^ 3 := by ring
          have hpow_bound : 4 * (u * v * w) ^ a < R ^ (3 * a) := by
            have h1 : (u * v * w) ^ a ≤ ((11 / 15 : ℝ) ^ 3 * R ^ 3) ^ a :=
              pow_le_pow_left₀ (mul_nonneg (mul_nonneg hu.le hv.le) hw.le) hcube_bound a
            conv_rhs at h1 => rw [mul_pow, ← pow_mul R 3 a]
            have h2 : ((11 / 15 : ℝ) ^ 3) ^ a ≤ ((11 / 15 : ℝ) ^ 3) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
            have h3 : 4 * ((11 / 15 : ℝ) ^ 3) ^ 2 < 1 := by norm_num
            have hRa : 0 < R ^ (3 * a) := pow_pos hR _
            nlinarith
          linarith

/-- **Theorem D** (`four-ring-rigidity/THEOREMS.md`): the four-ring pattern `(a, s, s, 2s)`
    with `2 ≤ a < 2s` and `a ≠ s` cannot satisfy force balance on the `2s`-ring for any
    Euler constant `c : ℂ` and any distinct radii (`A + B ≠ 0`). -/
theorem four_ring_a_s_s_2s_impossible {a s : ℕ} (ha : 2 ≤ a) (hs : 2 ≤ s)
    (ha_lt : a < 2 * s) (ha_ne : a ≠ s)
    {A B T D : ℂ} (hAB : A + B ≠ 0) (hT : T ≠ 0) (hD : D ≠ 0) (c : ℂ) :
    ¬ ((X ^ (2 * s) - C D) ∣
      eulerOp c ((X ^ s - C A) * (X ^ s - C B) * (X ^ a - C T))) := by
  intro hdvd
  have hm : 0 < 2 * s := by omega
  let S := A + B
  let P := A * B
  let P₀ : Polynomial ℂ := (X ^ s - C A) * (X ^ s - C B) * (X ^ a - C T)
  have hP0_exp : P₀ = X ^ (2 * s + a) - C T * X ^ (2 * s) - C S * X ^ (s + a) +
      C (S * T) * X ^ s + C P * X ^ a - C (P * T) := by
    simp only [P₀, S, P, map_mul, map_add]
    have h2s : X ^ (2 * s) = (X ^ s : Polynomial ℂ) * X ^ s := by
      rw [← pow_add, two_mul]
    have h2sa : X ^ (2 * s + a) = (X ^ s : Polynomial ℂ) * X ^ s * X ^ a := by
      rw [pow_add, h2s]
    have hsa : X ^ (s + a) = (X ^ s : Polynomial ℂ) * X ^ a := pow_add X s a
    rw [h2s, h2sa, hsa]
    ring
  have hP0_coeff (e : ℕ) :
      P₀.coeff e =
        (if e = 2 * s + a then (1 : ℂ) else 0) -
        (if e = 2 * s then T else 0) -
        (if e = s + a then S else 0) +
        (if e = s then S * T else 0) +
        (if e = a then P else 0) -
        (if e = 0 then P * T else 0) := by
    rw [hP0_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  have hP0_deg : P₀.natDegree = 2 * s + a := by
    have h1 : (X ^ s - C A : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C A (by omega)).ne_zero
    have h2 : (X ^ s - C B : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C B (by omega)).ne_zero
    have h3 : (X ^ a - C T : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C T (by omega)).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero h1 h2) h3, Polynomial.natDegree_mul h1 h2,
      Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_X_pow_sub_C]
    omega
  have hres := (dvd_eulerOp_iff hm D c P₀).mp hdvd
  have hK : P₀.natDegree / (2 * s) + 1 = 2 := by
    rw [hP0_deg]
    have : (2 * s + a) / (2 * s) = 1 := by
      rw [show 2 * s + a = (2 * s) * 1 + a by omega, Nat.mul_add_div hm,
        Nat.div_eq_of_lt ha_lt, add_zero]
    omega
  -- Residue `r = s`: only `q = 0` contributes, giving `((s : ℂ) + c) * (S * T) = 0`.
  have hrs := hres s (by omega)
  rw [hK, Finset.sum_range_succ, Finset.sum_range_one] at hrs
  have hcs0 : P₀.coeff s = S * T := by
    rw [hP0_coeff]
    simp only [show s ≠ 2 * s + a by omega, show s ≠ 2 * s by omega, show s ≠ s + a by omega,
      if_true, ha_ne.symm, show s ≠ 0 by omega, if_false]; ring
  have hcs1 : P₀.coeff (2 * s + s) = 0 := by
    rw [hP0_coeff]
    simp only [show 2 * s + s ≠ 2 * s + a by omega, show 2 * s + s ≠ 2 * s by omega,
      show 2 * s + s ≠ s + a by omega, show 2 * s + s ≠ s by omega,
      show 2 * s + s ≠ a by omega, show 2 * s + s ≠ 0 by omega, if_false]; ring
  simp only [zero_mul, one_mul, zero_add, pow_zero, mul_one, hcs0, hcs1,
    mul_zero, zero_mul, add_zero] at hrs
  have hcs_eq : (s : ℂ) + c = 0 :=
    (mul_eq_zero.mp hrs).resolve_right (mul_ne_zero hAB hT)
  -- Residue `r_* = (s + a) % (2 * s)`: only `s + a` contributes, giving `-((s + a) + c) * S * D^q = 0`.
  let rstar := (s + a) % (2 * s)
  let qstar := (s + a) / (2 * s)
  have hrstar_lt : rstar < 2 * s := Nat.mod_lt _ hm
  have hqstar_cases : (qstar = 0 ∧ rstar = s + a) ∨ (qstar = 1 ∧ 2 * s + rstar = s + a) := by
    by_cases hlt : s + a < 2 * s
    · left; exact ⟨Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt⟩
    · right
      have hq1 : (s + a) / (2 * s) = 1 := by
        have h1 : 1 * (2 * s) ≤ s + a := by omega
        have h2 : s + a < 2 * (2 * s) := by omega
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr h2))
          ((Nat.le_div_iff_mul_le hm).mpr h1)
      have hr : 2 * s + (s + a) % (2 * s) = s + a := by
        have := Nat.div_add_mod (s + a) (2 * s)
        rw [hq1] at this; omega
      exact ⟨hq1, hr⟩
  have hrr := hres rstar hrstar_lt
  rw [hK, Finset.sum_range_succ, Finset.sum_range_one] at hrr
  have hc_sa : P₀.coeff (s + a) = -S := by
    rw [hP0_coeff]
    simp only [show s + a ≠ 2 * s + a by omega, show s + a ≠ 2 * s by omega, if_true,
      show s + a ≠ s by omega, show s + a ≠ a by omega, show s + a ≠ 0 by omega, if_false]; ring
  rcases hqstar_cases with ⟨_, hr_eq⟩ | ⟨_, hr_eq⟩
  · have hother : P₀.coeff (2 * s + rstar) = 0 := by
      rw [hP0_coeff]
      simp only [show 2 * s + rstar ≠ 2 * s + a by omega, show 2 * s + rstar ≠ 2 * s by omega,
        show 2 * s + rstar ≠ s + a by omega, show 2 * s + rstar ≠ s by omega,
        show 2 * s + rstar ≠ a by omega, show 2 * s + rstar ≠ 0 by omega, if_false]; ring
    simp only [zero_mul, one_mul, zero_add, pow_zero, mul_one, hr_eq, hc_sa,
      show 2 * s + (s + a) = 2 * s + rstar by omega, hother, mul_zero, zero_mul, add_zero] at hrr
    have hsa_eq : ((s + a : ℕ) : ℂ) + c = 0 :=
      (mul_eq_zero.mp hrr).resolve_right (neg_ne_zero.mpr hAB)
    have : (a : ℂ) = 0 := by push_cast at hsa_eq; linear_combination hsa_eq - hcs_eq
    exact (Nat.cast_ne_zero.mpr (by omega : a ≠ 0)) this
  · have hother : P₀.coeff rstar = 0 := by
      rw [hP0_coeff]
      simp only [show rstar ≠ 2 * s + a by omega, show rstar ≠ 2 * s by omega,
        show rstar ≠ s + a by omega, show rstar ≠ s by omega,
        show rstar ≠ a by omega, show rstar ≠ 0 by omega, if_false]; ring
    simp only [zero_mul, one_mul, zero_add, pow_zero, pow_one, mul_one, hother, mul_zero, zero_mul,
      hr_eq, hc_sa] at hrr
    have hsa_eq : ((s + a : ℕ) : ℂ) + c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hrr).resolve_right hD)).resolve_right (neg_ne_zero.mpr hAB)
    have : (a : ℂ) = 0 := by push_cast at hsa_eq; linear_combination hsa_eq - hcs_eq
    exact (Nat.cast_ne_zero.mpr (by omega : a ≠ 0)) this

/-- **Theorem E** (`four-ring-rigidity/THEOREMS.md`): in any stationary four-ring
    configuration with distinct positive radii and populations `(s, s, s, m)` (`m ≠ s`),
    necessarily `m = 2s`. -/
theorem four_ring_s_s_s_m_forces_double (M : MultiRingStationary 4)
    (hs01 : (M.rings 0).pop = (M.rings 1).pop)
    (hs12 : (M.rings 1).pop = (M.rings 2).pop)
    (hne : (M.rings 3).pop ≠ (M.rings 0).pop)
    (hward_2q :
      ∀ q : ℕ, (M.rings 0).pop = 2 * q → (M.rings 3).pop = 3 * q →
      (M.rings 0).rootConst + (M.rings 1).rootConst + (M.rings 2).rootConst = 0 →
      ((M.rings 0).radiusSq : ℂ) * (M.rings 0).rootConst +
        ((M.rings 1).radiusSq : ℂ) * (M.rings 1).rootConst +
        ((M.rings 2).radiusSq : ℂ) * (M.rings 2).rootConst = 0)
    (hward_3s :
      (M.rings 3).pop = 3 * (M.rings 0).pop →
      (M.rings 0).rootConst + (M.rings 1).rootConst + (M.rings 2).rootConst = 0 →
      ((M.rings 0).radiusSq : ℂ) * (M.rings 0).rootConst +
        ((M.rings 1).radiusSq : ℂ) * (M.rings 1).rootConst +
        ((M.rings 2).radiusSq : ℂ) * (M.rings 2).rootConst = 0) :
    (M.rings 3).pop = 2 * (M.rings 0).pop := by
  set s := (M.rings 0).pop
  set m := (M.rings 3).pop
  have hs2 : 2 ≤ s := (M.rings 0).pop_ge
  -- First, `m > s` by Theorem A (otherwise `m < s` has only 1 ring strictly smaller than `s`).
  have hgt : s < m := by
    by_contra hle
    have hlt : m < s := by omega
    have hge3 := multi_ring_at_least_three_smaller M ⟨3, 0, hne⟩
    dsimp only at hge3
    have hsup : Finset.univ.sup (fun i : Fin 4 => (M.rings i).pop) = s := by
      refine le_antisymm ?_ (Finset.le_sup (f := fun i : Fin 4 => (M.rings i).pop) (Finset.mem_univ 0))
      rw [Finset.sup_le_iff]
      intro i _
      fin_cases i <;> dsimp <;> omega
    have hfilt : (Finset.univ.filter (fun i : Fin 4 => (M.rings i).pop < s)) = {3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> dsimp <;> omega
    rw [hsup, hfilt] at hge3
    norm_num at hge3
  -- By Theorem B, `m < 3 * s`.
  have hlt3s : m < 3 * s := by
    have hB := four_ring_sum_gt_max M
      ⟨le_of_eq hs01, le_of_eq hs12, by rw [← hs12, ← hs01]; exact hgt⟩
      (fun _ _ h3 hS1 => hward_3s h3 hS1)
    omega
  -- Now inspect the two endpoints `0` and `3s` of `P₀ = X^{3s} - S₁ X^{2s} + S₂ X^s - S₃`.
  set A := (M.rings 0).rootConst
  set B := (M.rings 1).rootConst
  set E := (M.rings 2).rootConst
  set D := (M.rings 3).rootConst
  have hA : A ≠ 0 := (M.rings 0).rootConst_ne
  have hB : B ≠ 0 := (M.rings 1).rootConst_ne
  have hE : E ≠ 0 := (M.rings 2).rootConst_ne
  have hD : D ≠ 0 := (M.rings 3).rootConst_ne
  let S₁ : ℂ := A + B + E
  let S₂ : ℂ := A * B + A * E + B * E
  let S₃ : ℂ := A * B * E
  let P₀ : Polynomial ℂ := (X ^ s - C A) * (X ^ s - C B) * (X ^ s - C E)
  have hext3 : extPoly M.rings 3 = P₀ := by
    unfold extPoly
    have hset : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [RingSpec.poly, P₀, ← hs12, ← hs01, s, A, B, E]
    ring
  have hbal3 := M.balanced 3
  rw [hext3] at hbal3
  set ceff : ℂ := (((m : ℂ) - 1) / 2) + (M.h : ℂ) - (M.κ : ℂ) * ((M.rings 3).radiusSq : ℂ)
  have hP0_exp : P₀ = X ^ (3 * s) - C S₁ * X ^ (2 * s) + C S₂ * X ^ s - C S₃ := by
    simp only [P₀, S₁, S₂, S₃, map_add, map_mul]
    have h2 : X ^ (2 * s) = (X ^ s : Polynomial ℂ) * X ^ s := by rw [← pow_add, two_mul]
    have h3 : X ^ (3 * s) = (X ^ s : Polynomial ℂ) * X ^ s * X ^ s := by
      rw [show 3 * s = 2 * s + s by omega, pow_add, h2]
    rw [h2, h3]; ring
  have hP0_coeff (e : ℕ) :
      P₀.coeff e =
        (if e = 3 * s then (1 : ℂ) else 0) -
        (if e = 2 * s then S₁ else 0) +
        (if e = s then S₂ else 0) -
        (if e = 0 then S₃ else 0) := by
    rw [hP0_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  have hP0_deg : P₀.natDegree = 3 * s := by
    have h1 : (X ^ s - C A : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C A (by omega)).ne_zero
    have h2 : (X ^ s - C B : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C B (by omega)).ne_zero
    have h3 : (X ^ s - C E : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_pow_sub_C E (by omega)).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero h1 h2) h3, Polynomial.natDegree_mul h1 h2,
      Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_X_pow_sub_C]
    omega
  have hm_pos : 0 < m := by omega
  have hres := (dvd_eulerOp_iff hm_pos D ceff P₀).mp hbal3
  -- Notice `3 * s < 3 * m` since `s < m`, so `q ∈ {0, 1, 2}` suffices.
  by_cases hm2s : m = 2 * s
  · exact hm2s
  · exfalso
    by_cases h2m3s : 2 * m = 3 * s
    · -- Branch `s = 2q, m = 3q` (`q ≥ 1`).
      have hs_even : 2 ∣ s := by omega
      obtain ⟨q, hsq⟩ := hs_even
      have hq1 : 1 ≤ q := by omega
      have hmq : m = 3 * q := by omega
      have hK : P₀.natDegree / m + 1 = 3 := by
        rw [hP0_deg, hsq, hmq, show 3 * (2 * q) = (3 * q) * 2 by ring,
          Nat.mul_div_cancel_left 2 (by omega)]
      have hr0 := hres 0 hm_pos
      have hrq := hres q (by omega)
      have hr2q := hres (2 * q) (by omega)
      rw [hK, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hr0 hrq hr2q
      have hc0 : P₀.coeff 0 = -S₃ := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; ring
      have hc3q : P₀.coeff m = 0 := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have hc6q : P₀.coeff (2 * m) = 1 := by
        rw [hP0_coeff, if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have hcq0 : P₀.coeff q = 0 := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have hcq1 : P₀.coeff (m + q) = -S₁ := by
        rw [hP0_coeff, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have hcq2 : P₀.coeff (2 * m + q) = 0 := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have hc2q0 : P₀.coeff (2 * q) = S₂ := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
      have hc2q1 : P₀.coeff (m + 2 * q) = 0 := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have hc2q2 : P₀.coeff (2 * m + 2 * q) = 0 := by
        rw [hP0_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      simp only [zero_mul, one_mul, zero_add, add_zero, pow_zero, pow_one, mul_one,
        Nat.cast_zero, hc0, hc3q, hc6q, mul_zero, zero_mul] at hr0
      simp only [zero_mul, one_mul, zero_add, pow_zero, pow_one, mul_one,
        hcq0, hcq1, hcq2, mul_zero, zero_mul, add_zero] at hrq
      simp only [zero_mul, one_mul, zero_add, pow_zero, pow_one, mul_one,
        hc2q0, hc2q1, hc2q2, mul_zero, zero_mul, add_zero] at hr2q
      by_cases hS1 : S₁ = 0
      · -- `S₁ = 0`: apply `hward_2q` + Three-Vector Lemma.
        have hward := hward_2q q hsq hmq hS1
        have h2q_exp : (2 : ℝ) / ((2 * q : ℕ) : ℝ) = (1 : ℝ) / (q : ℝ) := by
          push_cast; field_simp
        have h0_rad : (M.rings 0).radiusSq = ‖A‖ ^ ((1 : ℝ) / (q : ℝ)) := by
          unfold RingSpec.radiusSq; rw [show (M.rings 0).pop = 2 * q from hsq, h2q_exp]
        have h1_rad : (M.rings 1).radiusSq = ‖B‖ ^ ((1 : ℝ) / (q : ℝ)) := by
          unfold RingSpec.radiusSq; rw [hs01.symm.trans hsq, h2q_exp]
        have h2_rad : (M.rings 2).radiusSq = ‖E‖ ^ ((1 : ℝ) / (q : ℝ)) := by
          unfold RingSpec.radiusSq; rw [(hs01.trans hs12).symm.trans hsq, h2q_exp]
        rw [h0_rad, h1_rad, h2_rad] at hward
        have hnorm_eq := three_vectors_equal_norm_of_power_sum hA hB hE
          (div_pos one_pos (Nat.cast_pos.mpr (by omega))) hS1 hward
        exact RingSpec.norm_ne_of_radiusSq_ne hs01
          (M.distinct_radii.ne (by decide : (0 : Fin 4) ≠ 1)) hnorm_eq.1
      · -- `S₁ ≠ 0`: `ceff = -4q`, `D^2 = -2 S₃`, virial gives `(u+v+w)/(3R) ≤ 3/4 < 2^(-1/3)`.
        have hceff_eq : ceff = -((4 * q : ℕ) : ℂ) := by
          have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp hrq).resolve_right hD)).resolve_right
            (neg_ne_zero.mpr hS1)
          have hmqC : ((m + q : ℕ) : ℂ) = ((4 * q : ℕ) : ℂ) := by
            have : m + q = 4 * q := by omega
            exact_mod_cast this
          rw [hmqC] at h1; linear_combination h1
        have hD2_eq : D ^ 2 = -2 * S₃ := by
          have h2mC : ((2 * m : ℕ) : ℂ) = 6 * (q : ℂ) := by
            have : 2 * m = 6 * q := by omega
            exact_mod_cast this
          rw [h2mC, hceff_eq] at hr0
          push_cast at hr0
          have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hfac : 2 * (q : ℂ) * (D ^ 2 + 2 * S₃) = 0 := by linear_combination hr0
          linear_combination (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hq_ne)
        set u := (M.rings 0).radiusSq
        set v := (M.rings 1).radiusSq
        set w := (M.rings 2).radiusSq
        set R := (M.rings 3).radiusSq
        have hu : 0 < u := (M.rings 0).radiusSq_pos
        have hv : 0 < v := (M.rings 1).radiusSq_pos
        have hw : 0 < w := (M.rings 2).radiusSq_pos
        have hR : 0 < R := (M.rings 3).radiusSq_pos
        have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkR : 2 * M.κ * R = 11 * (q : ℝ) - 1 + 2 * (M.h : ℝ) := by
          have hre := congrArg Complex.re hceff_eq
          simp only [ceff, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re,
            Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero, Complex.neg_re] at hre
          have hmqR : (m : ℝ) = 3 * (q : ℝ) := by exact_mod_cast hmq
          push_cast at hre
          rw [hmqR] at hre
          linarith
        have hsum_pop : (∑ i : Fin 4, (M.rings i).pop) = 9 * q := by
          simp only [Fin.sum_univ_four]
          change (M.rings 0).pop + (M.rings 1).pop + (M.rings 2).pop + m = 9 * q; omega
        have hsum_Q : (∑ i : Fin 4, ((M.rings i).pop : ℝ) * (M.rings i).radiusSq) =
            (q : ℝ) * (2 * (u + v + w) + 3 * R) := by
          simp only [Fin.sum_univ_four]
          change (s : ℝ) * u + ((M.rings 1).pop : ℝ) * v + ((M.rings 2).pop : ℝ) * w + (m : ℝ) * R = _
          have h0R : (s : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hsq
          have h1R : ((M.rings 1).pop : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (hs01.symm.trans hsq)
          have h2R : ((M.rings 2).pop : ℝ) = 2 * (q : ℝ) := by
            exact_mod_cast ((hs01.trans hs12).symm.trans hsq)
          have hmR : (m : ℝ) = 3 * (q : ℝ) := by exact_mod_cast hmq
          rw [h0R, h1R, h2R, hmR]; ring
        have hvir := M.virial
        dsimp only at hvir
        rw [hsum_pop, hsum_Q] at hvir
        have hvir_id : (((M.h + 9 * q : ℕ) : ℝ)) * (((M.h + 9 * q : ℕ) : ℝ) - 1) =
            9 * (q : ℝ) * (9 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) := by
          have hh : M.h = 0 ∨ M.h = 1 := by have := M.h_le; omega
          rcases hh with h0 | h1
          · rw [h0]; push_cast; ring
          · rw [h1]; push_cast; ring
        have hratio_upper : (u + v + w) / (3 * R) ≤ 3 / 4 := by
          have hlin : (11 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) * (2 * (u + v + w)) =
              6 * R * (8 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) := by
            have h2 : 2 * M.κ * (2 * (u + v + w) + 3 * R) =
                9 * (9 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) := by
              have h3 : (q : ℝ) * (2 * M.κ * (2 * (u + v + w) + 3 * R) -
                  9 * (9 * (q : ℝ) - 1 + 2 * (M.h : ℝ))) = 0 := by
                linarith [hvir, hvir_id]
              exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hq_posR.ne')
            have h1 := congrArg (fun t => R * t) h2
            dsimp only at h1
            have h1' : (2 * M.κ * R) * (2 * (u + v + w) + 3 * R) =
                9 * R * (9 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) := by linarith
            rw [hkR] at h1'
            linarith
          have hden_pos : 0 < 11 * (q : ℝ) - 1 + 2 * (M.h : ℝ) := by
            have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have hh0 : (0 : ℝ) ≤ (M.h : ℝ) := Nat.cast_nonneg _
            linarith
          have hfrac_le : (8 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) / (11 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) ≤
              3 / 4 := by
            rw [div_le_iff₀ hden_pos]
            have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have hh1 : (M.h : ℝ) ≤ 1 := by exact_mod_cast M.h_le
            linarith
          rw [div_le_iff₀ (by linarith)]
          have hmul := mul_le_mul_of_nonneg_left hfrac_le (show 0 ≤ 3 * R by linarith)
          have heq_uvw : u + v + w =
              3 * R * ((8 * (q : ℝ) - 1 + 2 * (M.h : ℝ)) / (11 * (q : ℝ) - 1 + 2 * (M.h : ℝ))) := by
            rw [← mul_div_assoc, eq_div_iff hden_pos.ne']
            linarith
          linarith
        -- From `D^2 = -2 S₃`, `R^{6q} = 4 * (u v w)^{2q}`, i.e. `R^{3q} = 2 * (u v w)^q`.
        have hnormD : R ^ (3 * q) = 2 * (u * v * w) ^ q := by
          have h1 : ‖D‖ ^ 4 = 4 * (‖A‖ ^ 2 * ‖B‖ ^ 2 * ‖E‖ ^ 2) := by
            have hsq : ‖D ^ 2‖ ^ 2 = ‖(-2 : ℂ) * A * B * E‖ ^ 2 := by
              rw [hD2_eq]; simp [S₃]; ring_nf
            simp only [norm_pow, norm_mul, norm_neg, Complex.norm_ofNat] at hsq
            linarith
          have hRpow := (M.rings 3).radiusSq_pow_pop
          have hupow := (M.rings 0).radiusSq_pow_pop
          have hvpow := (M.rings 1).radiusSq_pow_pop
          have hwpow := (M.rings 2).radiusSq_pow_pop
          change R ^ m = ‖D‖ ^ 2 at hRpow
          change u ^ s = ‖A‖ ^ 2 at hupow
          change v ^ (M.rings 1).pop = ‖B‖ ^ 2 at hvpow
          change w ^ (M.rings 2).pop = ‖E‖ ^ 2 at hwpow
          rw [hmq] at hRpow; rw [hsq] at hupow
          rw [hs01.symm.trans hsq] at hvpow; rw [(hs01.trans hs12).symm.trans hsq] at hwpow
          have hsq2 : (R ^ (3 * q)) ^ 2 = (2 * (u * v * w) ^ q) ^ 2 := by
            have hR4 : (R ^ (3 * q)) ^ 2 = ‖D‖ ^ 4 := by rw [hRpow]; ring
            have huvw2 : (u * v * w) ^ (2 * q) = ((u * v * w) ^ q) ^ 2 := by
              rw [← pow_mul, mul_comm q 2]
            rw [hR4, h1, ← hupow, ← hvpow, ← hwpow]
            calc
              4 * (u ^ (2 * q) * v ^ (2 * q) * w ^ (2 * q))
                  = 4 * (u * v * w) ^ (2 * q) := by rw [mul_pow, mul_pow]
              _ = 4 * ((u * v * w) ^ q) ^ 2 := by rw [huvw2]
              _ = (2 * (u * v * w) ^ q) ^ 2 := by ring
          exact (pow_left_inj₀ (pow_nonneg hR.le _)
            (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (mul_nonneg hu.le hv.le) hw.le) _))
            (by norm_num)).mp hsq2
        have ham := am_gm_three hu.le hv.le hw.le
        have ham_cube : u * v * w ≤ ((u + v + w) / 3) ^ 3 := by
          have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg hu.le hv.le) hw.le) _)
            ham 3
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (mul_nonneg hu.le hv.le) hw.le)] at h1
          norm_num at h1; exact h1
        have hcube_bound : u * v * w ≤ (3 / 4 : ℝ) ^ 3 * R ^ 3 := by
          have h1 : (u + v + w) / 3 ≤ (3 / 4 : ℝ) * R := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * R)] at hratio_upper
            linarith
          calc
            u * v * w ≤ ((u + v + w) / 3) ^ 3 := ham_cube
            _ ≤ ((3 / 4 : ℝ) * R) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
            _ = (3 / 4 : ℝ) ^ 3 * R ^ 3 := by ring
        have hpow_bound : 2 * (u * v * w) ^ q < R ^ (3 * q) := by
          have h1 : (u * v * w) ^ q ≤ ((3 / 4 : ℝ) ^ 3 * R ^ 3) ^ q :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg hu.le hv.le) hw.le) hcube_bound q
          conv_rhs at h1 => rw [mul_pow, ← pow_mul R 3 q]
          have h2 : ((3 / 4 : ℝ) ^ 3) ^ q ≤ ((3 / 4 : ℝ) ^ 3) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hq1
          have h3 : 2 * ((3 / 4 : ℝ) ^ 3) ^ 1 < 1 := by norm_num
          have hRq : 0 < R ^ (3 * q) := pow_pos hR _
          nlinarith
        linarith
    · -- Neither `m = 2s` nor `2m = 3s`: both endpoints `0` and `3s` are isolated mod `m`.
      have hnd2s : ¬ m ∣ 2 * s := by
        rintro ⟨k, hk⟩
        have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
        have hk2 : k < 2 := by
          by_contra hge
          have : m * 2 ≤ m * k := Nat.mul_le_mul_left m (by omega)
          omega
        have hk1 : k = 1 := by omega
        rw [hk1, mul_one] at hk
        exact hm2s hk.symm
      have hnd3s : ¬ m ∣ 3 * s := by
        rintro ⟨k, hk⟩
        have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
        have hk3 : k < 3 := by
          by_contra hge
          have : m * 3 ≤ m * k := Nat.mul_le_mul_left m (by omega)
          omega
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · rw [mul_one] at hk; omega
        · exact h2m3s (by omega)
      have h0_res := hres 0 hm_pos
      have h0_single : ∀ q ∈ Finset.range (P₀.natDegree / m + 1), q ≠ 0 →
          (((q * m + 0 : ℕ) : ℂ) + ceff) * P₀.coeff (q * m + 0) * D ^ q = 0 := by
        intro q _ hq0
        have hqm_pos : 0 < q * m := Nat.mul_pos (Nat.pos_of_ne_zero hq0) hm_pos
        have hqm_ne_s : q * m ≠ s := by
          intro h
          have hle : m ≤ q * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hq0)
          omega
        have hqm_ne_2s : q * m ≠ 2 * s := fun h => hnd2s ⟨q, (mul_comm q m) ▸ h.symm⟩
        have hqm_ne_3s : q * m ≠ 3 * s := fun h => hnd3s ⟨q, (mul_comm q m) ▸ h.symm⟩
        have h0c : P₀.coeff (q * m + 0) = 0 := by
          rw [add_zero, hP0_coeff]
          simp only [hqm_ne_3s, hqm_ne_2s, hqm_ne_s, hqm_pos.ne', if_false]; ring
        rw [h0c, mul_zero, zero_mul]
      rw [Finset.sum_eq_single 0 h0_single (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)] at h0_res
      have hc0 : P₀.coeff 0 = -S₃ := by
        rw [hP0_coeff]; simp only [show (0 : ℕ) ≠ 3 * s by omega, show (0 : ℕ) ≠ 2 * s by omega,
          show (0 : ℕ) ≠ s by omega, if_false, if_true]; ring
      simp only [zero_mul, zero_add, pow_zero, mul_one, Nat.cast_zero, hc0] at h0_res
      have hceff0 : ceff = 0 :=
        (mul_eq_zero.mp h0_res).resolve_right (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA hB) hE))
      -- Now isolate `3s` in residue class `r_top = (3s) % m`.
      let rtop := (3 * s) % m
      let qtop := (3 * s) / m
      have hrtop_lt : rtop < m := Nat.mod_lt _ hm_pos
      have hrtop_pos : 0 < rtop := by
        by_contra h0; exact hnd3s (Nat.dvd_of_mod_eq_zero (by omega))
      have hqtop_mem : qtop ∈ Finset.range (P₀.natDegree / m + 1) := by
        rw [hP0_deg]; exact Finset.mem_range.mpr (Nat.lt_succ_self _)
      have htop_res := hres rtop hrtop_lt
      have htop_single : ∀ q ∈ Finset.range (P₀.natDegree / m + 1), q ≠ qtop →
          (((q * m + rtop : ℕ) : ℂ) + ceff) * P₀.coeff (q * m + rtop) * D ^ q = 0 := by
        intro q _ hne
        have hmod : (q * m + rtop) % m = rtop := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrtop_lt]
        have hne_3s : q * m + rtop ≠ 3 * s := by
          intro heq
          apply hne
          have hdiv : (q * m + rtop) / m = q := by
            rw [mul_comm q m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrtop_lt, add_zero]
          exact hdiv.symm.trans (by rw [heq])
        have hne_2s : q * m + rtop ≠ 2 * s := by
          intro heq
          have hmeq : 2 * s ≡ 3 * s [MOD m] := by
            change (2 * s) % m = (3 * s) % m
            rw [← heq, hmod]
          have hdvd_s : m ∣ s := by
            simpa [show 3 * s - 2 * s = s by omega] using
              (Nat.modEq_iff_dvd' (by omega : 2 * s ≤ 3 * s)).mp hmeq
          exact absurd (Nat.le_of_dvd (by omega) hdvd_s) (not_le.mpr hgt)
        have hne_s : q * m + rtop ≠ s := by
          intro heq
          have hmeq : s ≡ 3 * s [MOD m] := by
            change s % m = (3 * s) % m
            conv_lhs => rw [← heq]
            exact hmod
          have hdvd_2s : m ∣ 2 * s := by
            simpa [show 3 * s - s = 2 * s by omega] using
              (Nat.modEq_iff_dvd' (by omega : s ≤ 3 * s)).mp hmeq
          exact hnd2s hdvd_2s
        have h0c : P₀.coeff (q * m + rtop) = 0 := by
          rw [hP0_coeff]; simp only [hne_3s, hne_2s, hne_s, show q * m + rtop ≠ 0 by omega, if_false]; ring
        simp [h0c]
      rw [Finset.sum_eq_single qtop htop_single (fun h => absurd hqtop_mem h)] at htop_res
      have hqr_eq : qtop * m + rtop = 3 * s := by
        simp only [qtop, rtop]; rw [mul_comm]; exact Nat.div_add_mod (3 * s) m
      have hc3s : P₀.coeff (3 * s) = 1 := by
        rw [hP0_coeff]; simp only [if_true, show 3 * s ≠ 2 * s by omega, show 3 * s ≠ s by omega,
          show 3 * s ≠ 0 by omega, if_false]; ring
      rw [hqr_eq, hc3s, hceff0, add_zero, mul_one] at htop_res
      exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : 3 * s ≠ 0)) (pow_ne_zero _ hD)) htop_res

/-- **Theorem C** (`four-ring-rigidity/THEOREMS.md`): `t ≥ 1` external regular rings with
    populations `2 ≤ a_j < m`, total degree `∑ a_j ≤ 2m`, and pairwise distinct subset sums
    cannot satisfy pointwise force balance on an `m`-ring for ANY Euler parameter `c : ℂ`
    and ANY nonzero root constants `D, A_j`. -/
theorem subset_sum_obstruction {t m : ℕ} (ht : 1 ≤ t) {a : Fin t → ℕ}
    (ha_pos : ∀ j, 0 < a j) (ha_lt : ∀ j, a j < m)
    (hsum_le : (∑ j : Fin t, a j) ≤ 2 * m)
    (hdist : Function.Injective (fun S : Finset (Fin t) => ∑ j ∈ S, a j))
    {D : ℂ} (hD : D ≠ 0) {A : Fin t → ℂ} (hA : ∀ j, A j ≠ 0) (c : ℂ) :
    ¬ ((X ^ m - C D) ∣ eulerOp c (∏ j : Fin t, (X ^ (a j) - C (A j)))) := by
  intro hdvd
  haveI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hm_pos : 0 < m := lt_trans (ha_pos ⟨0, ht⟩) (ha_lt ⟨0, ht⟩)
  let M : ℕ := ∑ j : Fin t, a j
  let P₀ : Polynomial ℂ := ∏ j : Fin t, (X ^ (a j) - C (A j))
  let ssum (S : Finset (Fin t)) : ℕ := ∑ j ∈ S, a j
  let coeffS (S : Finset (Fin t)) : ℂ := ∏ j ∈ Finset.univ \ S, (-A j)
  have hcoeffS_ne (S : Finset (Fin t)) : coeffS S ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hA j)
  -- Exact expansion of `P₀` over all `2^t` subsets.
  have hP0_exp : P₀ = ∑ S : Finset (Fin t), C (coeffS S) * X ^ (ssum S) := by
    have h1 : P₀ = ∏ j ∈ (Finset.univ : Finset (Fin t)), (X ^ (a j) + C (-A j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_; simp [sub_eq_add_neg]
    rw [h1, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin t)).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, ← map_prod, mul_comm]
  have hP0_coeff_eq (S : Finset (Fin t)) : P₀.coeff (ssum S) = coeffS S := by
    rw [hP0_exp, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single S]
    · simp
    · intro S' _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (hdist.ne hne).symm]
    · intro h; exact absurd (Finset.mem_univ S) h
  have hP0_coeff_zero (e : ℕ) (hno : ∀ S : Finset (Fin t), ssum S ≠ e) : P₀.coeff e = 0 := by
    rw [hP0_exp, Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (hno S).symm]
  have hP0_deg : P₀.natDegree = M := by
    rw [natDegree_prod_monic _ _ (fun j _ => Polynomial.monic_X_pow_sub_C _ (ha_pos j).ne')]
    simp [M]
  have hres := (dvd_eulerOp_iff hm_pos D c P₀).mp hdvd
  -- Partition `Finset (Fin t)` into fibers by `ssum S % m`.
  let fiber (r : ℕ) : Finset (Finset (Fin t)) :=
    Finset.univ.filter (fun S : Finset (Fin t) => ssum S % m = r)
  -- At most one fiber can have cardinality 1.
  have huniq_single {r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
      (hc₁ : (fiber r₁).card = 1) (hc₂ : (fiber r₂).card = 1) : r₁ = r₂ := by
    obtain ⟨S₁, hS₁⟩ := Finset.card_eq_one.mp hc₁
    obtain ⟨S₂, hS₂⟩ := Finset.card_eq_one.mp hc₂
    have hval (r : ℕ) (hr : r < m) (S : Finset (Fin t)) (hSf : fiber r = {S}) :
        ((ssum S : ℂ) + c) = 0 := by
      have hSr : ssum S % m = r := by
        have hmem : S ∈ fiber r := by rw [hSf]; exact Finset.mem_singleton_self S
        exact (Finset.mem_filter.mp hmem).2
      have hq_mem : ssum S / m ∈ Finset.range (P₀.natDegree / m + 1) := by
        rw [hP0_deg]
        refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))
        exact Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)
      have hsum := hres r hr
      have hsingle : ∀ q ∈ Finset.range (P₀.natDegree / m + 1), q ≠ ssum S / m →
          (((q * m + r : ℕ) : ℂ) + c) * P₀.coeff (q * m + r) * D ^ q = 0 := by
        intro q _ hqne
        have h0 : P₀.coeff (q * m + r) = 0 := by
          refine hP0_coeff_zero _ fun S' hS' => ?_
          have hS'mem : S' ∈ fiber r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hS', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
          rw [hSf, Finset.mem_singleton] at hS'mem
          subst hS'mem
          apply hqne
          have hdiv : (q * m + r) / m = q := by
            rw [mul_comm q m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr, add_zero]
          rw [← hdiv, ← hS']
        simp [h0]
      rw [Finset.sum_eq_single (ssum S / m) hsingle (fun h => absurd hq_mem h)] at hsum
      have hqr : ssum S / m * m + r = ssum S := by
        rw [mul_comm, ← hSr]; exact Nat.div_add_mod (ssum S) m
      rw [hqr, hP0_coeff_eq S] at hsum
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ hD))).resolve_right
        (hcoeffS_ne S)
    have hc1 := hval r₁ hr₁ S₁ hS₁
    have hc2 := hval r₂ hr₂ S₂ hS₂
    have heqC : (ssum S₁ : ℂ) = (ssum S₂ : ℂ) := by linear_combination hc1 - hc2
    have heqN : ssum S₁ = ssum S₂ := by exact_mod_cast heqC
    have h1 : ssum S₁ % m = r₁ := by
      have hmem : S₁ ∈ fiber r₁ := by rw [hS₁]; exact Finset.mem_singleton_self S₁
      exact (Finset.mem_filter.mp hmem).2
    have h2 : ssum S₂ % m = r₂ := by
      have hmem : S₂ ∈ fiber r₂ := by rw [hS₂]; exact Finset.mem_singleton_self S₂
      exact (Finset.mem_filter.mp hmem).2
    rw [← h1, heqN, h2]
  -- Every fiber has cardinality ≤ 2.
  have hfiber_le_two (r : ℕ) (hr : r < m) : (fiber r).card ≤ 2 := by
    have hssum_le (S : Finset (Fin t)) : ssum S ≤ 2 * m :=
      (Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)).trans hsum_le
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hM2m : M = 2 * m
      · -- `m` cannot be a subset sum when `M = 2m`, since its complement has the same sum `m`.
        have hno_m (S : Finset (Fin t)) : ssum S ≠ m := by
          intro hSm
          have hcompl : ssum Sᶜ = m := by
            have hadd := Finset.sum_add_sum_compl S a
            change ssum S + ssum Sᶜ = M at hadd
            omega
          have hSSc : S = Sᶜ := hdist (hSm.trans hcompl.symm)
          have h0 : (⟨0, ht⟩ : Fin t) ∈ S ↔ (⟨0, ht⟩ : Fin t) ∈ Sᶜ := by rw [← hSSc]
          simp at h0
        have himg : (fiber 0).image ssum ⊆ {0, 2 * m} := by
          intro e he
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
          have hmod := (Finset.mem_filter.mp hS).2
          have hle := hssum_le S
          have hne := hno_m S
          have : ssum S = 0 ∨ ssum S = 2 * m := by
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have : q ≤ 2 := by nlinarith
            have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
            rcases this with rfl | rfl | rfl <;> omega
          simp [this]
        calc
          (fiber 0).card = ((fiber 0).image ssum).card :=
            (Finset.card_image_of_injective _ hdist).symm
          _ ≤ ({0, 2 * m} : Finset ℕ).card := Finset.card_le_card himg
          _ ≤ 2 := Finset.card_le_two
      · have himg : (fiber 0).image ssum ⊆ {0, m} := by
          intro e he
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
          have hmod := (Finset.mem_filter.mp hS).2
          have hlt : ssum S < 2 * m :=
            (Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)).trans_lt (by omega)
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
          have hqlt : q < 2 := by nlinarith
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> simp [hq]
        calc
          (fiber 0).card = ((fiber 0).image ssum).card :=
            (Finset.card_image_of_injective _ hdist).symm
          _ ≤ ({0, m} : Finset ℕ).card := Finset.card_le_card himg
          _ ≤ 2 := Finset.card_le_two
    · have himg : (fiber r).image ssum ⊆ {r, r + m} := by
        intro e he
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
        have hmod := (Finset.mem_filter.mp hS).2
        have hle := hssum_le S
        have hlt2m : ssum S < 2 * m := by
          have hne2m : ssum S ≠ 2 * m := by
            intro h; rw [h, Nat.mul_mod_left] at hmod; exact hr0 hmod.symm
          omega
        have hdiv_lt : ssum S / m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
        have hdm := Nat.div_add_mod (ssum S) m
        have hor : ssum S = r ∨ ssum S = r + m := by
          cases hq : ssum S / m with
          | zero => rw [hq, mul_zero, zero_add] at hdm; left; omega
          | succ k =>
            rw [hq] at hdiv_lt
            have hk0 : k = 0 := by omega
            subst hk0; rw [hq, zero_add, mul_one] at hdm; right; omega
        simp [hor]
      calc
        (fiber r).card = ((fiber r).image ssum).card :=
          (Finset.card_image_of_injective _ hdist).symm
        _ ≤ ({r, r + m} : Finset ℕ).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
  -- Sum of fiber cardinalities is `2^t` (even), so no fiber can have cardinality 1!
  have hsum_fibers : (∑ r ∈ Finset.range m, (fiber r).card) = 2 ^ t := by
    have hcard := Finset.card_biUnion (s := Finset.range m) (t := fiber) (by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hunion : (Finset.range m).biUnion fiber = Finset.univ := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true, fiber]
      exact ⟨ssum S % m, Nat.mod_lt _ hm_pos, rfl⟩
    rw [hunion, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard
    exact hcard.symm
  have hno_single (r : ℕ) (hr : r < m) : (fiber r).card ≠ 1 := by
    intro h1
    have hother_even (r' : ℕ) (hr' : r' ∈ Finset.range m) (hne : r' ≠ r) :
        Even (fiber r').card := by
      have hle2 := hfiber_le_two r' (Finset.mem_range.mp hr')
      have hne1 : (fiber r').card ≠ 1 := fun h => hne (huniq_single (Finset.mem_range.mp hr') hr h h1)
      have : (fiber r').card = 0 ∨ (fiber r').card = 2 := by omega
      rcases this with h | h <;> simp [h]
    have hsum_even : Even (∑ r' ∈ Finset.range m, (fiber r').card) := by
      rw [hsum_fibers]
      exact ⟨2 ^ (t - 1), by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel ht]⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr), h1] at hsum_even
    have herase_even : Even (∑ r' ∈ (Finset.range m).erase r, (fiber r').card) :=
      Finset.even_sum (fun r' => (fiber r').card) fun r' hr' =>
        hother_even r' (Finset.mem_erase.mp hr').2 (Finset.mem_erase.mp hr').1
    rcases hsum_even with ⟨k, hk⟩
    rcases herase_even with ⟨l, hl⟩
    omega
  -- Now evaluate `F(ζ) = ∏ (1 + ζ^{a_j}) = ∑_S ζ^{ssum S}` at `ζ = exp(π i / m)`.
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (m : ℂ))
  have hζ_pow (k : ℕ) : ζ ^ k = Complex.exp (Real.pi * (k : ℂ) * Complex.I / (m : ℂ)) := by
    simp only [ζ, ← Complex.exp_nat_mul]; congr 1; ring
  have hζ_m : ζ ^ m = -1 := by
    rw [hζ_pow]
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [show Real.pi * (m : ℂ) * Complex.I / (m : ℂ) = Real.pi * Complex.I by field_simp [hm']]
    exact Complex.exp_pi_mul_I
  have hF_exp : (∏ j : Fin t, (1 + ζ ^ (a j))) = ∑ S : Finset (Fin t), ζ ^ (ssum S) := by
    have h1 : (∏ j ∈ (Finset.univ : Finset (Fin t)), (ζ ^ (a j) + 1)) =
        ∑ S ∈ (Finset.univ : Finset (Fin t)).powerset, (∏ j ∈ S, ζ ^ (a j)) * 1 := by
      rw [Finset.prod_add]; simp
    have hpow : (Finset.univ : Finset (Fin t)).powerset = Finset.univ := by ext S; simp
    rw [hpow] at h1
    calc
      (∏ j : Fin t, (1 + ζ ^ (a j))) = ∏ j : Fin t, (ζ ^ (a j) + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      _ = ∑ S : Finset (Fin t), ζ ^ (ssum S) := by
        rw [h1]; refine Finset.sum_congr rfl fun S _ => by rw [mul_one, Finset.prod_pow_eq_pow_sum]
  have hF_by_fiber : (∑ S : Finset (Fin t), ζ ^ (ssum S)) =
      ∑ r ∈ Finset.range m, ∑ S ∈ fiber r, ζ ^ (ssum S) := by
    have hunion : (Finset.range m).biUnion fiber = Finset.univ := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, fiber]; exact ⟨ssum S % m, Nat.mod_lt _ hm_pos, rfl⟩
    conv_lhs => rw [← hunion]
    exact Finset.sum_biUnion fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- For any `r > 0` (and for `r = 0` when `M < 2m`), the fiber sum vanishes!
  have hfiber_sum_zero (r : ℕ) (hr : r < m) (hnot2m : r = 0 → M < 2 * m) :
      (∑ S ∈ fiber r, ζ ^ (ssum S)) = 0 := by
    have hle2 := hfiber_le_two r hr
    have hne1 := hno_single r hr
    have h02 : (fiber r).card = 0 ∨ (fiber r).card = 2 := by omega
    rcases h02 with h0 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    · obtain ⟨S₁, S₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
      rw [hpair, Finset.sum_pair hne]
      have hs1_mod := (Finset.mem_filter.mp (hpair ▸ Finset.mem_insert_self S₁ {S₂})).2
      have hs2_mod := (Finset.mem_filter.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂))).2
      have hs1_lt : ssum S₁ < 2 * m := by
        have hle : ssum S₁ ≤ M := Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)
        by_cases hr0 : r = 0
        · exact hle.trans_lt (hnot2m hr0)
        · have : ssum S₁ ≠ 2 * m := by intro h; rw [h, Nat.mul_mod_left] at hs1_mod; exact hr0 hs1_mod.symm
          omega
      have hs2_lt : ssum S₂ < 2 * m := by
        have hle : ssum S₂ ≤ M := Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)
        by_cases hr0 : r = 0
        · exact hle.trans_lt (hnot2m hr0)
        · have : ssum S₂ ≠ 2 * m := by intro h; rw [h, Nat.mul_mod_left] at hs2_mod; exact hr0 hs2_mod.symm
          omega
      have hdiff_m : (ssum S₁ = r ∧ ssum S₂ = r + m) ∨ (ssum S₁ = r + m ∧ ssum S₂ = r) := by
        have h1 : ssum S₁ = r ∨ ssum S₁ = r + m := by
          have hdm := Nat.div_add_mod (ssum S₁) m
          have hlt : ssum S₁ / m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
          cases hq : ssum S₁ / m with
          | zero => rw [hq, mul_zero, zero_add] at hdm; left; omega
          | succ k =>
            rw [hq] at hlt
            have hk0 : k = 0 := by omega
            subst hk0; rw [hq, zero_add, mul_one] at hdm; right; omega
        have h2 : ssum S₂ = r ∨ ssum S₂ = r + m := by
          have hdm := Nat.div_add_mod (ssum S₂) m
          have hlt : ssum S₂ / m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
          cases hq : ssum S₂ / m with
          | zero => rw [hq, mul_zero, zero_add] at hdm; left; omega
          | succ k =>
            rw [hq] at hlt
            have hk0 : k = 0 := by omega
            subst hk0; rw [hq, zero_add, mul_one] at hdm; right; omega
        have hne_sum : ssum S₁ ≠ ssum S₂ := hdist.ne hne
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      rcases hdiff_m with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, pow_add, hζ_m]; ring
      · rw [h1, h2, pow_add, hζ_m]; ring
  -- Express `1 + ζ^{a_j} = 2 * exp(i π a_j / (2m)) * cos(π a_j / (2m))`.
  have hfactor (j : Fin t) :
      1 + ζ ^ (a j) = 2 * Complex.exp (Real.pi * (a j : ℂ) * Complex.I / (2 * (m : ℂ))) *
        ((Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) : ℝ) : ℂ) := by
    let θ : ℝ := Real.pi * (a j : ℝ) / (2 * (m : ℝ))
    have hcos : ((Real.cos θ : ℝ) : ℂ) =
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    have hθC : (θ : ℂ) * Complex.I = Real.pi * (a j : ℂ) * Complex.I / (2 * (m : ℂ)) := by
      simp only [θ]; push_cast; ring
    rw [hζ_pow, show Real.pi * (a j : ℂ) * Complex.I / (m : ℂ) =
        ((θ : ℂ) * Complex.I) + ((θ : ℂ) * Complex.I) by rw [hθC]; ring,
      Complex.exp_add, ← hθC, hcos]
    have hcancel : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -hcancel
  have hcos_pos (j : Fin t) : 0 < Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    have h1 : (0 : ℝ) < (a j : ℝ) := Nat.cast_pos.mpr (ha_pos j)
    have h2 : (a j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (ha_lt j)
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · have : 0 < Real.pi * (a j : ℝ) / (2 * (m : ℝ)) := div_pos (mul_pos hpi h1) (by linarith)
      linarith
    · rw [div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith
  have hprod_eval :
      (∏ j : Fin t, (1 + ζ ^ (a j))) =
        ((2 : ℂ) ^ t) * Complex.exp (Real.pi * (M : ℂ) * Complex.I / (2 * (m : ℂ))) *
          ((∏ j : Fin t, Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) : ℝ) : ℂ) := by
    calc
      (∏ j : Fin t, (1 + ζ ^ (a j)))
          = ∏ j : Fin t, (2 * Complex.exp (Real.pi * (a j : ℂ) * Complex.I / (2 * (m : ℂ))) *
              ((Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) : ℝ) : ℂ)) :=
            Finset.prod_congr rfl fun j _ => hfactor j
      _ = (∏ j : Fin t, (2 : ℂ)) *
            (∏ j : Fin t, Complex.exp (Real.pi * (a j : ℂ) * Complex.I / (2 * (m : ℂ)))) *
            (∏ j : Fin t, ((Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) : ℝ) : ℂ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = ((2 : ℂ) ^ t) * Complex.exp (Real.pi * (M : ℂ) * Complex.I / (2 * (m : ℂ))) *
            ((∏ j : Fin t, Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) : ℝ) : ℂ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum,
              Complex.ofReal_prod]
            congr 2
            simp only [M, Nat.cast_sum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_eq_of_le hsum_le with hM_lt | hM_eq
  · -- Case `M < 2m`: `F(ζ) = 0`, contradicting `∏ (1 + ζ^{a_j}) ≠ 0`.
    have hF0 : (∏ j : Fin t, (1 + ζ ^ (a j))) = 0 := by
      rw [hF_exp, hF_by_fiber]
      exact Finset.sum_eq_zero fun r hr => hfiber_sum_zero r (Finset.mem_range.mp hr) (fun _ => hM_lt)
    rw [hprod_eval] at hF0
    have hprod_cos : (0 : ℝ) < ∏ j : Fin t, Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) :=
      Finset.prod_pos fun j _ => hcos_pos j
    have hne : ((2 : ℂ) ^ t) * Complex.exp (Real.pi * (M : ℂ) * Complex.I / (2 * (m : ℂ))) *
        ((∏ j : Fin t, Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
        (Complex.ofReal_ne_zero.mpr hprod_cos.ne')
    exact hne hF0
  · -- Case `M = 2m`: `F(ζ) = 2` from fibers, whereas `Re F(ζ) < 0` from the cosine product!
    have hfib0 : fiber 0 = {∅, Finset.univ} := by
      have hsub : ({∅, Finset.univ} : Finset (Finset (Fin t))) ⊆ fiber 0 := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ssum]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (∑ j : Fin t, a j) % m = 0; rw [hM_eq]; simp⟩
      have hne_eu : (∅ : Finset (Fin t)) ≠ Finset.univ := by
        intro h; exact Finset.notMem_empty (⟨0, ht⟩ : Fin t) (h ▸ Finset.mem_univ _)
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_pair hne_eu]
      exact hfiber_le_two 0 hm_pos
    have hF2 : (∏ j : Fin t, (1 + ζ ^ (a j))) = 2 := by
      rw [hF_exp, hF_by_fiber, Finset.sum_eq_single 0]
      · have hne_eu : (∅ : Finset (Fin t)) ≠ Finset.univ := by
          intro h; exact Finset.notMem_empty (⟨0, ht⟩ : Fin t) (h ▸ Finset.mem_univ _)
        rw [hfib0, Finset.sum_pair hne_eu]
        have h1 : ssum ∅ = 0 := by simp [ssum]
        have h2 : ssum Finset.univ = 2 * m := hM_eq
        rw [h1, h2, pow_zero, show 2 * m = m + m by omega, pow_add, hζ_m]
        norm_num
      · intro r hr hr0
        exact hfiber_sum_zero r (Finset.mem_range.mp hr) (fun h => absurd h hr0)
      · intro h; exact absurd (Finset.mem_range.mpr hm_pos) h
    rw [hprod_eval] at hF2
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hexp_neg : Complex.exp (Real.pi * (M : ℂ) * Complex.I / (2 * (m : ℂ))) = -1 := by
      have hMC : (M : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hM_eq
      rw [hMC, show Real.pi * (2 * (m : ℂ)) * Complex.I / (2 * (m : ℂ)) = Real.pi * Complex.I by
        field_simp [hm']]
      exact Complex.exp_pi_mul_I
    rw [hexp_neg] at hF2
    have hre := congrArg Complex.re hF2
    simp only [mul_neg_one, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, show ((2 : ℂ) ^ t).re = (2 : ℝ) ^ t by
        rw [show (2 : ℂ) ^ t = (((2 : ℝ) ^ t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re],
      Complex.re_ofNat] at hre
    have hprod_cos : (0 : ℝ) < ∏ j : Fin t, Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) :=
      Finset.prod_pos fun j _ => hcos_pos j
    have hpos : (0 : ℝ) < (2 : ℝ) ^ t * ∏ j : Fin t, Real.cos (Real.pi * (a j : ℝ) / (2 * (m : ℝ))) :=
      mul_pos (pow_pos two_pos t) hprod_cos
    linarith

/-! ### Section 4: General-`n` Rotational Hessian Upper Bound (Theorem 2) -/

/-- The exact Fourier eigenvalue sum `c_k = ∑_{ℓ=1}^{m-1} (1 - ω_m^{kℓ}) / (1 - ω_m^ℓ)²`. -/
def fourierEigenvalue (m k : ℕ) : ℂ :=
  ∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ (k * l)) / (1 - omega m ^ l) ^ 2

private lemma sum_inv_one_sub_omega {m : ℕ} (hm : 2 ≤ m) :
    (∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ l)⁻¹) = ((m : ℂ) - 1) / 2 := by
  let S := Finset.Ico 1 m
  have hrev : (∑ l ∈ S, (1 - omega m ^ l)⁻¹) = ∑ l ∈ S, (1 - omega m ^ (m - l))⁻¹ := by
    refine Finset.sum_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
    · intro l hl; dsimp only; simp only [S, Finset.mem_Ico] at hl ⊢; omega
    · intro a ha b hb h; dsimp only at h; simp only [S, Finset.mem_Ico] at ha hb; omega
    · intro l hl; refine ⟨m - l, ?_, ?_⟩
      · simp only [S, Finset.mem_Ico] at hl ⊢; omega
      · dsimp only; simp only [S, Finset.mem_Ico] at hl; omega
    · intro l hl; dsimp only; simp only [S, Finset.mem_Ico] at hl
      rw [show m - (m - l) = l by omega]
  have hpair (l : ℕ) (hl : l ∈ S) :
      (1 - omega m ^ l)⁻¹ + (1 - omega m ^ (m - l))⁻¹ = 1 := by
    simp only [S, Finset.mem_Ico] at hl
    have hne1 : 1 - omega m ^ l ≠ 0 := sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2))
    have hne2 : 1 - omega m ^ (m - l) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt (by omega) (by omega)))
    have hmul : omega m ^ l * omega m ^ (m - l) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hl.2.le, omega_pow_self (by omega)]
    field_simp [hne1, hne2]
    linear_combination -hmul
  have h2 : 2 * (∑ l ∈ S, (1 - omega m ^ l)⁻¹) = ((m : ℂ) - 1) := by
    calc
      2 * (∑ l ∈ S, (1 - omega m ^ l)⁻¹)
          = (∑ l ∈ S, (1 - omega m ^ l)⁻¹) + (∑ l ∈ S, (1 - omega m ^ (m - l))⁻¹) := by
            rw [two_mul, ← hrev]
      _ = ∑ l ∈ S, ((1 - omega m ^ l)⁻¹ + (1 - omega m ^ (m - l))⁻¹) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ l ∈ S, (1 : ℂ) := Finset.sum_congr rfl hpair
      _ = (m : ℂ) - 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega), Nat.cast_one]
  linear_combination h2 / 2

private lemma sum_omega_Ico_eq_neg_one {m k : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k) (hkm : k < m) :
    (∑ l ∈ Finset.Ico 1 m, omega m ^ (k * l)) = -1 := by
  have hall := sum_omega_pow_eq_zero (by omega : 0 < m)
    (fun hd => absurd (Nat.le_of_dvd hk0 hd) (not_le.mpr hkm))
  rw [Fin.sum_univ_eq_sum_range] at hall
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hall
  simp only [pow_zero] at hall
  have heq : (∑ l ∈ Finset.Ico 1 m, (omega m ^ k) ^ l) = ∑ l ∈ Finset.Ico 1 m, omega m ^ (k * l) :=
    Finset.sum_congr rfl fun l _ => (pow_mul _ k l).symm
  rw [heq] at hall
  linear_combination hall

private lemma fourierDiff_eq {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    (∑ l ∈ Finset.Ico 1 m, omega m ^ (k * l) / (1 - omega m ^ l)) =
      (k : ℂ) - ((m : ℂ) + 1) / 2 := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have hterm (l : ℕ) (hl : l ∈ Finset.Ico 1 m) :
        omega m ^ (1 * l) / (1 - omega m ^ l) = (1 - omega m ^ l)⁻¹ - 1 := by
      simp only [Finset.mem_Ico] at hl
      have hne : 1 - omega m ^ l ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2))
      rw [one_mul]; field_simp [hne]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_inv_one_sub_omega hm,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
      Nat.cast_one]
    ring
  | succ k hk ih =>
    have hstep : (∑ l ∈ Finset.Ico 1 m, omega m ^ ((k + 1) * l) / (1 - omega m ^ l)) -
        (∑ l ∈ Finset.Ico 1 m, omega m ^ (k * l) / (1 - omega m ^ l)) = 1 := by
      rw [← Finset.sum_sub_distrib]
      have hterm (l : ℕ) (hl : l ∈ Finset.Ico 1 m) :
          omega m ^ ((k + 1) * l) / (1 - omega m ^ l) - omega m ^ (k * l) / (1 - omega m ^ l) =
            -(omega m ^ (k * l)) := by
        simp only [Finset.mem_Ico] at hl
        have hne : 1 - omega m ^ l ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2))
        rw [add_mul, one_mul, pow_add]
        field_simp [hne]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
        sum_omega_Ico_eq_neg_one hm (by omega) (by omega), neg_neg]
    have hprev := ih (by omega)
    push_cast
    linear_combination hstep + hprev

/-- Exact closed form of the Fourier eigenvalues `c_k = (k - 2)(k - m) / 2` for `1 ≤ k ≤ m`. -/
theorem fourierEigenvalue_eq {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    fourierEigenvalue m k = ((k : ℂ) - 2) * ((k : ℂ) - (m : ℂ)) / 2 := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    unfold fourierEigenvalue
    have hterm (l : ℕ) (hl : l ∈ Finset.Ico 1 m) :
        (1 - omega m ^ (1 * l)) / (1 - omega m ^ l) ^ 2 = (1 - omega m ^ l)⁻¹ := by
      simp only [Finset.mem_Ico] at hl
      have hne : 1 - omega m ^ l ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2))
      rw [one_mul]; field_simp [hne]
    rw [Finset.sum_congr rfl hterm, sum_inv_one_sub_omega hm]
    push_cast; ring
  | succ k hk ih =>
    have hstep : fourierEigenvalue m (k + 1) - fourierEigenvalue m k =
        ∑ l ∈ Finset.Ico 1 m, omega m ^ (k * l) / (1 - omega m ^ l) := by
      unfold fourierEigenvalue
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_Ico] at hl
      have hne : 1 - omega m ^ l ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2))
      rw [add_mul, one_mul, pow_add]
      field_simp [hne]; ring
    rw [fourierDiff_eq hm hk (by omega)] at hstep
    have hprev := ih (by omega)
    push_cast
    linear_combination hstep + hprev

/-- Exact eigenvalue spread `c_1 - c_{⌊m/2⌋ + 1} = (1/2) ⌊m² / 4⌋`. -/
theorem fourierEigenvalue_spread {m : ℕ} (hm : 2 ≤ m) :
    fourierEigenvalue m 1 - fourierEigenvalue m (m / 2 + 1) =
      (((m ^ 2 / 4 : ℕ) : ℝ) : ℂ) / 2 := by
  rw [fourierEigenvalue_eq hm (le_refl 1) (by omega),
    fourierEigenvalue_eq hm (by omega) (by omega)]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q) / 2 = q := by omega
    have h2 : (q + q) ^ 2 / 4 = q ^ 2 := by
      have : (q + q) ^ 2 = 4 * q ^ 2 := by ring
      omega
    rw [h1, h2]
    push_cast; ring
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1) ^ 2 / 4 = q ^ 2 + q := by
      have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
      omega
    rw [h1, h2]
    push_cast; ring

/-- Helper: every complex number `u` has a unit complex number `η` (`Complex.normSq η = 1`)
    such that `(η ^ 2 * u).re = -‖u‖`. -/
private lemma exists_unit_sq_neg_norm (u : ℂ) :
    ∃ η : ℂ, Complex.normSq η = 1 ∧ (η ^ 2 * u).re = -‖u‖ := by
  by_cases hu : u = 0
  · exact ⟨1, by simp, by simp [hu]⟩
  · let θ : ℝ := (Real.pi - Complex.arg u) / 2
    let η : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    refine ⟨η, ?_, ?_⟩
    · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    · have hη2 : η ^ 2 = Complex.exp (((Real.pi - Complex.arg u : ℝ) : ℂ) * Complex.I) := by
        simp only [η, ← Complex.exp_nat_mul, θ]
        congr 1; push_cast; ring
      have hu_polar : u = (‖u‖ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I u).symm
      have hprod : η ^ 2 * u = -(‖u‖ : ℂ) := by
        calc
          η ^ 2 * u = Complex.exp (((Real.pi - Complex.arg u : ℝ) : ℂ) * Complex.I) *
              ((‖u‖ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I)) := by rw [hη2, ← hu_polar]
          _ = (‖u‖ : ℂ) * (Complex.exp (((Real.pi - Complex.arg u : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg u : ℂ) * Complex.I)) := by ring
          _ = (‖u‖ : ℂ) * Complex.exp (Real.pi * Complex.I) := by
                rw [← Complex.exp_add]; congr 2; push_cast; ring
          _ = -(‖u‖ : ℂ) := by rw [Complex.exp_pi_mul_I]; ring
      rw [hprod]; simp

/-- Helper: every complex number `u` has a unit complex number `η` (`Complex.normSq η = 1`)
    such that `(η * u).re = -‖u‖`. -/
private lemma exists_unit_neg_norm (u : ℂ) :
    ∃ η : ℂ, Complex.normSq η = 1 ∧ (η * u).re = -‖u‖ := by
  by_cases hu : u = 0
  · exact ⟨1, by simp, by simp [hu]⟩
  · refine ⟨-conj u / (‖u‖ : ℂ), ?_, ?_⟩
    · have hnorm_ne : (‖u‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hu
      rw [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, sq]
      exact div_self (mul_ne_zero hnorm_ne hnorm_ne)
    · have hnorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      have hmul : -conj u / (‖u‖ : ℂ) * u = -(‖u‖ : ℂ) := by
        rw [div_mul_eq_mul_div, neg_mul, Complex.conj_mul', sq, neg_div,
          mul_div_cancel_right₀ _ hnorm_ne]
      rw [hmul]; simp

/-- Exact bilinear intra-orbit pairing on a regular `m`-orbit:
    `(1/2) ∑_{j ≠ j'} (ω^{aj} - ω^{aj'}) (ω^{bj} - ω^{bj'}) / (ω^j - ω^{j'})²`. -/
private lemma orbit_fourier_bilinear {m a b : ℕ} (hm : 2 ≤ m)
    (ha1 : 1 ≤ a) (ham : a ≤ m) :
    (∑ j : Fin m, ∑ j' : Fin m,
      if j = j' then (0 : ℂ)
      else (omega m ^ (a * j.val) - omega m ^ (a * j'.val)) *
           (omega m ^ (b * j.val) - omega m ^ (b * j'.val)) /
           (omega m ^ j.val - omega m ^ j'.val) ^ 2) =
    if m ∣ (a + b + m - 2) then 2 * (m : ℂ) * fourierEigenvalue m a else 0 := by
  -- Reindex `j' = (j + l) mod m` for `l ∈ Ico 1 m`.
  have hshift (j : Fin m) :
      (∑ j' : Fin m, if j = j' then (0 : ℂ)
        else (omega m ^ (a * j.val) - omega m ^ (a * j'.val)) *
             (omega m ^ (b * j.val) - omega m ^ (b * j'.val)) /
             (omega m ^ j.val - omega m ^ j'.val) ^ 2) =
      ∑ l ∈ Finset.Ico 1 m,
        omega m ^ ((a + b + m - 2) * j.val) *
          ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [if_true, zero_add]
    refine Finset.sum_bij (fun j' _ => (j'.val + m - j.val) % m) ?_ ?_ ?_ ?_
    · intro j' hj'
      dsimp only
      have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
      have hne_val : j'.val ≠ j.val := fun h => hne (Fin.ext h)
      refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0
      have hm0 : (j'.val + m - j.val) % m = 0 := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
      have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
      have hq2 : q < 2 := by
        by_contra hge
        have : m * 2 ≤ m * q := Nat.mul_le_mul_left m (by omega)
        omega
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      omega
    · intro x hx y hy heq
      dsimp only at heq
      have hxne : x.val ≠ j.val := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hyne : y.val ≠ j.val := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h)
      apply Fin.ext
      by_cases hxj : j.val < x.val <;> by_cases hyj : j.val < y.val
      · have h1 : (x.val + m - j.val) % m = x.val - j.val := by
          conv_lhs => rw [show x.val + m - j.val = m + (x.val - j.val) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (y.val + m - j.val) % m = y.val - j.val := by
          conv_lhs => rw [show y.val + m - j.val = m + (y.val - j.val) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (x.val + m - j.val) % m = x.val - j.val := by
          conv_lhs => rw [show x.val + m - j.val = m + (x.val - j.val) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (y.val + m - j.val) % m = y.val + m - j.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (x.val + m - j.val) % m = x.val + m - j.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (y.val + m - j.val) % m = y.val - j.val := by
          conv_lhs => rw [show y.val + m - j.val = m + (y.val - j.val) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (x.val + m - j.val) % m = x.val + m - j.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (y.val + m - j.val) % m = y.val + m - j.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    · intro l hl
      simp only [Finset.mem_Ico] at hl
      refine ⟨⟨(j.val + l) % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        by_cases hjl : j.val + l < m
        · rw [Nat.mod_eq_of_lt hjl] at hval; omega
        · have hmod : (j.val + l) % m = j.val + l - m := by
            conv_lhs => rw [show j.val + l = m + (j.val + l - m) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      · dsimp only
        by_cases hjl : j.val + l < m
        · rw [Nat.mod_eq_of_lt hjl]
          conv_lhs => rw [show j.val + l + m - j.val = m + l by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hl.2]
        · have hmod : (j.val + l) % m = j.val + l - m := by
            conv_lhs => rw [show j.val + l = m + (j.val + l - m) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show j.val + l - m + m - j.val = l by omega, Nat.mod_eq_of_lt hl.2]
    · intro j' hj'
      dsimp only
      have hne : j ≠ j' := (Finset.mem_erase.mp hj').1.symm
      rw [if_neg hne]
      set l := (j'.val + m - j.val) % m
      have hpow_mod (k : ℕ) : omega m ^ (k * j'.val) = omega m ^ (k * j.val) * omega m ^ (k * l) := by
        rw [← pow_add]
        have hcong : omega m ^ (j.val + l) = omega m ^ j'.val := by
          have h1 : (j.val + l) % m = j'.val := by
            by_cases hjj : j.val ≤ j'.val
            · have hl : l = j'.val - j.val := by
                change (j'.val + m - j.val) % m = j'.val - j.val
                conv_lhs => rw [show j'.val + m - j.val = m + (j'.val - j.val) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hl, Nat.add_sub_of_le hjj, Nat.mod_eq_of_lt j'.isLt]
            · have hl : l = j'.val + m - j.val := Nat.mod_eq_of_lt (by omega)
              rw [hl]
              conv_lhs => rw [show j.val + (j'.val + m - j.val) = m + j'.val by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt j'.isLt]
          have hdm := Nat.div_add_mod (j.val + l) m
          rw [h1] at hdm
          rw [← hdm, pow_add, pow_mul, omega_pow_self (by omega), one_pow, one_mul]
        calc
          omega m ^ (k * j'.val) = (omega m ^ j'.val) ^ k := by rw [← pow_mul, mul_comm]
          _ = (omega m ^ (j.val + l)) ^ k := by rw [hcong]
          _ = omega m ^ (k * j.val + k * l) := by rw [← pow_mul, mul_comm, mul_add]
      have h1 : omega m ^ j'.val = omega m ^ j.val * omega m ^ l := by
        simpa using hpow_mod 1
      have hpow_m : omega m ^ ((a + b + m - 2) * j.val) * (omega m ^ j.val) ^ 2 =
          omega m ^ (a * j.val) * omega m ^ (b * j.val) := by
        rw [← pow_mul, ← pow_add, ← pow_add,
          show (a + b + m - 2) * j.val + j.val * 2 = m * j.val + (a * j.val + b * j.val) by
            have : a + b + m - 2 + 2 = m + a + b := by omega
            nlinarith,
          pow_add, pow_mul, omega_pow_self (by omega), one_pow, one_mul]
      have hne_w : omega m ^ j.val ≠ 0 := pow_ne_zero _ (omega_ne_zero m)
      rw [hpow_mod a, hpow_mod b, h1]
      have hnum : (omega m ^ (a * j.val) - omega m ^ (a * j.val) * omega m ^ (a * l)) *
          (omega m ^ (b * j.val) - omega m ^ (b * j.val) * omega m ^ (b * l)) =
          omega m ^ (a * j.val) * omega m ^ (b * j.val) *
            ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l))) := by ring
      have hden : (omega m ^ j.val - omega m ^ j.val * omega m ^ l) ^ 2 =
          (omega m ^ j.val) ^ 2 * (1 - omega m ^ l) ^ 2 := by ring
      rw [hnum, hden, ← hpow_m]
      have hne_w2 : (omega m ^ j.val) ^ 2 ≠ 0 := pow_ne_zero 2 hne_w
      field_simp [hne_w2]
  simp_rw [hshift]
  rw [Finset.sum_comm]
  have hfactor : (∑ l ∈ Finset.Ico 1 m, ∑ j : Fin m,
      omega m ^ ((a + b + m - 2) * j.val) *
        ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2)) =
      (∑ j : Fin m, (omega m ^ (a + b + m - 2)) ^ j.val) *
        (∑ l ∈ Finset.Ico 1 m,
          (1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [pow_mul]
  rw [hfactor]
  split_ifs with hdvd
  · have hsum_j : (∑ j : Fin m, (omega m ^ (a + b + m - 2)) ^ j.val) = (m : ℂ) := by
      have h1 : omega m ^ (a + b + m - 2) = 1 := (omega_pow_eq_one_iff (by omega) _).mpr hdvd
      simp [h1]
    rw [hsum_j]
    have hpair_sum :
        (∑ l ∈ Finset.Ico 1 m,
          (1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) =
        2 * fourierEigenvalue m a := by
      have hwb (l : ℕ) : omega m ^ (a * l) * omega m ^ (b * l) = omega m ^ (2 * l) := by
        obtain ⟨q, hq⟩ := hdvd
        have heq : a * l + b * l + m * l = m * (q * l) + 2 * l := by
          have : a + b + m = m * q + 2 := by omega
          nlinarith
        have hml : omega m ^ (m * l) = 1 := by
          rw [pow_mul, omega_pow_self (by omega), one_pow]
        have hmql : omega m ^ (m * (q * l)) = 1 := by
          rw [pow_mul, omega_pow_self (by omega), one_pow]
        have h1 : omega m ^ (a * l + b * l + m * l) = omega m ^ (m * (q * l) + 2 * l) := by
          rw [heq]
        rw [pow_add, pow_add, hml, mul_one, pow_add, hmql, one_mul] at h1
        exact h1
      have hsplit : (∑ l ∈ Finset.Ico 1 m,
            (1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) =
          fourierEigenvalue m a +
            ∑ l ∈ Finset.Ico 1 m, (omega m ^ (2 * l) - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2 := by
        unfold fourierEigenvalue
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← add_div]; congr 1
        linear_combination hwb l
      have hrev : (∑ l ∈ Finset.Ico 1 m, (omega m ^ (2 * l) - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) =
          fourierEigenvalue m a := by
        unfold fourierEigenvalue
        refine Finset.sum_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
        · intro l hl; dsimp only; simp only [Finset.mem_Ico] at hl ⊢; omega
        · intro x hx y hy h; dsimp only at h; simp only [Finset.mem_Ico] at hx hy; omega
        · intro l hl
          refine ⟨m - l, ?_, ?_⟩
          · simp only [Finset.mem_Ico] at hl ⊢; omega
          · dsimp only; simp only [Finset.mem_Ico] at hl; omega
        · intro l hl
          dsimp only
          simp only [Finset.mem_Ico] at hl
          have hml : omega m ^ l * omega m ^ (m - l) = 1 := by
            rw [← pow_add, Nat.add_sub_of_le hl.2.le, omega_pow_self (by omega)]
          have h2l : (omega m ^ l) ^ 2 = omega m ^ (2 * l) := by rw [← pow_mul, mul_comm]
          have hden : (1 - omega m ^ (m - l)) ^ 2 * omega m ^ (2 * l) = (1 - omega m ^ l) ^ 2 := by
            have hbase : (1 - omega m ^ (m - l)) * omega m ^ l = -(1 - omega m ^ l) := by
              linear_combination -hml
            rw [← h2l, ← mul_pow, hbase, neg_sq]
          have hnum : (1 - omega m ^ (a * (m - l))) * omega m ^ (2 * l) =
              omega m ^ (2 * l) - omega m ^ (b * l) := by
            have hmul : omega m ^ (a * (m - l)) * omega m ^ (2 * l) = omega m ^ (b * l) := by
              have h1 : omega m ^ (a * (m - l)) * omega m ^ (a * l) = 1 := by
                rw [← pow_add, ← mul_add, Nat.sub_add_cancel hl.2.le, mul_comm, pow_mul,
                  omega_pow_self (by omega), one_pow]
              have h2 := hwb l
              have hne : omega m ^ (a * l) ≠ 0 := pow_ne_zero _ (omega_ne_zero m)
              apply mul_right_cancel₀ hne
              calc
                omega m ^ (a * (m - l)) * omega m ^ (2 * l) * omega m ^ (a * l)
                    = (omega m ^ (a * (m - l)) * omega m ^ (a * l)) * omega m ^ (2 * l) := by ring
                _ = omega m ^ (2 * l) := by rw [h1, one_mul]
                _ = omega m ^ (b * l) * omega m ^ (a * l) := by rw [← h2, mul_comm]
            linear_combination -hmul
          have hne_w : omega m ^ (2 * l) ≠ 0 := pow_ne_zero _ (omega_ne_zero m)
          have hne_d1 : (1 - omega m ^ l) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2)))
          have hne_d2 : (1 - omega m ^ (m - l)) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt (by omega) (by omega))))
          rw [div_eq_div_iff hne_d1 hne_d2]
          apply mul_right_cancel₀ hne_w
          calc
            (omega m ^ (2 * l) - omega m ^ (b * l)) * (1 - omega m ^ (m - l)) ^ 2 * omega m ^ (2 * l)
                = (omega m ^ (2 * l) - omega m ^ (b * l)) * ((1 - omega m ^ (m - l)) ^ 2 * omega m ^ (2 * l)) := by ring
            _ = (omega m ^ (2 * l) - omega m ^ (b * l)) * (1 - omega m ^ l) ^ 2 := by rw [hden]
            _ = (1 - omega m ^ (a * (m - l))) * omega m ^ (2 * l) * (1 - omega m ^ l) ^ 2 := by rw [← hnum]
            _ = (1 - omega m ^ (a * (m - l))) * (1 - omega m ^ l) ^ 2 * omega m ^ (2 * l) := by ring
      rw [hsplit, hrev, two_mul]
    rw [hpair_sum]; ring
  · rw [sum_omega_pow_eq_zero (by omega) hdvd, zero_mul]

/-- Exact off-orbit external constant `E`: on a rotationally invariant configuration with
    `K` orbits of size `m` plus `h` origin points, `∑_{l ∉ orbit k₀} (z(k₀, j) - z l)⁻²`
    equals `ω^{-2j} * ∑_{l ∉ orbit k₀} (z(k₀, 0) - z l)⁻²`. -/
private lemma external_inv_sq_sum_equivariant {n K m h : ℕ} (hm : 2 ≤ m)
    {z : Configuration n} (e : Fin K × Fin m ⊕ Fin h ≃ Fin n)
    {radius : Fin K → ℝ} {phase : Fin K → ℂ}
    (horbit : ∀ k j, z (e (Sum.inl (k, j))) = (radius k : ℂ) * phase k * omega m ^ j.val)
    (horigin : ∀ o : Fin h, z (e (Sum.inr o)) = 0)
    (k₀ : Fin K) (j : Fin m) :
    (∑ l ∈ (Finset.univ.filter (fun i : Fin n => ∀ j' : Fin m, i ≠ e (Sum.inl (k₀, j')))),
      (z (e (Sum.inl (k₀, j))) - z l)⁻¹ ^ 2) =
    (omega m ^ j.val)⁻¹ ^ 2 *
      (∑ l ∈ (Finset.univ.filter (fun i : Fin n => ∀ j' : Fin m, i ≠ e (Sum.inl (k₀, j')))),
        (z (e (Sum.inl (k₀, ⟨0, by omega⟩))) - z l)⁻¹ ^ 2) := by
  let S := Finset.univ.filter (fun i : Fin n => ∀ j' : Fin m, i ≠ e (Sum.inl (k₀, j')))
  let shift (r : Fin m) : Fin m := ⟨(r.val + j.val) % m, Nat.mod_lt _ (by omega)⟩
  let rotSum : Fin K × Fin m ⊕ Fin h → Fin K × Fin m ⊕ Fin h
    | Sum.inl (k, r) => Sum.inl (k, shift r)
    | Sum.inr o => Sum.inr o
  let rot (i : Fin n) : Fin n := e (rotSum (e.symm i))
  have hpow_shift (r : Fin m) : omega m ^ (shift r).val = omega m ^ j.val * omega m ^ r.val := by
    have hdm := Nat.div_add_mod (r.val + j.val) m
    have h1 : omega m ^ (r.val + j.val) = omega m ^ ((r.val + j.val) % m) := by
      conv_lhs => rw [← hdm, pow_add, pow_mul, omega_pow_self (by omega), one_pow, one_mul]
    simp only [shift, ← h1, pow_add, mul_comm]
  have hz_rot (i : Fin n) : z (rot i) = omega m ^ j.val * z i := by
    unfold rot
    rcases he : e.symm i with ⟨k, r⟩ | o
    · have hi : i = e (Sum.inl (k, r)) := by rw [← he, Equiv.apply_symm_apply]
      simp only [rotSum]
      conv_rhs => rw [hi]
      rw [horbit, horbit, hpow_shift]; ring
    · have hi : i = e (Sum.inr o) := by rw [← he, Equiv.apply_symm_apply]
      simp only [rotSum]
      conv_rhs => rw [hi]
      rw [horigin, mul_zero]
  have hshift_inj : Function.Injective shift := by
    intro a b hab
    have h1 : omega m ^ a.val = omega m ^ b.val := by
      have h := congrArg (fun r : Fin m => omega m ^ r.val) hab
      dsimp only at h
      rw [hpow_shift, hpow_shift] at h
      exact mul_left_cancel₀ (pow_ne_zero _ (omega_ne_zero m)) h
    exact omega_pow_inj h1
  have hrot_inj : Function.Injective rot := by
    intro a b hab
    have h1 := e.injective hab
    apply e.symm.injective
    rcases ha : e.symm a with ⟨ka, ra⟩ | oa <;> rcases hb : e.symm b with ⟨kb, rb⟩ | ob <;>
      simp only [ha, hb, rotSum] at h1
    · rcases Sum.inl.inj h1 with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, hr⟩
      rw [hshift_inj hr]
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · rw [Sum.inr.inj h1]
  have hrot_mem (i : Fin n) (hi : i ∈ S) : rot i ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' heq => ?_⟩
    have hnot := (Finset.mem_filter.mp hi).2
    have h1 := e.injective heq
    rcases hs : e.symm i with ⟨k, r⟩ | o
    · simp only [hs, rotSum] at h1
      rcases Prod.mk.inj (Sum.inl.inj h1) with ⟨rfl, _⟩
      exact hnot r (by rw [← hs, Equiv.apply_symm_apply])
    · simp only [hs, rotSum] at h1
      exact absurd h1 (by simp)
  have hS_bij : Finset.image rot S = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact hrot_mem i hi
    · rw [Finset.card_image_of_injective _ hrot_inj]
  change (∑ l ∈ S, (z (e (Sum.inl (k₀, j))) - z l)⁻¹ ^ 2) =
    (omega m ^ j.val)⁻¹ ^ 2 * (∑ l ∈ S, (z (e (Sum.inl (k₀, ⟨0, by omega⟩))) - z l)⁻¹ ^ 2)
  rw [Finset.mul_sum]
  conv_lhs => rw [← hS_bij, Finset.sum_image (fun a _ b _ h => hrot_inj h)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hz_rot l, horbit k₀ j, horbit k₀ ⟨0, by omega⟩, pow_zero, mul_one]
  have hfac : (radius k₀ : ℂ) * phase k₀ * omega m ^ j.val - omega m ^ j.val * z l =
      omega m ^ j.val * ((radius k₀ : ℂ) * phase k₀ - z l) := by ring
  rw [hfac, mul_inv, mul_pow]

/-- **Per-Orbit Full-Hessian Lower Bound**: on any `m`-orbit of radius `r > 0` in a
    rotationally invariant positive-mass maximizer `IsMaximizer q z` (`m ≥ 2`),
    `⌊m² / 4⌋ ≤ 4 * (pairCount n / q) * r²`. -/
theorem orbit_hessian_lower_bound {n K m h : ℕ} (hm : 2 ≤ m) (hn : 1 < n)
    {q : ℝ} (hq : 0 < q) {z : Configuration n} (hz : IsMaximizer q z)
    (e : Fin K × Fin m ⊕ Fin h ≃ Fin n)
    {radius : Fin K → ℝ} {phase : Fin K → ℂ}
    (hradius : ∀ k, 0 < radius k) (hphase : ∀ k, Complex.normSq (phase k) = 1)
    (horbit : ∀ k j, z (e (Sum.inl (k, j))) = (radius k : ℂ) * phase k * omega m ^ j.val)
    (horigin : ∀ o : Fin h, z (e (Sum.inr o)) = 0)
    (k₀ : Fin K) :
    ((m ^ 2 / 4 : ℕ) : ℝ) ≤ 4 * ((pairCount n : ℝ) / q) * radius k₀ ^ 2 := by
  let κ : ℝ := (pairCount n : ℝ) / q
  let orbIdx (j : Fin m) : Fin n := e (Sum.inl (k₀, j))
  let orbSet : Finset (Fin n) := Finset.univ.image orbIdx
  let extSet : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => ∀ j' : Fin m, i ≠ e (Sum.inl (k₀, j')))
  have horbIdx_inj : Function.Injective orbIdx := fun a b hab => by
    have h1 := Sum.inl.inj (e.injective hab)
    exact (Prod.mk.inj h1).2
  have hext_compl : extSet = orbSetᶜ := by
    ext i
    simp [extSet, orbSet, orbIdx, eq_comm]
  let w₀ : ℂ := (radius k₀ : ℂ) * phase k₀
  have hw₀_ne : w₀ ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (hradius k₀).ne') ?_
    intro h0; have := hphase k₀; rw [h0, map_zero] at this; norm_num at this
  have hw₀_normSq : Complex.normSq w₀ = radius k₀ ^ 2 := by
    simp only [w₀, Complex.normSq_mul, Complex.normSq_ofReal, hphase k₀, mul_one, sq]
  let E : ℂ := w₀ ^ 2 * ∑ l ∈ extSet, (z (orbIdx ⟨0, by omega⟩) - z l)⁻¹ ^ 2
  -- Key evaluation: for any vector `v` supported on `orbSet`, compute `pairSum` explicitly.
  have hpair_eval (v : Configuration n) (hv_ext : ∀ l ∈ extSet, v l = 0) :
      (pairSum (fun i j => (((v i - v j) / (z i - z j)) ^ 2).re) : ℝ) =
      (((1 / 2 : ℂ) * (∑ j : Fin m, ∑ j' : Fin m,
          if j = j' then (0 : ℂ)
          else ((v (orbIdx j) - v (orbIdx j')) / (z (orbIdx j) - z (orbIdx j'))) ^ 2) +
        w₀⁻¹ ^ 2 * E * (∑ j : Fin m, v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2))).re := by
    let F (i j : Fin n) : ℂ := if i = j then 0 else ((v i - v j) / (z i - z j)) ^ 2
    have hFsym (i j : Fin n) : F i j = F j i := by
      by_cases hij : i = j
      · subst hij; simp [F]
      · simp only [F, if_neg hij, if_neg (Ne.symm hij)]
        rw [show v j - v i = -(v i - v j) by ring, show z j - z i = -(z i - z j) by ring,
          neg_div_neg_eq]
    have hFdiag (i : Fin n) : F i i = 0 := by simp [F]
    have hps := twice_pairSum (fun i j => (F i j).re) (fun i j => congrArg Complex.re (hFsym i j))
    have hps_eq : pairSum (fun i j => (((v i - v j) / (z i - z j)) ^ 2).re) =
        pairSum (fun i j => (F i j).re) := by
      unfold pairSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · simp [F, ne_of_lt hij]
      · rfl
    rw [hps_eq]
    have hdiag0 : (∑ i : Fin n, (F i i).re) = 0 := by simp [hFdiag]
    rw [hdiag0, sub_zero] at hps
    have hre_sum (S : Finset (Fin n)) (g : Fin n → ℂ) : (∑ i ∈ S, g i).re = ∑ i ∈ S, (g i).re :=
      map_sum Complex.reAddGroupHom g S
    have hdouble : (∑ i : Fin n, ∑ j : Fin n, F i j) =
        (∑ j : Fin m, ∑ j' : Fin m,
          if j = j' then (0 : ℂ)
          else ((v (orbIdx j) - v (orbIdx j')) / (z (orbIdx j) - z (orbIdx j'))) ^ 2) +
        2 * (w₀⁻¹ ^ 2 * E * (∑ j : Fin m, v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2)) := by
      have hsplit_i (g : Fin n → ℂ) :
          (∑ i : Fin n, g i) = (∑ i ∈ orbSet, g i) + (∑ i ∈ extSet, g i) := by
        rw [hext_compl]; exact (Finset.sum_add_sum_compl orbSet g).symm
      rw [hsplit_i]
      have horb_split : (∑ i ∈ orbSet, ∑ j : Fin n, F i j) =
          (∑ i ∈ orbSet, ∑ j ∈ orbSet, F i j) + (∑ i ∈ orbSet, ∑ j ∈ extSet, F i j) := by
        simp_rw [hsplit_i, Finset.sum_add_distrib]
      have hext_split : (∑ i ∈ extSet, ∑ j : Fin n, F i j) =
          (∑ i ∈ extSet, ∑ j ∈ orbSet, F i j) + (∑ i ∈ extSet, ∑ j ∈ extSet, F i j) := by
        simp_rw [hsplit_i, Finset.sum_add_distrib]
      have hext_ext : (∑ i ∈ extSet, ∑ j ∈ extSet, F i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        by_cases hij : i = j
        · simp [F, hij]
        · simp [F, hij, hv_ext i hi, hv_ext j hj]
      have hcross_eq : (∑ i ∈ extSet, ∑ j ∈ orbSet, F i j) = ∑ i ∈ orbSet, ∑ j ∈ extSet, F i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hFsym j i
      have horb_orb : (∑ i ∈ orbSet, ∑ j ∈ orbSet, F i j) =
          ∑ j : Fin m, ∑ j' : Fin m,
            if j = j' then (0 : ℂ)
            else ((v (orbIdx j) - v (orbIdx j')) / (z (orbIdx j) - z (orbIdx j'))) ^ 2 := by
        simp only [orbSet, Finset.sum_image (fun a _ b _ h => horbIdx_inj h)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        simp only [F, horbIdx_inj.eq_iff]
      have horb_ext : (∑ i ∈ orbSet, ∑ j ∈ extSet, F i j) =
          w₀⁻¹ ^ 2 * E * (∑ j : Fin m, v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2) := by
        simp only [orbSet, Finset.sum_image (fun a _ b _ h => horbIdx_inj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hterm (l : Fin n) (hl : l ∈ extSet) :
            F (orbIdx j) l = v (orbIdx j) ^ 2 * (z (orbIdx j) - z l)⁻¹ ^ 2 := by
          have hne : orbIdx j ≠ l := ((Finset.mem_filter.mp hl).2 j).symm
          simp only [F, if_neg hne, hv_ext l hl, sub_zero, div_eq_mul_inv, mul_pow]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have heq_ext := external_inv_sq_sum_equivariant hm e horbit horigin k₀ j
        change (∑ l ∈ extSet, (z (orbIdx j) - z l)⁻¹ ^ 2) =
          (omega m ^ j.val)⁻¹ ^ 2 * (∑ l ∈ extSet, (z (orbIdx ⟨0, by omega⟩) - z l)⁻¹ ^ 2) at heq_ext
        rw [heq_ext]
        have hEw : w₀⁻¹ ^ 2 * E = ∑ l ∈ extSet, (z (orbIdx ⟨0, by omega⟩) - z l)⁻¹ ^ 2 := by
          simp only [E, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw₀_ne, one_pow, one_mul]
        rw [hEw]; ring
      rw [horb_split, hext_split, hext_ext, add_zero, hcross_eq, horb_orb, horb_ext]
      ring
    have hps_half : (pairSum (fun i j => (F i j).re) : ℝ) =
        ((1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, F i j).re := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, (F i j).re) = (∑ i : Fin n, ∑ j : Fin n, F i j).re := by
        rw [hre_sum]; exact Finset.sum_congr rfl fun i _ => (hre_sum Finset.univ _).symm
      rw [h1] at hps
      have h2 : ((1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, F i j).re =
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, F i j).re := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    rw [hps_half, hdouble]
    congr 1; ring
  -- Main claim: for every `1 ≤ k ≤ m`, `‖E + c_k‖ ≤ κ * r²`.
  have hmode (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      ‖E + fourierEigenvalue m k‖ ≤ κ * radius k₀ ^ 2 := by
    let u : ℂ := w₀⁻¹ ^ 2 * (E + fourierEigenvalue m k)
    have hu_norm : ‖u‖ = ‖E + fourierEigenvalue m k‖ / radius k₀ ^ 2 := by
      simp only [u, norm_mul, norm_pow, norm_inv]
      rw [inv_pow, ← Complex.normSq_eq_norm_sq, hw₀_normSq, div_eq_mul_inv, mul_comm]
    by_cases hdiv : m ∣ (k + k + m - 2)
    · -- Self-paired Fourier mode: `v(orbIdx j) = η * ω^{k j}` with `|η| = 1`.
      obtain ⟨η, hη_norm, hη_re⟩ := exists_unit_sq_neg_norm u
      let v : Configuration n := fun i =>
        match e.symm i with
        | Sum.inl (k', j) => if k' = k₀ then η * omega m ^ (k * j.val) else 0
        | Sum.inr _ => 0
      have hv_orb (j : Fin m) : v (orbIdx j) = η * omega m ^ (k * j.val) := by
        simp [v, orbIdx]
      have hv_ext : ∀ l ∈ extSet, v l = 0 := by
        intro l hl
        have hnot := (Finset.mem_filter.mp hl).2
        simp only [v]
        rcases hs : e.symm l with ⟨k', j'⟩ | o
        · by_cases hk' : k' = k₀
          · subst hk'
            exfalso; exact hnot j' (by rw [← hs, Equiv.apply_symm_apply])
          · simp [hk']
        · rfl
      have hmass_v : mass v = (m : ℝ) := by
        unfold mass
        rw [← Finset.sum_add_sum_compl orbSet, ← hext_compl]
        have h0 : (∑ l ∈ extSet, Complex.normSq (v l)) = 0 :=
          Finset.sum_eq_zero fun l hl => by rw [hv_ext l hl, map_zero]
        rw [h0, add_zero, Finset.sum_image (fun a _ b _ h => horbIdx_inj h)]
        have h1 (j : Fin m) : Complex.normSq (v (orbIdx j)) = 1 := by
          rw [hv_orb j, Complex.normSq_mul, hη_norm, omega_pow_normSq, mul_one]
        simp [h1]
      have hsec := secondVariation_nonneg hn hq hz v
      change 0 ≤ κ * mass v + pairSum (fun i j => (((v i - v j) / (z i - z j)) ^ 2).re) at hsec
      rw [hmass_v, hpair_eval v hv_ext] at hsec
      have hintra :
          (∑ j : Fin m, ∑ j' : Fin m,
            if j = j' then (0 : ℂ)
            else ((v (orbIdx j) - v (orbIdx j')) / (z (orbIdx j) - z (orbIdx j'))) ^ 2) =
          η ^ 2 * w₀⁻¹ ^ 2 * (2 * (m : ℂ) * fourierEigenvalue m k) := by
        have hbil := orbit_fourier_bilinear (a := k) (b := k) hm hk1 hkm
        rw [if_pos hdiv] at hbil
        rw [← hbil, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases hjj : j = j'
        · simp [hjj]
        · simp only [if_neg hjj, hv_orb, orbIdx, horbit k₀]
          change ((η * omega m ^ (k * j.val) - η * omega m ^ (k * j'.val)) /
              (w₀ * omega m ^ j.val - w₀ * omega m ^ j'.val)) ^ 2 = _
          have h1 : η * omega m ^ (k * j.val) - η * omega m ^ (k * j'.val) =
              η * (omega m ^ (k * j.val) - omega m ^ (k * j'.val)) := by ring
          have h2 : w₀ * omega m ^ j.val - w₀ * omega m ^ j'.val =
              w₀ * (omega m ^ j.val - omega m ^ j'.val) := by ring
          rw [h1, h2, mul_div_mul_comm, mul_pow, div_pow, div_pow, div_eq_mul_inv (a := η ^ 2), inv_pow]
          ring
      have hextra : (∑ j : Fin m, v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2) = (m : ℂ) * η ^ 2 := by
        have hterm (j : Fin m) : v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2 = η ^ 2 := by
          rw [hv_orb j, mul_pow]
          have hpow1 : (omega m ^ (k * j.val)) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2 = 1 := by
            have hne : omega m ^ j.val ≠ 0 := pow_ne_zero _ (omega_ne_zero m)
            rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero 2 hne), ← pow_mul, ← pow_mul]
            obtain ⟨q, hq⟩ := hdiv
            have heq : k * j.val * 2 + m * j.val = m * (q * j.val) + j.val * 2 := by
              have : k + k + m = m * q + 2 := by omega
              nlinarith
            have hmj : omega m ^ (m * j.val) = 1 := by
              rw [pow_mul, omega_pow_self (by omega), one_pow]
            have hmqj : omega m ^ (m * (q * j.val)) = 1 := by
              rw [pow_mul, omega_pow_self (by omega), one_pow]
            have h1 : omega m ^ (k * j.val * 2 + m * j.val) = omega m ^ (m * (q * j.val) + j.val * 2) := by
              rw [heq]
            rw [pow_add, hmj, mul_one, pow_add, hmqj, one_mul] at h1
            exact h1
          rw [mul_assoc, hpow1, mul_one]
        simp_rw [hterm]
        simp
      rw [hintra, hextra] at hsec
      have hcomb : (1 / 2 : ℂ) * (η ^ 2 * w₀⁻¹ ^ 2 * (2 * (m : ℂ) * fourierEigenvalue m k)) +
          w₀⁻¹ ^ 2 * E * ((m : ℂ) * η ^ 2) = (m : ℂ) * (η ^ 2 * u) := by
        simp only [u]; ring
      rw [hcomb, show ((m : ℂ) * (η ^ 2 * u)).re = (m : ℝ) * (η ^ 2 * u).re by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero], hη_re, hu_norm] at hsec
      have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr2_pos : 0 < radius k₀ ^ 2 := sq_pos_of_pos (hradius k₀)
      have hle : ‖E + fourierEigenvalue m k‖ / radius k₀ ^ 2 ≤ κ := by nlinarith
      exact (div_le_iff₀ hr2_pos).mp hle
    · -- Conjugate-paired Fourier mode `k` and `k' = m + 2 - k` (`1 ≤ k' ≤ m`, `k ≠ k'`).
      let k' : ℕ := m + 2 - k
      have hk'1 : 1 ≤ k' := by omega
      have hk'm : k' ≤ m := by
        by_contra hgt
        -- `k' > m` means `k = 1`, which satisfies `m ∣ (1 + 1 + m - 2) = m`!
        have hk_eq1 : k = 1 := by omega
        apply hdiv; rw [hk_eq1]; simp
      have hsum_kk' : m ∣ (k + k' + m - 2) := by
        refine ⟨2, ?_⟩; omega
      have hnd_k' : ¬ m ∣ (k' + k' + m - 2) := by
        rintro ⟨q, hq⟩
        apply hdiv
        have hk'_add : k' + k = m + 2 := by omega
        have hqle : q ≤ 4 := Nat.le_of_mul_le_mul_left (show m * q ≤ m * 4 by omega) (by omega)
        have hmul_sub : m * (4 - q) + m * q = 4 * m := by
          rw [← mul_add, Nat.sub_add_cancel hqle, mul_comm]
        refine ⟨4 - q, ?_⟩
        omega
      have hnd_diff : ¬ m ∣ (k + m - k') := by
        rintro ⟨q, hq⟩
        apply hdiv
        have h1 : k + k + m - 2 = k + m - k' + m := by omega
        rw [h1, hq]; exact ⟨q + 1, by ring⟩
      obtain ⟨η, hη_norm, hη_re⟩ := exists_unit_neg_norm u
      let v : Configuration n := fun i =>
        match e.symm i with
        | Sum.inl (idx, j) =>
          if idx = k₀ then η * omega m ^ (k * j.val) + omega m ^ (k' * j.val) else 0
        | Sum.inr _ => 0
      have hv_orb (j : Fin m) :
          v (orbIdx j) = η * omega m ^ (k * j.val) + omega m ^ (k' * j.val) := by
        simp [v, orbIdx]
      have hv_ext : ∀ l ∈ extSet, v l = 0 := by
        intro l hl
        have hnot := (Finset.mem_filter.mp hl).2
        simp only [v]
        rcases hs : e.symm l with ⟨idx, j'⟩ | o
        · by_cases hidx : idx = k₀
          · subst hidx
            exfalso; exact hnot j' (by rw [← hs, Equiv.apply_symm_apply])
          · simp [hidx]
        · rfl
      have hmass_v : mass v = 2 * (m : ℝ) := by
        unfold mass
        rw [← Finset.sum_add_sum_compl orbSet, ← hext_compl]
        have h0 : (∑ l ∈ extSet, Complex.normSq (v l)) = 0 :=
          Finset.sum_eq_zero fun l hl => by rw [hv_ext l hl, map_zero]
        rw [h0, add_zero, Finset.sum_image (fun a _ b _ h => horbIdx_inj h)]
        have hterm (j : Fin m) :
            Complex.normSq (v (orbIdx j)) =
              2 + 2 * (η * (omega m ^ (k + m - k')) ^ j.val).re := by
          rw [hv_orb j, Complex.normSq_add, Complex.normSq_mul, hη_norm,
            omega_pow_normSq, omega_pow_normSq, mul_one]
          have hconj : conj (omega m ^ (k' * j.val)) = omega m ^ ((m - k') * j.val) := by
            have hmul : omega m ^ (k' * j.val) * omega m ^ ((m - k') * j.val) = 1 := by
              rw [← pow_add, ← add_mul, Nat.add_sub_of_le hk'm, pow_mul,
                omega_pow_self (by omega), one_pow]
            have hunit : conj (omega m ^ (k' * j.val)) * omega m ^ (k' * j.val) = 1 := by
              rw [← Complex.normSq_eq_conj_mul_self, omega_pow_normSq, Complex.ofReal_one]
            exact mul_right_cancel₀ (pow_ne_zero _ (omega_ne_zero m)) (by rw [hunit, ← hmul, mul_comm])
          have hpow : omega m ^ (k * j.val) * omega m ^ ((m - k') * j.val) =
              (omega m ^ (k + m - k')) ^ j.val := by
            rw [← pow_add, ← pow_mul, show k * j.val + (m - k') * j.val = (k + m - k') * j.val by
              rw [← add_mul, show k + (m - k') = k + m - k' by omega]]
          rw [mul_assoc, hconj, hpow]
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hre_zero : (∑ j : Fin m, (η * (omega m ^ (k + m - k')) ^ j.val).re) = 0 := by
          change (∑ j : Fin m, Complex.reAddGroupHom (η * (omega m ^ (k + m - k')) ^ j.val)) = 0
          rw [← map_sum Complex.reAddGroupHom, ← Finset.mul_sum,
            sum_omega_pow_eq_zero (by omega) hnd_diff, mul_zero, map_zero]
        rw [hre_zero, mul_zero, add_zero]
        ring
      have hsec := secondVariation_nonneg hn hq hz v
      change 0 ≤ κ * mass v + pairSum (fun i j => (((v i - v j) / (z i - z j)) ^ 2).re) at hsec
      rw [hmass_v, hpair_eval v hv_ext] at hsec
      -- Expand intra-orbit quadratic form as `η² S(k,k) + 2 η S(k,k') + S(k',k')`.
      have hintra :
          (∑ j : Fin m, ∑ j' : Fin m,
            if j = j' then (0 : ℂ)
            else ((v (orbIdx j) - v (orbIdx j')) / (z (orbIdx j) - z (orbIdx j'))) ^ 2) =
          2 * η * w₀⁻¹ ^ 2 * (2 * (m : ℂ) * fourierEigenvalue m k) := by
        have hS1 := orbit_fourier_bilinear (a := k) (b := k) hm hk1 hkm
        have hS2 := orbit_fourier_bilinear (a := k) (b := k') hm hk1 hkm
        have hS3 := orbit_fourier_bilinear (a := k') (b := k') hm hk'1 hk'm
        rw [if_neg hdiv] at hS1
        rw [if_pos hsum_kk'] at hS2
        rw [if_neg hnd_k'] at hS3
        have hexpand (j j' : Fin m) :
            (if j = j' then (0 : ℂ)
              else ((v (orbIdx j) - v (orbIdx j')) / (z (orbIdx j) - z (orbIdx j'))) ^ 2) =
            η ^ 2 * w₀⁻¹ ^ 2 * (if j = j' then (0 : ℂ) else
              (omega m ^ (k * j.val) - omega m ^ (k * j'.val)) *
              (omega m ^ (k * j.val) - omega m ^ (k * j'.val)) /
              (omega m ^ j.val - omega m ^ j'.val) ^ 2) +
            2 * η * w₀⁻¹ ^ 2 * (if j = j' then (0 : ℂ) else
              (omega m ^ (k * j.val) - omega m ^ (k * j'.val)) *
              (omega m ^ (k' * j.val) - omega m ^ (k' * j'.val)) /
              (omega m ^ j.val - omega m ^ j'.val) ^ 2) +
            w₀⁻¹ ^ 2 * (if j = j' then (0 : ℂ) else
              (omega m ^ (k' * j.val) - omega m ^ (k' * j'.val)) *
              (omega m ^ (k' * j.val) - omega m ^ (k' * j'.val)) /
              (omega m ^ j.val - omega m ^ j'.val) ^ 2) := by
          by_cases hjj : j = j'
          · simp [hjj]
          · simp only [if_neg hjj, hv_orb, orbIdx, horbit k₀]
            change (((η * omega m ^ (k * j.val) + omega m ^ (k' * j.val)) -
                (η * omega m ^ (k * j'.val) + omega m ^ (k' * j'.val))) /
                (w₀ * omega m ^ j.val - w₀ * omega m ^ j'.val)) ^ 2 = _
            have hden : w₀ * omega m ^ j.val - w₀ * omega m ^ j'.val =
                w₀ * (omega m ^ j.val - omega m ^ j'.val) := by ring
            rw [hden, div_eq_mul_inv, mul_inv, mul_pow, mul_pow]
            simp only [div_eq_mul_inv, inv_pow]
            ring
        simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hS1, hS2, hS3]
        ring
      -- Expand off-orbit sum `∑_j v_j^2 ω^{-2j} = 2 m η`.
      have hextra : (∑ j : Fin m, v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2) = 2 * (m : ℂ) * η := by
        have hpow_neg (a b : ℕ) (j : Fin m) :
            omega m ^ (a * j.val) * omega m ^ (b * j.val) * (omega m ^ j.val)⁻¹ ^ 2 =
              (omega m ^ (a + b + m - 2)) ^ j.val := by
          have hne : (omega m ^ j.val) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (omega_ne_zero m))
          have hmj : omega m ^ (m * j.val) = 1 := by
            rw [pow_mul, omega_pow_self (by omega), one_pow]
          rw [inv_pow]
          apply mul_right_cancel₀ hne
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
            show (a + b + m - 2) * j.val + j.val * 2 = m * j.val + (a * j.val + b * j.val) by
              have : a + b + m - 2 + 2 = m + a + b := by omega
              nlinarith]
          conv_rhs => rw [pow_add, hmj, one_mul]
        have hterm (j : Fin m) :
            v (orbIdx j) ^ 2 * (omega m ^ j.val)⁻¹ ^ 2 =
              η ^ 2 * (omega m ^ (k + k + m - 2)) ^ j.val +
              2 * η * (omega m ^ (k + k' + m - 2)) ^ j.val +
              (omega m ^ (k' + k' + m - 2)) ^ j.val := by
          rw [hv_orb j, add_sq, mul_pow]
          have h1 := hpow_neg k k j
          have h2 := hpow_neg k k' j
          have h3 := hpow_neg k' k' j
          have hsq1 : (omega m ^ (k * j.val)) ^ 2 = omega m ^ (k * j.val) * omega m ^ (k * j.val) := sq _
          have hsq2 : (omega m ^ (k' * j.val)) ^ 2 = omega m ^ (k' * j.val) * omega m ^ (k' * j.val) := sq _
          rw [hsq1, hsq2]
          linear_combination η ^ 2 * h1 + 2 * η * h2 + h3
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_omega_pow_eq_zero (by omega) hdiv, sum_omega_pow_eq_zero (by omega) hnd_k']
        have hsum1 : (∑ j : Fin m, (omega m ^ (k + k' + m - 2)) ^ j.val) = (m : ℂ) := by
          have h1 : omega m ^ (k + k' + m - 2) = 1 := (omega_pow_eq_one_iff (by omega) _).mpr hsum_kk'
          simp [h1]
        rw [hsum1]; ring
      rw [hintra, hextra] at hsec
      have hcomb : (1 / 2 : ℂ) * (2 * η * w₀⁻¹ ^ 2 * (2 * (m : ℂ) * fourierEigenvalue m k)) +
          w₀⁻¹ ^ 2 * E * (2 * (m : ℂ) * η) = (2 * (m : ℂ)) * (η * u) := by
        simp only [u]; ring
      rw [hcomb, show ((2 * (m : ℂ)) * (η * u)).re = (2 * (m : ℝ)) * (η * u).re by
        rw [show (2 * (m : ℂ)) = (((2 * (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero], hη_re, hu_norm] at hsec
      have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr2_pos : 0 < radius k₀ ^ 2 := sq_pos_of_pos (hradius k₀)
      have hle : ‖E + fourierEigenvalue m k‖ / radius k₀ ^ 2 ≤ κ := by nlinarith
      exact (div_le_iff₀ hr2_pos).mp hle
  -- Apply `hmode` at `k = 1` and `k = m / 2 + 1` and use triangle inequality!
  have h1 := hmode 1 (le_refl 1) (by omega)
  have h2 := hmode (m / 2 + 1) (by omega) (by omega)
  have htri : ‖fourierEigenvalue m 1 - fourierEigenvalue m (m / 2 + 1)‖ ≤
      ‖E + fourierEigenvalue m 1‖ + ‖E + fourierEigenvalue m (m / 2 + 1)‖ := by
    have hdiff : fourierEigenvalue m 1 - fourierEigenvalue m (m / 2 + 1) =
        (E + fourierEigenvalue m 1) - (E + fourierEigenvalue m (m / 2 + 1)) := by ring
    rw [hdiff]
    exact norm_sub_le _ _
  rw [fourierEigenvalue_spread hm, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at htri
  linarith

private lemma pairCount_eq_mul_pred_div_two (n : ℕ) :
    (pairCount n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := twice_pairSum (fun _ _ : Fin n => (1 : ℝ)) (fun _ _ => rfl)
  have hc : (pairCount n : ℝ) = pairSum (fun _ _ : Fin n => (1 : ℝ)) := by
    simp only [pairCount, pairSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> norm_num
  rw [← hc] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

/-- **Theorem 2** (`ring-rigidity/THEOREMS.md`): for any positive-mass maximizer
    `IsMaximizer q z` invariant under rotation by `2π / m` (`m ≥ 2`), consisting of `K ≥ 1`
    orbits of size `m` plus `h ∈ {0, 1}` origin points (`n = K m + h`),
    `⌊m² / 4⌋ ≤ 2 (K m - 1 + 2 h) = 2 (n - 1 + h)`, with strict inequality whenever at least
    two orbits have distinct radii. -/
theorem rotational_order_hessian_bound {n K m h : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m) (hh : h ≤ 1)
    {q : ℝ} (hq : 0 < q) {z : Configuration n} (hz : IsMaximizer q z)
    (e : Fin K × Fin m ⊕ Fin h ≃ Fin n)
    {radius : Fin K → ℝ} {phase : Fin K → ℂ}
    (hradius : ∀ k, 0 < radius k) (hphase : ∀ k, Complex.normSq (phase k) = 1)
    (horbit : ∀ k j, z (e (Sum.inl (k, j))) = (radius k : ℂ) * phase k * omega m ^ j.val)
    (horigin : ∀ o : Fin h, z (e (Sum.inr o)) = 0) :
    m ^ 2 / 4 ≤ 2 * (K * m - 1 + 2 * h) ∧
    ((∃ k₁ k₂ : Fin K, radius k₁ ≠ radius k₂) → m ^ 2 / 4 < 2 * (K * m - 1 + 2 * h)) := by
  have hn_eq : n = K * m + h := by
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hcard.symm
  have hn1 : 1 < n := by nlinarith
  have hmass_eq : q = (m : ℝ) * ∑ k : Fin K, radius k ^ 2 := by
    rw [← hz.1]
    unfold mass
    rw [Fintype.sum_equiv e.symm (fun i => Complex.normSq (z i))
      (fun x => Complex.normSq (z (e x))) (fun i => by simp)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have horig0 : (∑ o : Fin h, Complex.normSq (z (e (Sum.inr o)))) = 0 :=
      Finset.sum_eq_zero fun o _ => by rw [horigin o, map_zero]
    rw [horig0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm (j : Fin m) : Complex.normSq (z (e (Sum.inl (k, j)))) = radius k ^ 2 := by
      rw [horbit k j, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
        hphase k, omega_pow_normSq, mul_one, mul_one, sq]
    simp [hterm]
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨kMin, _, hkMin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin K)) (fun k => radius k ^ 2)
      Finset.univ_nonempty
  have horb := orbit_hessian_lower_bound hm hn1 hq hz e hradius hphase horbit horigin kMin
  have hvir_id : (n : ℝ) * ((n : ℝ) - 1) = (K : ℝ) * (m : ℝ) * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) := by
    rw [hn_eq]
    have hh' : h = 0 ∨ h = 1 := by omega
    rcases hh' with rfl | rfl <;> push_cast <;> ring
  have hpair : (pairCount n : ℝ) = (K : ℝ) * (m : ℝ) * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) / 2 := by
    rw [pairCount_eq_mul_pred_div_two, hvir_id]
  have hsum_ge : (K : ℝ) * radius kMin ^ 2 ≤ ∑ k : Fin K, radius k ^ 2 := by
    calc
      (K : ℝ) * radius kMin ^ 2 = ∑ _k : Fin K, radius kMin ^ 2 := by simp
      _ ≤ ∑ k : Fin K, radius k ^ 2 := Finset.sum_le_sum fun k _ => hkMin k (Finset.mem_univ k)
  have hKm_pos : (0 : ℝ) < (K : ℝ) * (m : ℝ) := by positivity
  have hbound_real : ((m ^ 2 / 4 : ℕ) : ℝ) * q ≤
      2 * (K : ℝ) * (m : ℝ) * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) * radius kMin ^ 2 := by
    rw [hpair] at horb
    have h1 := (mul_le_mul_iff_left₀ hq).mpr horb
    have hcancel : q * (4 * ((K : ℝ) * (m : ℝ) * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) / 2 / q) *
        radius kMin ^ 2) =
        2 * (K : ℝ) * (m : ℝ) * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) * radius kMin ^ 2 := by
      field_simp [hq.ne']
      ring
    linarith
  have hfactor_pos : (0 : ℝ) < (K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ) := by
    have h1 : (2 : ℝ) ≤ (K : ℝ) * (m : ℝ) := by exact_mod_cast (show 2 ≤ K * m by nlinarith)
    have h2 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith
  have hbound_le : m ^ 2 / 4 ≤ 2 * (K * m - 1 + 2 * h) := by
    have hreal : ((m ^ 2 / 4 : ℕ) : ℝ) ≤ 2 * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) := by
      rw [hmass_eq] at hbound_real
      have h1 : ((m ^ 2 / 4 : ℕ) : ℝ) * ((m : ℝ) * ((K : ℝ) * radius kMin ^ 2)) ≤
          ((m ^ 2 / 4 : ℕ) : ℝ) * ((m : ℝ) * ∑ k : Fin K, radius k ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg m)) (Nat.cast_nonneg _)
      have hpos : 0 < (K : ℝ) * (m : ℝ) * radius kMin ^ 2 := mul_pos hKm_pos (sq_pos_of_pos (hradius kMin))
      nlinarith
    have hcast : ((2 * (K * m - 1 + 2 * h) : ℕ) : ℝ) =
        2 * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) := by
      have hge1 : 1 ≤ K * m := by nlinarith
      push_cast [Nat.cast_sub hge1]; ring
    rw [← hcast] at hreal
    exact_mod_cast hreal
  refine ⟨hbound_le, fun hdist => ?_⟩
  rcases hdist with ⟨k₁, k₂, hne⟩
  have hgt_ex : ∃ k : Fin K, radius kMin ^ 2 < radius k ^ 2 := by
    by_cases h1 : radius kMin < radius k₁
    · exact ⟨k₁, sq_lt_sq' (by linarith [hradius kMin, hradius k₁]) h1⟩
    · have heq1 : radius kMin = radius k₁ := by
        have hsq := hkMin k₁ (Finset.mem_univ k₁)
        have hle1 : radius kMin ≤ radius k₁ := by
          nlinarith [hradius kMin, hradius k₁]
        linarith
      have hne2 : radius kMin ≠ radius k₂ := heq1 ▸ hne
      have hle2 : radius kMin ≤ radius k₂ := by
        have hsq := hkMin k₂ (Finset.mem_univ k₂)
        nlinarith [hradius kMin, hradius k₂]
      exact ⟨k₂, sq_lt_sq' (by linarith [hradius kMin, hradius k₂]) (lt_of_le_of_ne hle2 hne2)⟩
  obtain ⟨kBig, hkBig⟩ := hgt_ex
  have hsum_gt : (K : ℝ) * radius kMin ^ 2 < ∑ k : Fin K, radius k ^ 2 := by
    calc
      (K : ℝ) * radius kMin ^ 2 = ∑ _k : Fin K, radius kMin ^ 2 := by simp
      _ < ∑ k : Fin K, radius k ^ 2 :=
        Finset.sum_lt_sum (fun k _ => hkMin k (Finset.mem_univ k)) ⟨kBig, Finset.mem_univ _, hkBig⟩
  have hreal_lt : ((m ^ 2 / 4 : ℕ) : ℝ) < 2 * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) := by
    rw [hmass_eq] at hbound_real
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (K : ℝ) * (m : ℝ) * radius kMin ^ 2 := mul_pos hKm_pos (sq_pos_of_pos (hradius kMin))
    by_cases hm0 : m ^ 2 / 4 = 0
    · rw [hm0, Nat.cast_zero]; linarith
    · have hm4_pos : (0 : ℝ) < ((m ^ 2 / 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hstrict : ((m ^ 2 / 4 : ℕ) : ℝ) * ((m : ℝ) * ((K : ℝ) * radius kMin ^ 2)) <
          ((m ^ 2 / 4 : ℕ) : ℝ) * ((m : ℝ) * ∑ k : Fin K, radius k ^ 2) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsum_gt hm_posR) hm4_pos
      nlinarith
  have hcast : ((2 * (K * m - 1 + 2 * h) : ℕ) : ℝ) =
      2 * ((K : ℝ) * (m : ℝ) - 1 + 2 * (h : ℝ)) := by
    have hge1 : 1 ≤ K * m := by nlinarith
    push_cast [Nat.cast_sub hge1]; ring
  rw [← hcast] at hreal_lt
  exact_mod_cast hreal_lt

/-! ### Arithmetic Corollaries: Gueron–Shafrir (`n ≥ 11`), `m < 8K`, and 3-Ring Bounds -/

/-- **Gueron–Shafrir Instability of Centered Regular Polygons (`m ≥ 10`, `n ≥ 11`)**:
    a centered regular `m`-gon (`K = 1, h = 1`) cannot be a maximizer for any `m ≥ 10`. -/
theorem centered_regular_polygon_not_maximizer {n m : ℕ} (hm : 10 ≤ m)
    {q : ℝ} (hq : 0 < q) {z : Configuration n}
    (e : Fin 1 × Fin m ⊕ Fin 1 ≃ Fin n)
    {radius : Fin 1 → ℝ} {phase : Fin 1 → ℂ}
    (hradius : ∀ k, 0 < radius k) (hphase : ∀ k, Complex.normSq (phase k) = 1)
    (horbit : ∀ k j, z (e (Sum.inl (k, j))) = (radius k : ℂ) * phase k * omega m ^ j.val)
    (horigin : ∀ o : Fin 1, z (e (Sum.inr o)) = 0) :
    ¬ IsMaximizer q z := by
  intro hz
  have h := (rotational_order_hessian_bound (le_refl 1) (by omega) (le_refl 1) hq hz e
    hradius hphase horbit horigin).1
  have hcontra : 2 * (1 * m - 1 + 2 * 1) < m ^ 2 / 4 := by
    have h1 : 4 * (2 * m + 2) + 3 < m ^ 2 := by nlinarith
    omega
  omega

/-- Exact uncentered rotational-order threshold: for `h = 0, K ≥ 1`, any maximizer satisfies
    `m < 8 * K`. -/
theorem uncentered_rotational_order_lt_eight_K {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    (hbound : m ^ 2 / 4 ≤ 2 * (K * m - 1 + 2 * 0)) : m < 8 * K := by
  by_contra hge
  push_neg at hge
  have hkm : 1 ≤ K * m := by nlinarith
  have hsub : K * m - 1 + 1 = K * m := Nat.sub_add_cancel hkm
  have h1 : 4 * (2 * (K * m - 1 + 2 * 0)) + 4 ≤ m ^ 2 := by
    have h2 : 8 * (K * m) ≤ m ^ 2 := by
      have : m ^ 2 = m * m := sq m
      nlinarith
    omega
  omega

/-- Exact centered rotational-order threshold: for `h = 1, K ≥ 2`, any maximizer satisfies
    `m ≤ 8 * K`. -/
theorem centered_rotational_order_le_eight_K {K m : ℕ} (hK : 2 ≤ K) (hm : 2 ≤ m)
    (hbound : m ^ 2 / 4 ≤ 2 * (K * m - 1 + 2 * 1)) : m ≤ 8 * K := by
  by_contra hgt
  push_neg at hgt
  have hge : 8 * K + 1 ≤ m := hgt
  have hkm : 1 ≤ K * m := by nlinarith
  have hsimp : K * m - 1 + 2 * 1 = K * m + 1 := by omega
  rw [hsimp] at hbound
  have h1 : 4 * (2 * (K * m + 1)) + 4 ≤ m ^ 2 := by
    have : m ^ 2 = m * m := sq m
    nlinarith
  omega

/-- Three-ring maximizer threshold: combining Theorem 1 (equal populations `(m, m, m)`) with
    Theorem 2 (`K = 3`), every three-ring maximizer satisfies `m ≤ 23` (uncentered) or
    `m ≤ 24` (centered). -/
theorem three_ring_maximizer_pop_le {m h : ℕ} (hm : 2 ≤ m) (hh : h ≤ 1)
    (hbound : m ^ 2 / 4 ≤ 2 * (3 * m - 1 + 2 * h)) :
    (h = 0 → m ≤ 23) ∧ (h = 1 → m ≤ 24) := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · subst h0
    have := uncentered_rotational_order_lt_eight_K (K := 3) (by decide) hm hbound
    omega
  · subst h1
    have := centered_rotational_order_le_eight_K (K := 3) (by decide) hm hbound
    omega

end RingRigidity
end Mordell
