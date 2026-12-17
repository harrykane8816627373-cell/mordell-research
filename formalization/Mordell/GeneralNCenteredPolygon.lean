import Mordell.EightNineGlobal
import Mordell.RingRigidity
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Centered Regular Polygons (`n ≥ 3`): Full Second-Order Stability Spectrum,
      All-`n ≥ 10` Constructive Global Suboptimality, and Exact Collinear Hermite Benchmark

Formalizes `studies/earlier-results/general_n_proof.md` §§5–8 completely and unconditionally
in Lean 4.28.0 (zero `sorry`, standard axioms only):

1. **Centered Regular `m`-gon (`n = m + 1 ≥ 3`) Exact Value, Stationarity & Full Constrained
   Hessian Spectrum (`general_n_proof.md` §6)**:
   - Exact closed-form mass-`n` value `C_n = n^{n(n-1)/2} / (n-1)^{(n-1)(n-2)/2}` and stationarity
     `Stationary (m / 2) (centeredPolygonMassN m)`.
   - Exact orthogonal Fourier + center-shift + common-translation diagonalization of the constrained
     second-variation quadratic form for ALL `m ≥ 3` and ALL perturbations `h : Configuration (m + 1)`:
     * common translation `t_0`: `((m + 1)^2 / 2) |t_0|^2`,
     * `k = 1` mode `a_1`: `m (m + 1) (Re a_1)^2` (vanishing iff pure infinitesimal rotation!),
     * coupled `(c, a_2)` block: `(m (m + 1) / 2) (|a_2 + 2 conj c|^2 + (m - 3) |c|^2)` (exact sum of
       squares, strictly positive for `m ≥ 4`!),
     * paired modes `3 ≤ k ≤ m - 1` with exact coefficients `D_k = 1 - (k - 2)(m - k) / 2`.
   - **Strict negative definiteness modulo rotation for ALL `n ∈ {5, 6, 7, 8, 9}`**
     (`centeredRegular_hessian_negDef_five_to_nine`), including globally suboptimal `n = 5`
     (`centeredPolygonFive_strictly_suboptimal`: `C_5 = 5^10 / 4^6 < 5^5 = Δ_5(regular 5-gon)`).
   - **Exact non-rotational zero mode at `n = 10` (`m = 9`)** (`centeredRegular_ten_degenerate_mode`).

2. **Explicit `n = 10` Two-Ring Counterexample & Constructive ALL-`n ≥ 11` Improvement
   (`general_n_proof.md` §§5 & 7)**:
   - Explicit `n = 10` two-ring `2 + 8` configuration (`u = 1/8, v = 39/32`) with `mass = 10` and
     `distanceProduct = 4 u · 8^8 · v^28 · (u^4 + v^4)^4 > (113 / 100) C_{10}`.
   - Elementary complex-log remainder bound `log |1 + z|^2 ≥ 2 Re z - Re(z^2) - (4/3) ‖z‖^3`
     for all `‖z‖ ≤ 1/2` (proved via 1D real monotonicity along `[0, 1]`).
   - Explicit constructive strict improvement for EVERY `n ≥ 11` (`m ≥ 10`): explicit perturbation
     `h`, explicit step `t = min(1 / (2 H), A_m / (4 N H^3))`, and explicit strict gain
     `log Δ_n(y) - log C_n ≥ (2 A_m / 3) t^2 > 0`.
   - **Unified ALL-`n ≥ 10` global suboptimality theorem** (`centeredPolygon_not_maximizer_ge_ten`).

3. **Exact Collinear Hermite Benchmark for ALL `n ≥ 2` (`general_n_proof.md` §8)**:
   - Automatic centering `∑ x_i = 0`, automatic mass `∑ x_i^2 = n`, and rescaled Hermite ODE
     `p'' - (n - 1) X p' + n (n - 1) p = 0` for every collinear stationary configuration.
   - First-order strict concavity global upper bound on ordered configurations (`StrictMono`),
     yielding global optimality and uniqueness of the collinear stationary point.
   - Monic physicists' Hermite polynomials `h_0 = 1, h_1 = X, h_{k+2} = X h_{k+1} - ((k+1)/2) h_k`:
     exact derivative `h_{k+1}' = (k+1) h_k`, ODE `h_k'' - 2 X h_k' + 2 k h_k = 0`, IVT interlacing
     proof of `k` simple real roots, and exact discriminant `2^{-n(n-1)/2} ∏_{k=1}^n k^k` via
     the resultant recurrence `J_n = ((n-1)/2)^{n-1} J_{n-1}`.
   - **Exact global maximum of the collinear subclass (`collinear_sharp_maximum`)**: for ALL `n ≥ 2`,
     `collinearMax n = (∏_{k=1}^n k^k) / (n - 1)^{n(n-1)/2}` is attained by the scaled Hermite roots
     and bounds every real mass-`n` configuration, with `collinearMax 6 / C_6 = 2 / 729`.
-/

open scoped BigOperators ComplexConjugate
open Polynomial

noncomputable section

namespace Mordell
namespace GeneralNCenteredPolygon

open RingRigidity

/-- Complex-valued ordered pair sum `∑_{i < j} f i j`. -/
private def pairSumC {n : ℕ} (f : Fin n → Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0

private lemma twice_pairSumC {n : ℕ} (f : Fin n → Fin n → ℂ)
    (hsym : ∀ i j, f i j = f j i) :
    2 * pairSumC f = (∑ i : Fin n, ∑ j : Fin n, f i j) - ∑ i : Fin n, f i i := by
  have hswap : pairSumC f = ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by
    unfold pairSumC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsym]
  have hadd : pairSumC f + pairSumC f =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f i j := by
    conv_lhs => rhs; rw [hswap]
    unfold pairSumC
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp [hij, hlt, hlt.not_gt]
      · simp [hij, hgt, hgt.not_gt]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f i j) + ∑ i : Fin n, f i i =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, add_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
  linear_combination hadd + hdiag

private lemma force_eq_sum_erase {n : ℕ} (z : Configuration n) (i : Fin n) :
    force z i = ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ := by
  unfold force
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm

private lemma pairSumC_re {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (pairSumC f).re = pairSum (fun i j => (f i j).re) := by
  unfold pairSumC pairSum
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

private lemma mul_eq_one_of_lt {m q a : ℕ} (h0 : 0 < a) (hlt : a < 2 * m) (h : a = m * q) : q = 1 := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rw [mul_zero] at h; omega
    · exact hpos
  have hq2 : q < 2 := by
    by_contra hge
    have : m * 2 ≤ m * q := Nat.mul_le_mul_left m (by omega)
    omega
  omega

private lemma mul_eq_one_or_two_of_lt {m q a : ℕ} (h0 : 0 < a) (hlt : a < 3 * m) (h : a = m * q) :
    q = 1 ∨ q = 2 := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rw [mul_zero] at h; omega
    · exact hpos
  have hq3 : q < 3 := by
    by_contra hge
    have : m * 3 ≤ m * q := Nat.mul_le_mul_left m (by omega)
    omega
  omega

/-! ### Part 1: Centered Regular `m`-gon Value, Stationarity & Full Constrained Hessian Spectrum -/

/-- Closed-form mass-`n` distance product `C_n = n^{n(n-1)/2} / (n-1)^{(n-1)(n-2)/2}`
    of the centered regular `(n - 1)`-gon (`n ≥ 3`). -/
def centeredPolygonValue (n : ℕ) : ℝ :=
  (n : ℝ) ^ (n * (n - 1) / 2) / ((n : ℝ) - 1) ^ ((n - 1) * (n - 2) / 2)

/-- Mass-`n` (`n = m + 1`) scaled centered regular `m`-gon: origin plus `r · ω_m^j` with
    `r = √((m + 1) / m)`. -/
def centeredPolygonMassN (m : ℕ) : Configuration (m + 1) :=
  scale ((Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) : ℝ) : ℂ) (EightNineGlobal.centeredRegularConfig m)

private lemma pairCount_succ_eq (m : ℕ) : pairCount (m + 1) = m * (m + 1) / 2 := by
  have h := pairCount_formula (m + 1)
  have hnat : ((pairCount (m + 1) : ℕ) : ℝ) = ((m * (m + 1) / 2 : ℕ) : ℝ) := by
    rw [h]
    have hev : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rw [Nat.cast_div hev (by norm_num)]
    push_cast; ring
  exact_mod_cast hnat

theorem centeredPolygonMassN_mass {m : ℕ} (hm : 1 ≤ m) :
    mass (centeredPolygonMassN m) = (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold centeredPolygonMassN
  rw [mass_scale, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (div_nonneg (by linarith) hm_pos.le),
    EightNineGlobal.centeredRegularConfig_mass, div_mul_cancel₀ _ hm_pos.ne']

theorem centeredPolygonMassN_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (centeredPolygonMassN m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr_pos : 0 < Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hm_pos)
  intro i j hij
  apply EightNineGlobal.centeredRegularConfig_injective
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hij

theorem centeredPolygonMassN_distanceProduct {m : ℕ} (hm : 2 ≤ m) :
    distanceProduct (centeredPolygonMassN m) = centeredPolygonValue (m + 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold centeredPolygonMassN centeredPolygonValue
  rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (div_nonneg (by linarith) hm_pos.le),
    EightNineGlobal.centeredRegularConfig_distanceProduct hm, pairCount_succ_eq m]
  have h1 : (m + 1) * (m + 1 - 1) / 2 = m * (m + 1) / 2 := by
    have : m + 1 - 1 = m := by omega
    rw [this, mul_comm]
  have h2 : (m + 1 - 1) * (m + 1 - 2) / 2 = m * (m - 1) / 2 := by
    have ha : m + 1 - 1 = m := by omega
    have hb : m + 1 - 2 = m - 1 := by omega
    rw [ha, hb]
  have hexp : m * (m - 1) / 2 + m = m * (m + 1) / 2 := by
    have hmul : m * (m - 1) + 2 * m = m * (m + 1) := by
      cases m with
      | zero => omega
      | succ k => simp; ring
    have hev : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · have h2k : 2 * k + 1 - 1 = 2 * k := by omega
        exact ⟨(2 * k + 1) * k, by rw [h2k]; ring⟩
    omega
  rw [h1, h2]
  have hcast1 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((m : ℝ) + 1 - 1) = (m : ℝ) := by ring
  rw [hcast1, hcast2, div_pow, ← hexp, pow_add ((m : ℝ) + 1), pow_add (m : ℝ), div_mul_eq_mul_div]
  have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
  rw [mul_div_mul_right _ _ hm_pow_ne]

private lemma sum_inv_one_sub_omega_eq {m : ℕ} (hm : 2 ≤ m) :
    (∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ l)⁻¹) = ((m : ℂ) - 1) / 2 := by
  have hpair : (∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ l)⁻¹) +
      (∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ (m - l))⁻¹) = ((m : ℂ) - 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm (l : ℕ) (hl : l ∈ Finset.Ico 1 m) :
        (1 - omega m ^ l)⁻¹ + (1 - omega m ^ (m - l))⁻¹ = 1 := by
      simp only [Finset.mem_Ico] at hl
      have hml : omega m ^ l * omega m ^ (m - l) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hl.2.le, omega_pow_self (by omega)]
      have hne1 : 1 - omega m ^ l ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2))
      have hne2 : 1 - omega m ^ (m - l) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt (by omega) (by omega)))
      field_simp [hne1, hne2]
      linear_combination -hml
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hrev : (∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ (m - l))⁻¹) =
      ∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ l)⁻¹ := by
    refine Finset.sum_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
    · intro l hl; dsimp only; simp only [Finset.mem_Ico] at hl ⊢; omega
    · intro x hx y hy h; dsimp only at h; simp only [Finset.mem_Ico] at hx hy; omega
    · intro l hl; refine ⟨m - l, ?_, ?_⟩
      · simp only [Finset.mem_Ico] at hl ⊢; omega
      · dsimp only; simp only [Finset.mem_Ico] at hl; omega
    · intro l _; rfl
  rw [hrev] at hpair
  linear_combination hpair / 2

private lemma conj_omega_pow (m k : ℕ) : conj (omega m ^ k) = (omega m ^ k)⁻¹ := by
  have hmul : omega m ^ k * conj (omega m ^ k) = 1 := by
    rw [Complex.mul_conj, omega_pow_normSq, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Stationarity of the unit-radius centered regular `m`-gon `centeredRegularConfig m` (`m ≥ 2`)
    with multiplier `(m + 1) / 2`. -/
theorem centeredRegularConfig_stationary {m : ℕ} (hm : 2 ≤ m) :
    Stationary ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) (EightNineGlobal.centeredRegularConfig m) := by
  let w := EightNineGlobal.centeredRegularConfig m
  intro i
  rw [force_eq_sum_erase]
  refine Fin.cases (motive := fun i => (∑ j ∈ Finset.univ.erase i, (w i - w j)⁻¹) =
      ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) * conj (w i)) ?_ ?_ i
  · -- Center point i = 0
    have hsum : (∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (w 0 - w j)⁻¹) =
        -(∑ k : Fin m, (omega m ^ (m - 1)) ^ k.val) := by
      have h1 : (∑ j : Fin (m + 1), if j = 0 then (0 : ℂ) else (w 0 - w j)⁻¹) =
          ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (w 0 - w j)⁻¹ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
      rw [← h1, Fin.sum_univ_succ, if_pos rfl, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.succ_ne_zero, ↓reduceIte, w, EightNineGlobal.centeredRegularConfig,
        Fin.cases_zero, Fin.cases_succ, zero_sub, inv_neg, neg_inj]
      have hmul : omega m ^ k.val * (omega m ^ (m - 1)) ^ k.val = 1 := by
        rw [← mul_pow, ← pow_succ', show m - 1 + 1 = m by omega, omega_pow_self (by omega), one_pow]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    dsimp only
    rw [hsum, sum_omega_pow_eq_zero (by omega) (by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega), neg_zero]
    simp [w, EightNineGlobal.centeredRegularConfig]
  · -- Ring point i = k.succ
    intro k
    have h1 : (∑ j ∈ Finset.univ.erase k.succ, (w k.succ - w j)⁻¹) =
        (omega m ^ k.val)⁻¹ +
          ∑ r ∈ Finset.univ.erase k, (omega m ^ k.val - omega m ^ r.val)⁻¹ := by
      have htot : (∑ j : Fin (m + 1), if j = k.succ then (0 : ℂ) else (w k.succ - w j)⁻¹) =
          ∑ j ∈ Finset.univ.erase k.succ, (w k.succ - w j)⁻¹ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ), if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
      rw [← htot, Fin.sum_univ_succ, if_neg (Fin.succ_ne_zero k).symm]
      simp only [w, EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, sub_zero, Fin.succ_inj]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
    have hring : (∑ r ∈ Finset.univ.erase k, (omega m ^ k.val - omega m ^ r.val)⁻¹) =
        (omega m ^ k.val)⁻¹ * ∑ l ∈ Finset.Ico 1 m, (1 - omega m ^ l)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => (r.val + m - k.val) % m) ?_ ?_ ?_ ?_
      · intro r hr
        dsimp only
        have hne : r.val ≠ k.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
        by_contra h0
        have hm0 : (r.val + m - k.val) % m = 0 := by omega
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
        have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
        subst hq1; omega
      · intro x hx y hy hxy
        dsimp only at hxy
        have hxne : x.val ≠ k.val := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hyne : y.val ≠ k.val := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h)
        apply Fin.ext
        by_cases hxk : k.val < x.val <;> by_cases hyk : k.val < y.val
        · have hx1 : (x.val + m - k.val) % m = x.val - k.val := by
            conv_lhs => rw [show x.val + m - k.val = m + (x.val - k.val) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hy1 : (y.val + m - k.val) % m = y.val - k.val := by
            conv_lhs => rw [show y.val + m - k.val = m + (y.val - k.val) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hx1 : (x.val + m - k.val) % m = x.val - k.val := by
            conv_lhs => rw [show x.val + m - k.val = m + (x.val - k.val) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hy1 : (y.val + m - k.val) % m = y.val + m - k.val := Nat.mod_eq_of_lt (by omega)
          omega
        · have hx1 : (x.val + m - k.val) % m = x.val + m - k.val := Nat.mod_eq_of_lt (by omega)
          have hy1 : (y.val + m - k.val) % m = y.val - k.val := by
            conv_lhs => rw [show y.val + m - k.val = m + (y.val - k.val) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hx1 : (x.val + m - k.val) % m = x.val + m - k.val := Nat.mod_eq_of_lt (by omega)
          have hy1 : (y.val + m - k.val) % m = y.val + m - k.val := Nat.mod_eq_of_lt (by omega)
          omega
      · intro l hl
        simp only [Finset.mem_Ico] at hl
        refine ⟨⟨(k.val + l) % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hv := congrArg Fin.val heq; dsimp only at hv
          by_cases hkl : k.val + l < m
          · rw [Nat.mod_eq_of_lt hkl] at hv; omega
          · have : (k.val + l) % m = k.val + l - m := by
              conv_lhs => rw [show k.val + l = m + (k.val + l - m) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
        · dsimp only
          by_cases hkl : k.val + l < m
          · rw [Nat.mod_eq_of_lt hkl, show k.val + l + m - k.val = m + l by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hl.2]
          · have hmod : (k.val + l) % m = k.val + l - m := by
              conv_lhs => rw [show k.val + l = m + (k.val + l - m) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show k.val + l - m + m - k.val = l by omega, Nat.mod_eq_of_lt hl.2]
      · intro r hr
        dsimp only
        set l := (r.val + m - k.val) % m
        have hpow : omega m ^ r.val = omega m ^ k.val * omega m ^ l := by
          rw [← pow_add]
          have hmod : (k.val + l) % m = r.val := by
            by_cases hkr : k.val ≤ r.val
            · have hl : l = r.val - k.val := by
                change (r.val + m - k.val) % m = r.val - k.val
                conv_lhs => rw [show r.val + m - k.val = m + (r.val - k.val) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hl, Nat.add_sub_of_le hkr, Nat.mod_eq_of_lt r.isLt]
            · have hl : l = r.val + m - k.val := Nat.mod_eq_of_lt (by omega)
              rw [hl, show k.val + (r.val + m - k.val) = m + r.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
          have hdm := Nat.div_add_mod (k.val + l) m
          rw [hmod] at hdm
          rw [← hdm, pow_add, pow_mul, omega_pow_self (by omega), one_pow, one_mul]
        rw [hpow, ← mul_one_sub, mul_inv]
    rw [h1, hring, sum_inv_one_sub_omega_eq hm]
    simp only [w, EightNineGlobal.centeredRegularConfig, Fin.cases_succ, conj_omega_pow]
    push_cast; ring

/-- Stationarity of the mass-`n` (`n = m + 1`) centered regular `m`-gon with multiplier `m / 2`. -/
theorem centeredPolygonMassN_stationary {m : ℕ} (hm : 2 ≤ m) :
    Stationary (((m : ℝ) / 2 : ℝ) : ℂ) (centeredPolygonMassN m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let r : ℝ := Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) hm_pos)
  have hr_sq : r ^ 2 = ((m : ℝ) + 1) / (m : ℝ) := Real.sq_sqrt (div_nonneg (by linarith) hm_pos.le)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  intro i
  rw [force_eq_sum_erase]
  have hst := centeredRegularConfig_stationary hm i
  rw [force_eq_sum_erase] at hst
  have hsum : (∑ j ∈ Finset.univ.erase i, (centeredPolygonMassN m i - centeredPolygonMassN m j)⁻¹) =
      (r : ℂ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        (EightNineGlobal.centeredRegularConfig m i - EightNineGlobal.centeredRegularConfig m j)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [centeredPolygonMassN, scale, ← mul_sub, mul_inv]
    rfl
  rw [hsum, hst]
  simp only [centeredPolygonMassN, scale, map_mul, Complex.conj_ofReal]
  have hcoeff : (r : ℂ)⁻¹ * ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) = (((m : ℝ) / 2 : ℝ) : ℂ) * (r : ℂ) := by
    have hr_sqC : (r : ℂ) ^ 2 = ((m : ℂ) + 1) / (m : ℂ) := by
      rw [← Complex.ofReal_pow, hr_sq]; push_cast; rfl
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    push_cast
    field_simp [hrC]
    rw [hr_sqC]
    field_simp [hmC]
  rw [← mul_assoc, hcoeff]; ring

/-! #### Orthogonal Fourier Diagonalization of the Constrained Second Variation -/

/-- Exact bilinear intra-ring Fourier pairing on the unit `m`-gon:
    `∑_{j ≠ j'} (ω^{aj} - ω^{aj'}) (ω^{bj} - ω^{bj'}) / (ω^j - ω^{j'})²`. -/
private lemma ring_fourier_bilinear {m a b : ℕ} (hm : 2 ≤ m) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    (∑ j : Fin m, ∑ j' : Fin m,
      if j = j' then (0 : ℂ)
      else (omega m ^ (a * j.val) - omega m ^ (a * j'.val)) *
           (omega m ^ (b * j.val) - omega m ^ (b * j'.val)) /
           (omega m ^ j.val - omega m ^ j'.val) ^ 2) =
    if m ∣ (a + b + m - 2) then 2 * (m : ℂ) * fourierEigenvalue m a else 0 := by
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
      have hne_val : j'.val ≠ j.val := fun h => (Finset.mem_erase.mp hj').1 (Fin.ext h)
      refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0
      have hm0 : (j'.val + m - j.val) % m = 0 := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
      have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
      subst hq1; omega
    · intro x hx y hy hxy
      dsimp only at hxy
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
        have h2 : (y.val + m - j.val) % m = y.val + m - j.val := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (x.val + m - j.val) % m = x.val + m - j.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (y.val + m - j.val) % m = y.val - j.val := by
          conv_lhs => rw [show y.val + m - j.val = m + (y.val - j.val) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (x.val + m - j.val) % m = x.val + m - j.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (y.val + m - j.val) % m = y.val + m - j.val := Nat.mod_eq_of_lt (by omega)
        omega
    · intro l hl
      simp only [Finset.mem_Ico] at hl
      refine ⟨⟨(j.val + l) % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hv := congrArg Fin.val heq; dsimp only at hv
        by_cases hjl : j.val + l < m
        · rw [Nat.mod_eq_of_lt hjl] at hv; omega
        · have : (j.val + l) % m = j.val + l - m := by
            conv_lhs => rw [show j.val + l = m + (j.val + l - m) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      · dsimp only
        by_cases hjl : j.val + l < m
        · rw [Nat.mod_eq_of_lt hjl, show j.val + l + m - j.val = m + l by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hl.2]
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
              rw [hl, show j.val + (j'.val + m - j.val) = m + j'.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt j'.isLt]
          have hdm := Nat.div_add_mod (j.val + l) m
          rw [h1] at hdm
          rw [← hdm, pow_add, pow_mul, omega_pow_self (by omega), one_pow, one_mul]
        calc omega m ^ (k * j'.val) = (omega m ^ j'.val) ^ k := by rw [← pow_mul, mul_comm]
          _ = (omega m ^ (j.val + l)) ^ k := by rw [hcong]
          _ = omega m ^ (k * j.val + k * l) := by rw [← pow_mul, mul_comm, mul_add]
      have h1 : omega m ^ j'.val = omega m ^ j.val * omega m ^ l := by simpa using hpow_mod 1
      have hpow_m : omega m ^ ((a + b + m - 2) * j.val) * (omega m ^ j.val) ^ 2 =
          omega m ^ (a * j.val) * omega m ^ (b * j.val) := by
        rw [← pow_mul, ← pow_add, ← pow_add,
          show (a + b + m - 2) * j.val + j.val * 2 = m * j.val + (a * j.val + b * j.val) by
            have : a + b + m - 2 + 2 = m + a + b := by omega
            nlinarith,
          pow_add, pow_mul, omega_pow_self (by omega), one_pow, one_mul]
      have hne_w2 : (omega m ^ j.val) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (omega_ne_zero m))
      rw [hpow_mod a, hpow_mod b, h1]
      have hnum : (omega m ^ (a * j.val) - omega m ^ (a * j.val) * omega m ^ (a * l)) *
          (omega m ^ (b * j.val) - omega m ^ (b * j.val) * omega m ^ (b * l)) =
          omega m ^ (a * j.val) * omega m ^ (b * j.val) *
            ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l))) := by ring
      have hden : (omega m ^ j.val - omega m ^ j.val * omega m ^ l) ^ 2 =
          (omega m ^ j.val) ^ 2 * (1 - omega m ^ l) ^ 2 := by ring
      rw [hnum, hden, ← hpow_m]
      calc omega m ^ ((a + b + m - 2) * j.val) * (omega m ^ j.val) ^ 2 *
              ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l))) /
              ((omega m ^ j.val) ^ 2 * (1 - omega m ^ l) ^ 2)
          = (omega m ^ j.val) ^ 2 * (omega m ^ ((a + b + m - 2) * j.val) *
              ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)))) /
              ((omega m ^ j.val) ^ 2 * (1 - omega m ^ l) ^ 2) := by ring
        _ = omega m ^ ((a + b + m - 2) * j.val) *
              ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l))) / (1 - omega m ^ l) ^ 2 :=
            mul_div_mul_left _ _ hne_w2
        _ = omega m ^ ((a + b + m - 2) * j.val) *
              ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) :=
            mul_div_assoc _ _ _
  simp_rw [hshift]
  rw [Finset.sum_comm]
  have hfactor : (∑ l ∈ Finset.Ico 1 m, ∑ j : Fin m,
      omega m ^ ((a + b + m - 2) * j.val) *
        ((1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2)) =
      (∑ j : Fin m, (omega m ^ (a + b + m - 2)) ^ j.val) *
        (∑ l ∈ Finset.Ico 1 m,
          (1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) := by
    rw [Finset.sum_mul, Finset.sum_comm]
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
        have hml : omega m ^ (m * l) = 1 := by rw [pow_mul, omega_pow_self (by omega), one_pow]
        have hmql : omega m ^ (m * (q * l)) = 1 := by rw [pow_mul, omega_pow_self (by omega), one_pow]
        have h1 : omega m ^ (a * l + b * l + m * l) = omega m ^ (m * (q * l) + 2 * l) := by rw [heq]
        rw [pow_add, pow_add, hml, mul_one, pow_add, hmql, one_mul] at h1
        exact h1
      have hsplit : (∑ l ∈ Finset.Ico 1 m,
            (1 - omega m ^ (a * l)) * (1 - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) =
          fourierEigenvalue m a +
            ∑ l ∈ Finset.Ico 1 m, (omega m ^ (2 * l) - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2 := by
        unfold fourierEigenvalue
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← add_div]; congr 1; linear_combination hwb l
      have hrev : (∑ l ∈ Finset.Ico 1 m, (omega m ^ (2 * l) - omega m ^ (b * l)) / (1 - omega m ^ l) ^ 2) =
          fourierEigenvalue m a := by
        unfold fourierEigenvalue
        refine Finset.sum_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
        · intro l hl; dsimp only; simp only [Finset.mem_Ico] at hl ⊢; omega
        · intro x hx y hy h; dsimp only at h; simp only [Finset.mem_Ico] at hx hy; omega
        · intro l hl; refine ⟨m - l, ?_, ?_⟩
          · simp only [Finset.mem_Ico] at hl ⊢; omega
          · dsimp only; simp only [Finset.mem_Ico] at hl; omega
        · intro l hl
          dsimp only; simp only [Finset.mem_Ico] at hl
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
              have hne : omega m ^ (a * l) ≠ 0 := pow_ne_zero _ (omega_ne_zero m)
              apply mul_right_cancel₀ hne
              calc omega m ^ (a * (m - l)) * omega m ^ (2 * l) * omega m ^ (a * l)
                  = (omega m ^ (a * (m - l)) * omega m ^ (a * l)) * omega m ^ (2 * l) := by ring
                _ = omega m ^ (2 * l) := by rw [h1, one_mul]
                _ = omega m ^ (b * l) * omega m ^ (a * l) := by rw [← hwb l, mul_comm]
            linear_combination -hmul
          have hne_w : omega m ^ (2 * l) ≠ 0 := pow_ne_zero _ (omega_ne_zero m)
          have hne_d1 : (1 - omega m ^ l) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt hl.1 hl.2)))
          have hne_d2 : (1 - omega m ^ (m - l)) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (omega_pow_ne_one_of_pos_lt (by omega) (by omega))))
          rw [div_eq_div_iff hne_d1 hne_d2]
          apply mul_right_cancel₀ hne_w
          calc (omega m ^ (2 * l) - omega m ^ (b * l)) * (1 - omega m ^ (m - l)) ^ 2 * omega m ^ (2 * l)
              = (omega m ^ (2 * l) - omega m ^ (b * l)) * ((1 - omega m ^ (m - l)) ^ 2 * omega m ^ (2 * l)) := by ring
            _ = (omega m ^ (2 * l) - omega m ^ (b * l)) * (1 - omega m ^ l) ^ 2 := by rw [hden]
            _ = (1 - omega m ^ (a * (m - l))) * omega m ^ (2 * l) * (1 - omega m ^ l) ^ 2 := by rw [← hnum]
            _ = (1 - omega m ^ (a * (m - l))) * (1 - omega m ^ l) ^ 2 * omega m ^ (2 * l) := by ring
      rw [hsplit, hrev, two_mul]
    rw [hpair_sum]; ring
  · rw [sum_omega_pow_eq_zero (by omega) hdvd, zero_mul]

/-- Discrete Fourier coefficient `a_k = (1/m) ∑_j h(j+1) ω^{-k j}` on the ring of a
    centered `(m + 1)`-point perturbation `h`. -/
def ringFourierCoeff (m : ℕ) (h : Configuration (m + 1)) (k : ℕ) : ℂ :=
  (1 / (m : ℂ)) * ∑ j : Fin m, h j.succ * (omega m ^ (k * j.val))⁻¹

/-- Common-translation coordinate `t_0 = (h 0 + ∑_j h(j+1)) / (m + 1)`. -/
def translationCoord (m : ℕ) (h : Configuration (m + 1)) : ℂ :=
  (h 0 + (m : ℂ) * ringFourierCoeff m h 0) / ((m : ℂ) + 1)

/-- Zero-sum center-vs-ring shift coordinate `c = (a_0 - h 0) / (m + 1)`. -/
def centerShiftCoord (m : ℕ) (h : Configuration (m + 1)) : ℂ :=
  (ringFourierCoeff m h 0 - h 0) / ((m : ℂ) + 1)

/-- Fourier mode coefficient `D_k = 1 - (k - 2)(m - k) / 2` (`general_n_proof.md` §6). -/
def modeCoeffD (m k : ℕ) : ℝ :=
  1 - (((k : ℝ) - 2) * ((m : ℝ) - (k : ℝ))) / 2

private lemma sum_omega_pow_mul_inv {m k l : ℕ} (hm : 0 < m) (hk : k < m) (hl : l < m) :
    (∑ j : Fin m, omega m ^ (k * j.val) * (omega m ^ (l * j.val))⁻¹) =
      if k = l then (m : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    have h1 (j : Fin m) : omega m ^ (k * j.val) * (omega m ^ (k * j.val))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ (omega_ne_zero m))
    simp [h1]
  · rw [if_neg hkl]
    have hpow (j : Fin m) : omega m ^ (k * j.val) * (omega m ^ (l * j.val))⁻¹ =
        (omega m ^ ((k + m - l) % m)) ^ j.val := by
      have heq : (k + m - l) * j.val = (k + m - l) % m * j.val + m * ((k + m - l) / m * j.val) := by
        have hdm := Nat.div_add_mod (k + m - l) m
        nlinarith
      have h1 : omega m ^ ((k + m - l) * j.val) = (omega m ^ ((k + m - l) % m)) ^ j.val := by
        rw [heq, pow_add, pow_mul (omega m) m, omega_pow_self hm, one_pow, mul_one, ← pow_mul]
      rw [← h1]
      apply mul_right_cancel₀ (pow_ne_zero (l * j.val) (omega_ne_zero m))
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (omega_ne_zero m)), mul_one, ← pow_add,
        show (k + m - l) * j.val + l * j.val = m * j.val + k * j.val by
          have : k + m - l + l = m + k := by omega
          nlinarith,
        pow_add, pow_mul (omega m) m, omega_pow_self hm, one_pow, one_mul]
    simp_rw [hpow]
    refine sum_omega_pow_eq_zero hm ?_
    intro hd
    have hlt : (k + m - l) % m < m := Nat.mod_lt _ hm
    have hpos : 0 < (k + m - l) % m := by
      by_cases hkl' : l < k
      · have : (k + m - l) % m = k - l := by
          conv_lhs => rw [show k + m - l = m + (k - l) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (k + m - l) % m = k + m - l := Nat.mod_eq_of_lt (by omega)
        omega
    exact absurd (Nat.le_of_dvd hpos hd) (not_le.mpr hlt)

private lemma ring_fourier_inversion {m : ℕ} (hm : 1 ≤ m) (h : Configuration (m + 1)) (j : Fin m) :
    h j.succ = ∑ k ∈ Finset.range m, ringFourierCoeff m h k * omega m ^ (k * j.val) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hinner (r : Fin m) :
      (∑ k ∈ Finset.range m, h r.succ * ((omega m ^ (k * r.val))⁻¹ * omega m ^ (k * j.val))) =
        if r = j then (m : ℂ) * h j.succ else 0 := by
    have h1 : (∑ k ∈ Finset.range m, h r.succ * ((omega m ^ (k * r.val))⁻¹ * omega m ^ (k * j.val))) =
        h r.succ * ∑ k : Fin m, omega m ^ (j.val * k.val) * (omega m ^ (r.val * k.val))⁻¹ := by
      rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [mul_comm k.val j.val, mul_comm k.val r.val, mul_comm]
    rw [h1, sum_omega_pow_mul_inv (by omega) j.isLt r.isLt]
    by_cases hrj : r = j
    · subst hrj; simp [mul_comm]
    · have hne : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
      simp [hrj, hne]
  have hsum : (∑ r : Fin m, ∑ k ∈ Finset.range m,
      h r.succ * ((omega m ^ (k * r.val))⁻¹ * omega m ^ (k * j.val))) = (m : ℂ) * h j.succ := by
    have hcongr : (∑ r : Fin m, ∑ k ∈ Finset.range m,
        h r.succ * ((omega m ^ (k * r.val))⁻¹ * omega m ^ (k * j.val))) =
        ∑ r : Fin m, if r = j then (m : ℂ) * h j.succ else 0 :=
      Finset.sum_congr rfl fun r _ => hinner r
    rw [hcongr]
    simp
  have h2 : (∑ k ∈ Finset.range m, ∑ r : Fin m,
      h r.succ * ((omega m ^ (k * r.val))⁻¹ * omega m ^ (k * j.val))) = (m : ℂ) * h j.succ := by
    rw [Finset.sum_comm]; exact hsum
  calc h j.succ = (1 / (m : ℂ)) * ((m : ℂ) * h j.succ) := by field_simp [hmC]
    _ = (1 / (m : ℂ)) * ∑ k ∈ Finset.range m, ∑ r : Fin m,
          h r.succ * ((omega m ^ (k * r.val))⁻¹ * omega m ^ (k * j.val)) := by rw [← h2]
    _ = _ := by
      simp only [ringFourierCoeff, mul_assoc, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring

private lemma ring_parseval {m : ℕ} (hm : 1 ≤ m) (h : Configuration (m + 1)) :
    (∑ j : Fin m, Complex.normSq (h j.succ)) =
      (m : ℝ) * ∑ k ∈ Finset.range m, Complex.normSq (ringFourierCoeff m h k) := by
  have hcomplex : ((∑ j : Fin m, Complex.normSq (h j.succ) : ℝ) : ℂ) =
      ((m : ℝ) * ∑ k ∈ Finset.range m, Complex.normSq (ringFourierCoeff m h k) : ℝ) := by
    have hL : ((∑ j : Fin m, Complex.normSq (h j.succ) : ℝ) : ℂ) =
        ∑ j : Fin m, h j.succ * conj (h j.succ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => (Complex.mul_conj _).symm
    have hR : (((m : ℝ) * ∑ k ∈ Finset.range m, Complex.normSq (ringFourierCoeff m h k) : ℝ) : ℂ) =
        (m : ℂ) * ∑ k ∈ Finset.range m, ringFourierCoeff m h k * conj (ringFourierCoeff m h k) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => (Complex.mul_conj _).symm
    rw [hL, hR]
    have hexp (j : Fin m) : h j.succ * conj (h j.succ) =
        ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ringFourierCoeff m h k * conj (ringFourierCoeff m h l) *
            (omega m ^ (k * j.val) * (omega m ^ (l * j.val))⁻¹) := by
      conv_lhs => rw [ring_fourier_inversion hm h j]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, conj_omega_pow]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ k ∈ Finset.range m, ∑ j : Fin m, ∑ l ∈ Finset.range m,
        ringFourierCoeff m h k * conj (ringFourierCoeff m h l) *
          (omega m ^ (k * j.val) * (omega m ^ (l * j.val))⁻¹)) =
        ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ringFourierCoeff m h k * conj (ringFourierCoeff m h l) *
            (∑ j : Fin m, omega m ^ (k * j.val) * (omega m ^ (l * j.val))⁻¹) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [Finset.sum_eq_single k]
    · rw [sum_omega_pow_mul_inv (by omega) hk_lt hk_lt, if_pos rfl]; ring
    · intro l hl hlk
      have hl_lt : l < m := Finset.mem_range.mp hl
      rw [sum_omega_pow_mul_inv (by omega) hk_lt hl_lt, if_neg hlk.symm, mul_zero]
    · intro hmem; exact (hmem hk).elim
  exact_mod_cast hcomplex

/-- Exact decomposition of `mass h` into orthogonal coordinates `(t_0, c, a_1, ..., a_{m-1})`. -/
theorem centeredRegular_mass_fourier {m : ℕ} (hm : 1 ≤ m) (h : Configuration (m + 1)) :
    mass h =
      ((m : ℝ) + 1) * Complex.normSq (translationCoord m h) +
      (m : ℝ) * ((m : ℝ) + 1) * Complex.normSq (centerShiftCoord m h) +
      (m : ℝ) * ∑ k ∈ Finset.Ico 1 m, Complex.normSq (ringFourierCoeff m h k) := by
  let t0 := translationCoord m h
  let c := centerShiftCoord m h
  let a0 := ringFourierCoeff m h 0
  have hm1C : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
  have hh0 : h 0 = t0 - (m : ℂ) * c := by
    dsimp only [t0, c, translationCoord, centerShiftCoord, a0]
    field_simp [hm1C]; ring
  have ha0 : a0 = t0 + c := by
    dsimp only [t0, c, translationCoord, centerShiftCoord, a0]
    field_simp [hm1C]; ring
  have hsplit : (∑ k ∈ Finset.range m, Complex.normSq (ringFourierCoeff m h k)) =
      Complex.normSq a0 + ∑ k ∈ Finset.Ico 1 m, Complex.normSq (ringFourierCoeff m h k) := by
    have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
  have hquad : Complex.normSq (t0 - (m : ℂ) * c) + (m : ℝ) * Complex.normSq (t0 + c) =
      ((m : ℝ) + 1) * Complex.normSq t0 + (m : ℝ) * ((m : ℝ) + 1) * Complex.normSq c := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
    ring
  unfold mass
  rw [Fin.sum_univ_succ, ring_parseval hm h, hsplit, hh0, ha0]
  linarith [hquad]

/-- Exact complex quadratic form `pairSumC (fun i j => ((h i - h j) / (w i - w j)) ^ 2)` on
    `w = centeredRegularConfig m` (`m ≥ 3`) in Fourier coordinates `(c, a_1, ..., a_{m-1})`. -/
theorem centeredRegular_pairSum_fourier {m : ℕ} (hm : 3 ≤ m) (h : Configuration (m + 1)) :
    pairSumC (fun i j =>
        ((h i - h j) /
          (EightNineGlobal.centeredRegularConfig m i -
            EightNineGlobal.centeredRegularConfig m j)) ^ 2) =
      (m : ℂ) * (((m : ℂ) + 1) / 2) * ringFourierCoeff m h 1 ^ 2 +
      2 * (m : ℂ) * ((m : ℂ) + 1) * centerShiftCoord m h * ringFourierCoeff m h 2 +
      (m : ℂ) * ∑ k ∈ Finset.Ico 3 m,
        ((modeCoeffD m k : ℝ) : ℂ) * ringFourierCoeff m h k * ringFourierCoeff m h (m + 2 - k) := by
  let w := EightNineGlobal.centeredRegularConfig m
  let a := ringFourierCoeff m h
  let c := centerShiftCoord m h
  have hm1C : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
  have hdiff_center (r : Fin m) :
      h r.succ - h 0 = ((m : ℂ) + 1) * c + ∑ k ∈ Finset.Ico 1 m, a k * omega m ^ (k * r.val) := by
    rw [ring_fourier_inversion (by omega) h r]
    have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [zero_mul, pow_zero, mul_one]
    have hc_eq : a 0 - h 0 = ((m : ℂ) + 1) * c := by
      dsimp only [c, centerShiftCoord, a]; field_simp [hm1C]
    linear_combination hc_eq
  have hdiff_ring (r s : Fin m) :
      h r.succ - h s.succ = ∑ k ∈ Finset.Ico 1 m, a k * (omega m ^ (k * r.val) - omega m ^ (k * s.val)) := by
    rw [ring_fourier_inversion (by omega) h r, ring_fourier_inversion (by omega) h s]
    have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [zero_mul, pow_zero, mul_one, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Split pairSumC into center-to-ring + (1/2) * ring-to-ring
  have hpair_split :
      pairSumC (fun i j => ((h i - h j) / (w i - w j)) ^ 2) =
        (∑ r : Fin m, ((h r.succ - h 0) / omega m ^ r.val) ^ 2) +
        (1 / 2 : ℂ) * (∑ r : Fin m, ∑ s : Fin m,
          if r = s then (0 : ℂ)
          else ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2) := by
    unfold pairSumC
    rw [Fin.sum_univ_succ]
    have hcenter_part :
        (∑ j : Fin (m + 1), if (0 : Fin (m + 1)) < j then ((h 0 - h j) / (w 0 - w j)) ^ 2 else 0) =
          ∑ r : Fin m, ((h r.succ - h 0) / omega m ^ r.val) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.succ_pos, w,
        EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, zero_sub]
      refine Finset.sum_congr rfl fun r _ => by
        rw [show h 0 - h r.succ = -(h r.succ - h 0) by ring, neg_div_neg_eq]
    have hring_part :
        (∑ r : Fin m, ∑ j : Fin (m + 1), if r.succ < j then ((h r.succ - h j) / (w r.succ - w j)) ^ 2 else 0) =
          (1 / 2 : ℂ) * (∑ r : Fin m, ∑ s : Fin m,
            if r = s then (0 : ℂ)
            else ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2) := by
      have h1 : (∑ r : Fin m, ∑ j : Fin (m + 1),
          if r.succ < j then ((h r.succ - h j) / (w r.succ - w j)) ^ 2 else 0) =
          pairSumC (fun r s : Fin m => ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2) := by
        unfold pairSumC
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.sum_univ_succ]
        have hnot : ¬ (r.succ < 0) := Fin.not_lt_zero r.succ
        simp only [hnot, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff, w,
          EightNineGlobal.centeredRegularConfig, Fin.cases_succ]
      rw [h1]
      let G (r s : Fin m) : ℂ :=
        if r = s then 0 else ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2
      have hGsym (r s : Fin m) : G r s = G s r := by
        by_cases hrs : r = s
        · subst hrs; simp [G]
        · simp only [G, if_neg hrs, if_neg (Ne.symm hrs)]
          rw [show h s.succ - h r.succ = -(h r.succ - h s.succ) by ring,
            show omega m ^ s.val - omega m ^ r.val = -(omega m ^ r.val - omega m ^ s.val) by ring,
            neg_div_neg_eq]
      have htw := twice_pairSumC G hGsym
      have hdiag : (∑ r : Fin m, G r r) = 0 := by simp [G]
      rw [hdiag, sub_zero] at htw
      have hpeq : pairSumC (fun r s : Fin m => ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2) =
          pairSumC G := by
        unfold pairSumC
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hrs
        · simp [G, ne_of_lt hrs]
        · rfl
      rw [hpeq]
      linear_combination htw / 2
    rw [hcenter_part, hring_part]
  -- Evaluate center-to-ring sum
  have hcenter_eval :
      (∑ r : Fin m, ((h r.succ - h 0) / omega m ^ r.val) ^ 2) =
        (m : ℂ) * a 1 ^ 2 + 2 * (m : ℂ) * ((m : ℂ) + 1) * c * a 2 +
        (m : ℂ) * ∑ k ∈ Finset.Ico 3 m, a k * a (m + 2 - k) := by
    have hterm (r : Fin m) : ((h r.succ - h 0) / omega m ^ r.val) ^ 2 =
        (((m : ℂ) + 1) * c) ^ 2 * (omega m ^ (m - 2)) ^ r.val +
        2 * (((m : ℂ) + 1) * c) * (∑ k ∈ Finset.Ico 1 m, a k * (omega m ^ (k + m - 2)) ^ r.val) +
        ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m,
          a k * a l * (omega m ^ (k + l + m - 2)) ^ r.val := by
      rw [hdiff_center r, div_pow, add_sq]
      have hinv2 : ((omega m ^ r.val) ^ 2)⁻¹ = (omega m ^ (m - 2)) ^ r.val := by
        symm
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_mul, ← pow_mul, ← pow_add,
          show r.val * 2 + (m - 2) * r.val = m * r.val by
            have : 2 + (m - 2) = m := by omega
            nlinarith,
          pow_mul, omega_pow_self (by omega), one_pow]
      have hmul_inv (s : ℕ) (hs : 2 ≤ s + m) :
          omega m ^ (s * r.val) * ((omega m ^ r.val) ^ 2)⁻¹ = (omega m ^ (s + m - 2)) ^ r.val := by
        rw [hinv2, ← pow_mul, ← pow_add,
          show s * r.val + (m - 2) * r.val = (s + m - 2) * r.val by
            have : s + (m - 2) = s + m - 2 := by omega
            nlinarith,
          pow_mul]
      rw [div_eq_mul_inv, add_mul, add_mul]
      congr 1
      · congr 1
        · rw [hinv2]
        · rw [mul_assoc (2 * (((m : ℂ) + 1) * c)), Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, hmul_inv k (by omega)]
      · rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hkl : a k * omega m ^ (k * r.val) * (a l * omega m ^ (l * r.val)) * ((omega m ^ r.val) ^ 2)⁻¹ =
            a k * a l * (omega m ^ ((k + l) * r.val) * ((omega m ^ r.val) ^ 2)⁻¹) := by
          rw [add_mul, pow_add]; ring
        rw [hkl, hmul_inv (k + l) (by omega)]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hp1 : (∑ r : Fin m, (((m : ℂ) + 1) * c) ^ 2 * (omega m ^ (m - 2)) ^ r.val) = 0 := by
      rw [← Finset.mul_sum, sum_omega_pow_eq_zero (by omega) (by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega), mul_zero]
    have hp2 : (∑ r : Fin m, 2 * (((m : ℂ) + 1) * c) * ∑ k ∈ Finset.Ico 1 m, a k * (omega m ^ (k + m - 2)) ^ r.val) =
        2 * (m : ℂ) * ((m : ℂ) + 1) * c * a 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.sum_eq_single 2]
      · rw [← Finset.mul_sum]
        have h1 : omega m ^ (2 + m - 2) = 1 := by
          rw [show 2 + m - 2 = m by omega, omega_pow_self (by omega)]
        simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      · intro k hk hk2
        simp only [Finset.mem_Ico] at hk
        rw [← Finset.mul_sum, sum_omega_pow_eq_zero (by omega) ?_, mul_zero]
        intro hd
        obtain ⟨q, hq⟩ := hd
        have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
        subst hq1; omega
      · intro h2; exact (h2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
    have hp3 : (∑ r : Fin m, ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m,
        a k * a l * (omega m ^ (k + l + m - 2)) ^ r.val) =
        (m : ℂ) * a 1 ^ 2 + (m : ℂ) * ∑ k ∈ Finset.Ico 3 m, a k * a (m + 2 - k) := by
      rw [Finset.sum_comm]
      have hinner (k : ℕ) (hk : k ∈ Finset.Ico 1 m) :
          (∑ r : Fin m, ∑ l ∈ Finset.Ico 1 m, a k * a l * (omega m ^ (k + l + m - 2)) ^ r.val) =
            if k = 1 then (m : ℂ) * a 1 ^ 2
            else if k = 2 then 0
            else (m : ℂ) * (a k * a (m + 2 - k)) := by
        simp only [Finset.mem_Ico] at hk
        rw [Finset.sum_comm]
        split_ifs with hk1 hk2
        · subst hk1
          rw [Finset.sum_eq_single 1]
          · rw [← Finset.mul_sum]
            have h1 : omega m ^ (1 + 1 + m - 2) = 1 := by
              rw [show 1 + 1 + m - 2 = m by omega, omega_pow_self (by omega)]
            simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            ring
          · intro l hl hl1
            simp only [Finset.mem_Ico] at hl
            rw [← Finset.mul_sum, sum_omega_pow_eq_zero (by omega) ?_, mul_zero]
            intro hd; obtain ⟨q, hq⟩ := hd
            have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
            subst hq1; omega
          · intro h1; exact (h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim
        · subst hk2
          refine Finset.sum_eq_zero fun l hl => ?_
          simp only [Finset.mem_Ico] at hl
          rw [← Finset.mul_sum, sum_omega_pow_eq_zero (by omega) ?_, mul_zero]
          intro hd; obtain ⟨q, hq⟩ := hd
          have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
          subst hq1; omega
        · rw [Finset.sum_eq_single (m + 2 - k)]
          · rw [← Finset.mul_sum]
            have h1 : omega m ^ (k + (m + 2 - k) + m - 2) = 1 := by
              rw [show k + (m + 2 - k) + m - 2 = m * 2 by omega, pow_mul,
                omega_pow_self (by omega), one_pow]
            simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            ring
          · intro l hl hlk
            simp only [Finset.mem_Ico] at hl
            rw [← Finset.mul_sum, sum_omega_pow_eq_zero (by omega) ?_, mul_zero]
            intro hd; obtain ⟨q, hq⟩ := hd
            rcases mul_eq_one_or_two_of_lt (by omega) (by omega) hq with rfl | rfl <;> omega
          · intro hm2; exact (hm2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
      rw [Finset.sum_congr rfl hinner]
      have hsplit : Finset.Ico 1 m = insert 1 (insert 2 (Finset.Ico 3 m)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, zero_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hp1, zero_add, hp2, hp3]; ring
  -- Evaluate ring-to-ring sum using ring_fourier_bilinear
  have hring_eval :
      (1 / 2 : ℂ) * (∑ r : Fin m, ∑ s : Fin m,
        if r = s then (0 : ℂ)
        else ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2) =
      (m : ℂ) * (((m : ℂ) - 1) / 2) * a 1 ^ 2 +
      (m : ℂ) * ∑ k ∈ Finset.Ico 3 m,
        (((k : ℂ) - 2) * ((k : ℂ) - (m : ℂ)) / 2) * a k * a (m + 2 - k) := by
    have hexp (r s : Fin m) :
        (if r = s then (0 : ℂ)
          else ((h r.succ - h s.succ) / (omega m ^ r.val - omega m ^ s.val)) ^ 2) =
        ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m,
          a k * a l * (if r = s then (0 : ℂ)
            else (omega m ^ (k * r.val) - omega m ^ (k * s.val)) *
                 (omega m ^ (l * r.val) - omega m ^ (l * s.val)) /
                 (omega m ^ r.val - omega m ^ s.val) ^ 2) := by
      by_cases hrs : r = s
      · simp [hrs]
      · rw [if_neg hrs, hdiff_ring r s, div_pow, sq (∑ _ ∈ _, _), Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => by rw [if_neg hrs]; ring
    simp_rw [hexp]
    have hcomm :
        (∑ r : Fin m, ∑ s : Fin m, ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m,
          a k * a l * (if r = s then (0 : ℂ)
            else (omega m ^ (k * r.val) - omega m ^ (k * s.val)) *
                 (omega m ^ (l * r.val) - omega m ^ (l * s.val)) /
                 (omega m ^ r.val - omega m ^ s.val) ^ 2)) =
        ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m,
          a k * a l * (if m ∣ (k + l + m - 2) then 2 * (m : ℂ) * fourierEigenvalue m k else 0) := by
      rw [Finset.sum_comm]
      have h1 : (∑ s : Fin m, ∑ r : Fin m, ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m,
          a k * a l * (if r = s then (0 : ℂ)
            else (omega m ^ (k * r.val) - omega m ^ (k * s.val)) *
                 (omega m ^ (l * r.val) - omega m ^ (l * s.val)) /
                 (omega m ^ r.val - omega m ^ s.val) ^ 2)) =
          ∑ k ∈ Finset.Ico 1 m, ∑ l ∈ Finset.Ico 1 m, ∑ r : Fin m, ∑ s : Fin m,
            a k * a l * (if r = s then (0 : ℂ)
              else (omega m ^ (k * r.val) - omega m ^ (k * s.val)) *
                   (omega m ^ (l * r.val) - omega m ^ (l * s.val)) /
                   (omega m ^ r.val - omega m ^ s.val) ^ 2) := by
        rw [Finset.sum_comm]
        trans (∑ r : Fin m, ∑ k ∈ Finset.Ico 1 m, ∑ s : Fin m, ∑ l ∈ Finset.Ico 1 m,
          a k * a l * (if r = s then (0 : ℂ)
            else (omega m ^ (k * r.val) - omega m ^ (k * s.val)) *
                 (omega m ^ (l * r.val) - omega m ^ (l * s.val)) /
                 (omega m ^ r.val - omega m ^ s.val) ^ 2))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        trans (∑ r : Fin m, ∑ l ∈ Finset.Ico 1 m, ∑ s : Fin m,
          a k * a l * (if r = s then (0 : ℂ)
            else (omega m ^ (k * r.val) - omega m ^ (k * s.val)) *
                 (omega m ^ (l * r.val) - omega m ^ (l * s.val)) /
                 (omega m ^ r.val - omega m ^ s.val) ^ 2))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.mem_Ico] at hk
      simp_rw [← Finset.mul_sum]
      rw [ring_fourier_bilinear (by omega) hk.1 (by omega)]
    rw [hcomm]
    have hinner (k : ℕ) (hk : k ∈ Finset.Ico 1 m) :
        (∑ l ∈ Finset.Ico 1 m,
          a k * a l * (if m ∣ (k + l + m - 2) then 2 * (m : ℂ) * fourierEigenvalue m k else 0)) =
        if k = 1 then 2 * (m : ℂ) * (((m : ℂ) - 1) / 2) * a 1 ^ 2
        else if k = 2 then 0
        else 2 * (m : ℂ) * ((((k : ℂ) - 2) * ((k : ℂ) - (m : ℂ)) / 2) * a k * a (m + 2 - k)) := by
      simp only [Finset.mem_Ico] at hk
      have hfe := fourierEigenvalue_eq (m := m) (k := k) (by omega) hk.1 (by omega)
      split_ifs with hk1 hk2
      · subst hk1
        rw [Finset.sum_eq_single 1]
        · have hd : m ∣ (1 + 1 + m - 2) := by rw [show 1 + 1 + m - 2 = m by omega]
          rw [if_pos hd, hfe]; push_cast; ring
        · intro l hl hl1
          simp only [Finset.mem_Ico] at hl
          rw [if_neg ?_, mul_zero]
          intro hd; obtain ⟨q, hq⟩ := hd
          have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
          subst hq1; omega
        · intro h1; exact (h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim
      · subst hk2
        refine Finset.sum_eq_zero fun l hl => ?_
        simp only [Finset.mem_Ico] at hl
        rw [if_neg ?_, mul_zero]
        intro hd; obtain ⟨q, hq⟩ := hd
        have hq1 : q = 1 := mul_eq_one_of_lt (by omega) (by omega) hq
        subst hq1; omega
      · rw [Finset.sum_eq_single (m + 2 - k)]
        · have hd : m ∣ (k + (m + 2 - k) + m - 2) := ⟨2, by omega⟩
          rw [if_pos hd, hfe]; ring
        · intro l hl hlk
          simp only [Finset.mem_Ico] at hl
          rw [if_neg ?_, mul_zero]
          intro hd; obtain ⟨q, hq⟩ := hd
          rcases mul_eq_one_or_two_of_lt (by omega) (by omega) hq with rfl | rfl <;> omega
        · intro hm2; exact (hm2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.Ico 1 m = insert 1 (insert 2 (Finset.Ico 3 m)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, zero_add]
    have hrest : (∑ k ∈ Finset.Ico 3 m,
        if k = 1 then 2 * (m : ℂ) * (((m : ℂ) - 1) / 2) * a 1 ^ 2
        else if k = 2 then 0
        else 2 * (m : ℂ) * ((((k : ℂ) - 2) * ((k : ℂ) - (m : ℂ)) / 2) * a k * a (m + 2 - k))) =
        2 * (m : ℂ) * ∑ k ∈ Finset.Ico 3 m,
          ((((k : ℂ) - 2) * ((k : ℂ) - (m : ℂ)) / 2) * a k * a (m + 2 - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hrest]; ring
  rw [hpair_split, hcenter_eval, hring_eval]
  have hsum_D : (m : ℂ) * (∑ k ∈ Finset.Ico 3 m, a k * a (m + 2 - k)) +
      (m : ℂ) * (∑ k ∈ Finset.Ico 3 m, (((k : ℂ) - 2) * ((k : ℂ) - (m : ℂ)) / 2) * a k * a (m + 2 - k)) =
      (m : ℂ) * ∑ k ∈ Finset.Ico 3 m, ((modeCoeffD m k : ℝ) : ℂ) * a k * a (m + 2 - k) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold modeCoeffD; push_cast; ring
  linear_combination hsum_D

/-- **Complete Orthogonal Diagonalization of the Constrained Second Variation**
    (`general_n_proof.md` §6): for ALL `m ≥ 3` and ALL perturbations `h : Configuration (m + 1)`
    on `w = centeredRegularConfig m` (with `κ = (m + 1) / 2`),
    `κ * mass h + Re(pairSum d_ij^2)` decomposes explicitly into non-negative orthogonal blocks
    (`t_0`, `Re a_1`, coupled sum-of-squares `(c, a_2)`) plus the paired `3 ≤ k ≤ m - 1` modes. -/
theorem centeredRegular_hessian_diagonalization {m : ℕ} (hm : 3 ≤ m) (h : Configuration (m + 1)) :
    (((m : ℝ) + 1) / 2) * mass h +
        pairSum (fun i j =>
          (((h i - h j) /
            (EightNineGlobal.centeredRegularConfig m i -
              EightNineGlobal.centeredRegularConfig m j)) ^ 2).re) =
      (((m : ℝ) + 1) ^ 2 / 2) * Complex.normSq (translationCoord m h) +
      (m : ℝ) * ((m : ℝ) + 1) * (ringFourierCoeff m h 1).re ^ 2 +
      ((m : ℝ) * ((m : ℝ) + 1) / 2) *
        (Complex.normSq (ringFourierCoeff m h 2 + 2 * conj (centerShiftCoord m h)) +
          ((m : ℝ) - 3) * Complex.normSq (centerShiftCoord m h)) +
      (m : ℝ) * ∑ k ∈ Finset.Ico 3 m,
        ((((m : ℝ) + 1) / 2) * Complex.normSq (ringFourierCoeff m h k) +
          modeCoeffD m k * (ringFourierCoeff m h k * ringFourierCoeff m h (m + 2 - k)).re) := by
  let a := ringFourierCoeff m h
  let c := centerShiftCoord m h
  let t0 := translationCoord m h
  have hps_re :
      pairSum (fun i j =>
          (((h i - h j) /
            (EightNineGlobal.centeredRegularConfig m i -
              EightNineGlobal.centeredRegularConfig m j)) ^ 2).re) =
        (pairSumC (fun i j =>
          ((h i - h j) /
            (EightNineGlobal.centeredRegularConfig m i -
              EightNineGlobal.centeredRegularConfig m j)) ^ 2)).re :=
    (pairSumC_re _).symm
  rw [hps_re, centeredRegular_pairSum_fourier hm h, centeredRegular_mass_fourier (by omega) h]
  have hsplit_Ico : (∑ k ∈ Finset.Ico 1 m, Complex.normSq (a k)) =
      Complex.normSq (a 1) + Complex.normSq (a 2) + ∑ k ∈ Finset.Ico 3 m, Complex.normSq (a k) := by
    have hset : Finset.Ico 1 m = insert 1 (insert 2 (Finset.Ico 3 m)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have hre_rhs :
      ((m : ℂ) * (((m : ℂ) + 1) / 2) * a 1 ^ 2 +
        2 * (m : ℂ) * ((m : ℂ) + 1) * c * a 2 +
        (m : ℂ) * ∑ k ∈ Finset.Ico 3 m, ((modeCoeffD m k : ℝ) : ℂ) * a k * a (m + 2 - k)).re =
      (m : ℝ) * (((m : ℝ) + 1) / 2) * (a 1 ^ 2).re +
      2 * (m : ℝ) * ((m : ℝ) + 1) * (c * a 2).re +
      (m : ℝ) * ∑ k ∈ Finset.Ico 3 m, modeCoeffD m k * (a k * a (m + 2 - k)).re := by
    have hre_real (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
      simp [Complex.mul_re]
    rw [Complex.add_re, Complex.add_re]
    congr 1
    · congr 1
      · have : (m : ℂ) * (((m : ℂ) + 1) / 2) * a 1 ^ 2 =
            (((m : ℝ) * (((m : ℝ) + 1) / 2) : ℝ) : ℂ) * a 1 ^ 2 := by push_cast; ring
        rw [this, hre_real]
      · have : 2 * (m : ℂ) * ((m : ℂ) + 1) * c * a 2 =
            (((2 * (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ)) * (c * a 2) := by push_cast; ring
        rw [this, hre_real]
    · have : (m : ℂ) * ∑ k ∈ Finset.Ico 3 m, ((modeCoeffD m k : ℝ) : ℂ) * a k * a (m + 2 - k) =
          (((m : ℝ) : ℂ)) * ∑ k ∈ Finset.Ico 3 m, ((modeCoeffD m k : ℝ) : ℂ) * (a k * a (m + 2 - k)) := by
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hre_real, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => hre_real _ _
  have ha1_id : Complex.normSq (a 1) + (a 1 ^ 2).re = 2 * (a 1).re ^ 2 := by
    simp only [Complex.normSq_apply, sq, Complex.mul_re]; ring
  have ha2c_id : Complex.normSq (a 2 + 2 * conj c) =
      Complex.normSq (a 2) + 4 * (c * a 2).re + 4 * Complex.normSq c := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre_rhs]
  change (((m : ℝ) + 1) / 2) *
      (((m : ℝ) + 1) * Complex.normSq t0 + (m : ℝ) * ((m : ℝ) + 1) * Complex.normSq c +
        (m : ℝ) * ∑ k ∈ Finset.Ico 1 m, Complex.normSq (a k)) + _ = _
  rw [hsplit_Ico, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (m : ℝ) * (((m : ℝ) + 1) / 2) * ha1_id -
    ((m : ℝ) * ((m : ℝ) + 1) / 2) * ha2c_id

/-- **Strict Negative Definiteness Modulo Rotation for ALL `n ∈ {5, 6, 7, 8, 9}` (`4 ≤ m ≤ 8`)**
    (`general_n_proof.md` §6):
    On the mass-`n` centered regular `m`-gon `z* = centeredPolygonMassN m` (`λ = m / 2`), for EVERY
    perturbation `h : Configuration (m + 1)`:
    1. `0 ≤ (m / 2) * mass h + pairSum (fun i j => (((h i - h j) / (z* i - z* j)) ^ 2).re)`
       (equivalently, the constrained second variation `-Re(h^T B h) - λ ‖h‖² ≤ 0`), AND
    2. Equality holds **if and only if** `h` is a pure infinitesimal rotation `scale (θ * I) z*`. -/
theorem centeredRegular_hessian_negDef_five_to_nine {m : ℕ} (hm4 : 4 ≤ m) (hm8 : m ≤ 8)
    (h : Configuration (m + 1)) :
    0 ≤ ((m : ℝ) / 2) * mass h +
          pairSum (fun i j =>
            (((h i - h j) /
              (centeredPolygonMassN m i - centeredPolygonMassN m j)) ^ 2).re) ∧
    (((m : ℝ) / 2) * mass h +
          pairSum (fun i j =>
            (((h i - h j) /
              (centeredPolygonMassN m i - centeredPolygonMassN m j)) ^ 2).re) = 0 ↔
        ∃ θ : ℝ, h = scale ((θ : ℂ) * Complex.I) (centeredPolygonMassN m)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let r : ℝ := Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) hm_pos)
  have hr_sq : r ^ 2 = ((m : ℝ) + 1) / (m : ℝ) := Real.sq_sqrt (div_nonneg (by linarith) hm_pos.le)
  let w := EightNineGlobal.centeredRegularConfig m
  let v : Configuration (m + 1) := scale ((r⁻¹ : ℝ) : ℂ) h
  have hv_mass : mass v = r⁻¹ ^ 2 * mass h := by
    rw [mass_scale, Complex.normSq_ofReal, ← sq]
  have hscale_eq :
      ((m : ℝ) / 2) * mass h +
        pairSum (fun i j => (((h i - h j) / (centeredPolygonMassN m i - centeredPolygonMassN m j)) ^ 2).re) =
      (((m : ℝ) + 1) / 2) * mass v +
        pairSum (fun i j => (((v i - v j) / (w i - w j)) ^ 2).re) := by
    have h1 : (((m : ℝ) + 1) / 2) * mass v = ((m : ℝ) / 2) * mass h := by
      rw [hv_mass, inv_pow, hr_sq]
      field_simp [hm_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
    have h2 : pairSum (fun i j => (((v i - v j) / (w i - w j)) ^ 2).re) =
        pairSum (fun i j => (((h i - h j) / (centeredPolygonMassN m i - centeredPolygonMassN m j)) ^ 2).re) := by
      unfold pairSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · have hq : (v i - v j) / (w i - w j) =
            (h i - h j) / (centeredPolygonMassN m i - centeredPolygonMassN m j) := by
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          simp only [v, centeredPolygonMassN, scale, ← mul_sub, Complex.ofReal_inv]
          change (r : ℂ)⁻¹ * (h i - h j) / (w i - w j) = (h i - h j) / ((r : ℂ) * (w i - w j))
          field_simp [hrC]
        dsimp only
        rw [hq]
      · rfl
    rw [h1, h2]
  rw [hscale_eq, centeredRegular_hessian_diagonalization (by omega) v]
  let a := ringFourierCoeff m v
  let c := centerShiftCoord m v
  let t0 := translationCoord m v
  -- Show each mode in 3 ≤ k < m has strictly positive margin (m+1)/2 - |D_k| > 0
  have hD_gap (k : ℕ) (hk : k ∈ Finset.Ico 3 m) : |modeCoeffD m k| < ((m : ℝ) + 1) / 2 := by
    simp only [Finset.mem_Ico] at hk
    unfold modeCoeffD
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkm : (k : ℝ) ≤ (m : ℝ) - 1 := by
      have : k + 1 ≤ m := hk.2
      have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have hm8R : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
    have hquad_le : 4 * ((k : ℝ) - 2) * ((m : ℝ) - (k : ℝ)) ≤ ((m : ℝ) - 2) ^ 2 := by
      nlinarith [sq_nonneg (2 * (k : ℝ) - (m : ℝ) - 2)]
    have hquad_ge : (1 : ℝ) ≤ ((k : ℝ) - 2) * ((m : ℝ) - (k : ℝ)) := by nlinarith
    have hm_neg : (m : ℝ) ^ 2 - 8 * (m : ℝ) - 8 < 0 := by nlinarith
    rw [abs_lt]
    constructor <;> nlinarith
  -- Pair mode sum lower bound: ∑_{k=3}^{m-1} ((m+1)/2 |a_k|^2 + D_k Re(a_k a_{m+2-k})) ≥ ∑ ((m+1)/2 - |D_k|) |a_k|^2
  have hmodes_lb :
      (∑ k ∈ Finset.Ico 3 m, (((m : ℝ) + 1) / 2 - |modeCoeffD m k|) * Complex.normSq (a k)) ≤
      ∑ k ∈ Finset.Ico 3 m,
        ((((m : ℝ) + 1) / 2) * Complex.normSq (a k) + modeCoeffD m k * (a k * a (m + 2 - k)).re) := by
    have hre_bound (k : ℕ) :
        -(|modeCoeffD m k| * (Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2) ≤
          modeCoeffD m k * (a k * a (m + 2 - k)).re := by
      have hcs : |(a k * a (m + 2 - k)).re| ≤ (Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2 := by
        calc |(a k * a (m + 2 - k)).re| ≤ ‖a k * a (m + 2 - k)‖ := Complex.abs_re_le_norm _
          _ = ‖a k‖ * ‖a (m + 2 - k)‖ := norm_mul _ _
          _ ≤ (‖a k‖ ^ 2 + ‖a (m + 2 - k)‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a k‖ - ‖a (m + 2 - k)‖)]
          _ = (Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2 := by
            rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have habs : |modeCoeffD m k * (a k * a (m + 2 - k)).re| ≤
          |modeCoeffD m k| * ((Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      have hneg := (abs_le.mp habs).1
      linarith
    have hsym_sum :
        (∑ k ∈ Finset.Ico 3 m, |modeCoeffD m k| * Complex.normSq (a (m + 2 - k))) =
        ∑ k ∈ Finset.Ico 3 m, |modeCoeffD m k| * Complex.normSq (a k) := by
      refine Finset.sum_bij (fun k _ => m + 2 - k) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro x hx y hy hxy; dsimp only at hxy; simp only [Finset.mem_Ico] at hx hy; omega
      · intro k hk; refine ⟨m + 2 - k, ?_, ?_⟩
        · simp only [Finset.mem_Ico] at hk ⊢; omega
        · dsimp only; simp only [Finset.mem_Ico] at hk; omega
      · intro k hk
        dsimp only; simp only [Finset.mem_Ico] at hk
        congr 1; unfold modeCoeffD
        have hcast : ((m + 2 - k : ℕ) : ℝ) = (m : ℝ) + 2 - (k : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
        rw [hcast]; congr 1; ring
    have h1 : (∑ k ∈ Finset.Ico 3 m, -(|modeCoeffD m k| * (Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2)) ≤
        ∑ k ∈ Finset.Ico 3 m, modeCoeffD m k * (a k * a (m + 2 - k)).re :=
      Finset.sum_le_sum fun k _ => hre_bound k
    have h2 : (∑ k ∈ Finset.Ico 3 m, -(|modeCoeffD m k| * (Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2)) =
        -(∑ k ∈ Finset.Ico 3 m, |modeCoeffD m k| * Complex.normSq (a k)) := by
      have ha : (∑ k ∈ Finset.Ico 3 m, |modeCoeffD m k| * (Complex.normSq (a k) + Complex.normSq (a (m + 2 - k))) / 2) =
          ((∑ k ∈ Finset.Ico 3 m, |modeCoeffD m k| * Complex.normSq (a k)) +
            ∑ k ∈ Finset.Ico 3 m, |modeCoeffD m k| * Complex.normSq (a (m + 2 - k))) / 2 := by
        rw [← Finset.sum_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_neg_distrib, ha, hsym_sum]; ring
    rw [h2] at h1
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  have hmodes_nn : 0 ≤ ∑ k ∈ Finset.Ico 3 m, (((m : ℝ) + 1) / 2 - |modeCoeffD m k|) * Complex.normSq (a k) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (by linarith [hD_gap k hk]) (Complex.normSq_nonneg _)
  have hterm1_nn : 0 ≤ (((m : ℝ) + 1) ^ 2 / 2) * Complex.normSq t0 :=
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  have hterm2_nn : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) * (a 1).re ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hterm3_nn : 0 ≤ ((m : ℝ) * ((m : ℝ) + 1) / 2) *
      (Complex.normSq (a 2 + 2 * conj c) + ((m : ℝ) - 3) * Complex.normSq c) :=
    mul_nonneg (by positivity) (add_nonneg (Complex.normSq_nonneg _) (mul_nonneg hm3_pos.le (Complex.normSq_nonneg _)))
  have hterm4_nn : 0 ≤ (m : ℝ) * ∑ k ∈ Finset.Ico 3 m,
      ((((m : ℝ) + 1) / 2) * Complex.normSq (a k) + modeCoeffD m k * (a k * a (m + 2 - k)).re) :=
    mul_nonneg hm_pos.le (hmodes_nn.trans hmodes_lb)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hzero
    -- Every block must vanish individually
    have hT1_0 : (((m : ℝ) + 1) ^ 2 / 2) * Complex.normSq t0 = 0 := by linarith
    have hT2_0 : (m : ℝ) * ((m : ℝ) + 1) * (a 1).re ^ 2 = 0 := by linarith
    have hT3_0 : ((m : ℝ) * ((m : ℝ) + 1) / 2) *
        (Complex.normSq (a 2 + 2 * conj c) + ((m : ℝ) - 3) * Complex.normSq c) = 0 := by linarith
    have hT4_0 : (m : ℝ) * ∑ k ∈ Finset.Ico 3 m,
        ((((m : ℝ) + 1) / 2) * Complex.normSq (a k) + modeCoeffD m k * (a k * a (m + 2 - k)).re) = 0 := by linarith
    have ht0_0 : t0 = 0 := by
      have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 / 2 := by positivity
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hT1_0).resolve_left hpos.ne')
    have ha1_re : (a 1).re = 0 := by
      have hpos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hT2_0).resolve_left hpos.ne')
    have h3_inner : Complex.normSq (a 2 + 2 * conj c) + ((m : ℝ) - 3) * Complex.normSq c = 0 := by
      have hpos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) / 2 := by positivity
      exact (mul_eq_zero.mp hT3_0).resolve_left hpos.ne'
    have hc_0 : c = 0 := by
      have hsq : ((m : ℝ) - 3) * Complex.normSq c = 0 := by
        linarith [Complex.normSq_nonneg (a 2 + 2 * conj c), mul_nonneg hm3_pos.le (Complex.normSq_nonneg c)]
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hm3_pos.ne')
    have ha2_0 : a 2 = 0 := by
      have hsq : Complex.normSq (a 2 + 2 * conj c) = 0 := by
        linarith [Complex.normSq_nonneg (a 2 + 2 * conj c), mul_nonneg hm3_pos.le (Complex.normSq_nonneg c)]
      have hsum0 := Complex.normSq_eq_zero.mp hsq
      rw [hc_0, map_zero, mul_zero, add_zero] at hsum0
      exact hsum0
    have hak_0 : ∀ k ∈ Finset.Ico 3 m, a k = 0 := by
      have hsum_real : (∑ k ∈ Finset.Ico 3 m,
          ((((m : ℝ) + 1) / 2) * Complex.normSq (a k) + modeCoeffD m k * (a k * a (m + 2 - k)).re)) = 0 :=
        (mul_eq_zero.mp hT4_0).resolve_left hm_pos.ne'
      have hsum0 : (∑ k ∈ Finset.Ico 3 m, (((m : ℝ) + 1) / 2 - |modeCoeffD m k|) * Complex.normSq (a k)) = 0 := by
        linarith [hmodes_lb, hmodes_nn]
      intro k hk
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
        mul_nonneg (by linarith [hD_gap j hj]) (Complex.normSq_nonneg _))).mp hsum0 k hk
      have hpos : 0 < ((m : ℝ) + 1) / 2 - |modeCoeffD m k| := by linarith [hD_gap k hk]
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hpos.ne')
    have ha0_0 : a 0 = 0 := by
      have hm1C : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
      have h1 : a 0 = t0 + c := by
        dsimp only [t0, c, translationCoord, centerShiftCoord, a]; field_simp [hm1C]; ring
      rw [h1, ht0_0, hc_0, add_zero]
    have hv0_0 : v 0 = 0 := by
      have hm1C : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
      have h1 : v 0 = t0 - (m : ℂ) * c := by
        dsimp only [t0, c, translationCoord, centerShiftCoord, a]; field_simp [hm1C]; ring
      rw [h1, ht0_0, hc_0, mul_zero, sub_zero]
    -- Therefore v = ((a 1).im * I) • w, hence h = ((a 1).im * I) • centeredPolygonMassN m
    refine ⟨(a 1).im, ?_⟩
    ext i
    have ha1_eq : a 1 = ((a 1).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ha1_re]
    have hv_eq (i : Fin (m + 1)) : v i = (((a 1).im : ℂ) * Complex.I) * w i := by
      refine Fin.cases (motive := fun i => v i = (((a 1).im : ℂ) * Complex.I) * w i) ?_ ?_ i
      · simp [hv0_0, w, EightNineGlobal.centeredRegularConfig]
      · intro j
        rw [ring_fourier_inversion (by omega) v j]
        have hsplit : Finset.range m = insert 0 (insert 1 (insert 2 (Finset.Ico 3 m))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest : (∑ k ∈ Finset.Ico 3 m, a k * omega m ^ (k * j.val)) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hak_0 k hk, zero_mul]
        change a 0 * _ + (a 1 * _ + (a 2 * _ + ∑ k ∈ Finset.Ico 3 m, a k * omega m ^ (k * j.val))) = _
        rw [ha0_0, ha2_0, hrest, ha1_eq]
        simp [w, EightNineGlobal.centeredRegularConfig]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hhv := hv_eq i
    simp only [v, centeredPolygonMassN, scale, Complex.ofReal_inv] at hhv ⊢
    calc h i = (r : ℂ) * ((r : ℂ)⁻¹ * h i) := (mul_inv_cancel_left₀ hrC _).symm
      _ = (r : ℂ) * ((((a 1).im : ℂ) * Complex.I) * w i) := by rw [hhv]
      _ = (((a 1).im : ℂ) * Complex.I) * ((r : ℂ) * w i) := by ring
  · rintro ⟨θ, rfl⟩
    -- Pure rotation: v = (θ * I) • w, so only a 1 = θ * I is nonzero (with Re = 0)!
    have hv_rot : v = scale ((θ : ℂ) * Complex.I) w := by
      ext i
      simp only [v, centeredPolygonMassN, scale, Complex.ofReal_inv]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [mul_left_comm, inv_mul_cancel_left₀ hrC]
    have ha_val (k : ℕ) (hk : k < m) : a k = if k = 1 then (θ : ℂ) * Complex.I else 0 := by
      dsimp only [a, ringFourierCoeff]
      have h1 : (∑ j : Fin m, v j.succ * (omega m ^ (k * j.val))⁻¹) =
          ((θ : ℂ) * Complex.I) * ∑ j : Fin m, omega m ^ (1 * j.val) * (omega m ^ (k * j.val))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [hv_rot]; simp [scale, w, EightNineGlobal.centeredRegularConfig]; ring
      rw [h1, sum_omega_pow_mul_inv (by omega) (by omega) hk]
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      by_cases hk1 : k = 1
      · subst hk1; rw [if_pos rfl, if_pos rfl]; field_simp [hmC]
      · have hne : (1 : ℕ) ≠ k := Ne.symm hk1
        simp [hk1, hne]
    have hv0 : v 0 = 0 := by rw [hv_rot]; simp [scale, w, EightNineGlobal.centeredRegularConfig]
    have ht0_0 : translationCoord m v = 0 := by
      unfold translationCoord
      change (v 0 + (m : ℂ) * a 0) / ((m : ℂ) + 1) = 0
      rw [hv0, ha_val 0 (by omega)]; simp
    have hc_0 : centerShiftCoord m v = 0 := by
      unfold centerShiftCoord
      change (a 0 - v 0) / ((m : ℂ) + 1) = 0
      rw [hv0, ha_val 0 (by omega)]; simp
    have ha1_re : (ringFourierCoeff m v 1).re = 0 := by
      change (a 1).re = 0; rw [ha_val 1 (by omega)]; simp
    have ha2_0 : ringFourierCoeff m v 2 = 0 := by
      change a 2 = 0; rw [ha_val 2 (by omega)]; simp
    have hrest : (∑ k ∈ Finset.Ico 3 m,
        ((((m : ℝ) + 1) / 2) * Complex.normSq (ringFourierCoeff m v k) +
          modeCoeffD m k * (ringFourierCoeff m v k * ringFourierCoeff m v (m + 2 - k)).re)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      change (((m : ℝ) + 1) / 2) * Complex.normSq (a k) + modeCoeffD m k * (a k * a (m + 2 - k)).re = 0
      rw [ha_val k hk.2, if_neg (by omega)]; simp
    rw [ht0_0, hc_0, ha1_re, ha2_0, hrest]
    simp

/-- Contrast at `n = 5` (`general_n_proof.md` §6): although the centered square (`m = 4`) is a
    strict second-order local maximizer modulo rotation, it is strictly suboptimal globally
    (`C_5 = 5^10 / 4^6 < 5^5 = Δ_5(regular 5-gon)`). -/
theorem centeredPolygonFive_strictly_suboptimal :
    centeredPolygonValue 5 < (5 : ℝ) ^ 5 ∧
    ∃ y : Configuration 5, mass y = 5 ∧
      distanceProduct (centeredPolygonMassN 4) < distanceProduct y := by
  have hlt : centeredPolygonValue 5 < (5 : ℝ) ^ 5 := by
    unfold centeredPolygonValue; norm_num
  refine ⟨hlt, ?_⟩
  let y : Configuration 5 := fun k => omega 5 ^ k.val
  have hy_mass : mass y = 5 := by
    unfold mass
    have h1 (k : Fin 5) : Complex.normSq (y k) = 1 := omega_pow_normSq 5 k.val
    simp [h1]
  have hy_prod : distanceProduct y = (5 : ℝ) ^ 5 := by
    -- Same pairwise distances as the ring of centeredRegularConfig 5 (whose origin factors are 1)!
    have h1 : distanceProduct y = distanceProduct (EightNineGlobal.centeredRegularConfig 5) := by
      unfold distanceProduct
      conv_rhs => rw [Fin.prod_univ_succ]
      have h0 : (∏ j : Fin 6, if (0 : Fin 6) < j then
          distanceSq (EightNineGlobal.centeredRegularConfig 5) 0 j else 1) = 1 := by
        rw [Fin.prod_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, one_mul, Fin.succ_pos, distanceSq,
          EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, zero_sub,
          Complex.normSq_neg, omega_pow_normSq, Finset.prod_const_one]
      rw [h0, one_mul]
      refine Finset.prod_congr rfl fun k _ => ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      have hnot : ¬ (k.succ < 0) := Fin.not_lt_zero k.succ
      simp only [hnot, ↓reduceIte, one_mul, Fin.succ_lt_succ_iff, distanceSq,
        EightNineGlobal.centeredRegularConfig, Fin.cases_succ, y]
    rw [h1, EightNineGlobal.centeredRegularConfig_distanceProduct (by norm_num)]
    norm_num
  refine ⟨y, hy_mass, ?_⟩
  rw [hy_prod, centeredPolygonMassN_distanceProduct (by norm_num)]
  exact hlt

/-- **Exact Non-Rotational Zero Mode at `n = 10` (`m = 9`)** (`general_n_proof.md` §6):
    On the centered regular 9-gon `z* = centeredPolygonMassN 9`, the `k = 5, 6` Fourier perturbation
    is zero-sum, tangent to the mass-10 sphere, NOT an infinitesimal rotation, yet has
    **exact zero** constrained second variation! -/
theorem centeredRegular_ten_degenerate_mode :
    ∃ h : Configuration 10,
      (∑ i : Fin 10, h i) = 0 ∧
      (∑ i : Fin 10, (conj (centeredPolygonMassN 9 i) * h i).re) = 0 ∧
      (¬ ∃ θ : ℝ, h = scale ((θ : ℂ) * Complex.I) (centeredPolygonMassN 9)) ∧
      ((9 : ℝ) / 2) * mass h +
        pairSum (fun i j =>
          (((h i - h j) / (centeredPolygonMassN 9 i - centeredPolygonMassN 9 j)) ^ 2).re) = 0 := by
  let r : ℝ := Real.sqrt (10 / 9 : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 10 / 9 := Real.sq_sqrt (by norm_num)
  let v : Configuration 10 := Fin.cases 0 (fun j : Fin 9 => omega 9 ^ (5 * j.val) + omega 9 ^ (6 * j.val))
  let h : Configuration 10 := scale (r : ℂ) v
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · -- Zero sum
    have hv_sum : (∑ i : Fin 10, v i) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [v, Fin.cases_zero, Fin.cases_succ, zero_add, Finset.sum_add_distrib]
      have h5 : (∑ j : Fin 9, omega 9 ^ (5 * j.val)) = 0 := by
        simpa [pow_mul] using sum_omega_pow_eq_zero (m := 9) (k := 5) (by norm_num) (by decide)
      have h6 : (∑ j : Fin 9, omega 9 ^ (6 * j.val)) = 0 := by
        simpa [pow_mul] using sum_omega_pow_eq_zero (m := 9) (k := 6) (by norm_num) (by decide)
      rw [h5, h6, add_zero]
    simp only [h, scale, ← Finset.mul_sum, hv_sum, mul_zero]
  · -- Radial tangency ∑ Re(conj(z*_i) h_i) = 0
    have hsumC : (∑ i : Fin 10, conj (centeredPolygonMassN 9 i) * h i) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [centeredPolygonMassN, h, v, scale, EightNineGlobal.centeredRegularConfig,
        Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      have hterm (j : Fin 9) :
          conj (((Real.sqrt ((((9 : ℕ) : ℝ) + 1) / ((9 : ℕ) : ℝ)) : ℝ) : ℂ) * omega 9 ^ j.val) *
            ((r : ℂ) * (omega 9 ^ (5 * j.val) + omega 9 ^ (6 * j.val))) =
          ((r : ℂ) ^ 2) * ((omega 9 ^ 4) ^ j.val + (omega 9 ^ 5) ^ j.val) := by
        have hsqrt : Real.sqrt ((((9 : ℕ) : ℝ) + 1) / ((9 : ℕ) : ℝ)) = r := by dsimp only [r]; norm_num
        rw [hsqrt, map_mul, Complex.conj_ofReal, conj_omega_pow]
        have h4 : (omega 9 ^ j.val)⁻¹ * omega 9 ^ (5 * j.val) = (omega 9 ^ 4) ^ j.val := by
          rw [← pow_mul, show 5 * j.val = j.val + 4 * j.val by ring, pow_add,
            inv_mul_cancel_left₀ (pow_ne_zero _ (omega_ne_zero 9))]
        have h5 : (omega 9 ^ j.val)⁻¹ * omega 9 ^ (6 * j.val) = (omega 9 ^ 5) ^ j.val := by
          rw [← pow_mul, show 6 * j.val = j.val + 5 * j.val by ring, pow_add,
            inv_mul_cancel_left₀ (pow_ne_zero _ (omega_ne_zero 9))]
        rw [mul_add (r : ℂ), mul_add,
          show (r : ℂ) * (omega 9 ^ j.val)⁻¹ * ((r : ℂ) * omega 9 ^ (5 * j.val)) =
            (r : ℂ) ^ 2 * ((omega 9 ^ j.val)⁻¹ * omega 9 ^ (5 * j.val)) by ring,
          show (r : ℂ) * (omega 9 ^ j.val)⁻¹ * ((r : ℂ) * omega 9 ^ (6 * j.val)) =
            (r : ℂ) ^ 2 * ((omega 9 ^ j.val)⁻¹ * omega 9 ^ (6 * j.val)) by ring, h4, h5, ← mul_add]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_omega_pow_eq_zero (m := 9) (k := 4) (by norm_num) (by decide),
        sum_omega_pow_eq_zero (m := 9) (k := 5) (by norm_num) (by decide), add_zero, mul_zero]
    rw [← Complex.re_sum, hsumC, Complex.zero_re]
  · -- Not a pure rotation: at j = 0, v 1 = 2 (real nonzero), whereas (θ * I) * w 1 = θ * I (purely imaginary)!
    rintro ⟨θ, hθ⟩
    have h1 := congrFun hθ (1 : Fin 10)
    simp only [h, v, centeredPolygonMassN, scale, EightNineGlobal.centeredRegularConfig] at h1
    change (r : ℂ) * (omega 9 ^ (5 * 0) + omega 9 ^ (6 * 0)) =
      ((θ : ℂ) * Complex.I) * (((Real.sqrt (((9 : ℝ) + 1) / (9 : ℝ)) : ℝ) : ℂ) * omega 9 ^ 0) at h1
    have hsqrt : Real.sqrt (((9 : ℝ) + 1) / (9 : ℝ)) = r := by dsimp only [r]; norm_num
    rw [hsqrt] at h1
    simp only [mul_zero, pow_zero, mul_one] at h1
    have hre := congrArg Complex.re h1
    simp [Complex.mul_re] at hre
    linarith
  · -- Exact zero second variation via centeredRegular_hessian_diagonalization!
    have hscale_eq :
        ((9 : ℝ) / 2) * mass h +
          pairSum (fun i j => (((h i - h j) / (centeredPolygonMassN 9 i - centeredPolygonMassN 9 j)) ^ 2).re) =
        (((9 : ℝ) + 1) / 2) * mass v +
          pairSum (fun i j =>
            (((v i - v j) / (EightNineGlobal.centeredRegularConfig 9 i - EightNineGlobal.centeredRegularConfig 9 j)) ^ 2).re) := by
      have hm1 : ((9 : ℝ) / 2) * mass h = (((9 : ℝ) + 1) / 2) * mass v := by
        simp only [h, mass_scale, Complex.normSq_ofReal, ← sq, hr_sq]; ring
      have hp1 : pairSum (fun i j => (((h i - h j) / (centeredPolygonMassN 9 i - centeredPolygonMassN 9 j)) ^ 2).re) =
          pairSum (fun i j =>
            (((v i - v j) / (EightNineGlobal.centeredRegularConfig 9 i - EightNineGlobal.centeredRegularConfig 9 j)) ^ 2).re) := by
        unfold pairSum
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · have hq : (h i - h j) / (centeredPolygonMassN 9 i - centeredPolygonMassN 9 j) =
              (v i - v j) / (EightNineGlobal.centeredRegularConfig 9 i - EightNineGlobal.centeredRegularConfig 9 j) := by
            have hsqrt : Real.sqrt ((((9 : ℕ) : ℝ) + 1) / ((9 : ℕ) : ℝ)) = r := by dsimp only [r]; norm_num
            have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
            simp only [h, centeredPolygonMassN, scale, hsqrt, ← mul_sub]
            exact mul_div_mul_left _ _ hrC
          dsimp only
          rw [hq]
        · rfl
      rw [hm1, hp1]
    have h9cast : (((9 : ℝ) + 1) / 2) = ((((9 : ℕ) : ℝ) + 1) / 2) := by norm_num
    rw [hscale_eq, h9cast, centeredRegular_hessian_diagonalization (m := 9) (by norm_num) v]
    have ha (k : ℕ) (hk : k < 9) : ringFourierCoeff 9 v k = (if k = 5 then 1 else 0) + (if k = 6 then 1 else 0) := by
      dsimp only [ringFourierCoeff, v]
      simp only [Fin.cases_succ, add_mul, Finset.sum_add_distrib]
      rw [sum_omega_pow_mul_inv (m := 9) (by norm_num) (by norm_num) hk,
        sum_omega_pow_mul_inv (m := 9) (by norm_num) (by norm_num) hk]
      split_ifs <;> first | omega | norm_num
    have hv0 : v 0 = 0 := rfl
    have ht0 : translationCoord 9 v = 0 := by
      dsimp only [translationCoord]; rw [hv0, ha 0 (by norm_num)]; simp
    have hc : centerShiftCoord 9 v = 0 := by
      dsimp only [centerShiftCoord]; rw [hv0, ha 0 (by norm_num)]; simp
    have ha1 : ringFourierCoeff 9 v 1 = 0 := by rw [ha 1 (by norm_num)]; simp
    have ha2 : ringFourierCoeff 9 v 2 = 0 := by rw [ha 2 (by norm_num)]; simp
    have hsum : (∑ k ∈ Finset.Ico 3 9,
        (((((9 : ℕ) : ℝ) + 1) / 2) * Complex.normSq (ringFourierCoeff 9 v k) +
          modeCoeffD 9 k * (ringFourierCoeff 9 v k * ringFourierCoeff 9 v (9 + 2 - k)).re)) = 0 := by
      have hset : Finset.Ico 3 9 = {3, 4, 5, 6, 7, 8} := by decide
      rw [hset]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true]
      rw [ha 3 (by norm_num), ha 4 (by norm_num), ha 5 (by norm_num),
        ha 6 (by norm_num), ha 7 (by norm_num), ha 8 (by norm_num)]
      unfold modeCoeffD
      norm_num
    rw [ht0, hc, ha1, ha2, hsum]
    simp

/-! ### Part 2: Explicit `n = 10` Two-Ring Counterexample & ALL-`n ≥ 11` Constructive Improvement -/

/-- Explicit `n = 10` two-ring `2 + 8` configuration (`general_n_proof.md` §5):
    inner 2-gon of squared radius `u = 1/8` (`±√(1/8)`) and outer 8-gon of squared radius
    `v = 39/32` (`√(39/32) · exp(i π (2k + 1) / 8)`, roots of `z^8 + v^4 = 0`). -/
def twoRingTen : Configuration 10 := fun i =>
  if i.val = 0 then (Real.sqrt (1 / 8 : ℝ) : ℂ)
  else if i.val = 1 then -(Real.sqrt (1 / 8 : ℝ) : ℂ)
  else (Real.sqrt (39 / 32 : ℝ) : ℂ) * Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) * omega 8 ^ (i.val - 2)

theorem twoRingTen_mass : mass twoRingTen = 10 := by
  have hzeta : Complex.normSq (Complex.exp ((Real.pi / 8 : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hpt (i : Fin 10) : Complex.normSq (twoRingTen i) = if i.val < 2 then 1 / 8 else 39 / 32 := by
    unfold twoRingTen
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos (by omega), Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]
    · by_cases h1 : i.val = 1
      · rw [if_neg h0, if_pos h1, if_pos (by omega), Complex.normSq_neg, Complex.normSq_ofReal, ← sq,
          Real.sq_sqrt (by norm_num)]
      · rw [if_neg h0, if_neg h1, if_neg (by omega), Complex.normSq_mul, Complex.normSq_mul,
          Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num), hzeta, omega_pow_normSq, mul_one, mul_one]
  unfold mass
  rw [Finset.sum_congr rfl fun i _ => hpt i]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num

theorem twoRingTen_distanceProduct :
    distanceProduct twoRingTen =
      4 * (1 / 8 : ℝ) * (8 : ℝ) ^ 8 * (39 / 32 : ℝ) ^ 28 * ((1 / 8 : ℝ) ^ 4 + (39 / 32 : ℝ) ^ 4) ^ 4 := by
  let r1 : ℝ := Real.sqrt (1 / 8 : ℝ)
  let r2 : ℝ := Real.sqrt (39 / 32 : ℝ)
  let ζ : ℂ := Complex.exp ((Real.pi / 8 : ℝ) * Complex.I)
  have hr1_sq : r1 ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  have hr2_sq : r2 ^ 2 = 39 / 32 := Real.sq_sqrt (by norm_num)
  have hζ_normSq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hζ8 : ζ ^ 8 = -1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have : ((8 : ℕ) : ℂ) * ((Real.pi / 8 : ℝ) * Complex.I) = Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hr2_ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  -- Key ring polynomial identity: ∏_{k : Fin 8} (x - r2 * ζ * ω_8^k) = x^8 + (39/32)^4
  have hring_eval (x : ℂ) :
      (∏ k : Fin 8, (x - (r2 : ℂ) * ζ * omega 8 ^ k.val)) = x ^ 8 + ((39 / 32 : ℝ) : ℂ) ^ 4 := by
    have hfac := RingRigidity.ring_poly_eq_prod (m := 8) (w₀ := (r2 : ℂ) * ζ) (by norm_num)
      (mul_ne_zero hr2_ne hζ_ne)
    have hev := congrArg (Polynomial.eval x) hfac
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at hev
    rw [← hev, mul_pow, hζ8]
    have hr2_8 : (r2 : ℂ) ^ 8 = ((39 / 32 : ℝ) : ℂ) ^ 4 := by
      have : (r2 : ℂ) ^ 2 = ((39 / 32 : ℝ) : ℂ) := by exact_mod_cast hr2_sq
      calc (r2 : ℂ) ^ 8 = ((r2 : ℂ) ^ 2) ^ 4 := by ring
        _ = ((39 / 32 : ℝ) : ℂ) ^ 4 := by rw [this]
    rw [hr2_8]; ring
  -- Inner-outer product for a single inner point ±r1
  have hcross_one (s : ℂ) (hs8 : s ^ 8 = ((1 / 8 : ℝ) : ℂ) ^ 4) :
      (∏ k : Fin 8, Complex.normSq (s - (r2 : ℂ) * ζ * omega 8 ^ k.val)) =
        ((1 / 8 : ℝ) ^ 4 + (39 / 32 : ℝ) ^ 4) ^ 2 := by
    rw [← map_prod, hring_eval s, hs8]
    have hreal : ((1 / 8 : ℝ) : ℂ) ^ 4 + ((39 / 32 : ℝ) : ℂ) ^ 4 =
        (((1 / 8 : ℝ) ^ 4 + (39 / 32 : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.normSq_ofReal, sq]
  -- Outer-outer product = (39/32)^28 * 8^8
  have houter :
      (∏ a : Fin 8, ∏ b : Fin 8,
        if a < b then Complex.normSq ((r2 : ℂ) * ζ * omega 8 ^ a.val - (r2 : ℂ) * ζ * omega 8 ^ b.val) else 1) =
        (8 : ℝ) ^ 8 * (39 / 32 : ℝ) ^ 28 := by
    let g : Configuration 8 := fun k => omega 8 ^ k.val
    have hg_prod : distanceProduct g = (8 : ℝ) ^ 8 := by
      have h1 : distanceProduct g = distanceProduct (EightNineGlobal.centeredRegularConfig 8) := by
        unfold distanceProduct
        conv_rhs => rw [Fin.prod_univ_succ]
        have h0 : (∏ j : Fin 9, if (0 : Fin 9) < j then
            distanceSq (EightNineGlobal.centeredRegularConfig 8) 0 j else 1) = 1 := by
          rw [Fin.prod_univ_succ]
          simp only [lt_self_iff_false, ↓reduceIte, one_mul, Fin.succ_pos, distanceSq,
            EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, zero_sub,
            Complex.normSq_neg, omega_pow_normSq, Finset.prod_const_one]
        rw [h0, one_mul]
        refine Finset.prod_congr rfl fun k _ => ?_
        conv_rhs => rw [Fin.prod_univ_succ]
        have hnot : ¬ (k.succ < 0) := Fin.not_lt_zero k.succ
        simp only [hnot, ↓reduceIte, one_mul, Fin.succ_lt_succ_iff, distanceSq,
          EightNineGlobal.centeredRegularConfig, Fin.cases_succ, g]
      rw [h1, EightNineGlobal.centeredRegularConfig_distanceProduct (by norm_num)]
      norm_num
    have hsc := distanceProduct_scale ((r2 : ℂ) * ζ) g
    have hp8 : pairCount 8 = 28 := by decide
    rw [hp8, hg_prod, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hr2_sq, hζ_normSq, mul_one] at hsc
    rw [mul_comm ((8 : ℝ) ^ 8), ← hsc]
    unfold distanceProduct distanceSq scale g
    rfl
  -- Split distanceProduct twoRingTen via Fin.prod_univ_succ twice!
  unfold distanceProduct
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  -- Row 0: i = 0, j ∈ {1, ..., 9}
  have hrow0 : (∏ j : Fin 10, if (0 : Fin 10) < j then distanceSq twoRingTen 0 j else 1) =
      4 * (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ 4 + (39 / 32 : ℝ) ^ 4) ^ 2 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul, Fin.succ_pos]
    have h01 : distanceSq twoRingTen 0 1 = 4 * (1 / 8 : ℝ) := by
      unfold distanceSq twoRingTen
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      have : (r1 : ℂ) - -(r1 : ℂ) = ((2 * r1 : ℝ) : ℂ) := by push_cast; ring
      change Complex.normSq ((r1 : ℂ) - -(r1 : ℂ)) = _
      rw [this, Complex.normSq_ofReal]; nlinarith [hr1_sq]
    have h0out : (∏ k : Fin 8, distanceSq twoRingTen 0 k.succ.succ) =
        ((1 / 8 : ℝ) ^ 4 + (39 / 32 : ℝ) ^ 4) ^ 2 := by
      have hr1_8 : (r1 : ℂ) ^ 8 = ((1 / 8 : ℝ) : ℂ) ^ 4 := by
        have : (r1 : ℂ) ^ 2 = ((1 / 8 : ℝ) : ℂ) := by exact_mod_cast hr1_sq
        calc (r1 : ℂ) ^ 8 = ((r1 : ℂ) ^ 2) ^ 4 := by ring
          _ = ((1 / 8 : ℝ) : ℂ) ^ 4 := by rw [this]
      rw [← hcross_one (r1 : ℂ) hr1_8]
      refine Finset.prod_congr rfl fun k _ => ?_
      unfold distanceSq twoRingTen
      simp [Fin.val_succ, r1, r2, ζ]
    change distanceSq twoRingTen 0 1 * (∏ k : Fin 8, distanceSq twoRingTen 0 k.succ.succ) = _
    rw [h01, h0out]
  -- Row 1: i = 1, j ∈ {2, ..., 9}
  have hrow1 : (∏ j : Fin 10, if (1 : Fin 10) < j then distanceSq twoRingTen 1 j else 1) =
      ((1 / 8 : ℝ) ^ 4 + (39 / 32 : ℝ) ^ 4) ^ 2 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h10 : ¬ ((1 : Fin 10) < 0) := by decide
    have h11 : ¬ ((1 : Fin 10) < (0 : Fin 9).succ) := by decide
    rw [if_neg h10, if_neg h11, one_mul, one_mul]
    have hr1_8 : (-(r1 : ℂ)) ^ 8 = ((1 / 8 : ℝ) : ℂ) ^ 4 := by
      have : (r1 : ℂ) ^ 2 = ((1 / 8 : ℝ) : ℂ) := by exact_mod_cast hr1_sq
      calc (-(r1 : ℂ)) ^ 8 = ((r1 : ℂ) ^ 2) ^ 4 := by ring
        _ = ((1 / 8 : ℝ) : ℂ) ^ 4 := by rw [this]
    rw [← hcross_one (-(r1 : ℂ)) hr1_8]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1k : (1 : Fin 10) < k.succ.succ := by
      change 1 < k.val + 2; omega
    rw [if_pos h1k]
    unfold distanceSq twoRingTen
    simp [Fin.val_succ, r1, r2, ζ]
  -- Rows 2..9: outer-outer product
  have hrows_out : (∏ a : Fin 8, ∏ j : Fin 10,
      if a.succ.succ < j then distanceSq twoRingTen a.succ.succ j else 1) =
      (8 : ℝ) ^ 8 * (39 / 32 : ℝ) ^ 28 := by
    rw [← houter]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ha0 : ¬ (a.succ.succ < (0 : Fin 10)) := Fin.not_lt_zero _
    have ha1 : ¬ (a.succ.succ < (0 : Fin 9).succ) := by
      change ¬ (a.val + 2 < 1); omega
    rw [if_neg ha0, if_neg ha1, one_mul, one_mul]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Fin.succ_lt_succ_iff]
    split_ifs
    · unfold distanceSq twoRingTen
      simp [Fin.val_succ, r2, ζ]
    · rfl
  change (∏ j : Fin 10, if (0 : Fin 10) < j then distanceSq twoRingTen 0 j else 1) *
    ((∏ j : Fin 10, if (1 : Fin 10) < j then distanceSq twoRingTen 1 j else 1) *
      ∏ a : Fin 8, ∏ j : Fin 10, if a.succ.succ < j then distanceSq twoRingTen a.succ.succ j else 1) = _
  rw [hrow0, hrow1, hrows_out]
  ring

/-- **Strict `n = 10` Global Counterexample (`general_n_proof.md` §5)**:
    `twoRingTen` strictly beats `(113 / 100) * C_{10}` (exact ratio `≈ 1.139872...`). -/
theorem twoRingTen_beats_centeredPolygon_ratio :
    (113 / 100 : ℝ) * centeredPolygonValue 10 < distanceProduct twoRingTen := by
  rw [twoRingTen_distanceProduct]
  unfold centeredPolygonValue
  norm_num

/-- **Elementary Complex-Log Remainder Inequality (`general_n_proof.md` §7)**:
    For every `z : ℂ` with `‖z‖ ≤ 1 / 2`,
    `2 * z.re - (z ^ 2).re - (4 / 3) * ‖z‖ ^ 3 ≤ Real.log (Complex.normSq (1 + z))`. -/
theorem log_normSq_one_add_ge {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    2 * z.re - (z ^ 2).re - (4 / 3 : ℝ) * ‖z‖ ^ 3 ≤ Real.log (Complex.normSq (1 + z)) := by
  -- Real-variable monotonicity of H(t) = log|1 + t z|^2 - (2 t Re z - t^2 Re(z^2) - (4/3) t^3 ‖z‖^3) on [0, 1]
  let f : ℝ → ℝ := fun t => 1 + 2 * z.re * t + Complex.normSq z * t ^ 2
  let H : ℝ → ℝ := fun t =>
    Real.log (f t) - (2 * z.re * t - (z ^ 2).re * t ^ 2 - (4 / 3 : ℝ) * ‖z‖ ^ 3 * t ^ 3)
  have hf_eq (t : ℝ) : f t = Complex.normSq (1 + (t : ℂ) * z) := by
    simp only [f, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hf_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 / 4 : ℝ) ≤ f t := by
    rw [hf_eq t, Complex.normSq_eq_norm_sq]
    have hnorm : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (t : ℂ) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * z))
      simp only [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1] at htri
      nlinarith [ht.1, ht.2, norm_nonneg z]
    nlinarith
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt H
        ((2 * z.re + 2 * Complex.normSq z * t) / f t -
          (2 * z.re - 2 * (z ^ 2).re * t - 4 * ‖z‖ ^ 3 * t ^ 2)) t := by
    have hf' : HasDerivAt f (2 * z.re + 2 * Complex.normSq z * t) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * z.re * x) (2 * z.re) t := by
        convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * z.re)) using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ => Complex.normSq z * x ^ 2) (2 * Complex.normSq z * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (Complex.normSq z) using 1; ring
      exact h1.add h2
    have hlog' : HasDerivAt (fun x : ℝ => Real.log (f x)) ((2 * z.re + 2 * Complex.normSq z * t) / f t) t :=
      hf'.log (by linarith [hf_pos t ht])
    have hpoly' : HasDerivAt
        (fun x : ℝ => 2 * z.re * x - (z ^ 2).re * x ^ 2 - (4 / 3 : ℝ) * ‖z‖ ^ 3 * x ^ 3)
        (2 * z.re - 2 * (z ^ 2).re * t - 4 * ‖z‖ ^ 3 * t ^ 2) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * z.re * x) (2 * z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * z.re)
      have hb : HasDerivAt (fun x : ℝ => (z ^ 2).re * x ^ 2) (2 * (z ^ 2).re * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (z ^ 2).re using 1; ring
      have hc : HasDerivAt (fun x : ℝ => (4 / 3 : ℝ) * ‖z‖ ^ 3 * x ^ 3) (4 * ‖z‖ ^ 3 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul ((4 / 3 : ℝ) * ‖z‖ ^ 3) using 1; ring
      exact (ha.sub hb).sub hc
    exact hlog'.sub hpoly'
  have hderiv_nn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ (2 * z.re + 2 * Complex.normSq z * t) / f t -
          (2 * z.re - 2 * (z ^ 2).re * t - 4 * ‖z‖ ^ 3 * t ^ 2) := by
    -- Exact algebraic identity: (2 Re z + 2 |z|^2 t) / f t - (2 Re z - 2 Re(z^2) t) = 2 t^2 Re(z^3 / (1 + t z))
    have hne : (1 : ℂ) + (t : ℂ) * z ≠ 0 := by
      intro h0
      have hns := hf_eq t
      rw [h0, map_zero] at hns
      linarith [hf_pos t ht]
    have hquot : (2 * z.re + 2 * Complex.normSq z * t) / f t =
        2 * (z / (1 + (t : ℂ) * z)).re := by
      rw [hf_eq t, div_eq_mul_inv (a := z), Complex.inv_def, Complex.mul_re]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have halg : z / (1 + (t : ℂ) * z) =
        z - (t : ℂ) * z ^ 2 + (t : ℂ) ^ 2 * z ^ 3 / (1 + (t : ℂ) * z) := by
      refine (div_eq_iff hne).mpr ?_
      rw [add_mul, div_mul_cancel₀ _ hne]; ring
    have hre_alg : 2 * (z / (1 + (t : ℂ) * z)).re =
        2 * z.re - 2 * (z ^ 2).re * t + 2 * t ^ 2 * (z ^ 3 / (1 + (t : ℂ) * z)).re := by
      rw [halg, Complex.add_re, Complex.sub_re]
      have h1 : ((t : ℂ) * z ^ 2).re = (z ^ 2).re * t := by simp [Complex.mul_re]; ring
      have h2 : ((t : ℂ) ^ 2 * z ^ 3 / (1 + (t : ℂ) * z)).re =
          t ^ 2 * (z ^ 3 / (1 + (t : ℂ) * z)).re := by
        rw [mul_div_assoc]
        have : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1, h2]; ring
    have hrem : -(2 * ‖z‖ ^ 3) ≤ (z ^ 3 / (1 + (t : ℂ) * z)).re := by
      have hnorm_den : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (t : ℂ) * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * z))
        simp only [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1] at htri
        nlinarith [ht.1, ht.2, norm_nonneg z]
      have habs : |(z ^ 3 / (1 + (t : ℂ) * z)).re| ≤ 2 * ‖z‖ ^ 3 := by
        calc |(z ^ 3 / (1 + (t : ℂ) * z)).re| ≤ ‖z ^ 3 / (1 + (t : ℂ) * z)‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ ^ 3 / ‖(1 : ℂ) + (t : ℂ) * z‖ := by rw [norm_div, norm_pow]
          _ ≤ ‖z‖ ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) 3) (by norm_num) hnorm_den
          _ = 2 * ‖z‖ ^ 3 := by ring
      linarith [(abs_le.mp habs).1]
    rw [hquot, hre_alg]
    nlinarith [sq_nonneg t]
  have hmono : MonotoneOn H (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hderiv_nn t (interior_subset ht)
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hH0 : H 0 = 0 := by simp [H, f]
  have hH1 : H 1 = Real.log (Complex.normSq (1 + z)) -
      (2 * z.re - (z ^ 2).re - (4 / 3 : ℝ) * ‖z‖ ^ 3) := by
    simp only [H, hf_eq 1, Complex.ofReal_one, one_mul, mul_one, one_pow]
  rw [hH0, hH1] at hle
  linarith

/-- Unit-scale unstable Fourier perturbation `h_w` on `w = centeredRegularConfig m` (`m ≥ 10`). -/
private def improvePerturb (m : ℕ) : Configuration (m + 1) :=
  let k : ℕ := (m + 2) / 2
  Fin.cases 0 (fun j : Fin m =>
    if Even m then omega m ^ (k * j.val)
    else omega m ^ (k * j.val) + omega m ^ ((m + 2 - k) * j.val))

private lemma improvePerturb_props {m : ℕ} (hm : 10 ≤ m) :
    let w := EightNineGlobal.centeredRegularConfig m
    let hw := improvePerturb m
    let q : ℕ := (m - 2) ^ 2 / 4
    let b : ℝ := if Even m then 1 else 2
    (∑ i : Fin (m + 1), conj (w i) * hw i) = 0 ∧
    mass hw = b * (m : ℝ) ∧
    pairSumC (fun i j => (hw i - hw j) / (w i - w j)) = 0 ∧
    pairSum (fun i j => (((hw i - hw j) / (w i - w j)) ^ 2).re) =
      b * (m : ℝ) * (1 - (q : ℝ) / 2) ∧
    (∀ i j : Fin (m + 1), i ≠ j → ‖(hw i - hw j) / (w i - w j)‖ ≤ (m : ℝ) + 2) := by
  intro w hw q b
  let k : ℕ := (m + 2) / 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk_bounds : 3 ≤ k ∧ k < m := by dsimp only [k]; omega
  have hmk_bounds : 3 ≤ m + 2 - k ∧ m + 2 - k < m := by dsimp only [k]; omega
  have hq_eq : q = (k - 2) * (m - k) := by
    dsimp only [q, k]
    rcases Nat.even_or_odd m with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hk : (p + p + 2) / 2 = p + 1 := by omega
      have h1 : (p + p - 2) ^ 2 = 4 * (p - 1) ^ 2 := by
        have hp1 : 1 ≤ p := by omega
        zify [hp1, (by omega : 2 ≤ p + p)]; ring
      rw [hk, h1, Nat.mul_div_cancel_left _ (by norm_num)]
      have h2 : p + 1 - 2 = p - 1 := by omega
      have h3 : p + p - (p + 1) = p - 1 := by omega
      rw [h2, h3, sq]
    · have hk : (2 * p + 1 + 2) / 2 = p + 1 := by omega
      have h1 : (2 * p + 1 - 2) ^ 2 = 4 * ((p - 1) * p) + 1 := by
        have hp1 : 1 ≤ p := by omega
        zify [hp1, (by omega : 2 ≤ 2 * p + 1)]; ring
      rw [hk, h1]
      have hdiv : (4 * ((p - 1) * p) + 1) / 4 = (p - 1) * p := by omega
      rw [hdiv]
      have h2 : p + 1 - 2 = p - 1 := by omega
      have h3 : 2 * p + 1 - (p + 1) = p := by omega
      rw [h2, h3]
  have ha_hw (l : ℕ) (hl : l < m) :
      ringFourierCoeff m hw l =
        if Even m then (if l = k then 1 else 0)
        else (if l = k then 1 else 0) + (if l = m + 2 - k then 1 else 0) := by
    dsimp only [ringFourierCoeff, hw, improvePerturb]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    by_cases hev : Even m
    · rw [if_pos hev]
      simp only [Fin.cases_succ, if_pos hev]
      rw [sum_omega_pow_mul_inv (by omega) hk_bounds.2 hl]
      by_cases hlk : l = k
      · subst hlk; simp [hmC]
      · simp [hlk, Ne.symm hlk]
    · rw [if_neg hev]
      simp only [Fin.cases_succ, if_neg hev, add_mul, Finset.sum_add_distrib]
      rw [sum_omega_pow_mul_inv (by omega) hk_bounds.2 hl,
        sum_omega_pow_mul_inv (by omega) hmk_bounds.2 hl]
      have hne_kmk : k ≠ m + 2 - k := by
        rcases Nat.even_or_odd m with h' | ⟨p, rfl⟩
        · exact (hev h').elim
        · dsimp only [k]; omega
      by_cases hlk : l = k
      · subst hlk
        rw [if_pos rfl, if_neg hne_kmk.symm, if_pos rfl, if_neg hne_kmk, add_zero, add_zero]
        field_simp [hmC]
      · by_cases hlmk : l = m + 2 - k
        · subst hlmk
          rw [if_neg hne_kmk, if_pos rfl, if_neg hne_kmk.symm, if_pos rfl, zero_add, zero_add]
          field_simp [hmC]
        · rw [if_neg (Ne.symm hlk), if_neg (Ne.symm hlmk), if_neg hlk, if_neg hlmk, add_zero, mul_zero]
  have horth : (∑ i : Fin (m + 1), conj (w i) * hw i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [w, hw, improvePerturb, EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ,
      map_zero, zero_mul, zero_add, conj_omega_pow]
    have hpow_sub (a : ℕ) (ha1 : 2 ≤ a) (ham : a < m) :
        (∑ j : Fin m, (omega m ^ j.val)⁻¹ * omega m ^ (a * j.val)) = 0 := by
      have hterm (j : Fin m) : (omega m ^ j.val)⁻¹ * omega m ^ (a * j.val) = (omega m ^ (a - 1)) ^ j.val := by
        have hex : a * j.val = j.val + (a - 1) * j.val := by
          have : 1 + (a - 1) = a := by omega
          nlinarith
        rw [← pow_mul, hex, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (omega_ne_zero m))]
      simp_rw [hterm]
      exact sum_omega_pow_eq_zero (by omega) (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))
    split_ifs with hev
    · exact hpow_sub k (by omega) hk_bounds.2
    · simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hpow_sub k (by omega) hk_bounds.2, hpow_sub (m + 2 - k) (by omega) hmk_bounds.2, add_zero]
  have hmass_hw : mass hw = b * (m : ℝ) := by
    unfold mass
    rw [Fin.sum_univ_succ]
    simp only [hw, improvePerturb, Fin.cases_zero, Fin.cases_succ, map_zero, zero_add]
    dsimp only [b]
    by_cases hev : Even m
    · rw [if_pos hev]
      simp only [if_pos hev, omega_pow_normSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, one_mul]
    · rw [if_neg hev]
      simp only [if_neg hev]
      have hne_k : m + 2 - k = k + 1 := by
        rcases Nat.even_or_odd m with h' | ⟨p, rfl⟩
        · exact (hev h').elim
        · dsimp only [k]; omega
      have hterm (j : Fin m) :
          Complex.normSq (omega m ^ (k * j.val) + omega m ^ ((m + 2 - k) * j.val)) =
            2 + 2 * ((omega m ^ 1) ^ j.val).re := by
        rw [Complex.normSq_add, omega_pow_normSq, omega_pow_normSq, hne_k]
        have hmul : omega m ^ (k * j.val) * conj (omega m ^ ((k + 1) * j.val)) =
            conj ((omega m ^ 1) ^ j.val) := by
          rw [← pow_mul, one_mul, conj_omega_pow, conj_omega_pow,
            show (k + 1) * j.val = k * j.val + j.val by ring, pow_add, mul_inv,
            mul_inv_cancel_left₀ (pow_ne_zero _ (omega_ne_zero m))]
        rw [hmul, Complex.conj_re]; ring
      have hsum_om1 : (∑ j : Fin m, (omega m ^ 1) ^ j.val) = 0 :=
        sum_omega_pow_eq_zero (by omega) (fun hd => absurd (Nat.le_of_dvd zero_lt_one hd) (by omega))
      have hcongr : (∑ x : Fin m,
          Complex.normSq (omega m ^ ((m + 2) / 2 * x.val) + omega m ^ ((m + 2 - (m + 2) / 2) * x.val))) =
          ∑ j : Fin m, (2 + 2 * ((omega m ^ 1) ^ j.val).re) :=
        Finset.sum_congr rfl fun j _ => hterm j
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, hsum_om1, Complex.zero_re,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hlin_zero : pairSumC (fun i j => (hw i - hw j) / (w i - w j)) = 0 := by
    let F (i j : Fin (m + 1)) : ℂ := if i = j then 0 else (hw i - hw j) / (w i - w j)
    have hFsym (i j : Fin (m + 1)) : F i j = F j i := by
      by_cases hij : i = j
      · subst hij; simp [F]
      · simp only [F, if_neg hij, if_neg (Ne.symm hij)]
        rw [show hw j - hw i = -(hw i - hw j) by ring, show w j - w i = -(w i - w j) by ring, neg_div_neg_eq]
    have htw := twice_pairSumC F hFsym
    have hdiag : (∑ i : Fin (m + 1), F i i) = 0 := by simp [F]
    rw [hdiag, sub_zero] at htw
    have hpeq : pairSumC (fun i j => (hw i - hw j) / (w i - w j)) = pairSumC F := by
      unfold pairSumC
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · simp [F, ne_of_lt hij]
      · rfl
    have hdouble : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j) =
        2 * ∑ i : Fin (m + 1), hw i * ∑ j ∈ Finset.univ.erase i, (w i - w j)⁻¹ := by
      have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j) =
          (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, hw i / (w i - w j)) -
          (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, hw j / (w i - w j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show F i i = 0 by simp [F], zero_add,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show F i j = (hw i - hw j) / (w i - w j) by simp [F, (Finset.mem_erase.mp hj).1.symm], sub_div]
      have hswap : (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, hw j / (w i - w j)) =
          -(∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, hw i / (w i - w j)) := by
        have h1 : ∀ f : Fin (m + 1) → Fin (m + 1) → ℂ,
            (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, f i j) =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i = j then 0 else f i j := by
          intro f
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
          exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.mem_erase.mp hj).1.symm).symm
        rw [h1, h1]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, if_neg (Ne.symm hij), show w j - w i = -(w i - w j) by ring, div_neg]
      rw [hsplit, hswap, sub_neg_eq_add, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => div_eq_mul_inv _ _
    have hstat_zero : (∑ i : Fin (m + 1), hw i * ∑ j ∈ Finset.univ.erase i, (w i - w j)⁻¹) = 0 := by
      have h1 : (∑ i : Fin (m + 1), hw i * ∑ j ∈ Finset.univ.erase i, (w i - w j)⁻¹) =
          ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) * ∑ i : Fin (m + 1), conj (w i) * hw i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hst := centeredRegularConfig_stationary (m := m) (by omega) i
        rw [force_eq_sum_erase] at hst
        change hw i * (∑ j ∈ Finset.univ.erase i, (w i - w j)⁻¹) = _
        rw [hst]; ring
      rw [h1, horth, mul_zero]
    rw [hpeq]
    rw [hdouble, hstat_zero, mul_zero] at htw
    linear_combination htw / 2
  have hquad_re :
      pairSum (fun i j => (((hw i - hw j) / (w i - w j)) ^ 2).re) =
        b * (m : ℝ) * (1 - (q : ℝ) / 2) := by
    rw [← pairSumC_re, centeredRegular_pairSum_fourier (by omega) hw]
    have ha1 : ringFourierCoeff m hw 1 = 0 := by
      rw [ha_hw 1 (by omega)]
      by_cases hev : Even m
      · rw [if_pos hev, if_neg (by omega)]
      · rw [if_neg hev, if_neg (by omega), if_neg (by omega), add_zero]
    have ha2 : ringFourierCoeff m hw 2 = 0 := by
      rw [ha_hw 2 (by omega)]
      by_cases hev : Even m
      · rw [if_pos hev, if_neg (by omega)]
      · rw [if_neg hev, if_neg (by omega), if_neg (by omega), add_zero]
    have hD_k : modeCoeffD m k = 1 - (q : ℝ) / 2 := by
      unfold modeCoeffD
      have hqR : (q : ℝ) = ((k : ℝ) - 2) * ((m : ℝ) - (k : ℝ)) := by
        rw [hq_eq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [hqR]
    have hD_mk : modeCoeffD m (m + 2 - k) = 1 - (q : ℝ) / 2 := by
      rw [← hD_k]; unfold modeCoeffD
      have hcast : ((m + 2 - k : ℕ) : ℝ) = (m : ℝ) + 2 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
      rw [hcast]; ring
    rw [ha1, ha2]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
    dsimp only [b]
    by_cases hev : Even m
    · rw [if_pos hev]
      have hmk_eq : m + 2 - k = k := by
        rcases hev with ⟨p, rfl⟩; dsimp only [k]; omega
      have hsum : (∑ l ∈ Finset.Ico 3 m,
          ((modeCoeffD m l : ℝ) : ℂ) * ringFourierCoeff m hw l * ringFourierCoeff m hw (m + 2 - l)) =
          ((modeCoeffD m k : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single k]
        · rw [hmk_eq, ha_hw k hk_bounds.2, if_pos hev, if_pos rfl]; ring
        · intro l hl hlk
          simp only [Finset.mem_Ico] at hl
          rw [ha_hw l hl.2, if_pos hev, if_neg hlk, mul_zero, zero_mul]
        · intro hkmem; exact (hkmem (Finset.mem_Ico.mpr hk_bounds)).elim
      rw [hsum, hD_k]
      simp [Complex.mul_re]
    · rw [if_neg hev]
      have hne_kmk : k ≠ m + 2 - k := by
        rcases Nat.even_or_odd m with h' | ⟨p, rfl⟩
        · exact (hev h').elim
        · dsimp only [k]; omega
      have hsum : (∑ l ∈ Finset.Ico 3 m,
          ((modeCoeffD m l : ℝ) : ℂ) * ringFourierCoeff m hw l * ringFourierCoeff m hw (m + 2 - l)) =
          2 * ((1 - (q : ℝ) / 2 : ℝ) : ℂ) := by
        have hsub : {k, m + 2 - k} ⊆ Finset.Ico 3 m := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Ico.mpr (by omega)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne_kmk]
          have hinv : m + 2 - (m + 2 - k) = k := by omega
          rw [hinv, ha_hw k hk_bounds.2, ha_hw (m + 2 - k) hmk_bounds.2, if_neg hev, if_neg hev,
            if_pos rfl, if_neg hne_kmk, if_neg hne_kmk.symm, if_pos rfl, hD_k, hD_mk]
          ring
        · intro l hl hnot
          simp only [Finset.mem_Ico] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [ha_hw l hl.2, if_neg hev, if_neg hnot.1, if_neg hnot.2]; ring
      rw [hsum]
      have : (m : ℂ) * (2 * ((1 - (q : ℝ) / 2 : ℝ) : ℂ)) =
          ((2 * (m : ℝ) * (1 - (q : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
  have hd_bound (i j : Fin (m + 1)) (hij : i ≠ j) : ‖(hw i - hw j) / (w i - w j)‖ ≤ (m : ℝ) + 2 := by
    have hnorm_om1 : ‖omega m‖ = 1 := by
      have hsq : ‖omega m‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, omega_normSq]
      nlinarith [norm_nonneg (omega m)]
    have hnorm_om (x : ℕ) : ‖omega m ^ x‖ = 1 := by rw [norm_pow, hnorm_om1, one_pow]
    have hpow_quot (a : ℕ) (r s : Fin m) (hrs : r ≠ s) :
        ‖(omega m ^ (a * r.val) - omega m ^ (a * s.val)) / (omega m ^ r.val - omega m ^ s.val)‖ ≤ (a : ℝ) := by
      have hne : omega m ^ r.val - omega m ^ s.val ≠ 0 :=
        sub_ne_zero.mpr fun heq => hrs (omega_pow_inj heq)
      have hgeom : omega m ^ (a * r.val) - omega m ^ (a * s.val) =
          (omega m ^ r.val - omega m ^ s.val) *
            ∑ u ∈ Finset.range a, (omega m ^ r.val) ^ u * (omega m ^ s.val) ^ (a - 1 - u) := by
        rw [mul_comm a r.val, mul_comm a s.val, pow_mul, pow_mul, mul_comm, geom_sum₂_mul]
      rw [hgeom, mul_div_cancel_left₀ _ hne]
      calc ‖∑ u ∈ Finset.range a, (omega m ^ r.val) ^ u * (omega m ^ s.val) ^ (a - 1 - u)‖
          ≤ ∑ u ∈ Finset.range a, ‖(omega m ^ r.val) ^ u * (omega m ^ s.val) ^ (a - 1 - u)‖ :=
            norm_sum_le _ _
        _ = ∑ _u ∈ Finset.range a, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, hnorm_om1, one_pow, one_pow,
              one_pow, one_pow, mul_one]
        _ = (a : ℝ) := by simp
    have hcenter_bd (r : Fin m) : ‖hw r.succ / omega m ^ r.val‖ ≤ (m : ℝ) + 2 := by
      rw [norm_div, hnorm_om, div_one]
      simp only [hw, improvePerturb, Fin.cases_succ]
      split_ifs
      · rw [hnorm_om]; linarith
      · calc ‖omega m ^ (k * r.val) + omega m ^ ((m + 2 - k) * r.val)‖
            ≤ ‖omega m ^ (k * r.val)‖ + ‖omega m ^ ((m + 2 - k) * r.val)‖ := norm_add_le _ _
          _ = 2 := by rw [hnorm_om, hnorm_om]; norm_num
          _ ≤ (m : ℝ) + 2 := by linarith
    refine Fin.cases (motive := fun i => i ≠ j → ‖(hw i - hw j) / (w i - w j)‖ ≤ (m : ℝ) + 2) ?_ ?_ i hij
    · intro h0j
      refine Fin.cases (motive := fun j => (0 : Fin (m + 1)) ≠ j → ‖(hw 0 - hw j) / (w 0 - w j)‖ ≤ (m : ℝ) + 2)
        (fun h => (h rfl).elim) (fun r _ => ?_) j h0j
      simp only [w, hw, improvePerturb, EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, zero_sub]
      rw [neg_div_neg_eq]
      exact hcenter_bd r
    · intro r hrj
      refine Fin.cases (motive := fun j => r.succ ≠ j → ‖(hw r.succ - hw j) / (w r.succ - w j)‖ ≤ (m : ℝ) + 2)
        (fun _ => ?_) (fun s hrs => ?_) j hrj
      · simp only [w, hw, improvePerturb, EightNineGlobal.centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, sub_zero]
        exact hcenter_bd r
      · have hrs' : r ≠ s := fun heq => hrs (congrArg Fin.succ heq)
        simp only [w, hw, improvePerturb, EightNineGlobal.centeredRegularConfig, Fin.cases_succ]
        split_ifs
        · calc ‖(omega m ^ (k * r.val) - omega m ^ (k * s.val)) / (omega m ^ r.val - omega m ^ s.val)‖
              ≤ (k : ℝ) := hpow_quot k r s hrs'
            _ ≤ (m : ℝ) + 2 := by
                have : k ≤ m + 2 := by omega
                exact_mod_cast this
        · have hsplit :
              (omega m ^ (k * r.val) + omega m ^ ((m + 2 - k) * r.val) -
                (omega m ^ (k * s.val) + omega m ^ ((m + 2 - k) * s.val))) /
                (omega m ^ r.val - omega m ^ s.val) =
              (omega m ^ (k * r.val) - omega m ^ (k * s.val)) / (omega m ^ r.val - omega m ^ s.val) +
              (omega m ^ ((m + 2 - k) * r.val) - omega m ^ ((m + 2 - k) * s.val)) /
                (omega m ^ r.val - omega m ^ s.val) := by ring
          rw [hsplit]
          calc ‖_ + _‖ ≤ ‖(omega m ^ (k * r.val) - omega m ^ (k * s.val)) / (omega m ^ r.val - omega m ^ s.val)‖ +
                ‖(omega m ^ ((m + 2 - k) * r.val) - omega m ^ ((m + 2 - k) * s.val)) /
                  (omega m ^ r.val - omega m ^ s.val)‖ := norm_add_le _ _
            _ ≤ (k : ℝ) + ((m + 2 - k : ℕ) : ℝ) := add_le_add (hpow_quot k r s hrs') (hpow_quot (m + 2 - k) r s hrs')
            _ = (m : ℝ) + 2 := by
                rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]; ring
  exact ⟨horth, hmass_hw, hlin_zero, hquad_re, hd_bound⟩

/-- **Explicit Constructive Strict Improvement for ALL `n ≥ 11` (`m ≥ 10`)** (`general_n_proof.md` §7):
    For every `m ≥ 10`, the explicit normalized Fourier perturbation `y = (z* + t h) / √(1 + b t²)`
    with `b = 1` (even `m`) or `b = 2` (odd `m`), `q = ⌊(m - 2)^2 / 4⌋`,
    `A_m = b m (q - m - 3) / 2 > 0`, `H = m + 2`, `N = m (m + 1) / 2`, and
    `t = min (1 / (2 H)) (A_m / (4 N H^3))` satisfies `mass y = m + 1`, `Function.Injective y`,
    and the explicit strict logarithmic gain
    `(2 * A_m / 3) * t ^ 2 ≤ log Δ_{m+1}(y) - log C_{m+1}` (hence `C_{m+1} < Δ_{m+1}(y)`). -/
theorem centeredRegular_strict_improvement_ge_eleven {m : ℕ} (hm : 10 ≤ m) :
    let q : ℕ := (m - 2) ^ 2 / 4
    let b : ℝ := if Even m then 1 else 2
    let A_m : ℝ := b * (m : ℝ) * (((q : ℝ) - (m : ℝ) - 3) / 2)
    let N : ℝ := (m : ℝ) * ((m : ℝ) + 1) / 2
    let H : ℝ := (m : ℝ) + 2
    let t : ℝ := min (1 / (2 * H)) (A_m / (4 * N * H ^ 3))
    0 < A_m ∧ 0 < t ∧
    ∃ y : Configuration (m + 1),
      mass y = (m : ℝ) + 1 ∧
      Function.Injective y ∧
      (2 * A_m / 3) * t ^ 2 ≤
        Real.log (distanceProduct y) - Real.log (centeredPolygonValue (m + 1)) ∧
      centeredPolygonValue (m + 1) < distanceProduct y := by
  intro q b A_m N H t
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> norm_num
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hH_pos : 0 < H := by dsimp only [H]; linarith
  have hq_ge : m + 4 ≤ q := by
    dsimp only [q]
    have h1 : 4 * (m + 4) ≤ (m - 2) ^ 2 := by
      have : (m - 2) ^ 2 + 4 * m = m ^ 2 + 4 := by
        zify [(by omega : 2 ≤ m)]; ring
      nlinarith
    omega
  have hq_gt : (m : ℝ) + 3 < (q : ℝ) := by
    have : ((m + 4 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    push_cast at this; linarith
  have hAm_pos : 0 < A_m := by
    dsimp only [A_m]
    exact mul_pos (mul_pos hb_pos hm_pos) (by linarith)
  have ht_pos : 0 < t := lt_min (div_pos one_pos (by linarith))
    (div_pos hAm_pos (mul_pos (mul_pos (by norm_num) hN_pos) (pow_pos hH_pos 3)))
  refine ⟨hAm_pos, ht_pos, ?_⟩
  let w := EightNineGlobal.centeredRegularConfig m
  let hw := improvePerturb m
  obtain ⟨horth, hmass_hw, hlin_zero, hquad_re, hd_bound⟩ := improvePerturb_props hm
  -- Construct normalized configuration y = √(((m+1)/m) / (1 + b t^2)) • (w + t • hw)
  have h1bt_pos : 0 < 1 + b * t ^ 2 := by nlinarith [hb_pos, sq_nonneg t]
  let cscale : ℝ := Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) * (1 + b * t ^ 2)))
  have hcscale_pos : 0 < cscale :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos hm_pos h1bt_pos))
  have hcscale_sq : cscale ^ 2 = ((m : ℝ) + 1) / ((m : ℝ) * (1 + b * t ^ 2)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (mul_pos hm_pos h1bt_pos).le)
  let u : Configuration (m + 1) := fun i => w i + (t : ℂ) * hw i
  let y : Configuration (m + 1) := scale (cscale : ℂ) u
  have hu_mass : mass u = (m : ℝ) * (1 + b * t ^ 2) := by
    unfold mass
    have hpt (i : Fin (m + 1)) :
        Complex.normSq (u i) = Complex.normSq (w i) + 2 * t * (conj (w i) * hw i).re + t ^ 2 * Complex.normSq (hw i) := by
      simp only [u, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have hcongr : (∑ i : Fin (m + 1), Complex.normSq (u i)) =
        ∑ i : Fin (m + 1), (Complex.normSq (w i) + 2 * t * (conj (w i) * hw i).re + t ^ 2 * Complex.normSq (hw i)) :=
      Finset.sum_congr rfl fun i _ => hpt i
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.re_sum, show (∑ i : Fin (m + 1), conj (w i) * hw i) = 0 from horth, Complex.zero_re,
      mul_zero, add_zero]
    change mass w + t ^ 2 * mass hw = _
    rw [EightNineGlobal.centeredRegularConfig_mass, show mass hw = b * (m : ℝ) from hmass_hw]; ring
  have hy_mass : mass y = (m : ℝ) + 1 := by
    rw [mass_scale, Complex.normSq_ofReal, ← sq, hcscale_sq, hu_mass,
      div_mul_cancel₀ _ (mul_pos hm_pos h1bt_pos).ne']
  have htH : t * H ≤ 1 / 2 := by
    have ht1 : t ≤ 1 / (2 * H) := min_le_left _ _
    have := (le_div_iff₀ (by linarith : 0 < 2 * H)).mp ht1
    linarith
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hwne : w i - w j ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (EightNineGlobal.centeredRegularConfig_injective h)
    have h1 : (1 : ℂ) + (t : ℂ) * ((hw i - hw j) / (w i - w j)) = 0 := by
      have hdiff : u i - u j = (w i - w j) * (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))) := by
        simp only [u]; field_simp [hwne]; ring
      rw [hij, sub_self] at hdiff
      exact (mul_eq_zero.mp hdiff.symm).resolve_left hwne
    have hnorm : ‖(t : ℂ) * ((hw i - hw j) / (w i - w j))‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_left (hd_bound i j hne) ht_pos.le).trans htH
    have hge := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * ((hw i - hw j) / (w i - w j))))
    simp only [sub_neg_eq_add, h1, norm_zero, norm_one, norm_neg] at hge
    linarith
  have hy_inj : Function.Injective y := fun i j hij =>
    hu_inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hcscale_pos.ne') hij)
  -- Compute log Δ(y) - log C_{m+1} explicitly!
  have hlog_gain : (2 * A_m / 3) * t ^ 2 ≤
      Real.log (distanceProduct y) - Real.log (centeredPolygonValue (m + 1)) := by
    have hpos_C : 0 < centeredPolygonValue (m + 1) := by
      rw [← centeredPolygonMassN_distanceProduct (by omega)]
      exact distanceProduct_pos (centeredPolygonMassN_injective (by omega))
    have hpos_w : 0 < distanceProduct w := distanceProduct_pos EightNineGlobal.centeredRegularConfig_injective
    have hpos_u : 0 < distanceProduct u := distanceProduct_pos hu_inj
    have hpos_y : 0 < distanceProduct y := distanceProduct_pos hy_inj
    have hpN : (pairCount (m + 1) : ℝ) = N := by
      rw [pairCount_formula]; dsimp only [N]; push_cast; ring
    have hratio_y : distanceProduct y / centeredPolygonValue (m + 1) =
        (1 + b * t ^ 2)⁻¹ ^ pairCount (m + 1) * (distanceProduct u / distanceProduct w) := by
      rw [← centeredPolygonMassN_distanceProduct (by omega)]
      have h1 : distanceProduct y = (cscale ^ 2) ^ pairCount (m + 1) * distanceProduct u := by
        rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq]
      have h2 : distanceProduct (centeredPolygonMassN m) =
          (((m : ℝ) + 1) / (m : ℝ)) ^ pairCount (m + 1) * distanceProduct w := by
        unfold centeredPolygonMassN
        rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq,
          Real.sq_sqrt (div_nonneg (by linarith) hm_pos.le)]
      rw [h1, h2, hcscale_sq]
      have hdiv : (((m : ℝ) + 1) / ((m : ℝ) * (1 + b * t ^ 2))) =
          (1 + b * t ^ 2)⁻¹ * (((m : ℝ) + 1) / (m : ℝ)) := by
        field_simp [hm_pos.ne', h1bt_pos.ne']
      rw [hdiv, mul_pow]
      have hne_fac : (((m : ℝ) + 1) / (m : ℝ)) ^ pairCount (m + 1) ≠ 0 :=
        pow_ne_zero _ (div_pos (by linarith) hm_pos).ne'
      field_simp [hne_fac, hpos_w.ne']
    have hlog_split : Real.log (distanceProduct y) - Real.log (centeredPolygonValue (m + 1)) =
        -N * Real.log (1 + b * t ^ 2) +
          pairSum (fun i j => Real.log (Complex.normSq (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))))) := by
      rw [← Real.log_div hpos_y.ne' hpos_C.ne', hratio_y,
        Real.log_mul (pow_pos (inv_pos.mpr h1bt_pos) _).ne' (div_pos hpos_u hpos_w).ne',
        Real.log_pow, Real.log_inv, hpN]
      have hlog_ratio : Real.log (distanceProduct u / distanceProduct w) =
          pairSum (fun i j => Real.log (Complex.normSq (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))))) := by
        have hprod_eq : distanceProduct u / distanceProduct w =
            ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
              if i < j then Complex.normSq (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))) else 1 := by
          unfold distanceProduct distanceSq
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs with hij
          · have hwne : w i - w j ≠ 0 :=
              sub_ne_zero.mpr fun h => (ne_of_lt hij) (EightNineGlobal.centeredRegularConfig_injective h)
            have hdiff : u i - u j = (w i - w j) * (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))) := by
              simp only [u]; field_simp [hwne]; ring
            rw [hdiff, Complex.normSq_mul, mul_div_cancel_left₀ _ (Complex.normSq_pos.mpr hwne).ne']
          · norm_num
        rw [hprod_eq, Real.log_prod]
        · unfold pairSum
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.log_prod]
          · refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          · intro j _; split_ifs with hij
            · have hwne : w i - w j ≠ 0 :=
                sub_ne_zero.mpr fun h => (ne_of_lt hij) (EightNineGlobal.centeredRegularConfig_injective h)
              have hune : u i - u j ≠ 0 := sub_ne_zero.mpr fun h => (ne_of_lt hij) (hu_inj h)
              have hdiff : u i - u j = (w i - w j) * (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))) := by
                simp only [u]; field_simp [hwne]; ring
              have h1ne : 1 + (t : ℂ) * ((hw i - hw j) / (w i - w j)) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hdiff; exact hune hdiff
              exact (Complex.normSq_pos.mpr h1ne).ne'
            · exact one_ne_zero
        · intro i _
          refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
          split_ifs with hij
          · have hwne : w i - w j ≠ 0 :=
              sub_ne_zero.mpr fun h => (ne_of_lt hij) (EightNineGlobal.centeredRegularConfig_injective h)
            have hune : u i - u j ≠ 0 := sub_ne_zero.mpr fun h => (ne_of_lt hij) (hu_inj h)
            have hdiff : u i - u j = (w i - w j) * (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))) := by
              simp only [u]; field_simp [hwne]; ring
            have h1ne : 1 + (t : ℂ) * ((hw i - hw j) / (w i - w j)) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hdiff; exact hune hdiff
            exact (Complex.normSq_pos.mpr h1ne).ne'
          · exact one_ne_zero
      rw [hlog_ratio]; ring
    rw [hlog_split]
    -- Apply log_normSq_one_add_ge termwise to every pair i < j!
    have hpair_lb :
        pairSum (fun i j =>
            2 * t * ((hw i - hw j) / (w i - w j)).re -
            t ^ 2 * (((hw i - hw j) / (w i - w j)) ^ 2).re -
            (4 / 3 : ℝ) * H ^ 3 * t ^ 3) ≤
        pairSum (fun i j => Real.log (Complex.normSq (1 + (t : ℂ) * ((hw i - hw j) / (w i - w j))))) := by
      unfold pairSum
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · have hne : i ≠ j := ne_of_lt hij
        let z0 : ℂ := (t : ℂ) * ((hw i - hw j) / (w i - w j))
        have hz0_norm : ‖z0‖ ≤ t * H := by
          dsimp only [z0]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          exact mul_le_mul_of_nonneg_left (hd_bound i j hne) ht_pos.le
        have hstep := log_normSq_one_add_ge (hz0_norm.trans htH)
        have hre1 : z0.re = t * ((hw i - hw j) / (w i - w j)).re := by
          dsimp only [z0]; simp [Complex.mul_re]
        have hre2 : (z0 ^ 2).re = t ^ 2 * (((hw i - hw j) / (w i - w j)) ^ 2).re := by
          dsimp only [z0]
          rw [mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        have hcube : ‖z0‖ ^ 3 ≤ H ^ 3 * t ^ 3 := by
          calc ‖z0‖ ^ 3 ≤ (t * H) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz0_norm 3
            _ = H ^ 3 * t ^ 3 := by ring
        linarith
      · exact le_rfl
    have hpair_eval :
        pairSum (fun i j =>
            2 * t * ((hw i - hw j) / (w i - w j)).re -
            t ^ 2 * (((hw i - hw j) / (w i - w j)) ^ 2).re -
            (4 / 3 : ℝ) * H ^ 3 * t ^ 3) =
        -(b * (m : ℝ) * (1 - (q : ℝ) / 2)) * t ^ 2 - (4 / 3 : ℝ) * N * H ^ 3 * t ^ 3 := by
      have hlin_re : pairSum (fun i j => ((hw i - hw j) / (w i - w j)).re) = 0 := by
        rw [← pairSumC_re, hlin_zero, Complex.zero_re]
      have hconst : pairSum (fun _ _ : Fin (m + 1) => (1 : ℝ)) = N := by
        rw [← hpN]
        unfold pairCount pairSum
        push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
      have hsplit : pairSum (fun i j =>
            2 * t * ((hw i - hw j) / (w i - w j)).re -
            t ^ 2 * (((hw i - hw j) / (w i - w j)) ^ 2).re -
            (4 / 3 : ℝ) * H ^ 3 * t ^ 3) =
          (2 * t) * pairSum (fun i j => ((hw i - hw j) / (w i - w j)).re) -
          t ^ 2 * pairSum (fun i j => (((hw i - hw j) / (w i - w j)) ^ 2).re) -
          ((4 / 3 : ℝ) * H ^ 3 * t ^ 3) * pairSum (fun _ _ : Fin (m + 1) => (1 : ℝ)) := by
        unfold pairSum
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsplit, hlin_re, hquad_re, hconst]; ring
    have hlog_norm : Real.log (1 + b * t ^ 2) ≤ b * t ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos h1bt_pos]
    have hcoeff_id : -N * (b * t ^ 2) - b * (m : ℝ) * (1 - (q : ℝ) / 2) * t ^ 2 = A_m * t ^ 2 := by
      dsimp only [A_m, N]; ring
    have ht_cub : (4 / 3 : ℝ) * N * H ^ 3 * t ^ 3 ≤ (A_m / 3) * t ^ 2 := by
      have ht2 : t ≤ A_m / (4 * N * H ^ 3) := min_le_right _ _
      have hden_pos : 0 < 4 * N * H ^ 3 := mul_pos (mul_pos (by norm_num) hN_pos) (pow_pos hH_pos 3)
      have hmul := (le_div_iff₀ hden_pos).mp ht2
      have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
      calc (4 / 3 : ℝ) * N * H ^ 3 * t ^ 3 = (1 / 3) * (t * (4 * N * H ^ 3)) * t ^ 2 := by ring
        _ ≤ (1 / 3) * A_m * t ^ 2 := by
            have h1 : (1 / 3 : ℝ) * (t * (4 * N * H ^ 3)) ≤ (1 / 3) * A_m := by linarith
            exact mul_le_mul_of_nonneg_right h1 hsq_nn
        _ = (A_m / 3) * t ^ 2 := by ring
    rw [hpair_eval] at hpair_lb
    have hnorm_term : -N * (b * t ^ 2) ≤ -N * Real.log (1 + b * t ^ 2) := by
      have := mul_le_mul_of_nonneg_left hlog_norm hN_pos.le
      linarith
    linarith [hnorm_term, hpair_lb, hcoeff_id, ht_cub]
  refine ⟨y, hy_mass, hy_inj, hlog_gain, ?_⟩
  have hpos_C : 0 < centeredPolygonValue (m + 1) := by
    rw [← centeredPolygonMassN_distanceProduct (by omega)]
    exact distanceProduct_pos (centeredPolygonMassN_injective (by omega))
  have hpos_y : 0 < distanceProduct y := distanceProduct_pos hy_inj
  have hgain_pos : 0 < (2 * A_m / 3) * t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos ht_pos)
  exact (Real.log_lt_log_iff hpos_C hpos_y).mp (by linarith)

/-- **Unified ALL-`n ≥ 10` Global Suboptimality of Centered Regular Polygons**
    (`general_n_proof.md` §§5 & 7):
    For EVERY `m ≥ 9` (`n = m + 1 ≥ 10`), there exists a mass-`(m + 1)` configuration `y`
    strictly beating `centeredPolygonValue (m + 1)`, so `centeredPolygonMassN m` is NEVER a
    global maximizer! -/
theorem centeredPolygon_not_maximizer_ge_ten {m : ℕ} (hm : 9 ≤ m) :
    (∃ y : Configuration (m + 1),
        mass y = (m : ℝ) + 1 ∧ centeredPolygonValue (m + 1) < distanceProduct y) ∧
    ¬ IsMaximizer ((m : ℝ) + 1) (centeredPolygonMassN m) := by
  have hex : ∃ y : Configuration (m + 1),
      mass y = (m : ℝ) + 1 ∧ centeredPolygonValue (m + 1) < distanceProduct y := by
    by_cases hm9 : m = 9
    · subst hm9
      refine ⟨twoRingTen, by rw [twoRingTen_mass]; norm_num, ?_⟩
      have hpos : 0 < centeredPolygonValue 10 := by
        rw [← centeredPolygonMassN_distanceProduct (m := 9) (by norm_num)]
        exact distanceProduct_pos (centeredPolygonMassN_injective (by norm_num))
      linarith [twoRingTen_beats_centeredPolygon_ratio]
    · obtain ⟨_, _, y, hym, _, _, hlt⟩ := centeredRegular_strict_improvement_ge_eleven (m := m) (by omega)
      exact ⟨y, hym, hlt⟩
  refine ⟨hex, fun hmax => ?_⟩
  obtain ⟨y, hym, hlt⟩ := hex
  have hle := hmax.2 y hym
  rw [centeredPolygonMassN_distanceProduct (by omega)] at hle
  linarith

/-! ### Part 3: Exact Collinear Hermite Benchmark (`general_n_proof.md` §8) -/

/-- Exact closed-form collinear mass-`n` maximum `R_n = (∏_{k=1}^n k^k) / (n - 1)^{n(n-1)/2}`. -/
def collinearMax (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 1 n, (k : ℝ) ^ k) / ((n : ℝ) - 1) ^ (n * (n - 1) / 2)

/-- Collinear stationarity at mass `n`: `x` is injective and satisfies
    `∑_{j ≠ i} 1 / (x_i - x_j) = ((n - 1) / 2) * x_i` for every `i`. -/
def CollinearStationary (n : ℕ) (x : Fin n → ℝ) : Prop :=
  Function.Injective x ∧
  ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) = ((n : ℝ) - 1) / 2 * x i

/-- Gaussian-regularized collinear logarithmic energy `2 ∑_{i<j} log(x_j - x_i) - ((n-1)/2) ∑ x_i^2`. -/
def collinearEnergy (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  2 * pairSum (fun i j => Real.log (x j - x i)) - ((n : ℝ) - 1) / 2 * ∑ i : Fin n, x i ^ 2

/-- Automatic zero-sum and mass-`n` identities for any collinear stationary configuration (`n ≥ 2`). -/
theorem collinear_stationary_sum_and_mass {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : CollinearStationary n x) :
    (∑ i : Fin n, x i) = 0 ∧ (∑ i : Fin n, x i ^ 2) = (n : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hhelper (f : Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.mem_erase.mp hj).1.symm).symm
  -- 1. Zero sum
  have hsum0 : (∑ i : Fin n, x i) = 0 := by
    have h1 : ((n : ℝ) - 1) / 2 * (∑ i : Fin n, x i) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hx.2 i).symm
    have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) = 0 := by
      have hsym : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else (x i - x j)⁻¹) =
          -(∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else (x i - x j)⁻¹) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (Ne.symm hij), if_neg hij, show x j - x i = -(x i - x j) by ring, inv_neg]
      rw [hhelper]; linarith
    nlinarith
  -- 2. Mass = n
  have hmass : (∑ i : Fin n, x i ^ 2) = (n : ℝ) := by
    have h1 : ((n : ℝ) - 1) / 2 * (∑ i : Fin n, x i ^ 2) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * (x i - x j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hx.2 i]; ring
    have h2 : 2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * (x i - x j)⁻¹) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      rw [hhelper, two_mul]
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hmerge : (∑ i : Fin n, ((∑ j : Fin n, if i = j then (0 : ℝ) else x i * (x i - x j)⁻¹) +
          ∑ j : Fin n, if j = i then (0 : ℝ) else x j * (x j - x i)⁻¹)) =
          ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp only [if_neg hij, if_neg (Ne.symm hij)]
          have hne : x i - x j ≠ 0 := sub_ne_zero.mpr fun h => hij (hx.1 h)
          rw [show x j - x i = -(x i - x j) by ring, inv_neg]
          field_simp [hne]; ring
      rw [hmerge]
      have hrow (i : Fin n) : (∑ j : Fin n, if i = j then (0 : ℝ) else (1 : ℝ)) = (n : ℝ) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
        have h1' : (∑ j ∈ Finset.univ.erase i, if i = j then (0 : ℝ) else 1) =
            ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
        rw [h1', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      simp [hrow]; ring
    nlinarith
  exact ⟨hsum0, hmass⟩

/-- **First-Order Global Strict-Concavity Upper Bound** (`general_n_proof.md` §8):
    For any ordered collinear stationary point `x` (`StrictMono x`) and ANY ordered `y` (`StrictMono y`),
    `collinearEnergy n y - collinearEnergy n x ≤ -((n - 1) / 2) * ∑ (y_i - x_i)^2`. -/
theorem collinear_energy_global_bound {n : ℕ} (_hn : 2 ≤ n) {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_stat : CollinearStationary n x) (hy_mono : StrictMono y) :
    collinearEnergy n y - collinearEnergy n x ≤
      -((n : ℝ) - 1) / 2 * ∑ i : Fin n, (y i - x i) ^ 2 := by
  have hlog_le :
      2 * pairSum (fun i j => Real.log (y j - y i)) - 2 * pairSum (fun i j => Real.log (x j - x i)) ≤
      2 * pairSum (fun i j => ((y j - x j) - (y i - x i)) / (x j - x i)) := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    unfold pairSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · have hxp : 0 < x j - x i := sub_pos.mpr (hx_mono hij)
      have hyp : 0 < y j - y i := sub_pos.mpr (hy_mono hij)
      rw [← Real.log_div hyp.ne' hxp.ne']
      calc Real.log ((y j - y i) / (x j - x i))
          ≤ (y j - y i) / (x j - x i) - 1 := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
        _ = ((y j - x j) - (y i - x i)) / (x j - x i) := by field_simp [hxp.ne']; ring
    · linarith
  -- Antisymmetric summation: 2 * pairSum (((y j - x j) - (y i - x i)) / (x j - x i)) = 2 * ∑_i (y i - x i) ∑_{j≠i} 1/(x i - x j)
  have hlin_id :
      2 * pairSum (fun i j => ((y j - x j) - (y i - x i)) / (x j - x i)) =
        ((n : ℝ) - 1) * ∑ i : Fin n, x i * (y i - x i) := by
    let G (i j : Fin n) : ℝ := if i = j then 0 else ((y j - x j) - (y i - x i)) / (x j - x i)
    have hGsym (i j : Fin n) : G i j = G j i := by
      by_cases hij : i = j
      · subst hij; simp [G]
      · simp only [G, if_neg hij, if_neg (Ne.symm hij)]
        rw [show (y i - x i) - (y j - x j) = -((y j - x j) - (y i - x i)) by ring,
          show x i - x j = -(x j - x i) by ring, neg_div_neg_eq]
    have htw := twice_pairSum G hGsym
    have hdiag : (∑ i : Fin n, G i i) = 0 := by simp [G]
    rw [hdiag, sub_zero] at htw
    have hpeq : pairSum (fun i j => ((y j - x j) - (y i - x i)) / (x j - x i)) = pairSum G := by
      unfold pairSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · simp [G, ne_of_lt hij]
      · rfl
    rw [hpeq, htw]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, G i j) =
        2 * ∑ i : Fin n, (y i - x i) * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, G i j) =
          (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (y j - x j) / (x j - x i)) +
          (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (y i - x i) / (x i - x j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [G]
        · simp only [G, if_neg hij]
          have hne : x j - x i ≠ 0 := sub_ne_zero.mpr fun h => hij (hx_stat.1 h.symm)
          rw [show x i - x j = -(x j - x i) by ring]
          field_simp [hne]; ring
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else (y j - x j) / (x j - x i)) =
          ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else (y i - x i) / (x i - x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [h1, hswap, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Finset.mem_erase.mp hj).1.symm, div_eq_mul_inv]
    rw [hsplit]
    have hstat : (∑ i : Fin n, (y i - x i) * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
        (((n : ℝ) - 1) / 2) * ∑ i : Fin n, x i * (y i - x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hx_stat.2 i]; ring
    rw [hstat]; ring
  have hquad_id :
      ((n : ℝ) - 1) / 2 * (∑ i : Fin n, y i ^ 2) - ((n : ℝ) - 1) / 2 * (∑ i : Fin n, x i ^ 2) =
        ((n : ℝ) - 1) * (∑ i : Fin n, x i * (y i - x i)) +
        ((n : ℝ) - 1) / 2 * (∑ i : Fin n, (y i - x i) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  unfold collinearEnergy
  linarith [hlog_le, hlin_id, hquad_id]

/-- Uniqueness of the ordered collinear stationary point (`n ≥ 2`). -/
theorem collinear_stationary_unique {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) (hx_stat : CollinearStationary n x)
    (hy_mono : StrictMono y) (hy_stat : CollinearStationary n y) : x = y := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := collinear_energy_global_bound hn hx_mono hx_stat hy_mono
  have h2 := collinear_energy_global_bound hn hy_mono hy_stat hx_mono
  have hsum_eq : (∑ i : Fin n, (y i - x i) ^ 2) = 0 := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, (y i - x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsym : (∑ i : Fin n, (x i - y i) ^ 2) = ∑ i : Fin n, (y i - x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsym] at h2
    nlinarith
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum_eq i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hi]

/-! #### Monic Nodal Polynomial Logarithmic Derivative & Rescaled Hermite ODE -/

private lemma prod_X_sub_C_monic {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (x i))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)

private lemma prod_X_sub_C_natDegree {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (x i))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))]
  simp

private lemma prod_X_sub_C_deriv_eval {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∏ j : Fin n, (X - C (x j))).derivative.eval (x i) =
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  let Q : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  have hsplit : (∏ j : Fin n, (X - C (x j))) = (X - C (x i)) * Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ i)).symm
  rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero]
  simp [Q, eval_prod]

private lemma prod_X_sub_C_deriv2_eval {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n) :
    (∏ j : Fin n, (X - C (x j))).derivative.derivative.eval (x i) =
      2 * (∏ j ∈ Finset.univ.erase i, (x i - x j)) * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
  let Q : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  have hsplit : (∏ j : Fin n, (X - C (x j))) = (X - C (x i)) * Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ i)).symm
  have hd1 : ((X - C (x i)) * Q).derivative = Q + (X - C (x i)) * Q.derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hd2 : (Q + (X - C (x i)) * Q.derivative).derivative =
      2 * Q.derivative + (X - C (x i)) * Q.derivative.derivative := by
    rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]; ring
  rw [hsplit, hd1, hd2, eval_add, eval_mul, eval_ofNat, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero]
  -- Evaluate Q'(x i) = ∑_{j ≠ i} ∏_{k ≠ i, j} (x i - x k)
  have hQ' : Q.derivative.eval (x i) =
      (∏ j ∈ Finset.univ.erase i, (x i - x j)) * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
    have hprod_d : ∀ (S : Finset (Fin n)),
        (∏ j ∈ S, (X - C (x j))).derivative.eval (x i) =
          ∑ j ∈ S, ∏ k ∈ S.erase j, (x i - x k) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, eval_add, eval_mul,
          eval_sub, eval_X, eval_C, eval_prod, ih, Finset.sum_insert has, Finset.erase_insert has,
          Finset.mul_sum]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => by simp
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hja : a ≠ j := fun h => has (h ▸ hj)
          rw [Finset.erase_insert_of_ne hja, Finset.prod_insert (by simp [has])]
    rw [hprod_d (Finset.univ.erase i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => x i - x k) hj]
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hx h.symm)
    field_simp [hne]
  rw [hQ']; ring

/-- Helper: if a polynomial `P : ℝ[X]` vanishes at `n` distinct points `x : Fin n → ℝ`,
    then `∏ i, (X - C (x i)) ∣ P`. -/
private lemma prod_X_sub_C_dvd_of_eval_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {P : ℝ[X]} (hP : ∀ i : Fin n, P.eval (x i) = 0) :
    (∏ i : Fin n, (X - C (x i))) ∣ P := by
  have hS : ∀ S : Finset (Fin n), (∏ i ∈ S, (X - C (x i))) ∣ P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      obtain ⟨R, hR⟩ := ih
      have hRa : R.eval (x a) = 0 := by
        have hev := congrArg (Polynomial.eval (x a)) hR
        rw [hP a, eval_mul, eval_prod] at hev
        have hne : (∏ i ∈ s, (X - C (x i)).eval (x a)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
          simp only [eval_sub, eval_X, eval_C]
          exact sub_ne_zero.mpr fun h => has (hx h ▸ hi)
        exact (mul_eq_zero.mp hev.symm).resolve_left hne
      obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hRa
      refine ⟨T, ?_⟩
      rw [Finset.prod_insert has, hR, hT]; ring
  exact hS Finset.univ

/-- **Rescaled Hermite ODE for Every Collinear Stationary Point** (`general_n_proof.md` §8):
    For any collinear stationary `x : Fin n → ℝ` (`n ≥ 2`), its monic nodal polynomial
    `p = ∏ i, (X - C (x i))` satisfies `p'' - (n - 1) X p' + n (n - 1) p = 0`. -/
theorem collinear_stationary_hermite_ode {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : CollinearStationary n x) :
    let p : ℝ[X] := ∏ i : Fin n, (X - C (x i))
    p.derivative.derivative - C ((n : ℝ) - 1) * X * p.derivative +
      C ((n : ℝ) * ((n : ℝ) - 1)) * p = 0 := by
  intro p
  let Q : ℝ[X] := p.derivative.derivative - C ((n : ℝ) - 1) * X * p.derivative +
      C ((n : ℝ) * ((n : ℝ) - 1)) * p
  have hQ_roots (i : Fin n) : Q.eval (x i) = 0 := by
    dsimp only [Q]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
    have hp0 : p.eval (x i) = 0 := by
      dsimp only [p]; rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hp0, mul_zero, add_zero, prod_X_sub_C_deriv2_eval hx.1 i, prod_X_sub_C_deriv_eval x i, hx.2 i]
    ring
  have hdvd : p ∣ Q := prod_X_sub_C_dvd_of_eval_zero hx.1 hQ_roots
  -- Check that Q has degree < n (leading terms of X p' and n p cancel!)
  have hp_deg : p.natDegree = n := prod_X_sub_C_natDegree x
  have hp_monic : p.Monic := prod_X_sub_C_monic x
  have hQ_coeff : ∀ k : ℕ, n ≤ k → Q.coeff k = 0 := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    dsimp only [Q]
    rw [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul]
    have h1 : p.derivative.derivative.coeff (k' + 1) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hd1 : p.derivative.natDegree ≤ n - 1 := by
        calc p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
          _ = n - 1 := by rw [hp_deg]
      have hd2 : p.derivative.derivative.natDegree ≤ n - 2 := by
        calc p.derivative.derivative.natDegree ≤ p.derivative.natDegree - 1 :=
              Polynomial.natDegree_derivative_le p.derivative
          _ ≤ n - 2 := by omega
      omega
    rw [h1, zero_sub, Polynomial.coeff_derivative]
    by_cases hkn : k' + 1 = n
    · have hp_lead : p.coeff (k' + 1) = 1 := by rw [hkn, ← hp_deg]; exact hp_monic.leadingCoeff
      have hkcast : ((k' : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hkn
      rw [hp_lead, hkcast]; ring
    · have hgt : n < k' + 1 := lt_of_le_of_ne hk (Ne.symm hkn)
      have hpk : p.coeff (k' + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp_deg]; exact hgt)
      rw [hpk]; ring
  change Q = 0
  by_contra hQne
  obtain ⟨R, hR⟩ := hdvd
  have hRne : R ≠ 0 := fun h => hQne (by rw [hR, h, mul_zero])
  have hdegQ : n ≤ Q.natDegree := by
    rw [hR, Polynomial.natDegree_mul hp_monic.ne_zero hRne, hp_deg]; omega
  have hlead : Q.coeff Q.natDegree = 0 := hQ_coeff Q.natDegree hdegQ
  exact Polynomial.leadingCoeff_ne_zero.mpr hQne hlead

/-! #### Monic Physicists' Hermite Polynomials, Simple Real Roots & Exact Discriminant -/

/-- Monic physicists' Hermite polynomials: `h_0 = 1`, `h_1 = X`,
    `h_{k+2} = X * h_{k+1} - ((k + 1) / 2) * h_k`. -/
def monicHermite : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * monicHermite (k + 1) - C (((k + 1 : ℕ) : ℝ) / 2) * monicHermite k

theorem monicHermite_monic_and_deg (k : ℕ) :
    (monicHermite k).Monic ∧ (monicHermite k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      unfold monicHermite
      have hm1 : (X * monicHermite (m + 1)).Monic := Polynomial.monic_X.mul h1.1
      have hd1 : (X * monicHermite (m + 1)).natDegree = m + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.monic_X.ne_zero h1.1.ne_zero, Polynomial.natDegree_X, h1.2]; omega
      have hd0 : (C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m).degree < (X * monicHermite (m + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
        by_cases hc : C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m = 0
        · rw [hc, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hc]
          have hle : (C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m).natDegree ≤ m := by
            calc (C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m).natDegree
                ≤ (C (((m + 1 : ℕ) : ℝ) / 2)).natDegree + (monicHermite m).natDegree := Polynomial.natDegree_mul_le
              _ = m := by rw [Polynomial.natDegree_C, zero_add, h0.2]
          exact_mod_cast (by omega : _ < m + 2)
      refine ⟨?_, ?_⟩
      · exact Polynomial.Monic.sub_of_left hm1 hd0
      · have hdeg := Polynomial.degree_sub_eq_left_of_degree_lt hd0
        rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1] at hdeg
        exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

theorem monicHermite_deriv (k : ℕ) :
    (monicHermite (k + 1)).derivative = C ((k + 1 : ℕ) : ℝ) * monicHermite k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [monicHermite]
    | 1 =>
      change (X * X - C (((1 : ℕ) : ℝ) / 2) * 1).derivative = C ((2 : ℕ) : ℝ) * X
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C_mul, Polynomial.derivative_one, mul_zero, sub_zero, one_mul, mul_one]
      have h2 : C ((2 : ℕ) : ℝ) = (2 : ℝ[X]) := by rw [Nat.cast_ofNat, map_ofNat]
      rw [h2]; ring
    | r + 2 =>
      change (X * monicHermite (r + 2) - C (((r + 2 : ℕ) : ℝ) / 2) * monicHermite (r + 1)).derivative = _
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.derivative_C_mul, ih (r + 1) (by omega), ih r (by omega)]
      have hrec : monicHermite (r + 2) = X * monicHermite (r + 1) - C (((r + 1 : ℕ) : ℝ) / 2) * monicHermite r := rfl
      have hC1 : C (((r + 2 : ℕ) : ℝ) / 2) * C ((r + 1 : ℕ) : ℝ) =
          C ((r + 2 : ℕ) : ℝ) * C (((r + 1 : ℕ) : ℝ) / 2) := by
        rw [← C_mul, ← C_mul]; congr 1; ring
      have hC2 : C ((r + 3 : ℕ) : ℝ) = 1 + C ((r + 2 : ℕ) : ℝ) := by
        rw [← C_1, ← C_add]; congr 1; push_cast; ring
      calc monicHermite (r + 2) + X * (C ((r + 2 : ℕ) : ℝ) * monicHermite (r + 1)) -
              C (((r + 2 : ℕ) : ℝ) / 2) * (C ((r + 1 : ℕ) : ℝ) * monicHermite r)
          = monicHermite (r + 2) + C ((r + 2 : ℕ) : ℝ) *
              (X * monicHermite (r + 1) - C (((r + 1 : ℕ) : ℝ) / 2) * monicHermite r) := by
            rw [← mul_assoc (C (((r + 2 : ℕ) : ℝ) / 2)), hC1]; ring
        _ = monicHermite (r + 2) + C ((r + 2 : ℕ) : ℝ) * monicHermite (r + 2) := by rw [← hrec]
        _ = C ((r + 3 : ℕ) : ℝ) * monicHermite (r + 2) := by rw [hC2]; ring

/-- Parity identity `h_k(-x) = (-1)^k * h_k(x)`. -/
private lemma monicHermite_eval_neg (k : ℕ) (x : ℝ) :
    (monicHermite k).eval (-x) = (-1 : ℝ) ^ k * (monicHermite k).eval x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [monicHermite]
    | 1 => simp [monicHermite]
    | m + 2 =>
      unfold monicHermite
      simp only [eval_sub, eval_mul, eval_X, eval_C, ih (m + 1) (by omega), ih m (by omega)]
      ring

theorem monicHermite_ode (k : ℕ) :
    (monicHermite k).derivative.derivative - C 2 * X * (monicHermite k).derivative +
      C (2 * (k : ℝ)) * monicHermite k = 0 := by
  match k with
  | 0 => simp [monicHermite]
  | 1 => simp [monicHermite]
  | m + 2 =>
    have hd1 := monicHermite_deriv (m + 1)
    have hd2 : (monicHermite (m + 2)).derivative.derivative =
        C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * monicHermite m := by
      rw [hd1, Polynomial.derivative_C_mul, monicHermite_deriv m, ← mul_assoc, ← C_mul]
    rw [hd2, hd1]
    have hrec : monicHermite (m + 2) = X * monicHermite (m + 1) - C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m := rfl
    rw [hrec]
    have hC1 : C (2 * ((m + 2 : ℕ) : ℝ)) = C 2 * C ((m + 2 : ℕ) : ℝ) := by rw [C_mul]
    have hC2 : C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        C 2 * C ((m + 2 : ℕ) : ℝ) * C (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [← C_mul, ← C_mul]; congr 1; ring
    rw [hC1, hC2]; ring

/-- **Existence of `n` Simple Real Roots of `monicHermite n`** (via IVT strict interlacing):
    For every `n : ℕ`, there exists a strictly increasing `r : Fin n → ℝ` such that
    `monicHermite n = ∏ i : Fin n, (X - C (r i))`. -/
theorem monicHermite_exists_strictMono_roots (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ monicHermite n = ∏ i : Fin n, (X - C (r i)) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [monicHermite]⟩
  | succ k ih =>
    match k with
    | 0 =>
      refine ⟨fun _ => 0, fun i j hij => absurd hij (by omega), ?_⟩
      simp [monicHermite]
    | m + 1 =>
      obtain ⟨r, hr_mono, hr_fac⟩ := ih
      -- Sign of h_{m+2}(r_j) is strictly (-1)^(m + 1 - j)
      have hsign_r (j : Fin (m + 1)) :
          0 < (-1 : ℝ) ^ (m + 1 - j.val) * (monicHermite (m + 2)).eval (r j) := by
        have hrec : (monicHermite (m + 2)).eval (r j) =
            -(((m + 1 : ℕ) : ℝ) / 2) * (monicHermite m).eval (r j) := by
          have h0 : (monicHermite (m + 1)).eval (r j) = 0 := by
            rw [hr_fac, eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
          change (X * monicHermite (m + 1) - C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m).eval (r j) = _
          simp [h0]
        have hderiv : (monicHermite (m + 1)).derivative.eval (r j) =
            ((m + 1 : ℕ) : ℝ) * (monicHermite m).eval (r j) := by
          rw [monicHermite_deriv m, eval_mul, eval_C]
        have hprod_d : (monicHermite (m + 1)).derivative.eval (r j) =
            ∏ i ∈ Finset.univ.erase j, (r j - r i) := by
          rw [hr_fac]; exact prod_X_sub_C_deriv_eval r j
        have hsign_prod : 0 < (-1 : ℝ) ^ (m - j.val) * ∏ i ∈ Finset.univ.erase j, (r j - r i) := by
          let S_lt := (Finset.univ.erase j).filter (fun i : Fin (m + 1) => i < j)
          let S_gt := (Finset.univ.erase j).filter (fun i : Fin (m + 1) => j < i)
          have hdisj : Disjoint S_lt S_gt := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := (Finset.mem_filter.mp hi1).2
            have h2 := (Finset.mem_filter.mp hi2).2
            exact lt_asymm h1 h2
          have hunion : S_lt ∪ S_gt = Finset.univ.erase j := by
            ext i; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨hne, hlt⟩
              · exact Or.inr ⟨hne, hgt⟩
          have hcard_gt : S_gt.card = m - j.val := by
            have hbij : S_gt.card = (Finset.Ioo j.val (m + 1)).card := by
              refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi
                have h := (Finset.mem_filter.mp hi).2
                exact Finset.mem_Ioo.mpr ⟨h, i.isLt⟩
              · intro x _ y _ hxy; exact Fin.ext hxy
              · intro a ha
                simp only [Finset.mem_Ioo] at ha
                refine ⟨⟨a, ha.2⟩, ?_, rfl⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ha.1⟩
            rw [hbij, Nat.card_Ioo]; omega
          have hprod_eq : (-1 : ℝ) ^ (m - j.val) * ∏ i ∈ Finset.univ.erase j, (r j - r i) =
              (∏ i ∈ S_lt, (r j - r i)) * (∏ i ∈ S_gt, (r i - r j)) := by
            rw [← hunion, Finset.prod_union hdisj, ← hcard_gt]
            have hneg : (-1 : ℝ) ^ S_gt.card * ∏ i ∈ S_gt, (r j - r i) = ∏ i ∈ S_gt, (r i - r j) := by
              rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => by ring
            calc (-1 : ℝ) ^ S_gt.card * ((∏ i ∈ S_lt, (r j - r i)) * ∏ i ∈ S_gt, (r j - r i))
                = (∏ i ∈ S_lt, (r j - r i)) * ((-1 : ℝ) ^ S_gt.card * ∏ i ∈ S_gt, (r j - r i)) := by ring
              _ = (∏ i ∈ S_lt, (r j - r i)) * ∏ i ∈ S_gt, (r i - r j) := by rw [hneg]
          rw [hprod_eq]
          refine mul_pos (Finset.prod_pos fun i hi => sub_pos.mpr (hr_mono (Finset.mem_filter.mp hi).2))
            (Finset.prod_pos fun i hi => sub_pos.mpr (hr_mono (Finset.mem_filter.mp hi).2))
        have hexp : m + 1 - j.val = (m - j.val) + 1 := by omega
        rw [hrec, hexp, pow_succ]
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hhm : 0 < (-1 : ℝ) ^ (m - j.val) * (monicHermite m).eval (r j) := by
          have : (-1 : ℝ) ^ (m - j.val) * ((monicHermite (m + 1)).derivative.eval (r j)) =
              ((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (m - j.val) * (monicHermite m).eval (r j)) := by
            rw [hderiv]; ring
          rw [hprod_d] at this
          nlinarith
        have hrearr : (-1 : ℝ) ^ (m - j.val) * (-1) * (-(((m + 1 : ℕ) : ℝ) / 2) * (monicHermite m).eval (r j)) =
            (((m + 1 : ℕ) : ℝ) / 2) * ((-1 : ℝ) ^ (m - j.val) * (monicHermite m).eval (r j)) := by ring
        rw [hrearr]
        exact mul_pos (by linarith) hhm
      -- Pick M > max(|r 0|, |r (Fin.last m)|) such that h_{m+2}(M) > 0
      have htend : Filter.Tendsto (fun x : ℝ => (monicHermite (m + 2)).eval x) Filter.atTop Filter.atTop := by
        have hmd := monicHermite_monic_and_deg (m + 2)
        refine Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ ?_ ?_
        · rw [Polynomial.degree_eq_natDegree hmd.1.ne_zero, hmd.2]; exact_mod_cast (by omega : 0 < m + 2)
        · rw [hmd.1.leadingCoeff]; exact zero_le_one
      have hM_exists : ∃ M : ℝ, max |r 0| |r (Fin.last m)| < M ∧ 0 < (monicHermite (m + 2)).eval M := by
        have hev := (Filter.tendsto_atTop.mp htend) 1
        rw [Filter.eventually_atTop] at hev
        obtain ⟨B, hB⟩ := hev
        let M : ℝ := max B (max |r 0| |r (Fin.last m)| + 1)
        refine ⟨M, ?_, ?_⟩
        · have : max |r 0| |r (Fin.last m)| + 1 ≤ M := le_max_right _ _
          linarith
        · have : 1 ≤ (monicHermite (m + 2)).eval M := hB M (le_max_left _ _)
          linarith
      obtain ⟨M, hM_gt, hM_pos⟩ := hM_exists
      -- Extended strictly increasing grid a : Fin (m + 3) → ℝ = (-M, r_0, ..., r_m, M)
      let a : Fin (m + 3) → ℝ := fun idx =>
        if h0 : idx.val = 0 then -M
        else if hlast : idx.val = m + 2 then M
        else r ⟨idx.val - 1, by omega⟩
      have ha_mono : StrictMono a := by
        intro i j hij
        have hij' : i.val < j.val := hij
        dsimp only [a]
        split_ifs with hi0 hil hj0 hjl hj0' hjl'
        · omega
        · have h0_nn : 0 ≤ |r 0| := abs_nonneg _
          have hM_p : 0 < M := lt_of_le_of_lt (h0_nn.trans (le_max_left _ _)) hM_gt
          linarith
        · have hle : r 0 ≤ r ⟨j.val - 1, by omega⟩ := hr_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          have habs : -|r 0| ≤ r 0 := neg_abs_le _
          have hM0 : |r 0| < M := lt_of_le_of_lt (le_max_left _ _) hM_gt
          linarith
        · omega
        · omega
        · omega
        · omega
        · have hle : r ⟨i.val - 1, by omega⟩ ≤ r (Fin.last m) := hr_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have habs : r (Fin.last m) ≤ |r (Fin.last m)| := le_abs_self _
          have hMm : |r (Fin.last m)| < M := lt_of_le_of_lt (le_max_right _ _) hM_gt
          linarith
        · exact hr_mono (Fin.mk_lt_mk.mpr (by omega))
      have ha_sign (t : Fin (m + 3)) :
          0 < (-1 : ℝ) ^ (m + 2 - t.val) * (monicHermite (m + 2)).eval (a t) := by
        dsimp only [a]
        split_ifs with h0 hlast
        · rw [h0, Nat.sub_zero, monicHermite_eval_neg, ← mul_assoc, ← pow_add,
            show m + 2 + (m + 2) = 2 * (m + 2) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
          exact hM_pos
        · rw [hlast, Nat.sub_self, pow_zero, one_mul]
          exact hM_pos
        · have hsub : m + 2 - t.val = m + 1 - (t.val - 1) := by omega
          rw [hsub]
          exact hsign_r ⟨t.val - 1, by omega⟩
      -- By IVT on each open interval (a i.castSucc, a i.succ), find a root u i
      have hroot_in (i : Fin (m + 2)) :
          ∃ x ∈ Set.Ioo (a i.castSucc) (a i.succ), (monicHermite (m + 2)).eval x = 0 := by
        have hlt : a i.castSucc < a i.succ := ha_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
        have hs1 := ha_sign i.castSucc
        have hs2 := ha_sign i.succ
        have hexp : m + 2 - i.castSucc.val = (m + 2 - i.succ.val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hexp, pow_succ] at hs1
        have hcont : ContinuousOn (fun x => (monicHermite (m + 2)).eval x) (Set.Icc (a i.castSucc) (a i.succ)) :=
          (monicHermite (m + 2)).continuous.continuousOn
        have hopp : (monicHermite (m + 2)).eval (a i.castSucc) * (monicHermite (m + 2)).eval (a i.succ) < 0 := by
          have hprod : 0 < ((-1 : ℝ) ^ (m + 2 - i.succ.val) * (-1) * (monicHermite (m + 2)).eval (a i.castSucc)) *
              ((-1 : ℝ) ^ (m + 2 - i.succ.val) * (monicHermite (m + 2)).eval (a i.succ)) :=
            mul_pos hs1 hs2
          have hsq : ((-1 : ℝ) ^ (m + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          have hrew : ((-1 : ℝ) ^ (m + 2 - i.succ.val) * (-1) * (monicHermite (m + 2)).eval (a i.castSucc)) *
              ((-1 : ℝ) ^ (m + 2 - i.succ.val) * (monicHermite (m + 2)).eval (a i.succ)) =
              -(((monicHermite (m + 2)).eval (a i.castSucc) * (monicHermite (m + 2)).eval (a i.succ)) *
                ((-1 : ℝ) ^ (m + 2 - i.succ.val)) ^ 2) := by ring
          rw [hrew, hsq, mul_one] at hprod
          linarith
        have hne1 : (monicHermite (m + 2)).eval (a i.castSucc) ≠ 0 := by
          intro h; rw [h, zero_mul] at hopp; exact lt_irrefl 0 hopp
        have hne2 : (monicHermite (m + 2)).eval (a i.succ) ≠ 0 := by
          intro h; rw [h, mul_zero] at hopp; exact lt_irrefl 0 hopp
        rcases lt_or_gt_of_ne hne1 with hneg1 | hpos1
        · have hpos2 : 0 < (monicHermite (m + 2)).eval (a i.succ) := by nlinarith
          have hmem : (0 : ℝ) ∈ Set.Icc ((monicHermite (m + 2)).eval (a i.castSucc))
              ((monicHermite (m + 2)).eval (a i.succ)) := ⟨hneg1.le, hpos2.le⟩
          obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc hlt.le hcont hmem
          refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun h => hne1 (h.symm ▸ hxeq)),
            lt_of_le_of_ne hxIcc.2 (fun h => hne2 (h ▸ hxeq))⟩, hxeq⟩
        · have hneg2 : (monicHermite (m + 2)).eval (a i.succ) < 0 := by nlinarith
          have hmem : (0 : ℝ) ∈ Set.Icc ((monicHermite (m + 2)).eval (a i.succ))
              ((monicHermite (m + 2)).eval (a i.castSucc)) := ⟨hneg2.le, hpos1.le⟩
          obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc' hlt.le hcont hmem
          refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun h => hne1 (h.symm ▸ hxeq)),
            lt_of_le_of_ne hxIcc.2 (fun h => hne2 (h ▸ hxeq))⟩, hxeq⟩
      choose u hu_mem hu_root using hroot_in
      have hu_mono : StrictMono u := by
        intro i j hij
        have hle : a i.succ ≤ a j.castSucc := ha_mono.monotone (Fin.mk_le_mk.mpr hij)
        exact lt_trans (hu_mem i).2 (hle.trans_lt (hu_mem j).1)
      -- Factor monicHermite (m + 2) = ∏ i, (X - C (u i))
      have hfac : monicHermite (m + 2) = ∏ i : Fin (m + 2), (X - C (u i)) := by
        let Q := ∏ i : Fin (m + 2), (X - C (u i))
        have hdvd : Q ∣ monicHermite (m + 2) := prod_X_sub_C_dvd_of_eval_zero hu_mono.injective hu_root
        obtain ⟨R, hR⟩ := hdvd
        have hmd := monicHermite_monic_and_deg (m + 2)
        have hQ_monic : Q.Monic := prod_X_sub_C_monic u
        have hQ_deg : Q.natDegree = m + 2 := prod_X_sub_C_natDegree u
        have hR_ne : R ≠ 0 := fun h => hmd.1.ne_zero (by rw [hR, h, mul_zero])
        have hR_deg : R.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hR
          rw [hmd.2, Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at this
          omega
        have hR_lc : R.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hR
          rw [hmd.1.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at this
          exact this.symm
        have hR_one : R = 1 := by
          have h0 : R.coeff 0 = 1 := by
            rw [← hR_deg, ← Polynomial.leadingCoeff, hR_lc]
          rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, h0, C_1]
        rw [hR, hR_one, mul_one]
      exact ⟨u, hu_mono, hfac⟩

/-- **Exact Discriminant of `monicHermite n` via Resultant Recurrence (`general_n_proof.md` §8)**:
    For every `n : ℕ` and any root tuple `r : Fin n → ℝ` with `monicHermite n = ∏ i, (X - C (r i))`:
    `distanceProduct (fun i => (r i : ℂ)) = (∏ k ∈ Finset.Icc 1 n, (k : ℝ) ^ k) / 2 ^ (n * (n - 1) / 2)`. -/
theorem monicHermite_discriminant_exact (n : ℕ) {r : Fin n → ℝ}
    (hr : monicHermite n = ∏ i : Fin n, (X - C (r i))) :
    distanceProduct (fun i => (r i : ℂ)) =
      (∏ k ∈ Finset.Icc 1 n, (k : ℝ) ^ k) / (2 : ℝ) ^ (n * (n - 1) / 2) := by
  -- First prove the resultant modulus recurrence J n = |∏ i : Fin n, h_{n-1}(r_n i)| = (∏_{k=1}^{n-1} k^k) / 2^{n(n-1)/2}
  have hJ : ∀ m : ℕ, ∀ u : Fin (m + 1) → ℝ, monicHermite (m + 1) = ∏ i : Fin (m + 1), (X - C (u i)) →
      |∏ i : Fin (m + 1), (monicHermite m).eval (u i)| =
        (∏ k ∈ Finset.Icc 1 m, (k : ℝ) ^ k) / (2 : ℝ) ^ (m * (m + 1) / 2) := by
    intro m
    induction m with
    | zero =>
      intro u _
      simp [monicHermite]
    | succ m ih =>
      intro u hu
      obtain ⟨v, _, hv⟩ := monicHermite_exists_strictMono_roots (m + 1)
      -- Resultant symmetry: |∏_{i : Fin (m+2)} h_{m+1}(u i)| = |∏_{j : Fin (m+1)} h_{m+2}(v j)|
      have hsym : |∏ i : Fin (m + 2), (monicHermite (m + 1)).eval (u i)| =
          |∏ j : Fin (m + 1), (monicHermite (m + 2)).eval (v j)| := by
        have hL : (∏ i : Fin (m + 2), (monicHermite (m + 1)).eval (u i)) =
            ∏ i : Fin (m + 2), ∏ j : Fin (m + 1), (u i - v j) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hv, eval_prod]; simp
        have hR : (∏ j : Fin (m + 1), (monicHermite (m + 2)).eval (v j)) =
            ∏ j : Fin (m + 1), ∏ i : Fin (m + 2), (v j - u i) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hu, eval_prod]; simp
        rw [hL, hR, Finset.prod_comm]
        have hflip (j : Fin (m + 1)) :
            |∏ i : Fin (m + 2), (u i - v j)| = |∏ i : Fin (m + 2), (v j - u i)| := by
          rw [Finset.abs_prod, Finset.abs_prod]
          refine Finset.prod_congr rfl fun i _ => abs_sub_comm _ _
        rw [Finset.abs_prod, Finset.abs_prod]
        exact Finset.prod_congr rfl fun j _ => hflip j
      -- Evaluate h_{m+2}(v j) = -((m + 1) / 2) * h_m(v j) via recurrence!
      have hstep : |∏ j : Fin (m + 1), (monicHermite (m + 2)).eval (v j)| =
          (((m + 1 : ℕ) : ℝ) / 2) ^ (m + 1) * |∏ j : Fin (m + 1), (monicHermite m).eval (v j)| := by
        have hterm (j : Fin (m + 1)) :
            (monicHermite (m + 2)).eval (v j) = -(((m + 1 : ℕ) : ℝ) / 2) * (monicHermite m).eval (v j) := by
          have hv0 : (monicHermite (m + 1)).eval (v j) = 0 := by
            rw [hv, eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
          change (X * monicHermite (m + 1) - C (((m + 1 : ℕ) : ℝ) / 2) * monicHermite m).eval (v j) = _
          simp [hv0]
        rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, abs_mul, abs_pow, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [hsym, hstep, ih v hv]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hexp : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
        have hmul : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by ring
        have hev : 2 ∣ m * (m + 1) := by
          rcases Nat.even_or_odd m with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · exact ⟨p * (p + p + 1), by ring⟩
          · exact ⟨(2 * p + 1) * (p + 1), by ring⟩
        omega
      rw [hIcc, Finset.prod_insert hnotmem, div_pow, ← hexp, pow_add]
      ring
  -- Connect distanceProduct r to |∏_i h_n'(r_i)| = n^n * J_{n-1}
  match n with
  | 0 => simp [distanceProduct]
  | k + 1 =>
    have hdp_eq : distanceProduct (fun i : Fin (k + 1) => (r i : ℂ)) =
        |∏ i : Fin (k + 1), (monicHermite (k + 1)).derivative.eval (r i)| := by
      have hsq : distanceProduct (fun i : Fin (k + 1) => (r i : ℂ)) ^ 2 =
          (∏ i : Fin (k + 1), (monicHermite (k + 1)).derivative.eval (r i)) ^ 2 := by
        have hreal : distanceProduct (fun i : Fin (k + 1) => (r i : ℂ)) =
            ∏ i : Fin (k + 1), ∏ j : Fin (k + 1), if i < j then (r i - r j) ^ 2 else 1 := by
          unfold distanceProduct distanceSq
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · rw [← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
          · rfl
        rw [hreal, sq]
        have hswap : (∏ i : Fin (k + 1), ∏ j : Fin (k + 1), if i < j then (r i - r j) ^ 2 else 1) =
            ∏ i : Fin (k + 1), ∏ j : Fin (k + 1), if j < i then (r i - r j) ^ 2 else 1 := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · ring
          · rfl
        conv_lhs => rhs; rw [hswap]
        rw [← Finset.prod_mul_distrib]
        have hmerge (i : Fin (k + 1)) :
            (∏ j : Fin (k + 1), if i < j then (r i - r j) ^ 2 else 1) *
            (∏ j : Fin (k + 1), if j < i then (r i - r j) ^ 2 else 1) =
            (∏ j ∈ Finset.univ.erase i, (r i - r j)) ^ 2 := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_pow,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [lt_self_iff_false, ↓reduceIte, mul_one, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt, hlt.not_gt]
          · simp [hgt, hgt.not_gt]
        simp_rw [hmerge]
        rw [← Finset.prod_pow]
        simp_rw [hr, prod_X_sub_C_deriv_eval]
      have hnn : 0 ≤ distanceProduct (fun i : Fin (k + 1) => (r i : ℂ)) := distanceProduct_nonneg _
      have habs_nn : 0 ≤ |∏ i : Fin (k + 1), (monicHermite (k + 1)).derivative.eval (r i)| := abs_nonneg _
      have hsq_abs : distanceProduct (fun i : Fin (k + 1) => (r i : ℂ)) ^ 2 =
          |∏ i : Fin (k + 1), (monicHermite (k + 1)).derivative.eval (r i)| ^ 2 := by
        rw [sq_abs]; exact hsq
      nlinarith
    rw [hdp_eq]
    have hderiv_prod : |∏ i : Fin (k + 1), (monicHermite (k + 1)).derivative.eval (r i)| =
        ((k + 1 : ℕ) : ℝ) ^ (k + 1) * |∏ i : Fin (k + 1), (monicHermite k).eval (r i)| := by
      simp_rw [monicHermite_deriv k, eval_mul, eval_C]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_mul,
        abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hderiv_prod, hJ k r hr]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hmul_sub : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
      have : k + 1 - 1 = k := by omega
      rw [this, mul_comm]
    rw [hIcc, Finset.prod_insert hnotmem, hmul_sub]
    ring

/-- **Exact Global Maximum of the Collinear Subclass for ALL `n ≥ 2`** (`general_n_proof.md` §8):
    1. There exists a strictly increasing real configuration `x : Fin n → ℝ` (the rescaled Hermite
       roots) with `∑ x_i = 0`, `∑ x_i^2 = n`, and `distanceProduct (fun i => (x i : ℂ)) = collinearMax n`.
    2. For EVERY real configuration `y : Fin n → ℝ` with `∑ y_i^2 = n`,
       `distanceProduct (fun i => (y i : ℂ)) ≤ collinearMax n`. -/
theorem collinear_sharp_maximum {n : ℕ} (hn : 2 ≤ n) :
    (∃ x : Fin n → ℝ,
        StrictMono x ∧
        (∑ i : Fin n, x i) = 0 ∧
        (∑ i : Fin n, x i ^ 2) = (n : ℝ) ∧
        distanceProduct (fun i => (x i : ℂ)) = collinearMax n) ∧
    (∀ y : Fin n → ℝ, (∑ i : Fin n, y i ^ 2) = (n : ℝ) →
        distanceProduct (fun i => (y i : ℂ)) ≤ collinearMax n) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨r, hr_mono, hr_fac⟩ := monicHermite_exists_strictMono_roots n
  let c : ℝ := Real.sqrt (2 / ((n : ℝ) - 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos zero_lt_two hn1_pos)
  have hc_sq : c ^ 2 = 2 / ((n : ℝ) - 1) := Real.sq_sqrt (div_nonneg zero_le_two hn1_pos.le)
  let x : Fin n → ℝ := fun i => c * r i
  have hx_mono : StrictMono x := fun i j hij => mul_lt_mul_of_pos_left (hr_mono hij) hc_pos
  -- Show x is CollinearStationary from monicHermite_ode!
  have hx_stat : CollinearStationary n x := by
    refine ⟨hx_mono.injective, fun i => ?_⟩
    have hode := congrArg (Polynomial.eval (r i)) (monicHermite_ode n)
    have hr0 : (monicHermite n).eval (r i) = 0 := by
      rw [hr_fac, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero, hr0, mul_zero, add_zero] at hode
    rw [hr_fac, prod_X_sub_C_deriv2_eval hr_mono.injective i, prod_X_sub_C_deriv_eval r i] at hode
    have hprod_ne : (∏ j ∈ Finset.univ.erase i, (r i - r j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hr_mono.injective h.symm)
    have hr_stat : (∑ j ∈ Finset.univ.erase i, (r i - r j)⁻¹) = r i := by
      have hfac_eq : (∏ j ∈ Finset.univ.erase i, (r i - r j)) *
          (2 * (∑ j ∈ Finset.univ.erase i, (r i - r j)⁻¹) - 2 * r i) = 0 := by
        linarith
      have h0 := (mul_eq_zero.mp hfac_eq).resolve_left hprod_ne
      linarith
    have hscale : (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) = c⁻¹ * ∑ j ∈ Finset.univ.erase i, (r i - r j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [x, ← mul_sub, mul_inv]
    rw [hscale, hr_stat]
    dsimp only [x]
    have hinv_c : c⁻¹ = ((n : ℝ) - 1) / 2 * c := by
      have hcs : c ^ 2 * ((n : ℝ) - 1) = 2 := by rw [hc_sq, div_mul_cancel₀ _ hn1_pos.ne']
      field_simp [hc_pos.ne']
      nlinarith
    rw [hinv_c]; ring
  obtain ⟨hx_sum, hx_mass⟩ := collinear_stationary_sum_and_mass hn hx_stat
  -- Compute distanceProduct x = collinearMax n!
  have hx_prod : distanceProduct (fun i => (x i : ℂ)) = collinearMax n := by
    have hsc : distanceProduct (fun i => (x i : ℂ)) =
        (c ^ 2) ^ pairCount n * distanceProduct (fun i => (r i : ℂ)) := by
      have h1 : (fun i : Fin n => (x i : ℂ)) = scale (c : ℂ) (fun i => (r i : ℂ)) := by
        ext i; simp [x, scale]
      rw [h1, distanceProduct_scale, Complex.normSq_ofReal, ← sq]
    have hp : pairCount n = n * (n - 1) / 2 := by
      have h := pairCount_formula n
      have hev : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact ⟨p * (p + p - 1), by ring⟩
        · have h2p : 2 * p + 1 - 1 = 2 * p := by omega
          exact ⟨(2 * p + 1) * p, by rw [h2p]; ring⟩
      have hcast : ((pairCount n : ℕ) : ℝ) = ((n * (n - 1) / 2 : ℕ) : ℝ) := by
        rw [h, Nat.cast_div hev (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one,
          Nat.cast_ofNat]
      exact_mod_cast hcast
    rw [hsc, hc_sq, hp, monicHermite_discriminant_exact n hr_fac, div_pow]
    unfold collinearMax
    have h2ne : (2 : ℝ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [h2ne]
  refine ⟨⟨x, hx_mono, hx_sum, hx_mass, hx_prod⟩, ?_⟩
  -- Global upper bound for EVERY real mass-n configuration y!
  intro y hy_mass
  by_cases hy_inj : Function.Injective y
  · -- Sort y via Tuple.sort y into strictly increasing ys = y ∘ σ
    let σ : Equiv.Perm (Fin n) := Tuple.sort y
    let ys : Fin n → ℝ := y ∘ σ
    have hys_mono : StrictMono ys := (Tuple.monotone_sort y).strictMono_of_injective (hy_inj.comp σ.injective)
    have hys_mass : (∑ i : Fin n, ys i ^ 2) = (n : ℝ) := by
      rw [← hy_mass]
      exact Equiv.sum_comp σ (fun i => y i ^ 2)
    -- Permuting preserves distanceProduct!
    have hys_prod : distanceProduct (fun i => (ys i : ℂ)) = distanceProduct (fun i => (y i : ℂ)) := by
      have hsq_eq : distanceProduct (fun i => (ys i : ℂ)) ^ 2 = distanceProduct (fun i => (y i : ℂ)) ^ 2 := by
        have hstep (f : Fin n → ℝ) :
            distanceProduct (fun i => (f i : ℂ)) ^ 2 =
              ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (f i - f j) ^ 2 := by
          have hreal : distanceProduct (fun i => (f i : ℂ)) =
              ∏ i : Fin n, ∏ j : Fin n, if i < j then (f i - f j) ^ 2 else 1 := by
            unfold distanceProduct distanceSq
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            split_ifs
            · rw [← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
            · rfl
          rw [hreal, sq]
          have hswap : (∏ i : Fin n, ∏ j : Fin n, if i < j then (f i - f j) ^ 2 else 1) =
              ∏ i : Fin n, ∏ j : Fin n, if j < i then (f i - f j) ^ 2 else 1 := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            split_ifs
            · ring
            · rfl
          conv_lhs => rhs; rw [hswap]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [lt_self_iff_false, ↓reduceIte, mul_one, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt, hlt.not_gt]
          · simp [hgt, hgt.not_gt]
        rw [hstep ys, hstep y]
        rw [← Equiv.prod_comp σ (fun i => ∏ j ∈ Finset.univ.erase i, (y i - y j) ^ 2)]
        refine Finset.prod_congr rfl fun i _ => ?_
        refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩
        · intro a _ b _ hab; exact σ.injective hab
        · intro j hj
          refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by rw [← σ.apply_symm_apply j, h]), Finset.mem_univ _⟩
        · intro j _; rfl
      have hnn1 : 0 ≤ distanceProduct (fun i => (ys i : ℂ)) := distanceProduct_nonneg _
      have hnn2 : 0 ≤ distanceProduct (fun i => (y i : ℂ)) := distanceProduct_nonneg _
      nlinarith
    -- Apply collinear_energy_global_bound to ys and x!
    have hbound := collinear_energy_global_bound hn hx_mono hx_stat hys_mono
    have hsum_nn : 0 ≤ ∑ i : Fin n, (ys i - x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlog_le : 2 * pairSum (fun i j => Real.log (ys j - ys i)) ≤
        2 * pairSum (fun i j => Real.log (x j - x i)) := by
      unfold collinearEnergy at hbound
      rw [hys_mass, hx_mass] at hbound
      nlinarith
    have hlog_dp (f : Fin n → ℝ) (hf : StrictMono f) :
        Real.log (distanceProduct (fun i => (f i : ℂ))) =
          2 * pairSum (fun i j => Real.log (f j - f i)) := by
      have hreal : distanceProduct (fun i => (f i : ℂ)) =
          ∏ i : Fin n, ∏ j : Fin n, if i < j then (f j - f i) ^ 2 else 1 := by
        unfold distanceProduct distanceSq
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs
        · rw [← Complex.ofReal_sub, Complex.normSq_ofReal]; ring
        · rfl
      rw [hreal, Real.log_prod]
      · unfold pairSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_prod, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hij
          · rw [Real.log_pow]; push_cast; ring
          · simp
        · intro j _; split_ifs with hij
          · exact pow_ne_zero 2 (sub_pos.mpr (hf hij)).ne'
          · exact one_ne_zero
      · intro i _
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        split_ifs with hij
        · exact pow_ne_zero 2 (sub_pos.mpr (hf hij)).ne'
        · exact one_ne_zero
    have hpos_ys : 0 < distanceProduct (fun i => (ys i : ℂ)) :=
      distanceProduct_pos fun i j hij => hys_mono.injective (Complex.ofReal_injective hij)
    have hpos_x : 0 < distanceProduct (fun i => (x i : ℂ)) :=
      distanceProduct_pos fun i j hij => hx_mono.injective (Complex.ofReal_injective hij)
    rw [← hx_prod, ← hys_prod]
    exact (Real.log_le_log_iff hpos_ys hpos_x).mp (by rw [hlog_dp ys hys_mono, hlog_dp x hx_mono]; exact hlog_le)
  · -- Non-injective y has distanceProduct = 0 ≤ collinearMax n
    have h0 : distanceProduct (fun i => (y i : ℂ)) = 0 := by
      unfold Function.Injective at hy_inj
      push_neg at hy_inj
      obtain ⟨i, j, hij, hne⟩ := hy_inj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · unfold distanceProduct
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [if_pos hlt]; unfold distanceSq; dsimp only; rw [hij, sub_self, map_zero]
      · unfold distanceProduct
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [if_pos hgt]; unfold distanceSq; dsimp only; rw [hij, sub_self, map_zero]
    rw [h0, ← hx_prod]
    exact distanceProduct_nonneg _

/-- Concrete `n = 6` benchmark (`general_n_proof.md` §8): exact ratio `R_6 / C_6 = 2 / 729`. -/
theorem collinearMax_six_div_centeredPolygonValue_six :
    collinearMax 6 / centeredPolygonValue 6 = 2 / 729 := by
  unfold collinearMax centeredPolygonValue
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  norm_num

end GeneralNCenteredPolygon
end Mordell
