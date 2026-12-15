import Mordell.HarmonicKernel
import Mordell.SubsetDomain
import Mordell.SecondOrderSchwarz
import Mordell.RingRigidity
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Eight-Point & Nine-Point Global Sharp Bounds, Domain Reductions, and Equality Rigidity

Formalizes the complete analytic bridges, domain reductions, global sharp values, and
unique equality orbit classifications of:
- `studies/eight-point-global/PROOF_BRIDGE.md` (`n = 8`, `M_8 = 8^28 / 7^21`, centered regular 7-gon + origin), and
- `studies/nine-point-global/PROOF.md` (`n = 9`, `M_9 = 9^36 / 8^28`, centered regular 8-gon + origin).

Specifically:
1. **General Centered Regular Polygon & Newton Equality Rigidity (`m ≥ 2`)**:
   - Exact mass `m`, injectivity, and distance product `m^m` of `centeredRegularConfig m`
     (origin plus the `m`-th roots of unity).
   - Complete proof of Newton's power-sum identities for monic root polynomials, proving that
     any injective mass-`m` configuration on `m + 1` points with `∑ u_i (u_i - 1)^2 = 0` and
     `∑ z_i^k = 0` (`1 ≤ k < m`) lies in `SameOrbit z (centeredRegularConfig m)`.
2. **Eight-Point Global Bridge (`n = 8`)**:
   - Mass-7 maximizer domain reduction into `D_8` (`u, v ≤ 965267/524288`, `t^2 ≤ u v`,
     `u + v - 2 t ≥ 2/7`) directly via `SubsetDomain`.
   - Exact 7-block (`4×4` `Q_0..Q_6`) kernel summation, global sharp bound `M_8 = 8^28 / 7^21`,
     `EightSharpBound`, unique equality orbit classification, and emptiness of the residual
     non-symmetric system (`PROOF_BRIDGE.md` §4).
3. **Nine-Point Full Second-Order Moment Reduction & Global Bridge (`n = 9`)**:
   - Pure algebraic polarization proof of the full complex Hessian operator norm bound `‖A‖ ≤ 4`
     from `Variational.secondVariation_nonneg`, yielding `|z_i - z_j|^2 ≥ 9/32` (`d ≥ 1/4` at mass 8).
   - Exact matrix-vector identities for `A z^2`, `A z^3`, `A z^4`, the second Ward identity
     `4 ∑ |z_i|^2 z_i^2 = (15/2) S_2`, and the radial moment inequalities `T_2 ≤ 256/27`,
     `F_3 ≤ 0`, `F_4 ≤ 0`.
   - Exact quartic identity `F_4 + κ F_3 = 405 (∑ u_i^2 (u_i - ρ)^2 - L)` yielding the sharp
     radius ceiling `u_i < 1860281 / 1048576` and both joint two-point constraints (`F(W_0) ≤ 0`
     and the 7-point rounding Cauchy inequality) defining `D_9`.
   - Exact 8-block (`6×6` `Q_0..Q_7`) kernel summation, global sharp bound `M_9 = 9^36 / 8^28`,
     `NineSharpBound`, and unique equality orbit classification.

The external continuous 3D trivariate pair inequalities on `D_8` and `D_9` (`PROOF_BRIDGE.md` §2
and `PROOF.md` §4) are kept as explicit, transparent hypotheses on the corresponding positive
definite kernel structures (`EightKernelData`, `NineKernelData`).
-/

open scoped BigOperators ComplexConjugate Matrix
open Polynomial

noncomputable section

namespace Mordell
namespace EightNineGlobal

/-! ### Part 1: Centered Regular Polygon `centeredRegularConfig m` & Newton Equality Rigidity -/

/-- Canonical `(m + 1)`-point configuration of mass `m`: origin at index `0` and the `m`-th roots
    of unity `ω_m^k` at indices `k + 1`. -/
def centeredRegularConfig (m : ℕ) : Configuration (m + 1) :=
  Fin.cases 0 (fun k : Fin m => RingRigidity.omega m ^ k.val)

lemma centeredRegularConfig_injective {m : ℕ} :
    Function.Injective (centeredRegularConfig m) := by
  intro i j hij
  refine Fin.cases (motive := fun i => centeredRegularConfig m i = centeredRegularConfig m j → i = j)
    (fun h0 => Fin.cases (motive := fun j => centeredRegularConfig m 0 = centeredRegularConfig m j → 0 = j)
      (fun _ => rfl)
      (fun l hl => absurd hl.symm (pow_ne_zero _ (RingRigidity.omega_ne_zero m))) j h0)
    (fun k hk => Fin.cases (motive := fun j => centeredRegularConfig m k.succ = centeredRegularConfig m j → k.succ = j)
      (fun h0 => absurd h0 (pow_ne_zero _ (RingRigidity.omega_ne_zero m)))
      (fun l hl => congrArg Fin.succ (RingRigidity.omega_pow_inj hl)) j hk) i hij

lemma centeredRegularConfig_mass (m : ℕ) :
    mass (centeredRegularConfig m) = (m : ℝ) := by
  unfold mass
  rw [Fin.sum_univ_succ]
  simp [centeredRegularConfig, RingRigidity.omega_pow_normSq]

lemma centeredRegularConfig_distanceProduct {m : ℕ} (hm : 2 ≤ m) :
    distanceProduct (centeredRegularConfig m) = (m : ℝ) ^ m := by
  have hm0 : 0 < m := by omega
  let w := centeredRegularConfig m
  have hprod_ring : distanceProduct w =
      ∏ k : Fin m, ∏ l : Fin m,
        if k < l then Complex.normSq (RingRigidity.omega m ^ k.val - RingRigidity.omega m ^ l.val) else 1 := by
    unfold distanceProduct
    rw [Fin.prod_univ_succ]
    have hzero : (∏ j : Fin (m + 1), if (0 : Fin (m + 1)) < j then distanceSq w 0 j else 1) = 1 := by
      rw [Fin.prod_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte, one_mul, Fin.succ_pos, distanceSq, w,
        centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, zero_sub, Complex.normSq_neg,
        RingRigidity.omega_pow_normSq, Finset.prod_const_one]
    rw [hzero, one_mul]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_succ]
    have hnot : ¬ (k.succ < 0) := Fin.not_lt_zero k.succ
    simp only [hnot, ↓reduceIte, one_mul, Fin.succ_lt_succ_iff, distanceSq, w,
      centeredRegularConfig, Fin.cases_succ]
  have hsq : distanceProduct w ^ 2 =
      ∏ k : Fin m, ∏ l ∈ Finset.univ.erase k,
        Complex.normSq (RingRigidity.omega m ^ k.val - RingRigidity.omega m ^ l.val) := by
    rw [hprod_ring, sq]
    let f (k l : Fin m) : ℝ := Complex.normSq (RingRigidity.omega m ^ k.val - RingRigidity.omega m ^ l.val)
    have hfsym (k l : Fin m) : f l k = f k l := by
      dsimp only [f]
      rw [show RingRigidity.omega m ^ l.val - RingRigidity.omega m ^ k.val =
        -(RingRigidity.omega m ^ k.val - RingRigidity.omega m ^ l.val) by ring, Complex.normSq_neg]
    have hswap : (∏ k : Fin m, ∏ l : Fin m, if k < l then f k l else 1) =
        ∏ k : Fin m, ∏ l : Fin m, if l < k then f k l else 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
      by_cases h : l < k <;> simp [h, hfsym]
    conv_lhs => rhs; rw [hswap]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hmerge : (∏ l : Fin m, (if k < l then f k l else 1) * (if l < k then f k l else 1)) =
        ∏ l : Fin m, if k = l then 1 else f k l := by
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hkl : k = l
      · subst hkl; simp
      · rcases lt_or_gt_of_ne hkl with hlt | hgt
        · simp [hkl, hlt, hlt.not_gt]
        · simp [hkl, hgt, hgt.not_gt]
    rw [hmerge, ← Finset.mul_prod_erase Finset.univ (fun l => if k = l then 1 else f k l) (Finset.mem_univ k)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hl).1)]
  have hrow (k : Fin m) :
      (∏ l ∈ Finset.univ.erase k,
        Complex.normSq (RingRigidity.omega m ^ k.val - RingRigidity.omega m ^ l.val)) = (m : ℝ) ^ 2 := by
    have hfac : (X ^ m - C (1 : ℂ) : ℂ[X]) =
        ∏ l : Fin m, (X - C (RingRigidity.omega m ^ l.val)) := by
      simpa using RingRigidity.ring_poly_eq_prod hm0 (one_ne_zero : (1 : ℂ) ≠ 0)
    let Q : ℂ[X] := ∏ l ∈ Finset.univ.erase k, (X - C (RingRigidity.omega m ^ l.val))
    have hsplit : (X ^ m - C (1 : ℂ) : ℂ[X]) = (X - C (RingRigidity.omega m ^ k.val)) * Q := by
      rw [hfac]
      exact (Finset.mul_prod_erase Finset.univ
        (fun l : Fin m => X - C (RingRigidity.omega m ^ l.val)) (Finset.mem_univ k)).symm
    have hderiv := congrArg Polynomial.derivative hsplit
    have hd1 : (X ^ m - C (1 : ℂ) : ℂ[X]).derivative = C (m : ℂ) * X ^ (m - 1) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    have hd2 : ((X - C (RingRigidity.omega m ^ k.val)) * Q).derivative =
        Q + (X - C (RingRigidity.omega m ^ k.val)) * Q.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    rw [hd1, hd2] at hderiv
    have hev := congrArg (Polynomial.eval (RingRigidity.omega m ^ k.val)) hderiv
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_sub, sub_self, zero_mul, add_zero] at hev
    have hQeval : Q.eval (RingRigidity.omega m ^ k.val) =
        ∏ l ∈ Finset.univ.erase k, (RingRigidity.omega m ^ k.val - RingRigidity.omega m ^ l.val) := by
      simp [Q, Polynomial.eval_prod]
    rw [hQeval] at hev
    have hns := congrArg Complex.normSq hev
    rw [map_prod, Complex.normSq_mul, map_pow, RingRigidity.omega_pow_normSq, one_pow, mul_one,
      Complex.normSq_natCast] at hns
    simpa [sq] using hns.symm
  simp_rw [hrow] at hsq
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsq
  have hsq' : distanceProduct w ^ 2 = ((m : ℝ) ^ m) ^ 2 := by
    rw [hsq, ← pow_mul, mul_comm 2 m, pow_mul]
  have hnn1 : 0 ≤ distanceProduct w := distanceProduct_nonneg w
  have hnn2 : 0 ≤ (m : ℝ) ^ m := by positivity
  nlinarith

/-! ### General Newton Power-Sum Rigidity & Centered Regular Orbit Classification -/

private lemma prod_one_sub_C_X_deriv {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ S, (1 - C (a i) * X)).derivative =
      ∑ i ∈ S, C (-a i) * ∏ j ∈ S.erase i, (1 - C (a j) * X) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul_X,
      zero_sub, Finset.erase_insert hx, ih, Finset.mul_sum]
    have h1 : -C (a x) = C (-a x) := by simp
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : x ≠ i := fun h => hx (h ▸ hi)
    have her : (insert x s).erase i = insert x (s.erase i) := Finset.erase_insert_of_ne hne
    have hxnot : x ∉ s.erase i := fun h => hx (Finset.mem_of_mem_erase h)
    rw [her, Finset.prod_insert hxnot]
    ring

private lemma prod_one_sub_C_X_coeff_erase (Q Qi : ℂ[X]) (a : ℂ)
    (hfac : Q = (1 - C a * X) * Qi) :
    ∀ d : ℕ, Qi.coeff d = ∑ j ∈ Finset.range (d + 1), a ^ j * Q.coeff (d - j) := by
  have hrec0 : Qi.coeff 0 = Q.coeff 0 := by
    have h := congrArg (fun p : ℂ[X] => p.coeff 0) hfac
    simpa [sub_mul] using h.symm
  have hrec (n : ℕ) : Qi.coeff (n + 1) = Q.coeff (n + 1) + a * Qi.coeff n := by
    have h := congrArg (fun p : ℂ[X] => p.coeff (n + 1)) hfac
    dsimp only at h
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul] at h
    linear_combination -h
  intro d
  induction d with
  | zero => simp [hrec0]
  | succ n ih =>
    rw [hrec n, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    rw [add_comm (Q.coeff (n + 1))]
    refine congrArg (· + Q.coeff (n + 1)) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ']
    ring

private lemma prod_one_sub_C_X_newton {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℂ) * (∏ i ∈ S, (1 - C (a i) * X)).coeff k =
      -∑ j ∈ Finset.range k, (∑ i ∈ S, a i ^ (j + 1)) *
        (∏ i ∈ S, (1 - C (a i) * X)).coeff (k - 1 - j) := by
  let Q : ℂ[X] := ∏ i ∈ S, (1 - C (a i) * X)
  have hd : Q.derivative.coeff (k - 1) = (k : ℂ) * Q.coeff k := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk]
    have hcast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    rw [hcast, mul_comm]
  rw [← hd, prod_one_sub_C_X_deriv S a, Polynomial.finset_sum_coeff]
  have hterm (i : ι) (hi : i ∈ S) :
      (C (-a i) * ∏ j ∈ S.erase i, (1 - C (a j) * X)).coeff (k - 1) =
        -∑ j ∈ Finset.range k, a i ^ (j + 1) * Q.coeff (k - 1 - j) := by
    rw [Polynomial.coeff_C_mul]
    have hfac : Q = (1 - C (a i) * X) * ∏ j ∈ S.erase i, (1 - C (a j) * X) :=
      (Finset.mul_prod_erase S (fun j => 1 - C (a j) * X) hi).symm
    have hq := prod_one_sub_C_X_coeff_erase Q _ (a i) hfac (k - 1)
    rw [Nat.sub_add_cancel hk] at hq
    rw [hq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

private lemma prod_X_sub_C_coeff_eq_rev {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℂ) :
    ∀ k ≤ S.card,
      (∏ i ∈ S, (X - C (a i))).coeff (S.card - k) = (∏ i ∈ S, (1 - C (a i) * X)).coeff k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k hk; simp only [Finset.card_empty, Nat.le_zero] at hk; subst hk; simp
  | @insert x s hx ih =>
    intro k hk
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hdegX : (∏ i ∈ s, (X - C (a i))).natDegree ≤ s.card := by
      calc (∏ i ∈ s, (X - C (a i))).natDegree ≤ ∑ i ∈ s, (X - C (a i)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = s.card := by simp
    have hdeg1 : (∏ i ∈ s, (1 - C (a i) * X)).natDegree ≤ s.card := by
      have h1 : (∏ i ∈ s, (1 - C (a i) * X)).natDegree ≤ ∑ i ∈ s, (1 - C (a i) * X).natDegree :=
        Polynomial.natDegree_prod_le s (fun i => 1 - C (a i) * X)
      have h2 : (∑ i ∈ s, (1 - C (a i) * X).natDegree) ≤ ∑ _i ∈ s, (1 : ℕ) :=
        Finset.sum_le_sum fun i _ =>
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
            (Polynomial.natDegree_mul_le.trans (by simp)))
      exact h1.trans (h2.trans (by simp))
    cases k with
    | zero =>
      simp only [Nat.sub_zero, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, sub_zero]
      have h0 : (∏ i ∈ s, (X - C (a i))).coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero, sub_zero]
      simpa using ih 0 (Nat.zero_le _)
    | succ k' =>
      have hk' : k' ≤ s.card := by rw [Finset.card_insert_of_notMem hx] at hk; omega
      simp only [Nat.succ_sub_succ_eq_sub, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      by_cases hkm : k' = s.card
      · subst hkm
        simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub]
        have hB0 : (∏ i ∈ s, (1 - C (a i) * X)).coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hB0, zero_sub]
        simpa using congrArg (-a x * ·) (ih s.card le_rfl)
      · have hlt : k' < s.card := lt_of_le_of_ne hk' hkm
        have hsub : s.card - k' = (s.card - (k' + 1)) + 1 := by omega
        have hX : (X * ∏ i ∈ s, (X - C (a i))).coeff (s.card - k') =
            (∏ i ∈ s, (X - C (a i))).coeff (s.card - (k' + 1)) := by
          rw [hsub, Polynomial.coeff_X_mul]
        rw [hX, ih (k' + 1) (by omega), ih k' hk']

private lemma sameOrbit_of_range_subset_card {n : ℕ} {z w : Configuration n} {s : ℂ}
    (hz : Function.Injective z) (hs : Complex.normSq s = 1)
    (hsub : Set.range z ⊆ Set.range (scale s w)) : SameOrbit z w := by
  have hchoice : ∀ i : Fin n, ∃ j : Fin n, z i = scale s w j := fun i => by
    obtain ⟨j, hj⟩ := hsub ⟨i, rfl⟩
    exact ⟨j, hj.symm⟩
  choose f hf using hchoice
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hz
    rw [hf i, hf j, hij]
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
  exact ⟨s, Equiv.ofBijective f hf_bij, hs, fun i => hf i⟩

/-- **General Centered Regular Polygon Rigidity (`m ≥ 2`)**: every injective mass-`m` configuration
    on `m + 1` points whose radial support satisfies `∑ u_i (u_i - 1)^2 = 0` and whose first
    `m - 1` complex power moments vanish lies in the rotation-relabeling orbit of
    `centeredRegularConfig m`. -/
theorem sameOrbit_centeredRegular_of_moments {m : ℕ} (hm : 2 ≤ m) {z : Configuration (m + 1)}
    (hi : Function.Injective z) (hmass : mass z = (m : ℝ))
    (hrad : ∑ i : Fin (m + 1), Complex.normSq (z i) * (Complex.normSq (z i) - 1) ^ 2 = 0)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < m → ∑ i : Fin (m + 1), z i ^ k = 0) :
    SameOrbit z (centeredRegularConfig m) := by
  have hm0 : 0 < m := by omega
  have hsupp (i : Fin (m + 1)) : Complex.normSq (z i) = 0 ∨ Complex.normSq (z i) = 1 := by
    have hnn (j : Fin (m + 1)) : 0 ≤ Complex.normSq (z j) * (Complex.normSq (z j) - 1) ^ 2 :=
      mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
    have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    rw [hrad] at hle
    have h0 : Complex.normSq (z i) * (Complex.normSq (z i) - 1) ^ 2 = 0 := le_antisymm hle (hnn i)
    rcases mul_eq_zero.mp h0 with hz0 | hsq
    · exact Or.inl hz0
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  -- Exactly one point lies at the origin and the remaining `m` lie on the unit circle.
  have hex0 : ∃ i₀ : Fin (m + 1), Complex.normSq (z i₀) = 0 := by
    by_contra hall
    push_neg at hall
    have hall1 (i : Fin (m + 1)) : Complex.normSq (z i) = 1 := (hsupp i).resolve_left (hall i)
    have hsum : mass z = (m : ℝ) + 1 := by
      unfold mass; simp [hall1]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex0
  have hz₀ : z i₀ = 0 := Complex.normSq_eq_zero.mp hi₀
  let S : Finset (Fin (m + 1)) := Finset.univ.erase i₀
  have hScard : S.card = m := by simp [S]
  have hSunit (i : Fin (m + 1)) (his : i ∈ S) : Complex.normSq (z i) = 1 := by
    have hne : i ≠ i₀ := (Finset.mem_erase.mp his).1
    refine (hsupp i).resolve_left fun h0 => hne (hi ?_)
    rw [Complex.normSq_eq_zero.mp h0, hz₀]
  have hSmom (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) : (∑ i ∈ S, z i ^ k) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => z i ^ k) (Finset.mem_univ i₀)
    dsimp only at hsplit
    have h0k : z i₀ ^ k = 0 := by rw [hz₀, zero_pow (by omega)]
    rw [h0k, zero_add] at hsplit
    exact hsplit.trans (hmom k hk1 hkm)
  -- Newton's identities kill all intermediate coefficients of `P = ∏ i ∈ S, (X - C (z i))`.
  let P : ℂ[X] := ∏ i ∈ S, (X - C (z i))
  let Q : ℂ[X] := ∏ i ∈ S, (1 - C (z i) * X)
  have hQ0 (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) : Q.coeff k = 0 := by
    have hnewt := prod_one_sub_C_X_newton S z hk1
    have hsum0 : (∑ j ∈ Finset.range k, (∑ i ∈ S, z i ^ (j + 1)) * Q.coeff (k - 1 - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt := Finset.mem_range.mp hj
      rw [hSmom (j + 1) (by omega) (by omega), zero_mul]
    rw [hsum0, neg_zero] at hnewt
    exact (mul_eq_zero.mp hnewt).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hPmonic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hPdeg : P.natDegree = m := by
    have h1 : ∀ i ∈ S, (X - C (z i) : ℂ[X]).Monic := fun _ _ => Polynomial.monic_X_sub_C _
    have hdeg : ∀ (T : Finset (Fin (m + 1))), (∏ i ∈ T, (X - C (z i))).natDegree = T.card := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have hmt : (∏ i ∈ t, (X - C (z i))).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmt.ne_zero,
          Polynomial.natDegree_X_sub_C, ih]
        omega
    rw [hdeg S, hScard]
  have hPmid (r : ℕ) (hr1 : 1 ≤ r) (hrm : r < m) : P.coeff r = 0 := by
    have hrev := prod_X_sub_C_coeff_eq_rev S z (m - r) (by omega)
    rw [hScard, show m - (m - r) = r by omega] at hrev
    exact hrev.trans (hQ0 (m - r) (by omega) (by omega))
  -- Pick one root `w₀ = z i₁` on the unit circle; then `P = X^m - C (w₀^m)`.
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := hSnon
  let s : ℂ := z i₁
  have hs1 : Complex.normSq s = 1 := hSunit i₁ hi₁
  have hsne : s ≠ 0 := Complex.normSq_pos.mp (by rw [hs1]; norm_num)
  have hPeq : P = X ^ m - C (s ^ m) := by
    have hPform : P = X ^ m + C (P.coeff 0) := by
      ext r
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      by_cases hr0 : r = 0
      · subst hr0; simp [hm0.ne'.symm]
      · by_cases hrm : r = m
        · rw [hrm]
          have hlc : P.coeff m = 1 := by simpa [Polynomial.leadingCoeff, hPdeg] using hPmonic.leadingCoeff
          simp [hm0.ne', hlc]
        · by_cases hlt : r < m
          · simp [hr0, hrm, hPmid r (by omega) hlt]
          · simp [hr0, hrm, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < r)]
    have hroot1 : P.eval s = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hi₁ (by simp [s])
    rw [hPform, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hroot1
    have hc0 : P.coeff 0 = -(s ^ m) := by linear_combination hroot1
    rw [hPform, hc0, map_neg, sub_eq_add_neg]
  have hPfac := hPeq.trans (RingRigidity.ring_poly_eq_prod hm0 hsne)
  apply sameOrbit_of_range_subset_card hi hs1
  rintro _ ⟨i, rfl⟩
  by_cases hi0 : i = i₀
  · subst hi0; exact ⟨0, by simp [scale, centeredRegularConfig, hz₀]⟩
  · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
    have hroot : (∏ j : Fin m, (X - C (s * RingRigidity.omega m ^ j.val))).eval (z i) = 0 := by
      rw [← hPfac, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hiS (by simp)
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨k, _, hk⟩ := hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    exact ⟨k.succ, by simp [scale, centeredRegularConfig, hk]⟩

/-! ### Part 2: Eight-Point Global Bridge (`n = 8`, `studies/eight-point-global/PROOF_BRIDGE.md`) -/

/-- Radius ceiling `U_8 = 965267 / 524288` of the certified eight-point pair domain `D_8`. -/
def U8 : ℝ := 965267 / 524288

/-- Necessary pair domain `D_8` for mass-7 eight-point global maximizers (`PROOF_BRIDGE.md` §1). -/
def inDomain8 (u v t : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ U8 ∧ 0 ≤ v ∧ v ≤ U8 ∧ t ^ 2 ≤ u * v ∧ 2 / 7 ≤ u + v - 2 * t

/-- Every mass-7 eight-point global maximizer satisfies `|q_i - q_j|^2 > 1/2`. -/
theorem eight_min_distance {q : Configuration 8} (hq : IsMaximizer 7 q) {i j : Fin 8} (hij : i ≠ j) :
    (1 / 2 : ℝ) < distanceSq q i j := by
  have h := min_distanceSq_of_maximizer (by decide : 2 < 8) (by norm_num : (0 : ℝ) < 7) hq hij
  norm_num at h
  exact h

/-- Every mass-7 eight-point global maximizer satisfies `|q_i|^2 < 49/32`. -/
theorem eight_radius_upper {q : Configuration 8} (hq : IsMaximizer 7 q) (i : Fin 8) :
    Complex.normSq (q i) < 49 / 32 := by
  have h := max_normSq_of_maximizer (by decide : 2 < 8) (by norm_num : (0 : ℝ) < 7) hq i
  norm_num at h
  exact h

private lemma normSq_sub_eq_realDot (a b : ℂ) :
    Complex.normSq a + Complex.normSq b - 2 * realDot a b = Complex.normSq (a - b) := by
  simp only [Complex.normSq_apply, realDot, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma realDot_sq_le (a b : ℂ) :
    realDot a b ^ 2 ≤ Complex.normSq a * Complex.normSq b := by
  have h : Complex.normSq a * Complex.normSq b - realDot a b ^ 2 = (a.re * b.im - a.im * b.re) ^ 2 := by
    simp only [Complex.normSq_apply, realDot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]

/-- Every mass-7 eight-point global maximizer is centered (`∑ q_i = 0`). -/
theorem eight_maximizer_centered {q : Configuration 8} (hq : IsMaximizer 7 q) :
    ∑ i : Fin 8, q i = 0 := by
  have hq' : IsMaximizer ((8 : ℝ) - 1) q := by norm_num; exact hq
  have hstat := stationary_at_mass_n_sub_one (n := 8) (z := q) (by decide) hq'
  exact centered_of_stationary (by norm_num) hstat

/-- Every pair of distinct points of a mass-7 eight-point global maximizer lies in `D_8`. -/
theorem eight_maximizer_pair_in_domain8 {q : Configuration 8} (hq : IsMaximizer 7 q)
    {i j : Fin 8} (hij : i ≠ j) :
    inDomain8 (Complex.normSq (q i)) (Complex.normSq (q j)) (realDot (q i) (q j)) := by
  have hri := eight_radius_upper hq i
  have hrj := eight_radius_upper hq j
  have hd := eight_min_distance hq hij
  have hgap : Complex.normSq (q i) + Complex.normSq (q j) - 2 * realDot (q i) (q j) =
      distanceSq q i j := normSq_sub_eq_realDot (q i) (q j)
  have hgram : realDot (q i) (q j) ^ 2 ≤ Complex.normSq (q i) * Complex.normSq (q j) :=
    realDot_sq_le (q i) (q j)
  refine ⟨Complex.normSq_nonneg _, by unfold U8; linarith,
    Complex.normSq_nonneg _, by unfold U8; linarith, hgram, by linarith⟩

/-- Radial feature vector `F(u) = (u - 7/8, u(u-1), u^2(u-1), u^3(u-1))` for `n = 8`. -/
def F8 (u : ℝ) : Fin 4 → ℝ :=
  ![u - 7 / 8, u * (u - 1), u ^ 2 * (u - 1), u ^ 3 * (u - 1)]

/-- Angular radial feature vector `V(u) = (1, u-1, (u-1)^2, (u-1)^3)` for `n = 8`. -/
def V8 (u : ℝ) : Fin 4 → ℝ :=
  ![1, u - 1, (u - 1) ^ 2, (u - 1) ^ 3]

/-- Eight-point seven-block positive definite kernel package (`PROOF_BRIDGE.md` §2). -/
structure EightKernelData where
  Q : Fin 7 → Matrix (Fin 4) (Fin 4) ℝ
  Q_posDef : ∀ k : Fin 7, (Q k).PosDef

def EightKernelData.K (D : EightKernelData) (u v t : ℝ) : ℝ :=
  matrixForm (D.Q 0) (F8 u) (F8 v) +
    ∑ k : Fin 6, harmonicPolynomial (u * v) t (k.val + 1) * matrixForm (D.Q k.succ) (V8 u) (V8 v)

def EightKernelData.p (D : EightKernelData) (u : ℝ) : ℝ :=
  (4 * u + (7 * Real.log 7 - 28) / 8 - D.K u u u / 2) / 7

def EightKernelData.h (D : EightKernelData) (u v t : ℝ) : ℝ :=
  D.p u + D.p v - D.K u v t

private def feat8 (q : Configuration 8) (k : Fin 7) (i : Fin 8) (a : Fin 4) : ℂ :=
  if k.val = 0 then (F8 (Complex.normSq (q i)) a : ℂ)
  else (V8 (Complex.normSq (q i)) a : ℂ) * q i ^ k.val

private lemma eightKernel_eq_baseKernel (D : EightKernelData) (q : Configuration 8) (i j : Fin 8) :
    D.h (Complex.normSq (q i)) (Complex.normSq (q j)) (realDot (q i) (q j)) =
      baseKernel (7 * Real.log 7) (fun l => Complex.normSq (q l))
        (blockGram D.Q (feat8 q)) i j := by
  have hKeq (a b : Fin 8) :
      D.K (Complex.normSq (q a)) (Complex.normSq (q b)) (realDot (q a) (q b)) =
        blockGram D.Q (feat8 q) a b := by
    unfold EightKernelData.K blockGram
    conv_rhs => rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
    · have h0 : matrixGram (D.Q 0) (feat8 q 0) a b =
          matrixForm (D.Q 0) (F8 (Complex.normSq (q a))) (F8 (Complex.normSq (q b))) := by
        unfold matrixGram matrixForm feat8
        simp only [Fin.val_zero, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          Finset.sum_const_zero, add_zero]
      exact h0.symm
    · have hk := matrixGram_harmonic (D.Q k.succ) q (fun l => V8 (Complex.normSq (q l))) (k.val + 1) a b
      have hf : (fun l r => (V8 (Complex.normSq (q l)) r : ℂ) * q l ^ (k.val + 1)) = feat8 q k.succ := by
        funext l r; simp [feat8]
      rw [hf] at hk
      exact hk.symm
  have hdiag (a : Fin 8) :
      D.K (Complex.normSq (q a)) (Complex.normSq (q a)) (Complex.normSq (q a)) =
        blockGram D.Q (feat8 q) a a := by
    have hrd : realDot (q a) (q a) = Complex.normSq (q a) := by
      unfold realDot; rw [Complex.mul_conj, Complex.ofReal_re]
    have h := hKeq a a
    rwa [hrd] at h
  unfold EightKernelData.h EightKernelData.p baseKernel
  rw [hKeq i j, hdiag i, hdiag j]
  norm_num
  ring

/-- **Eight-Point Global Sharp Theorem (Mass 7)** (`PROOF_BRIDGE.md` §3):
    assuming `D.h u v t ≥ log (u + v - 2 t)` on `D_8`, `centeredRegularConfig 7` is the unique
    mass-7 global maximizer up to rotation and relabeling, with sharp value `7^7`. -/
theorem eight_global_sharp_mass7 (D : EightKernelData)
    (hdom : ∀ u v t : ℝ, inDomain8 u v t → Real.log (u + v - 2 * t) ≤ D.h u v t) :
    IsMaximizer 7 (centeredRegularConfig 7) ∧
      (∀ q : Configuration 8, IsMaximizer 7 q → SameOrbit q (centeredRegularConfig 7)) := by
  have hw_mass : mass (centeredRegularConfig 7) = 7 := by
    simpa using centeredRegularConfig_mass 7
  have hw_inj : Function.Injective (centeredRegularConfig 7) :=
    centeredRegularConfig_injective
  have hw_dp : distanceProduct (centeredRegularConfig 7) = (7 : ℝ) ^ 7 := by
    simpa using centeredRegularConfig_distanceProduct (m := 7) (by decide)
  have hw_log : Real.log (distanceProduct (centeredRegularConfig 7)) = 7 * Real.log 7 := by
    rw [hw_dp, Real.log_pow]; norm_num
  have hcert : LogCertificate 7 (centeredRegularConfig 7) := by
    intro q hq hi
    have hq7 : mass q = (↑(8 : ℕ) : ℝ) - 1 := hq.1.trans (by norm_num)
    have hmaj : ∀ i j : Fin 8, i < j → Real.log (distanceSq q i j) ≤
        baseKernel (7 * Real.log 7) (fun l => Complex.normSq (q l))
          (blockGram D.Q (feat8 q)) i j + 0 - 0 := by
      intro i j hij
      rw [add_zero, sub_zero, ← eightKernel_eq_baseKernel D q i j]
      have hgap : Complex.normSq (q i) + Complex.normSq (q j) - 2 * realDot (q i) (q j) =
          distanceSq q i j := normSq_sub_eq_realDot (q i) (q j)
      rw [← hgap]
      exact hdom _ _ _ (eight_maximizer_pair_in_domain8 hq (ne_of_lt hij))
    obtain ⟨hle, heq⟩ := blockGram_majorant (by decide : 1 < 8) hi hq7 (7 * Real.log 7)
      D.Q D.Q_posDef (feat8 q) (fun _ _ => 0) (fun _ _ => 0)
      (by simp [pairSum]) (by simp [pairSum]) hmaj
    rw [hw_log]
    refine ⟨hle, fun hlog => ?_⟩
    have hzero := heq hlog
    have hrad : ∑ i : Fin 8, Complex.normSq (q i) * (Complex.normSq (q i) - 1) ^ 2 = 0 := by
      have h1 := congrArg Complex.re (hzero 0 1)
      have h2 := congrArg Complex.re (hzero 0 2)
      simp only [feat8, Fin.val_zero, ↓reduceIte, F8, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.re_sum, Complex.ofReal_re,
        Complex.zero_re] at h1 h2
      have hsub : (∑ i : Fin 8, Complex.normSq (q i) * (Complex.normSq (q i) - 1) ^ 2) =
          (∑ i : Fin 8, Complex.normSq (q i) ^ 2 * (Complex.normSq (q i) - 1)) -
            (∑ i : Fin 8, Complex.normSq (q i) * (Complex.normSq (q i) - 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hmom : ∀ k : ℕ, 1 ≤ k → k < 7 → ∑ i : Fin 8, q i ^ k = 0 := by
      intro k hk1 hk7
      have hk := hzero ⟨k, by omega⟩ 0
      simpa [feat8, show k ≠ 0 by omega, V8] using hk
    exact sameOrbit_centeredRegular_of_moments (m := 7) (by decide) hi hq.1 hrad hmom
  have hres := sharp_of_log_certificate (s := (1 : ℂ)) hw_mass hw_inj one_ne_zero hcert
  have hscale1 : scale (1 : ℂ) (centeredRegularConfig 7) = centeredRegularConfig 7 := by
    funext i; simp [scale]
  simpa [hscale1] using hres

/-- Canonical mass-8 rescaled centered regular 7-gon + origin (`√(8/7) * centeredRegularConfig 7`). -/
def exactEightConfiguration : Configuration 8 :=
  scale ((Real.sqrt (8 / 7) : ℝ) : ℂ) (centeredRegularConfig 7)

/-- **Eight-Point Global Sharp Theorem (Mass 8)** (`M_8 = 8^28 / 7^21`, `EightSharpBound`, and
    unique equality orbit classification). -/
theorem eight_global_sharp_mass8 (D : EightKernelData)
    (hdom : ∀ u v t : ℝ, inDomain8 u v t → Real.log (u + v - 2 * t) ≤ D.h u v t) :
    IsMaximizer 8 exactEightConfiguration ∧
      distanceProduct exactEightConfiguration = (8 : ℝ) ^ 28 / 7 ^ 21 ∧
      EightSharpBound ∧
      (∀ z : Configuration 8, IsMaximizer 8 z → SameOrbit z exactEightConfiguration) := by
  obtain ⟨hmax7, huniq7⟩ := eight_global_sharp_mass7 D hdom
  let s : ℂ := ((Real.sqrt (8 / 7) : ℝ) : ℂ)
  have hs_ns : Complex.normSq s = 8 / 7 := by
    simp only [s, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 7)]
  have hs_ne : s ≠ 0 := Complex.normSq_pos.mp (by rw [hs_ns]; norm_num)
  have hpc8 : pairCount 8 = 28 := by decide
  have hw_dp : distanceProduct (centeredRegularConfig 7) = (7 : ℝ) ^ 7 := by
    simpa using centeredRegularConfig_distanceProduct (m := 7) (by decide)
  have hexact_dp : distanceProduct exactEightConfiguration = (8 : ℝ) ^ 28 / 7 ^ 21 := by
    unfold exactEightConfiguration
    rw [distanceProduct_scale, hs_ns, hpc8, hw_dp]
    norm_num
  have hcert : LogCertificate 7 (centeredRegularConfig 7) := by
    intro q hq hi
    have hq_le := hmax7.2 q hq.1
    have hw_pos := distanceProduct_pos (centeredRegularConfig_injective (m := 7))
    have hq_pos := distanceProduct_pos hi
    refine ⟨(Real.log_le_log_iff hq_pos hw_pos).2 hq_le, fun hlog => ?_⟩
    have hdp_eq : distanceProduct q = distanceProduct (centeredRegularConfig 7) :=
      Real.log_injOn_pos hq_pos hw_pos hlog
    exact huniq7 q ⟨hq.1, fun u hu => (hmax7.2 u hu).trans hdp_eq.symm.le⟩
  have hres := sharp_of_log_certificate (s := s) (by simpa using centeredRegularConfig_mass 7)
    centeredRegularConfig_injective hs_ne hcert
  have hnorm8 : Complex.normSq s * 7 = 8 := by rw [hs_ns]; norm_num
  rw [hnorm8] at hres
  have hsharp : EightSharpBound := by
    intro z
    by_cases hm0 : mass z = 0
    · have hz0 (i : Fin 8) : z i = 0 := by
        have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
        change Complex.normSq (z i) ≤ mass z at hle
        rw [hm0] at hle
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      have hdp0 : distanceProduct z = 0 := by
        refine le_antisymm (le_of_not_gt fun hpos => ?_) (distanceProduct_nonneg z)
        have hinj := injective_of_distanceProduct_pos hpos
        exact absurd (hinj (by rw [hz0 0, hz0 1] : z 0 = z 1)) (by decide)
      rw [hdp0, hm0]; norm_num
    · have hmpos : 0 < mass z := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)) (Ne.symm hm0)
      let r : ℂ := ((Real.sqrt (7 / mass z) : ℝ) : ℂ)
      have hr : Complex.normSq r = 7 / mass z := by
        have hnn : (0 : ℝ) ≤ 7 / mass z := div_nonneg (by norm_num) hmpos.le
        simp only [r, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hnn]
      have hmr : mass (scale r z) = 7 := by
        rw [mass_scale, hr, div_mul_cancel₀ _ hmpos.ne']
      have hle := hmax7.2 (scale r z) hmr
      rw [distanceProduct_scale, hr, hpc8, hw_dp, div_pow] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hmpos.le 28)
      have hcancel : (7 : ℝ) ^ 28 / mass z ^ 28 * distanceProduct z * mass z ^ 28 =
          7 ^ 28 * distanceProduct z := by field_simp [hmpos.ne']
      rw [hcancel] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 7 ^ 28)
      convert hdiv using 1 <;> ring
  exact ⟨hres.1, hexact_dp, hsharp, hres.2⟩

/-- **Emptiness of the Eight-Point Residual System** (`PROOF_BRIDGE.md` §4):
    any mass-7 eight-point configuration with `distanceProduct q ≥ 7^7` is forced onto the
    symmetric orbit, so `powerMoment q 2 = 0`, `powerMoment q 3 = 0`, and its radial deficit
    `∑ u_i (u_i - 1)^2 = 0`. -/
theorem eight_residual_system_empty (D : EightKernelData)
    (hdom : ∀ u v t : ℝ, inDomain8 u v t → Real.log (u + v - 2 * t) ≤ D.h u v t)
    {q : Configuration 8} (hmass : mass q = 7) (hdp : (7 : ℝ) ^ 7 ≤ distanceProduct q) :
    powerMoment q 2 = 0 ∧ powerMoment q 3 = 0 ∧
      (∑ i : Fin 8, Complex.normSq (q i) * (Complex.normSq (q i) - 1) ^ 2) = 0 := by
  obtain ⟨hmax7, huniq7⟩ := eight_global_sharp_mass7 D hdom
  have hw_dp : distanceProduct (centeredRegularConfig 7) = (7 : ℝ) ^ 7 := by
    simpa using centeredRegularConfig_distanceProduct (m := 7) (by decide)
  have hqmax : IsMaximizer 7 q := ⟨hmass, fun u hu => (hmax7.2 u hu).trans (hw_dp.le.trans hdp)⟩
  obtain ⟨s, e, hs, he⟩ := huniq7 q hqmax
  have hpow (k : ℕ) (hk : 1 ≤ k ∧ k < 7) : powerMoment q k = 0 := by
    have hre : powerMoment q k = s ^ k * powerMoment (centeredRegularConfig 7) k := by
      unfold powerMoment
      simp_rw [he]
      rw [Equiv.sum_comp e (fun j => (s * centeredRegularConfig 7 j) ^ k)]
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [hre]
    have h0 : powerMoment (centeredRegularConfig 7) k = 0 := by
      unfold powerMoment
      rw [Fin.sum_univ_succ]
      simp only [centeredRegularConfig, Fin.cases_zero, Fin.cases_succ, zero_pow (by omega : k ≠ 0),
        zero_add, ← pow_mul, mul_comm _ k]
      simp_rw [pow_mul]
      exact RingRigidity.sum_omega_pow_eq_zero (by decide) (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
    rw [h0, mul_zero]
  have hrad : (∑ i : Fin 8, Complex.normSq (q i) * (Complex.normSq (q i) - 1) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [he i, Complex.normSq_mul, hs, one_mul]
    refine Fin.cases (motive := fun j => Complex.normSq (centeredRegularConfig 7 j) *
        (Complex.normSq (centeredRegularConfig 7 j) - 1) ^ 2 = 0)
      (by simp [centeredRegularConfig])
      (fun k => by simp [centeredRegularConfig, RingRigidity.omega_pow_normSq]) (e i)
  exact ⟨hpow 2 ⟨by omega, by omega⟩, hpow 3 ⟨by omega, by omega⟩, hrad⟩

/-! ### Part 3: Nine-Point Full Second-Order Moment Reduction (`n = 9`, `studies/nine-point-global/PROOF.md`) -/

/-- Complex symmetric second-variation matrix `A` for a nine-point configuration `z`:
    `A i j = -((z i - z j)^2)⁻¹` for `i ≠ j`, with diagonal making row sums `0`. -/
def hessMatrix9 (z : Configuration 9) : Matrix (Fin 9) (Fin 9) ℂ :=
  fun i j =>
    if i = j then ∑ k ∈ Finset.univ.erase i, ((z i - z k) ^ 2)⁻¹
    else -((z i - z j) ^ 2)⁻¹

private lemma hessMatrix9_symm (z : Configuration 9) (i j : Fin 9) :
    hessMatrix9 z i j = hessMatrix9 z j i := by
  unfold hessMatrix9
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    rw [show z j - z i = -(z i - z j) by ring, neg_sq]

private lemma hessMatrix9_mulVec (z : Configuration 9) (v : Fin 9 → ℂ) (i : Fin 9) :
    (hessMatrix9 z *ᵥ v) i = ∑ j ∈ Finset.univ.erase i, (v i - v j) * ((z i - z j) ^ 2)⁻¹ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun j => hessMatrix9 z i j * v j) (Finset.mem_univ i)]
  have hdiag : hessMatrix9 z i i * v i =
      ∑ j ∈ Finset.univ.erase i, v i * ((z i - z j) ^ 2)⁻¹ := by
    simp only [hessMatrix9, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hoff : (∑ j ∈ Finset.univ.erase i, hessMatrix9 z i j * v j) =
      ∑ j ∈ Finset.univ.erase i, -(v j * ((z i - z j) ^ 2)⁻¹) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp only [hessMatrix9, hne, ↓reduceIte]; ring
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma hessMatrix9_mulVec_const (z : Configuration 9) (c : ℂ) :
    hessMatrix9 z *ᵥ (fun _ => c) = 0 := by
  ext i; rw [hessMatrix9_mulVec]; simp

private lemma hessMatrix9_quad (z v : Configuration 9) :
    (v ⬝ᵥ (hessMatrix9 z *ᵥ v)).re =
      pairSum (fun i j => (((v i - v j) / (z i - z j)) ^ 2).re) := by
  have hcomplex : 2 * (v ⬝ᵥ (hessMatrix9 z *ᵥ v)) =
      ∑ i : Fin 9, ∑ j : Fin 9, if i = j then (0 : ℂ) else ((v i - v j) / (z i - z j)) ^ 2 := by
    have h1 : v ⬝ᵥ (hessMatrix9 z *ᵥ v) =
        ∑ i : Fin 9, ∑ j : Fin 9, if i = j then (0 : ℂ) else v i * (v i - v j) * ((z i - z j) ^ 2)⁻¹ := by
      simp only [dotProduct, hessMatrix9_mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]; ring
    have h2 : v ⬝ᵥ (hessMatrix9 z *ᵥ v) =
        ∑ i : Fin 9, ∑ j : Fin 9, if i = j then (0 : ℂ) else (-v j) * (v i - v j) * ((z i - z j) ^ 2)⁻¹ := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        rw [show z j - z i = -(z i - z j) by ring, neg_sq]; ring
    rw [two_mul]
    conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, div_eq_mul_inv, mul_pow, inv_pow]; ring
  have hsym (i j : Fin 9) :
      (((v i - v j) / (z i - z j)) ^ 2).re = (((v j - v i) / (z j - z i)) ^ 2).re := by
    congr 1
    rw [show v j - v i = -(v i - v j) by ring, show z j - z i = -(z i - z j) by ring,
      neg_div_neg_eq]
  have hpair := twice_pairSum (fun i j => (((v i - v j) / (z i - z j)) ^ 2).re) hsym
  have hdiag : (∑ i : Fin 9, (((v i - v i) / (z i - z i)) ^ 2).re) = 0 := by simp
  rw [hdiag, sub_zero] at hpair
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.re_sum] at hre
  have hentry (i j : Fin 9) :
      (if i = j then (0 : ℂ) else ((v i - v j) / (z i - z j)) ^ 2).re =
        (((v i - v j) / (z i - z j)) ^ 2).re := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hentry] at hre
  linarith

/-- **Full Complex Hessian Operator-Norm Bound (`‖A‖ ≤ 4`)** (`PROOF.md` §1):
    proved purely algebraically by complex polarization of `Variational.secondVariation_nonneg`. -/
theorem nine_hessian_opNorm_le_four {z : Configuration 9} (hz : IsMaximizer 9 z) (w : Fin 9 → ℂ) :
    mass (hessMatrix9 z *ᵥ w) ≤ 16 * mass w := by
  have hpc9 : pairCount 9 = 36 := by decide
  have hquad_bound (x : Fin 9 → ℂ) : |(x ⬝ᵥ (hessMatrix9 z *ᵥ x)).re| ≤ 4 * mass x := by
    have h1 := secondVariation_nonneg (n := 9) (q := 9) (by decide) (by norm_num) hz x
    have h2 := secondVariation_nonneg (n := 9) (q := 9) (by decide) (by norm_num) hz (fun i => Complex.I * x i)
    rw [hpc9, ← hessMatrix9_quad z x] at h1
    rw [hpc9, ← hessMatrix9_quad z (fun i => Complex.I * x i)] at h2
    have hmI : mass (fun i => Complex.I * x i) = mass x := by
      unfold mass; simp [Complex.normSq_mul]
    have hqI : ((fun i => Complex.I * x i) ⬝ᵥ (hessMatrix9 z *ᵥ (fun i => Complex.I * x i))).re =
        -(x ⬝ᵥ (hessMatrix9 z *ᵥ x)).re := by
      have hmul : (fun i => Complex.I * x i) ⬝ᵥ (hessMatrix9 z *ᵥ (fun i => Complex.I * x i)) =
          -(x ⬝ᵥ (hessMatrix9 z *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (x i * hessMatrix9 z i j * x j) * hI2
      rw [hmul, Complex.neg_re]
    rw [hmI, hqI] at h2
    norm_num at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Polarization: `4 (u ⬝ᵥ A w) = (u+w) ⬝ᵥ A(u+w) - (u-w) ⬝ᵥ A(u-w)`.
  have hpol (u : Fin 9 → ℂ) : |(u ⬝ᵥ (hessMatrix9 z *ᵥ w)).re| ≤ 2 * (mass u + mass w) := by
    have hid : 4 * (u ⬝ᵥ (hessMatrix9 z *ᵥ w)) =
        (u + w) ⬝ᵥ (hessMatrix9 z *ᵥ (u + w)) - (u - w) ⬝ᵥ (hessMatrix9 z *ᵥ (u - w)) := by
      have hsym_sum : (∑ i : Fin 9, ∑ j : Fin 9, w i * (hessMatrix9 z i j * u j)) =
          ∑ i : Fin 9, ∑ j : Fin 9, u i * (hessMatrix9 z i j * w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hessMatrix9_symm z j i]; ring
      have hlhs : u ⬝ᵥ (hessMatrix9 z *ᵥ w) = ∑ i : Fin 9, ∑ j : Fin 9, u i * (hessMatrix9 z i j * w j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hrhs : (u + w) ⬝ᵥ (hessMatrix9 z *ᵥ (u + w)) - (u - w) ⬝ᵥ (hessMatrix9 z *ᵥ (u - w)) =
          ∑ i : Fin 9, ∑ j : Fin 9,
            ((u i + w i) * (hessMatrix9 z i j * (u j + w j)) -
              (u i - w i) * (hessMatrix9 z i j * (u j - w j))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      have hexp : (∑ i : Fin 9, ∑ j : Fin 9,
          ((u i + w i) * (hessMatrix9 z i j * (u j + w j)) -
            (u i - w i) * (hessMatrix9 z i j * (u j - w j)))) =
          2 * (∑ i : Fin 9, ∑ j : Fin 9, u i * (hessMatrix9 z i j * w j)) +
          2 * (∑ i : Fin 9, ∑ j : Fin 9, w i * (hessMatrix9 z i j * u j)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs, hrhs, hexp, hsym_sum]; ring
    have hpara : mass (u + w) + mass (u - w) = 2 * (mass u + mass w) := by
      unfold mass
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]; ring
    have hre := congrArg Complex.re hid
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.sub_re] at hre
    have htri : |((u + w) ⬝ᵥ (hessMatrix9 z *ᵥ (u + w))).re -
        ((u - w) ⬝ᵥ (hessMatrix9 z *ᵥ (u - w))).re| ≤
        |((u + w) ⬝ᵥ (hessMatrix9 z *ᵥ (u + w))).re| +
        |((u - w) ⬝ᵥ (hessMatrix9 z *ᵥ (u - w))).re| := abs_sub _ _
    have h4 : 4 * |(u ⬝ᵥ (hessMatrix9 z *ᵥ w)).re| ≤ 4 * mass (u + w) + 4 * mass (u - w) := by
      have h4' : 4 * |(u ⬝ᵥ (hessMatrix9 z *ᵥ w)).re| = |4 * (u ⬝ᵥ (hessMatrix9 z *ᵥ w)).re| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [h4', hre]
      linarith [htri, hquad_bound (u + w), hquad_bound (u - w)]
    linarith
  -- Choose `u = (1/4) • conj (A w)`.
  let u : Fin 9 → ℂ := fun i => (1 / 4 : ℂ) * conj ((hessMatrix9 z *ᵥ w) i)
  have hu_dot : (u ⬝ᵥ (hessMatrix9 z *ᵥ w)).re = (1 / 4 : ℝ) * mass (hessMatrix9 z *ᵥ w) := by
    have hc : u ⬝ᵥ (hessMatrix9 z *ᵥ w) = ((1 / 4 : ℝ) * mass (hessMatrix9 z *ᵥ w) : ℝ) := by
      unfold dotProduct mass
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
    rw [hc, Complex.ofReal_re]
  have hu_mass : mass u = (1 / 16 : ℝ) * mass (hessMatrix9 z *ᵥ w) := by
    unfold mass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, Complex.normSq_mul, Complex.normSq_conj]
    have h14 : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by norm_num [Complex.normSq_apply]
    rw [h14]
  have hstep := hpol u
  have hmnn : 0 ≤ mass (hessMatrix9 z *ᵥ w) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [hu_dot, hu_mass, abs_of_nonneg (mul_nonneg (by norm_num) hmnn)] at hstep
  linarith

/-- **Nine-Point Minimum Separation (Mass 9)** (`PROOF.md` §1): `|z_i - z_j|^2 ≥ 9 / 32`. -/
theorem nine_min_distance_mass9 {z : Configuration 9} (hz : IsMaximizer 9 z)
    {i j : Fin 9} (hij : i ≠ j) :
    (9 / 32 : ℝ) ≤ distanceSq z i j := by
  have hi := injective_of_maximizer (by decide : 1 < 9) (by norm_num : (0 : ℝ) < 9) hz
  let pe (k : Fin 9) : Fin 9 → ℂ := fun l => (if l = k then (1 : ℂ) else 0) - (1 / 9 : ℂ)
  have hmass_pe (k : Fin 9) : mass (pe k) = 8 / 9 := by
    unfold mass pe
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hk : Complex.normSq ((if k = k then (1 : ℂ) else 0) - 1 / 9) = 64 / 81 := by
      norm_num [Complex.normSq_apply]
    have hrest : (∑ l ∈ Finset.univ.erase k, Complex.normSq ((if l = k then (1 : ℂ) else 0) - 1 / 9)) =
        8 * (1 / 81 : ℝ) := by
      have hterm (l : Fin 9) (hl : l ∈ Finset.univ.erase k) :
          Complex.normSq ((if l = k then (1 : ℂ) else 0) - 1 / 9) = 1 / 81 := by
        rw [if_neg (Finset.mem_erase.mp hl).1]; norm_num [Complex.normSq_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hk, hrest]; norm_num
  have hdot_eq : pe i ⬝ᵥ (hessMatrix9 z *ᵥ pe j) = hessMatrix9 z i j := by
    have h1 : hessMatrix9 z *ᵥ pe j = fun l => hessMatrix9 z l j := by
      ext l
      have hsub : pe j = (fun r => if r = j then (1 : ℂ) else 0) - (fun _ => (1 / 9 : ℂ)) := rfl
      rw [hsub, Matrix.mulVec_sub, hessMatrix9_mulVec_const, sub_zero]
      simp [Matrix.mulVec, dotProduct]
    rw [h1]
    simp only [dotProduct, pe, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hcol0 : (∑ l : Fin 9, hessMatrix9 z l j) = 0 := by
      have hrow0 := congrFun (hessMatrix9_mulVec_const z 1) j
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hrow0
      rw [← hrow0]
      exact Finset.sum_congr rfl fun l _ => hessMatrix9_symm z l j
    rw [hcol0, mul_zero, sub_zero]
  -- Cauchy-Schwarz: `|u ⬝ᵥ v|² ≤ mass u * mass v`.
  have hcs (u v : Fin 9 → ℂ) : Complex.normSq (u ⬝ᵥ v) ≤ mass u * mass v := by
    have hnorm : ‖∑ k : Fin 9, u k * v k‖ ≤ ∑ k : Fin 9, ‖u k‖ * ‖v k‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin 9)) (fun k => u k * v k)
    have hsq1 : (∑ k : Fin 9, ‖u k‖ * ‖v k‖) ^ 2 ≤ (∑ k : Fin 9, ‖u k‖ ^ 2) * (∑ k : Fin 9, ‖v k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖u k‖) (fun k => ‖v k‖)
    have hmu : mass u = ∑ k : Fin 9, ‖u k‖ ^ 2 := by simp [mass, Complex.normSq_eq_norm_sq]
    have hmv : mass v = ∑ k : Fin 9, ‖v k‖ ^ 2 := by simp [mass, Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_eq_norm_sq, hmu, hmv]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq1
  have hAij : Complex.normSq (hessMatrix9 z i j) ≤ (32 / 9 : ℝ) ^ 2 := by
    rw [← hdot_eq]
    calc Complex.normSq (pe i ⬝ᵥ (hessMatrix9 z *ᵥ pe j))
        ≤ mass (pe i) * mass (hessMatrix9 z *ᵥ pe j) := hcs _ _
      _ ≤ mass (pe i) * (16 * mass (pe j)) :=
          mul_le_mul_of_nonneg_left (nine_hessian_opNorm_le_four hz (pe j))
            (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      _ = (32 / 9 : ℝ) ^ 2 := by rw [hmass_pe i, hmass_pe j]; norm_num
  have hd_pos : 0 < distanceSq z i j := Complex.normSq_pos.mpr (sub_ne_zero.mpr (hi.ne hij))
  have hns_Aij : Complex.normSq (hessMatrix9 z i j) = (distanceSq z i j)⁻¹ ^ 2 := by
    simp only [hessMatrix9, hij, ↓reduceIte, Complex.normSq_neg, Complex.normSq_inv, map_pow,
      inv_pow, distanceSq]
  rw [hns_Aij] at hAij
  have hinv_le : (distanceSq z i j)⁻¹ ≤ 32 / 9 := by
    nlinarith [inv_nonneg.mpr hd_pos.le]
  have hmul := mul_le_mul_of_nonneg_right hinv_le hd_pos.le
  rw [inv_mul_cancel₀ hd_pos.ne'] at hmul
  linarith

private lemma nine_stationary_mass9 {z : Configuration 9} (hz : IsMaximizer 9 z) :
    Stationary (4 : ℂ) z := by
  have hstat := stationary_of_maximizer (n := 9) (q := 9) (by decide) (by norm_num) hz
  have hpc9 : pairCount 9 = 36 := by decide
  rw [hpc9] at hstat
  norm_num at hstat
  exact hstat

private lemma nine_Az2_Az3_Az4 {z : Configuration 9} (hz : IsMaximizer 9 z) :
    (∀ i : Fin 9, (hessMatrix9 z *ᵥ (fun j => z j ^ 2)) i = 8 * ((Complex.normSq (z i) : ℂ) - 1)) ∧
    (∀ i : Fin 9, (hessMatrix9 z *ᵥ (fun j => z j ^ 3)) i = 12 * (Complex.normSq (z i) : ℂ) * z i - 15 * z i) ∧
    (4 * ∑ i : Fin 9, (Complex.normSq (z i) : ℂ) * z i ^ 2 = (15 / 2 : ℂ) * powerMoment z 2) ∧
    (∀ i : Fin 9, (hessMatrix9 z *ᵥ (fun j => z j ^ 4)) i =
      16 * (Complex.normSq (z i) : ℂ) * z i ^ 2 - 21 * z i ^ 2 - powerMoment z 2) := by
  have hi := injective_of_maximizer (by decide : 1 < 9) (by norm_num : (0 : ℝ) < 9) hz
  have hstat := nine_stationary_mass9 hz
  have hcenter : ∑ j : Fin 9, z j = 0 := centered_of_stationary (by norm_num) hstat
  have hforce_erase (i : Fin 9) :
      (∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) = 4 * conj (z i) := by
    have hf := hstat i
    unfold force at hf
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, zero_add] at hf
    rw [← hf]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
  have hsum_z_erase (i : Fin 9) : (∑ j ∈ Finset.univ.erase i, z j) = -z i := by
    have h := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
    linear_combination h + hcenter
  have hsum_z2_erase (i : Fin 9) : (∑ j ∈ Finset.univ.erase i, z j ^ 2) = powerMoment z 2 - z i ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun j => z j ^ 2) (Finset.mem_univ i)
    change z i ^ 2 + ∑ j ∈ Finset.univ.erase i, z j ^ 2 = powerMoment z 2 at h
    linear_combination h
  have hcard_er (i : Fin 9) : (Finset.univ.erase i).card = 8 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [hessMatrix9_mulVec]
    have hpt (j : Fin 9) (hj : j ∈ Finset.univ.erase i) :
        (z i ^ 2 - z j ^ 2) * ((z i - z j) ^ 2)⁻¹ = 2 * z i * (z i - z j)⁻¹ - 1 := by
      have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hi.ne (Ne.symm (Finset.mem_erase.mp hj).1))
      field_simp [hne]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hforce_erase i,
      Finset.sum_const, hcard_er i, nsmul_eq_mul, mul_one]
    have hmul : z i * conj (z i) = (Complex.normSq (z i) : ℂ) := Complex.mul_conj (z i)
    linear_combination 8 * hmul
  · intro i
    rw [hessMatrix9_mulVec]
    have hpt (j : Fin 9) (hj : j ∈ Finset.univ.erase i) :
        (z i ^ 3 - z j ^ 3) * ((z i - z j) ^ 2)⁻¹ = 3 * z i ^ 2 * (z i - z j)⁻¹ - 2 * z i - z j := by
      have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hi.ne (Ne.symm (Finset.mem_erase.mp hj).1))
      field_simp [hne]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hforce_erase i, Finset.sum_const, hcard_er i, nsmul_eq_mul, hsum_z_erase i]
    have hmul : z i * conj (z i) = (Complex.normSq (z i) : ℂ) := Complex.mul_conj (z i)
    linear_combination 12 * z i * hmul
  · have hw := ward_identity hi hstat 2
    have hp0 : powerMoment z 0 = 9 := by simp [powerMoment]
    have hp1 : powerMoment z 1 = 0 := by simpa [powerMoment] using hcenter
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, hp0, hp1, zero_mul, zero_add] at hw
    linear_combination hw / 2
  · intro i
    rw [hessMatrix9_mulVec]
    have hpt (j : Fin 9) (hj : j ∈ Finset.univ.erase i) :
        (z i ^ 4 - z j ^ 4) * ((z i - z j) ^ 2)⁻¹ =
          4 * z i ^ 3 * (z i - z j)⁻¹ - 3 * z i ^ 2 - 2 * z i * z j - z j ^ 2 := by
      have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hi.ne (Ne.symm (Finset.mem_erase.mp hj).1))
      field_simp [hne]; ring
    have h2z : (∑ j ∈ Finset.univ.erase i, 2 * z i * z j) = 2 * z i * ∑ j ∈ Finset.univ.erase i, z j := by
      rw [Finset.mul_sum]
    have h4z : (∑ j ∈ Finset.univ.erase i, 4 * z i ^ 3 * (z i - z j)⁻¹) =
        4 * z i ^ 3 * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ := by
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, h4z, h2z, hforce_erase i,
      Finset.sum_const, hcard_er i, nsmul_eq_mul, hsum_z_erase i, hsum_z2_erase i]
    have hmul : z i * conj (z i) = (Complex.normSq (z i) : ℂ) := Complex.mul_conj (z i)
    linear_combination 16 * z i ^ 2 * hmul

/-- Exact algebraic constants of the nine-point quartic moment reduction (`PROOF.md` §2). -/
def rho9 : ℝ := (225 - Real.sqrt 18465) / 90
def kappa9 : ℝ := 504 - 405 * rho9
def L9 : ℝ := (14372 - 100 * Real.sqrt 18465) / 405
def U9 : ℝ := 1860281 / 1048576

/-- Quartic radial potential `f_9(a) = a^2 (a - ρ)^2` (`PROOF.md` §2). -/
def f9 (a : ℝ) : ℝ := a ^ 2 * (a - rho9) ^ 2

/-- Second-moment lower-bound quadratic `F(W_0)` for an ordered or unordered pair `(u, v)` (`PROOF.md` §3). -/
def ninePairF (u v : ℝ) : ℝ :=
  let s := u + v
  let a := u ^ 2 + v ^ 2
  let W0 := min (256 / 27 : ℝ) (a + 5 * (8 - s) / 4)
  2 * (u ^ 3 + v ^ 3 + (W0 - a) ^ 2 / (8 - s)) - 5 * W0 + 200 / 9

/-- Necessary pair domain `D_9` for mass-8 nine-point global maximizers (`PROOF.md` §3). -/
def inDomain9 (u v t : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ U9 ∧ 0 ≤ v ∧ v ≤ U9 ∧ t ^ 2 ≤ u * v ∧ 1 / 4 ≤ u + v - 2 * t ∧
    ninePairF u v ≤ 0 ∧
    ∃ k : Fin 8, f9 u + f9 v + (rho9 ^ 2 / 28) * (8 - u - v - (k.val : ℝ) * rho9) ^ 2 ≤ L9

private lemma sqrt18465_bounds :
    (13588598161 / 100000000 : ℝ) < Real.sqrt 18465 ∧
      Real.sqrt 18465 < (13588598162 / 100000000 : ℝ) := by
  have hsq : Real.sqrt 18465 ^ 2 = 18465 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 18465 := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- **Nine-Point Radial Moment Bounds & Radius Ceiling (Mass 8)** (`PROOF.md` §2):
    for every mass-8 nine-point global maximizer `x`, writing `u_i = |x_i|^2` and `T_j = ∑ u_i^j`,
    we have `T_2 ≤ 256/27`, `F_3 ≤ 0`, `F_4 ≤ 0`, `∑ f_9(u_i) ≤ L_9`, and `u_i < U_9` for all `i`. -/
theorem nine_mass8_moments_and_radius {x : Configuration 9} (hx : IsMaximizer 8 x) :
    let u (i : Fin 9) : ℝ := Complex.normSq (x i)
    let T2 : ℝ := ∑ i : Fin 9, u i ^ 2
    let T3 : ℝ := ∑ i : Fin 9, u i ^ 3
    let T4 : ℝ := ∑ i : Fin 9, u i ^ 4
    T2 ≤ 256 / 27 ∧
    2 * T3 - 5 * T2 + 200 / 9 ≤ 0 ∧
    405 * T4 - 1008 * T3 + 912 * T2 - 3072 ≤ 0 ∧
    (∑ i : Fin 9, f9 (u i)) ≤ L9 ∧
    (∀ i : Fin 9, u i < U9) ∧
    (∀ i j : Fin 9, i ≠ j → (1 / 4 : ℝ) ≤ distanceSq x i j) := by
  intro u T2 T3 T4
  -- Rescale `x` (mass 8) to `z = √(9/8) * x` (mass 9) so `IsMaximizer 9 z`.
  let s9 : ℂ := ((Real.sqrt (9 / 8) : ℝ) : ℂ)
  have hs9 : Complex.normSq s9 = 9 / 8 := by
    simp only [s9, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 8)]
  have hs9_ne : s9 ≠ 0 := Complex.normSq_pos.mp (by rw [hs9]; norm_num)
  let z : Configuration 9 := scale s9 x
  have hz : IsMaximizer 9 z := by
    refine ⟨by rw [mass_scale, hs9, hx.1]; norm_num, fun w hw => ?_⟩
    have hmw : mass (scale s9⁻¹ w) = 8 := by
      rw [mass_scale, Complex.normSq_inv, hs9, hw]; norm_num
    have hle := hx.2 (scale s9⁻¹ w) hmw
    have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) (pairCount 9))
    rw [← hs9, ← distanceProduct_scale s9 (scale s9⁻¹ w), ← distanceProduct_scale s9 x] at hmul
    have hrest : scale s9 (scale s9⁻¹ w) = w := by funext i; simp [scale, hs9_ne]
    rwa [hrest] at hmul
  -- Radial moments `R_{2k} = ∑ |z_i|^{2k}` and centered projection helper `mass (w - (∑ w / 9) • 1)`.
  let r (i : Fin 9) : ℝ := Complex.normSq (z i)
  let R4 : ℝ := ∑ i : Fin 9, r i ^ 2
  let R6 : ℝ := ∑ i : Fin 9, r i ^ 3
  let R8 : ℝ := ∑ i : Fin 9, r i ^ 4
  have hr_sum : ∑ i : Fin 9, r i = 9 := hz.1
  have hproj (v : Fin 9 → ℂ) :
      mass (fun i => v i - (∑ j : Fin 9, v j) / 9) =
        mass v - Complex.normSq (∑ j : Fin 9, v j) / 9 := by
    set S := ∑ j : Fin 9, v j
    have hterm (i : Fin 9) :
        Complex.normSq (v i - S / 9) =
          Complex.normSq (v i) - 2 / 9 * (v i * conj S).re + Complex.normSq S / 81 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    unfold mass
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre : (∑ i : Fin 9, (v i * conj S).re) = Complex.normSq S := by
      rw [← Complex.re_sum, ← Finset.sum_mul, Complex.mul_conj, Complex.ofReal_re]
    rw [hre]; ring
  have hop_proj (v : Fin 9 → ℂ) :
      mass (hessMatrix9 z *ᵥ v) ≤ 16 * (mass v - Complex.normSq (∑ j : Fin 9, v j) / 9) := by
    let v' : Fin 9 → ℂ := fun i => v i - (∑ j : Fin 9, v j) / 9
    have heq : hessMatrix9 z *ᵥ v' = hessMatrix9 z *ᵥ v := by
      change hessMatrix9 z *ᵥ (v - fun _ => (∑ j : Fin 9, v j) / 9) = hessMatrix9 z *ᵥ v
      rw [Matrix.mulVec_sub, hessMatrix9_mulVec_const, sub_zero]
    rw [← heq, ← hproj v]
    exact nine_hessian_opNorm_le_four hz v'
  obtain ⟨hAz2, hAz3, hW2, hAz4⟩ := nine_Az2_Az3_Az4 hz
  -- Second-moment bound: `3 R4 + |S2|^2 / 9 ≤ 36`.
  have hM2 : 3 * R4 + Complex.normSq (powerMoment z 2) / 9 ≤ 36 := by
    have hop := hop_proj (fun i => z i ^ 2)
    have hlhs : mass (hessMatrix9 z *ᵥ (fun i => z i ^ 2)) = 64 * (R4 - 9) := by
      unfold mass
      have ht (i : Fin 9) : Complex.normSq ((hessMatrix9 z *ᵥ (fun j => z j ^ 2)) i) =
          64 * (r i ^ 2 - 2 * r i + 1) := by
        rw [hAz2 i]
        have h1 : (8 : ℂ) * ((r i : ℂ) - 1) = ((8 * (r i - 1) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.normSq_ofReal]; ring
      simp_rw [ht, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr_sum]
      dsimp only [R4]; ring
    have hrhs : mass (fun i => z i ^ 2) = R4 := by
      unfold mass R4 r; refine Finset.sum_congr rfl fun i _ => by rw [map_pow]
    rw [hlhs, hrhs] at hop
    change 64 * (R4 - 9) ≤ 16 * (R4 - Complex.normSq (powerMoment z 2) / 9) at hop
    linarith
  -- Third-moment bound: `128 R6 - 360 R4 + 2025 ≤ 0`.
  have hM3 : 128 * R6 - 360 * R4 + 2025 ≤ 0 := by
    have hop := hop_proj (fun i => z i ^ 3)
    have hlhs : mass (hessMatrix9 z *ᵥ (fun i => z i ^ 3)) = 144 * R6 - 360 * R4 + 2025 := by
      unfold mass
      have ht (i : Fin 9) : Complex.normSq ((hessMatrix9 z *ᵥ (fun j => z j ^ 3)) i) =
          144 * r i ^ 3 - 360 * r i ^ 2 + 225 * r i := by
        rw [hAz3 i]
        have h1 : 12 * (r i : ℂ) * z i - 15 * z i = ((12 * r i - 15 : ℝ) : ℂ) * z i := by
          push_cast; ring
        rw [h1, Complex.normSq_mul, Complex.normSq_ofReal]; dsimp only [r]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr_sum]
      dsimp only [R6, R4]; ring
    have hrhs : mass (fun i => z i ^ 3) = R6 := by
      unfold mass R6 r; refine Finset.sum_congr rfl fun i _ => by rw [map_pow]
    rw [hlhs, hrhs] at hop
    have hnn : 0 ≤ Complex.normSq (∑ j : Fin 9, z j ^ 3) / 9 :=
      div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    linarith
  -- Fourth-moment bound: `240 R8 - 672 R6 + 684 R4 - 2916 ≤ 0`.
  have hM4 : 240 * R8 - 672 * R6 + 684 * R4 - 2916 ≤ 0 := by
    have hop := hop_proj (fun i => z i ^ 4)
    set S2 := powerMoment z 2
    have hlhs : mass (hessMatrix9 z *ᵥ (fun i => z i ^ 4)) =
        256 * R8 - 672 * R6 + 441 * R4 - 9 * Complex.normSq S2 := by
      unfold mass
      have ht (i : Fin 9) : Complex.normSq ((hessMatrix9 z *ᵥ (fun j => z j ^ 4)) i) =
          256 * r i ^ 4 - 672 * r i ^ 3 + 441 * r i ^ 2 + Complex.normSq S2 -
            2 * ((16 * (r i : ℂ) * z i ^ 2 - 21 * z i ^ 2) * conj S2).re := by
        rw [hAz4 i]
        set a : ℂ := 16 * (r i : ℂ) * z i ^ 2 - 21 * z i ^ 2
        have hsub : Complex.normSq (a - S2) =
            Complex.normSq a + Complex.normSq S2 - 2 * (a * conj S2).re := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im]; ring
        have ha : Complex.normSq a = 256 * r i ^ 4 - 672 * r i ^ 3 + 441 * r i ^ 2 := by
          have h1 : a = ((16 * r i - 21 : ℝ) : ℂ) * z i ^ 2 := by dsimp [a]; push_cast; ring
          rw [h1, Complex.normSq_mul, Complex.normSq_ofReal, map_pow]; dsimp only [r]; ring
        rw [hsub, ha]
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcross : (∑ i : Fin 9, ((16 * (r i : ℂ) * z i ^ 2 - 21 * z i ^ 2) * conj S2).re) =
          9 * Complex.normSq S2 := by
        rw [← Complex.re_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
        have h1 : (∑ i : Fin 9, 16 * (r i : ℂ) * z i ^ 2) = 30 * S2 := by
          have hmul : (∑ i : Fin 9, 16 * (r i : ℂ) * z i ^ 2) =
              4 * (4 * ∑ i : Fin 9, (r i : ℂ) * z i ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hmul, hW2]; ring
        have h2 : (∑ i : Fin 9, 21 * z i ^ 2) = 21 * S2 := by
          rw [← Finset.mul_sum]; rfl
        rw [h1, h2, show (30 * S2 - 21 * S2) * conj S2 = 9 * (S2 * conj S2) by ring,
          Complex.mul_conj]
        simp
      rw [hcross]; dsimp only [R8, R6, R4]; ring
    have hrhs : mass (fun i => z i ^ 4) = R8 := by
      unfold mass R8 r; refine Finset.sum_congr rfl fun i _ => by rw [map_pow]
    rw [hlhs, hrhs] at hop
    have hnn : 0 ≤ Complex.normSq (∑ j : Fin 9, z j ^ 4) / 9 :=
      div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    linarith
  -- Convert from mass-9 (`r i = (9/8) u i`) to mass-8 (`T_k = (8/9)^k R_{2k}`).
  have hru (i : Fin 9) : r i = (9 / 8 : ℝ) * u i := by
    simp only [r, z, scale, Complex.normSq_mul, hs9, u]
  have hT2_eq : R4 = (81 / 64 : ℝ) * T2 := by
    unfold R4 T2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hru i]; ring
  have hT3_eq : R6 = (729 / 512 : ℝ) * T3 := by
    unfold R6 T3; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hru i]; ring
  have hT4_eq : R8 = (6561 / 4096 : ℝ) * T4 := by
    unfold R8 T4; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hru i]; ring
  have hT2 : T2 ≤ 256 / 27 := by
    have hnn : 0 ≤ Complex.normSq (powerMoment z 2) / 9 :=
      div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    rw [hT2_eq] at hM2; linarith
  have hF3 : 2 * T3 - 5 * T2 + 200 / 9 ≤ 0 := by
    rw [hT3_eq, hT2_eq] at hM3; linarith
  have hF4 : 405 * T4 - 1008 * T3 + 912 * T2 - 3072 ≤ 0 := by
    rw [hT4_eq, hT3_eq, hT2_eq] at hM4; linarith
  -- Exact quartic identity `F4 + κ F3 = 405 (∑ f9(u_i) - L9)`.
  have hquart : (405 * T4 - 1008 * T3 + 912 * T2 - 3072) +
      kappa9 * (2 * T3 - 5 * T2 + 200 / 9) = 405 * ((∑ i : Fin 9, f9 (u i)) - L9) := by
    have hsumf : ∑ i : Fin 9, f9 (u i) = T4 - 2 * rho9 * T3 + rho9 ^ 2 * T2 := by
      unfold f9 T4 T3 T2
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsumf]
    unfold kappa9 L9 rho9
    have hsq : Real.sqrt 18465 ^ 2 = 18465 := Real.sq_sqrt (by norm_num)
    have h1 : ((225 - Real.sqrt 18465) / 90) ^ 2 = (69090 - 450 * Real.sqrt 18465) / 8100 := by
      nlinarith [hsq]
    rw [h1]; ring
  obtain ⟨hs_lo, hs_hi⟩ := sqrt18465_bounds
  have hκ_pos : 0 < kappa9 := by unfold kappa9 rho9; linarith
  have hf_sum : (∑ i : Fin 9, f9 (u i)) ≤ L9 := by
    nlinarith [hF4, hF3, hκ_pos, hquart]
  have hρ_hi : rho9 < (225 - 13588598161 / 100000000 : ℝ) / 90 := by unfold rho9; linarith
  have hL_hi : L9 < (14372 - 100 * (13588598161 / 100000000 : ℝ)) / 405 := by unfold L9; linarith
  have hU_sep : L9 < (U9 * (U9 - rho9)) ^ 2 := by
    let rhi : ℝ := (225 - 13588598161 / 100000000 : ℝ) / 90
    have hUpos : (0 : ℝ) < U9 := by unfold U9; norm_num
    have h1 : U9 * (U9 - rhi) < U9 * (U9 - rho9) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_left hρ_hi U9) hUpos
    have h2 : (0 : ℝ) < U9 * (U9 - rhi) := by unfold U9 rhi; norm_num
    have h3 : (14372 - 100 * (13588598161 / 100000000 : ℝ)) / 405 < (U9 * (U9 - rhi)) ^ 2 := by
      unfold U9 rhi; norm_num
    have hsq_lt : (U9 * (U9 - rhi)) ^ 2 < (U9 * (U9 - rho9)) ^ 2 :=
      pow_lt_pow_left₀ h1 h2.le (by decide)
    exact (hL_hi.trans h3).trans hsq_lt
  have hu_lt (i : Fin 9) : u i < U9 := by
    have hfi : f9 (u i) ≤ L9 := by
      have hle := Finset.single_le_sum (fun j _ => by unfold f9; positivity : ∀ j ∈ Finset.univ, 0 ≤ f9 (u j))
        (Finset.mem_univ i)
      exact hle.trans hf_sum
    by_contra hge
    push_neg at hge
    have hU_gt : rho9 < U9 := by
      have hnum : (225 - 13588598161 / 100000000 : ℝ) / 90 < U9 := by unfold U9; norm_num
      exact hρ_hi.trans hnum
    have hUpos : (0 : ℝ) < U9 := by unfold U9; norm_num
    have hprod_ge : U9 * (U9 - rho9) ≤ u i * (u i - rho9) :=
      mul_le_mul hge (sub_le_sub_right hge rho9) (sub_nonneg.mpr hU_gt.le) (hUpos.le.trans hge)
    have hf_ge : (U9 * (U9 - rho9)) ^ 2 ≤ f9 (u i) := by
      have hpos : 0 ≤ U9 * (U9 - rho9) := mul_nonneg hUpos.le (sub_nonneg.mpr hU_gt.le)
      have heq : f9 (u i) = (u i * (u i - rho9)) ^ 2 := by unfold f9; ring
      rw [heq]; exact pow_le_pow_left₀ hpos hprod_ge 2
    linarith
  have hsep (i j : Fin 9) (hij : i ≠ j) : (1 / 4 : ℝ) ≤ distanceSq x i j := by
    have h9 := nine_min_distance_mass9 hz hij
    have hds : distanceSq z i j = (9 / 8 : ℝ) * distanceSq x i j := by
      simp only [z, distanceSq_scale, hs9]
    linarith
  exact ⟨hT2, hF3, hF4, hf_sum, hu_lt, hsep⟩

/-- **Every pair of distinct points of a mass-8 nine-point global maximizer lies in `D_9`** (`PROOF.md` §3). -/
theorem nine_maximizer_pair_in_domain9 {x : Configuration 9} (hx : IsMaximizer 8 x)
    {i j : Fin 9} (hij : i ≠ j) :
    inDomain9 (Complex.normSq (x i)) (Complex.normSq (x j)) (realDot (x i) (x j)) := by
  obtain ⟨hT2, hF3, _, hf_sum, hu_lt, hsep⟩ := nine_mass8_moments_and_radius hx
  let u (k : Fin 9) : ℝ := Complex.normSq (x k)
  let R : Finset (Fin 9) := (Finset.univ.erase i).erase j
  have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hRcard : R.card = 7 := by
    simp [R, Finset.card_erase_of_mem hj_er]
  have hsplit_sum (g : Fin 9 → ℝ) : (∑ k : Fin 9, g k) = g i + g j + ∑ k ∈ R, g k := by
    have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) g hj_er
    linarith
  have hR1 : (∑ k ∈ R, u k) = 8 - (u i + u j) := by
    have h := hsplit_sum u; change mass x = _ at h; linarith [hx.1]
  have hR2 : (∑ k ∈ R, u k ^ 2) = (∑ k : Fin 9, u k ^ 2) - (u i ^ 2 + u j ^ 2) := by
    have h := hsplit_sum (fun k => u k ^ 2); linarith
  have hR3 : (∑ k ∈ R, u k ^ 3) = (∑ k : Fin 9, u k ^ 3) - (u i ^ 3 + u j ^ 3) := by
    have h := hsplit_sum (fun k => u k ^ 3); linarith
  have hs_pos : 0 < 8 - (u i + u j) := by
    have hiU := hu_lt i; have hjU := hu_lt j; unfold U9 at hiU hjU; linarith
  -- Weighted Cauchy on `R`: `(∑ u_k^2)^2 ≤ (∑ u_k) * (∑ u_k^3)`.
  have hwc : (∑ k ∈ R, u k ^ 2) ^ 2 ≤ (∑ k ∈ R, u k) * (∑ k ∈ R, u k ^ 3) := by
    have hid : 2 * ((∑ k ∈ R, u k) * (∑ k ∈ R, u k ^ 3) - (∑ k ∈ R, u k ^ 2) ^ 2) =
        ∑ k ∈ R, ∑ l ∈ R, u k * u l * (u k - u l) ^ 2 := by
      have hexp : (∑ k ∈ R, ∑ l ∈ R, u k * u l * (u k - u l) ^ 2) =
          (∑ k ∈ R, ∑ l ∈ R, u k ^ 3 * u l) + (∑ k ∈ R, ∑ l ∈ R, u k * u l ^ 3) -
            2 * (∑ k ∈ R, ∑ l ∈ R, u k ^ 2 * u l ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hexp]
      have h1 : (∑ k ∈ R, ∑ l ∈ R, u k ^ 3 * u l) = (∑ k ∈ R, u k ^ 3) * (∑ l ∈ R, u l) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h2 : (∑ k ∈ R, ∑ l ∈ R, u k * u l ^ 3) = (∑ k ∈ R, u k) * (∑ l ∈ R, u l ^ 3) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h3 : (∑ k ∈ R, ∑ l ∈ R, u k ^ 2 * u l ^ 2) = (∑ k ∈ R, u k ^ 2) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [h1, h2, h3]; ring
    have hnn : 0 ≤ ∑ k ∈ R, ∑ l ∈ R, u k * u l * (u k - u l) ^ 2 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (sq_nonneg _)
    linarith
  -- Deduce `ninePairF (u i) (u j) ≤ 0`.
  have hF0 : ninePairF (u i) (u j) ≤ 0 := by
    set s := u i + u j
    set a := u i ^ 2 + u j ^ 2
    set W := ∑ k : Fin 9, u k ^ 2
    set Wstar := a + 5 * (8 - s) / 4
    set W0 := min (256 / 27 : ℝ) Wstar
    have hFW : 2 * (u i ^ 3 + u j ^ 3 + (W - a) ^ 2 / (8 - s)) - 5 * W + 200 / 9 ≤ 0 := by
      have hdiv : (W - a) ^ 2 / (8 - s) ≤ ∑ k ∈ R, u k ^ 3 := by
        rw [div_le_iff₀ hs_pos]
        rw [← hR1, ← hR2]; linarith
      linarith [hR3, hF3]
    have hdiff : (2 * (u i ^ 3 + u j ^ 3 + (W - a) ^ 2 / (8 - s)) - 5 * W + 200 / 9) -
        (2 * (u i ^ 3 + u j ^ 3 + (W0 - a) ^ 2 / (8 - s)) - 5 * W0 + 200 / 9) =
        2 / (8 - s) * (W - W0) * (W + W0 - 2 * Wstar) := by
      dsimp only [Wstar]; field_simp [hs_pos.ne']; ring
    have hge0 : 0 ≤ 2 / (8 - s) * (W - W0) * (W + W0 - 2 * Wstar) := by
      by_cases hcmp : (256 / 27 : ℝ) ≤ Wstar
      · have hW0 : W0 = 256 / 27 := min_eq_left hcmp
        have h1 : W - W0 ≤ 0 := by rw [hW0]; exact sub_nonpos.mpr hT2
        have h2 : W + W0 - 2 * Wstar ≤ 0 := by rw [hW0]; linarith
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hs_pos.le) h1) h2
      · have hW0 : W0 = Wstar := min_eq_right (le_of_not_ge hcmp)
        rw [hW0]
        have hsq : 2 / (8 - s) * (W - Wstar) * (W + Wstar - 2 * Wstar) =
            2 / (8 - s) * (W - Wstar) ^ 2 := by ring
        rw [hsq]
        exact mul_nonneg (div_nonneg (by norm_num) hs_pos.le) (sq_nonneg _)
    change 2 * (u i ^ 3 + u j ^ 3 + (W0 - a) ^ 2 / (8 - s)) - 5 * W0 + 200 / 9 ≤ 0
    linarith
  -- Rounding Cauchy bound on the remaining 7 squared radii.
  have hround : ∃ k : Fin 8,
      f9 (u i) + f9 (u j) + (rho9 ^ 2 / 28) * (8 - u i - u j - (k.val : ℝ) * rho9) ^ 2 ≤ L9 := by
    let R1 : Finset (Fin 9) := R.filter (fun m => rho9 / 2 ≤ u m)
    have hR1_le : R1.card ≤ 7 := (Finset.card_filter_le R _).trans hRcard.le
    refine ⟨⟨R1.card, by omega⟩, ?_⟩
    let e (m : Fin 9) : ℝ := if rho9 / 2 ≤ u m then u m - rho9 else u m
    have hf_ge (m : Fin 9) : (rho9 ^ 2 / 4) * e m ^ 2 ≤ f9 (u m) := by
      have hm_nn : 0 ≤ u m := Complex.normSq_nonneg _
      have hρ_pos : 0 < rho9 := by
        obtain ⟨_, hs_hi⟩ := sqrt18465_bounds; unfold rho9; linarith
      unfold f9 e
      by_cases h : rho9 / 2 ≤ u m
      · rw [if_pos h]
        exact mul_le_mul_of_nonneg_right (by nlinarith : rho9 ^ 2 / 4 ≤ u m ^ 2) (sq_nonneg _)
      · rw [if_neg h]; push_neg at h
        have hsq : rho9 ^ 2 / 4 ≤ (u m - rho9) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (u m))
        linarith
    have he_sum : (∑ m ∈ R, e m) = 8 - u i - u j - (R1.card : ℝ) * rho9 := by
      have hterm (m : Fin 9) : e m = u m - (if rho9 / 2 ≤ u m then rho9 else 0) := by
        dsimp only [e]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, hR1, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, R1]; ring
    have hcs7 : (∑ m ∈ R, e m) ^ 2 ≤ 7 * ∑ m ∈ R, e m ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) e
      simp only [one_mul, one_pow, Finset.sum_const, hRcard, nsmul_eq_mul, mul_one] at h
      exact h
    have hfR : (∑ m ∈ R, f9 (u m)) = (∑ m : Fin 9, f9 (u m)) - f9 (u i) - f9 (u j) := by
      have h := hsplit_sum (fun m => f9 (u m)); linarith
    have hsum_e2 : (rho9 ^ 2 / 4) * (∑ m ∈ R, e m ^ 2) ≤ ∑ m ∈ R, f9 (u m) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => hf_ge m
    have hρ2_nn : 0 ≤ rho9 ^ 2 := sq_nonneg _
    have hcomb : (rho9 ^ 2 / 28) * (∑ m ∈ R, e m) ^ 2 ≤ (rho9 ^ 2 / 4) * (∑ m ∈ R, e m ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hcs7 (div_nonneg hρ2_nn (by norm_num : (0 : ℝ) ≤ 28))
      linarith
    dsimp only [Fin.val_mk]
    rw [← he_sum]
    linarith
  have hgap : u i + u j - 2 * realDot (x i) (x j) = distanceSq x i j :=
    normSq_sub_eq_realDot (x i) (x j)
  have hgram : realDot (x i) (x j) ^ 2 ≤ u i * u j := realDot_sq_le (x i) (x j)
  exact ⟨Complex.normSq_nonneg _, (hu_lt i).le, Complex.normSq_nonneg _, (hu_lt j).le,
    hgram, by linarith [hsep i j hij], hF0, hround⟩

/-! ### Part 4: Nine-Point Global Kernel Summation, Sharp Value `M_9 = 9^36 / 8^28`, and Rigidity -/

/-- Radial feature vector `F(u) = (u - 8/9, u(u-1), ..., u^5(u-1))` for `n = 9`. -/
def F9 (u : ℝ) : Fin 6 → ℝ :=
  ![u - 8 / 9, u * (u - 1), u ^ 2 * (u - 1), u ^ 3 * (u - 1), u ^ 4 * (u - 1), u ^ 5 * (u - 1)]

/-- Angular radial feature vector `V(u) = (1, u-1, ..., (u-1)^5)` for `n = 9`. -/
def V9 (u : ℝ) : Fin 6 → ℝ :=
  ![1, u - 1, (u - 1) ^ 2, (u - 1) ^ 3, (u - 1) ^ 4, (u - 1) ^ 5]

/-- Nine-point eight-block positive definite kernel package (`PROOF.md` §4). -/
structure NineKernelData where
  Q : Fin 8 → Matrix (Fin 6) (Fin 6) ℝ
  Q_posDef : ∀ k : Fin 8, (Q k).PosDef

def NineKernelData.K (D : NineKernelData) (u v t : ℝ) : ℝ :=
  matrixForm (D.Q 0) (F9 u) (F9 v) +
    ∑ k : Fin 7, harmonicPolynomial (u * v) t (k.val + 1) * matrixForm (D.Q k.succ) (V9 u) (V9 v)

def NineKernelData.p (D : NineKernelData) (u : ℝ) : ℝ :=
  ((9 / 2 : ℝ) * u + (8 * Real.log 8 - 36) / 9 - D.K u u u / 2) / 8

def NineKernelData.h (D : NineKernelData) (u v t : ℝ) : ℝ :=
  D.p u + D.p v - D.K u v t

private def feat9 (x : Configuration 9) (k : Fin 8) (i : Fin 9) (a : Fin 6) : ℂ :=
  if k.val = 0 then (F9 (Complex.normSq (x i)) a : ℂ)
  else (V9 (Complex.normSq (x i)) a : ℂ) * x i ^ k.val

private lemma nineKernel_eq_baseKernel (D : NineKernelData) (x : Configuration 9) (i j : Fin 9) :
    D.h (Complex.normSq (x i)) (Complex.normSq (x j)) (realDot (x i) (x j)) =
      baseKernel (8 * Real.log 8) (fun l => Complex.normSq (x l))
        (blockGram D.Q (feat9 x)) i j := by
  have hKeq (a b : Fin 9) :
      D.K (Complex.normSq (x a)) (Complex.normSq (x b)) (realDot (x a) (x b)) =
        blockGram D.Q (feat9 x) a b := by
    unfold NineKernelData.K blockGram
    conv_rhs => rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
    · have h0 : matrixGram (D.Q 0) (feat9 x 0) a b =
          matrixForm (D.Q 0) (F9 (Complex.normSq (x a))) (F9 (Complex.normSq (x b))) := by
        unfold matrixGram matrixForm feat9
        simp only [Fin.val_zero, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          Finset.sum_const_zero, add_zero]
      exact h0.symm
    · have hk := matrixGram_harmonic (D.Q k.succ) x (fun l => V9 (Complex.normSq (x l))) (k.val + 1) a b
      have hf : (fun l r => (V9 (Complex.normSq (x l)) r : ℂ) * x l ^ (k.val + 1)) = feat9 x k.succ := by
        funext l r; simp [feat9]
      rw [hf] at hk
      exact hk.symm
  have hdiag (a : Fin 9) :
      D.K (Complex.normSq (x a)) (Complex.normSq (x a)) (Complex.normSq (x a)) =
        blockGram D.Q (feat9 x) a a := by
    have hrd : realDot (x a) (x a) = Complex.normSq (x a) := by
      unfold realDot; rw [Complex.mul_conj, Complex.ofReal_re]
    have h := hKeq a a
    rwa [hrd] at h
  unfold NineKernelData.h NineKernelData.p baseKernel
  rw [hKeq i j, hdiag i, hdiag j]
  norm_num
  ring

/-- **Nine-Point Global Sharp Theorem (Mass 8)** (`PROOF.md` §5-6):
    assuming `D.h u v t ≥ log (u + v - 2 t)` on `D_9`, `centeredRegularConfig 8` is the unique
    mass-8 global maximizer up to rotation and relabeling, with sharp value `8^8`. -/
theorem nine_global_sharp_mass8 (D : NineKernelData)
    (hdom : ∀ u v t : ℝ, inDomain9 u v t → Real.log (u + v - 2 * t) ≤ D.h u v t) :
    IsMaximizer 8 (centeredRegularConfig 8) ∧
      (∀ x : Configuration 9, IsMaximizer 8 x → SameOrbit x (centeredRegularConfig 8)) := by
  have hw_mass : mass (centeredRegularConfig 8) = 8 := by
    simpa using centeredRegularConfig_mass 8
  have hw_inj : Function.Injective (centeredRegularConfig 8) :=
    centeredRegularConfig_injective
  have hw_dp : distanceProduct (centeredRegularConfig 8) = (8 : ℝ) ^ 8 := by
    simpa using centeredRegularConfig_distanceProduct (m := 8) (by decide)
  have hw_log : Real.log (distanceProduct (centeredRegularConfig 8)) = 8 * Real.log 8 := by
    rw [hw_dp, Real.log_pow]; norm_num
  have hcert : LogCertificate 8 (centeredRegularConfig 8) := by
    intro x hx hi
    have hx8 : mass x = (↑(9 : ℕ) : ℝ) - 1 := hx.1.trans (by norm_num)
    have hmaj : ∀ i j : Fin 9, i < j → Real.log (distanceSq x i j) ≤
        baseKernel (8 * Real.log 8) (fun l => Complex.normSq (x l))
          (blockGram D.Q (feat9 x)) i j + 0 - 0 := by
      intro i j hij
      rw [add_zero, sub_zero, ← nineKernel_eq_baseKernel D x i j]
      have hgap : Complex.normSq (x i) + Complex.normSq (x j) - 2 * realDot (x i) (x j) =
          distanceSq x i j := normSq_sub_eq_realDot (x i) (x j)
      rw [← hgap]
      exact hdom _ _ _ (nine_maximizer_pair_in_domain9 hx (ne_of_lt hij))
    obtain ⟨hle, heq⟩ := blockGram_majorant (by decide : 1 < 9) hi hx8 (8 * Real.log 8)
      D.Q D.Q_posDef (feat9 x) (fun _ _ => 0) (fun _ _ => 0)
      (by simp [pairSum]) (by simp [pairSum]) hmaj
    rw [hw_log]
    refine ⟨hle, fun hlog => ?_⟩
    have hzero := heq hlog
    have hrad : ∑ i : Fin 9, Complex.normSq (x i) * (Complex.normSq (x i) - 1) ^ 2 = 0 := by
      have h1 := congrArg Complex.re (hzero 0 1)
      have h2 := congrArg Complex.re (hzero 0 2)
      simp only [feat9, Fin.val_zero, ↓reduceIte, F9, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.re_sum, Complex.ofReal_re,
        Complex.zero_re] at h1 h2
      have hsub : (∑ i : Fin 9, Complex.normSq (x i) * (Complex.normSq (x i) - 1) ^ 2) =
          (∑ i : Fin 9, Complex.normSq (x i) ^ 2 * (Complex.normSq (x i) - 1)) -
            (∑ i : Fin 9, Complex.normSq (x i) * (Complex.normSq (x i) - 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hmom : ∀ k : ℕ, 1 ≤ k → k < 8 → ∑ i : Fin 9, x i ^ k = 0 := by
      intro k hk1 hk8
      have hk := hzero ⟨k, by omega⟩ 0
      simpa [feat9, show k ≠ 0 by omega, V9] using hk
    exact sameOrbit_centeredRegular_of_moments (m := 8) (by decide) hi hx.1 hrad hmom
  have hres := sharp_of_log_certificate (s := (1 : ℂ)) hw_mass hw_inj one_ne_zero hcert
  have hscale1 : scale (1 : ℂ) (centeredRegularConfig 8) = centeredRegularConfig 8 := by
    funext i; simp [scale]
  simpa [hscale1] using hres

/-- Canonical mass-9 rescaled centered regular 8-gon + origin (`√(9/8) * centeredRegularConfig 8`). -/
def exactNineConfiguration : Configuration 9 :=
  scale ((Real.sqrt (9 / 8) : ℝ) : ℂ) (centeredRegularConfig 8)

/-- **Nine-Point Global Sharp Theorem (Mass 9)** (`M_9 = 9^36 / 8^28`, `NineSharpBound`, and
    unique equality orbit classification). -/
theorem nine_global_sharp_mass9 (D : NineKernelData)
    (hdom : ∀ u v t : ℝ, inDomain9 u v t → Real.log (u + v - 2 * t) ≤ D.h u v t) :
    IsMaximizer 9 exactNineConfiguration ∧
      distanceProduct exactNineConfiguration = (9 : ℝ) ^ 36 / 8 ^ 28 ∧
      NineSharpBound ∧
      (∀ z : Configuration 9, IsMaximizer 9 z → SameOrbit z exactNineConfiguration) := by
  obtain ⟨hmax8, huniq8⟩ := nine_global_sharp_mass8 D hdom
  let s : ℂ := ((Real.sqrt (9 / 8) : ℝ) : ℂ)
  have hs_ns : Complex.normSq s = 9 / 8 := by
    simp only [s, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 8)]
  have hs_ne : s ≠ 0 := Complex.normSq_pos.mp (by rw [hs_ns]; norm_num)
  have hpc9 : pairCount 9 = 36 := by decide
  have hw_dp : distanceProduct (centeredRegularConfig 8) = (8 : ℝ) ^ 8 := by
    simpa using centeredRegularConfig_distanceProduct (m := 8) (by decide)
  have hexact_dp : distanceProduct exactNineConfiguration = (9 : ℝ) ^ 36 / 8 ^ 28 := by
    unfold exactNineConfiguration
    rw [distanceProduct_scale, hs_ns, hpc9, hw_dp]
    norm_num
  have hcert : LogCertificate 8 (centeredRegularConfig 8) := by
    intro x hx hi
    have hx_le := hmax8.2 x hx.1
    have hw_pos := distanceProduct_pos (centeredRegularConfig_injective (m := 8))
    have hx_pos := distanceProduct_pos hi
    refine ⟨(Real.log_le_log_iff hx_pos hw_pos).2 hx_le, fun hlog => ?_⟩
    have hdp_eq : distanceProduct x = distanceProduct (centeredRegularConfig 8) :=
      Real.log_injOn_pos hx_pos hw_pos hlog
    exact huniq8 x ⟨hx.1, fun u hu => (hmax8.2 u hu).trans hdp_eq.symm.le⟩
  have hres := sharp_of_log_certificate (s := s) (by simpa using centeredRegularConfig_mass 8)
    centeredRegularConfig_injective hs_ne hcert
  have hnorm9 : Complex.normSq s * 8 = 9 := by rw [hs_ns]; norm_num
  rw [hnorm9] at hres
  have hsharp : NineSharpBound := by
    intro z
    by_cases hm0 : mass z = 0
    · have hz0 (i : Fin 9) : z i = 0 := by
        have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
        change Complex.normSq (z i) ≤ mass z at hle
        rw [hm0] at hle
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      have hdp0 : distanceProduct z = 0 := by
        refine le_antisymm (le_of_not_gt fun hpos => ?_) (distanceProduct_nonneg z)
        have hinj := injective_of_distanceProduct_pos hpos
        exact absurd (hinj (by rw [hz0 0, hz0 1] : z 0 = z 1)) (by decide)
      rw [hdp0, hm0]; norm_num
    · have hmpos : 0 < mass z := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)) (Ne.symm hm0)
      let r : ℂ := ((Real.sqrt (8 / mass z) : ℝ) : ℂ)
      have hr : Complex.normSq r = 8 / mass z := by
        have hnn : (0 : ℝ) ≤ 8 / mass z := div_nonneg (by norm_num) hmpos.le
        simp only [r, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hnn]
      have hmr : mass (scale r z) = 8 := by
        rw [mass_scale, hr, div_mul_cancel₀ _ hmpos.ne']
      have hle := hmax8.2 (scale r z) hmr
      rw [distanceProduct_scale, hr, hpc9, hw_dp, div_pow] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hmpos.le 36)
      have hcancel : (8 : ℝ) ^ 36 / mass z ^ 36 * distanceProduct z * mass z ^ 36 =
          8 ^ 36 * distanceProduct z := by field_simp [hmpos.ne']
      rw [hcancel] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 8 ^ 36)
      convert hdiv using 1 <;> ring
  exact ⟨hres.1, hexact_dp, hsharp, hres.2⟩

end EightNineGlobal
end Mordell
