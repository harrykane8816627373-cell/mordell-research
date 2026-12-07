import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Arg
import Mordell.RingRigidity
import Mordell.SubsetDomain

/-! # Continuous Multi-Ring Phases, 2-adic Compatibility, Odd-Cycle Deficits & All-`n` Layer Bound

This module formalizes:
1. **Resultant cross-product identity & phase relaxation upper bound**
   (`studies/general-structure/CONTINUOUS_PHASES.md`, Section 1): for concentric regular rings
   with populations `m₁, m₂ ≥ 1`, radii `r₁, r₂ > 0` (`r₁ ≠ r₂`), and continuous rotation angles
   `θ₁, θ₂`, the exact cross squared-distance product is
   `X₁₂ = (r₁^L + r₂^L)^{2g} * (1 - η * sin²((L(θ₁ - θ₂) - π)/2))^g ≤ (r₁^L + r₂^L)^{2g}`,
   with equality iff `L(θ₁ - θ₂) ≡ π (mod 2π)`, where `g = gcd(m₁, m₂)` and `L = lcm(m₁, m₂)`.
2. **Complete 2-adic valuation classification** (`CONTINUOUS_PHASES.md`, Theorem 1):
   a multi-ring system admits continuous phases achieving all pairwise maxima simultaneously
   iff the minimum 2-adic valuation `ν₂(m_i)` occurs at most twice and every strictly larger
   valuation occurs at most once — and iff binary `{0, π}` ring-constant phases already suffice.
3. **Explicit positive logarithmic deficit on incompatible triangles & fractional packing bound**
   (`CONTINUOUS_PHASES.md`, Theorem 2): every incompatible triangle `T` pays a strictly positive
   logarithmic deficit `∑_{e ∈ E(T)} δ_e ≥ Γ_T = (∑ a_e² / (g_e η_e))⁻¹ > 0`, and any
   nonnegative triangle weighting with edge loads `≤ 1` yields
   `∏_{i<j} X_{ij} ≤ (∏_{i<j} (r_i^{L_{ij}} + r_j^{L_{ij}})^{2 g_{ij}}) * exp(-Γ) ≤ U / (1 + Γ)`.
4. **Twelve-point three-square-ring rational witness** (`CONTINUOUS_PHASES.md`, Section 4):
   for three square rings of radii `4/5, 1, 6/5`, exact `Γ = 207360000 / 216002897 > 0.9599`
   and the continuous phase `(0, π/6, π/3)` exceeds every sign-phase choice by the exact
   rational factor `52683087981963717553045822904169560038216434586857283041 /
   26289735752399568063842469449117496201774787038750390625 > 2`.
5. **Universal all-`n` layer lower bound** (`studies/collective-stability/RING_POPULATION.md`):
   for every `n ≥ 2` and every global maximizer `IsMaximizer q z` (with NO symmetry or
   equal-spacing assumption), the cubic budget `∑_{m_l ≥ 2} m_l³ < π² n(n - 1)` holds and the
   number of distinct radii satisfies `K > n / (π √(n - 1)) > √n / π`.
6. **Exponential population lower bound & `n ≥ 4096` impossibility**
   (`CONTINUOUS_PHASES.md`, Section 5): `K ≥ 3` phase-compatible regular rings (`m_i ≥ 2`)
   require `∑ m_i ≥ 2^{K-1} + 4` (tight), and combining with the universal layer bound proves
   that no global maximizer with `n ≥ 4096` (in fact `n ≥ 2704`) can be a phase-compatible
   multi-ring configuration (with or without an origin point).
-/

open scoped BigOperators
open Polynomial

noncomputable section

namespace Mordell
open RingRigidity

private lemma normSq_exp_ofReal_mul_I (x : ℝ) :
    Complex.normSq (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, mul_one]
  simpa [sq] using Real.cos_sq_add_sin_sq x

/-! ## Section 1: Resultant Cross-Product Identity & Phase Relaxation Upper Bound -/

/-- The `a`-th vertex of a regular `m`-gon of radius `r` rotated by physical angle `θ`. -/
def ringPoint (r θ : ℝ) (m : ℕ) (a : Fin m) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * omega m ^ a.val

/-- Cross squared-distance product between two concentric regular rings. -/
def ringCrossProduct (m₁ m₂ : ℕ) (r₁ r₂ θ₁ θ₂ : ℝ) : ℝ :=
  ∏ a : Fin m₁, ∏ b : Fin m₂, Complex.normSq (ringPoint r₁ θ₁ m₁ a - ringPoint r₂ θ₂ m₂ b)

/-- The dimensionless amplitude ratio `η = 4 A B / (A + B)² ∈ (0, 1)`. -/
def phaseEta (A B : ℝ) : ℝ := 4 * A * B / (A + B) ^ 2

lemma phaseEta_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : 0 < phaseEta A B := by
  unfold phaseEta
  positivity

lemma phaseEta_lt_one {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) : phaseEta A B < 1 := by
  unfold phaseEta
  rw [div_lt_one (sq_pos_of_pos (by linarith))]
  have hsq : 0 < (A - B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

lemma phaseEta_symm (A B : ℝ) : phaseEta A B = phaseEta B A := by
  unfold phaseEta; ring

private lemma omega_scale_pow {g p q : ℕ} (hg : 0 < g) (hp : 0 < p) (k : ℕ) :
    omega (g * p) ^ (g * q * k) = omega p ^ (q * k) := by
  unfold omega
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  push_cast
  field_simp [hgC, hpC]

private lemma ringPoint_pow_self (r θ : ℝ) (m : ℕ) (hm : 0 < m) (a : Fin m) :
    ringPoint r θ m a ^ m = (r : ℂ) ^ m * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
  unfold ringPoint
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm a.val m, pow_mul, omega_pow_self hm, one_pow, mul_one,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

private lemma ring_poly_eq_prod_any {m : ℕ} (hm : 0 < m) (w₀ : ℂ) :
    (X ^ m - C (w₀ ^ m) : ℂ[X]) = ∏ k : Fin m, (X - C (w₀ * omega m ^ k.val)) := by
  by_cases hw : w₀ = 0
  · subst hw
    simp [zero_pow hm.ne']
  · exact ring_poly_eq_prod hm hw

/-- Exact resultant identity for the cross squared-distance product of two regular rings. -/
theorem regularRing_crossProduct_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (r₁ r₂ θ₁ θ₂ : ℝ) :
    ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂ =
      Complex.normSq
        ((r₁ : ℂ) ^ Nat.lcm m₁ m₂ * Complex.exp (((Nat.lcm m₁ m₂ : ℝ) * θ₁ : ℝ) * Complex.I) -
         (r₂ : ℂ) ^ Nat.lcm m₁ m₂ * Complex.exp (((Nat.lcm m₁ m₂ : ℝ) * θ₂ : ℝ) * Complex.I)) ^
        Nat.gcd m₁ m₂ := by
  let g := Nat.gcd m₁ m₂
  let L := Nat.lcm m₁ m₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂ hm₁
  let p := m₁ / g
  let q := m₂ / g
  have hm₁_eq : g * p = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
  have hm₂_eq : g * q = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
  have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd hm₁ (Nat.gcd_dvd_left m₁ m₂)) hg_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm₂ (Nat.gcd_dvd_right m₁ m₂)) hg_pos
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hL_eq_m2p : m₂ * p = L := by
    have hgl : g * L = m₁ * m₂ := Nat.gcd_mul_lcm m₁ m₂
    have h1 : g * (m₂ * p) = g * L := by
      calc g * (m₂ * p) = (g * p) * m₂ := by ring
        _ = m₁ * m₂ := by rw [hm₁_eq]
        _ = g * L := hgl.symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  let z₁ : ℂ := (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
  let z₂ : ℂ := (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
  -- Step 1: evaluate the inner product over `b : Fin m₂` via `ring_poly_eq_prod`.
  have hinner (a : Fin m₁) :
      (∏ b : Fin m₂, (ringPoint r₁ θ₁ m₁ a - ringPoint r₂ θ₂ m₂ b)) =
        z₁ ^ m₂ * omega m₁ ^ (m₂ * a.val) - z₂ ^ m₂ := by
    have hpoly := ring_poly_eq_prod_any hm₂ z₂
    have heval := congrArg (Polynomial.eval (ringPoint r₁ θ₁ m₁ a)) hpoly
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at heval
    change (∏ b : Fin m₂, (ringPoint r₁ θ₁ m₁ a - z₂ * omega m₂ ^ b.val)) = _
    rw [← heval]
    have h1 : ringPoint r₁ θ₁ m₁ a ^ m₂ = z₁ ^ m₂ * omega m₁ ^ (m₂ * a.val) := by
      simp only [ringPoint, z₁, mul_pow, ← pow_mul, mul_comm a.val m₂]
    rw [h1]
  -- Step 2: evaluate the outer product over `a : Fin m₁` by splitting `m₁ = g * p`.
  have hcomplex :
      (∏ a : Fin m₁, ∏ b : Fin m₂, (ringPoint r₁ θ₁ m₁ a - ringPoint r₂ θ₂ m₂ b)) =
        ((-1 : ℂ) ^ p * (z₂ ^ L - z₁ ^ L)) ^ g := by
    simp_rw [hinner]
    let e : Fin g × Fin p ≃ Fin m₁ :=
      finProdFinEquiv.trans (finCongr hm₁_eq)
    rw [← Fintype.prod_equiv e (fun x => z₁ ^ m₂ * omega m₁ ^ (m₂ * (e x).val) - z₂ ^ m₂)
      (fun a => z₁ ^ m₂ * omega m₁ ^ (m₂ * a.val) - z₂ ^ m₂) (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    have hrow (k : Fin g) :
        (∏ c : Fin p, (z₁ ^ m₂ * omega m₁ ^ (m₂ * (e (k, c)).val) - z₂ ^ m₂)) =
          (-1 : ℂ) ^ p * (z₂ ^ L - z₁ ^ L) := by
      have hterm (c : Fin p) :
          omega m₁ ^ (m₂ * (e (k, c)).val) = omega p ^ ((q * c.val) % p) := by
        have hval : (e (k, c)).val = p * k.val + c.val := by
          simp [e, finProdFinEquiv]; ring
        rw [hval, ← hm₁_eq, ← hm₂_eq, omega_scale_pow hg_pos hp_pos]
        have h1 : q * (p * k.val + c.val) = p * (q * k.val) + q * c.val := by ring
        rw [h1, pow_add, pow_mul, omega_pow_self hp_pos, one_pow, one_mul]
        have hdm := Nat.div_add_mod (q * c.val) p
        conv_lhs => rw [← hdm, pow_add, pow_mul, omega_pow_self hp_pos, one_pow, one_mul]
      simp_rw [hterm]
      -- Reindex `c ↦ (q * c) % p` (a bijection on `Fin p` since `gcd(p, q) = 1`).
      let mulQ : Fin p → Fin p := fun c => ⟨(q * c.val) % p, Nat.mod_lt _ hp_pos⟩
      have hmulQ_inj : Function.Injective mulQ := by
        intro c₁ c₂ h
        have hmod : (q * c₁.val) % p = (q * c₂.val) % p := congrArg Fin.val h
        apply Fin.ext
        rcases le_total c₁.val c₂.val with hle | hle
        · have hdvd : p ∣ q * (c₂.val - c₁.val) := by
            have hmeq : q * c₁.val ≡ q * c₂.val [MOD p] := hmod
            simpa [Nat.mul_sub] using (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left q hle)).mp hmeq
          have hdvd' : p ∣ c₂.val - c₁.val := hcop.dvd_of_dvd_mul_left hdvd
          have h0 : c₂.val - c₁.val = 0 := by
            by_contra hne
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd'
            omega
          omega
        · have hdvd : p ∣ q * (c₁.val - c₂.val) := by
            have hmeq : q * c₂.val ≡ q * c₁.val [MOD p] := hmod.symm
            simpa [Nat.mul_sub] using (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left q hle)).mp hmeq
          have hdvd' : p ∣ c₁.val - c₂.val := hcop.dvd_of_dvd_mul_left hdvd
          have h0 : c₁.val - c₂.val = 0 := by
            by_contra hne
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd'
            omega
          omega
      have hmulQ_bij : Function.Bijective mulQ :=
        ⟨hmulQ_inj, Finite.injective_iff_surjective.mp hmulQ_inj⟩
      let eqQ : Fin p ≃ Fin p := Equiv.ofBijective mulQ hmulQ_bij
      have hreidx :
          (∏ c : Fin p, (z₁ ^ m₂ * omega p ^ ((q * c.val) % p) - z₂ ^ m₂)) =
            ∏ c : Fin p, (z₁ ^ m₂ * omega p ^ c.val - z₂ ^ m₂) :=
        Fintype.prod_equiv eqQ _ _ (fun _ => rfl)
      rw [hreidx]
      have hflip :
          (∏ c : Fin p, (z₁ ^ m₂ * omega p ^ c.val - z₂ ^ m₂)) =
            (-1 : ℂ) ^ p * ∏ c : Fin p, (z₂ ^ m₂ - z₁ ^ m₂ * omega p ^ c.val) := by
        have h1 : (∏ c : Fin p, (z₁ ^ m₂ * omega p ^ c.val - z₂ ^ m₂)) =
            ∏ c : Fin p, ((-1 : ℂ) * (z₂ ^ m₂ - z₁ ^ m₂ * omega p ^ c.val)) :=
          Finset.prod_congr rfl fun c _ => by ring
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hflip]
      have hpoly := ring_poly_eq_prod_any hp_pos (z₁ ^ m₂)
      have heval := congrArg (Polynomial.eval (z₂ ^ m₂)) hpoly
      simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at heval
      rw [← heval, ← pow_mul, ← pow_mul, hL_eq_m2p]
    simp_rw [hrow]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 3: take `Complex.normSq` of both sides.
  have hnorm := congrArg Complex.normSq hcomplex
  simp only [map_prod, map_pow, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_one,
    one_pow, one_mul] at hnorm
  have hsub : Complex.normSq (z₂ ^ L - z₁ ^ L) = Complex.normSq (z₁ ^ L - z₂ ^ L) := by
    rw [← Complex.normSq_neg, neg_sub]
  rw [hsub] at hnorm
  have hz₁L : z₁ ^ L = (r₁ : ℂ) ^ L * Complex.exp (((L : ℝ) * θ₁ : ℝ) * Complex.I) := by
    simp only [z₁, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hz₂L : z₂ ^ L = (r₂ : ℂ) ^ L * Complex.exp (((L : ℝ) * θ₂ : ℝ) * Complex.I) := by
    simp only [z₂, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [hz₁L, hz₂L] at hnorm
  exact hnorm

/-- Exact trigonometric identity for `|A e^{i φ} - B|²`. -/
lemma normSq_sub_exp_formula (A B φ : ℝ) :
    Complex.normSq ((A : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (B : ℂ)) =
      (A + B) ^ 2 - 4 * A * B * Real.sin ((φ - Real.pi) / 2) ^ 2 := by
  rw [Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
  have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hhalf : 2 * Real.sin ((φ - Real.pi) / 2) ^ 2 = 1 + Real.cos φ := by
    have hcos := Real.cos_two_mul ((φ - Real.pi) / 2)
    rw [show 2 * ((φ - Real.pi) / 2) = φ - Real.pi by ring, Real.cos_sub_pi] at hcos
    have hsc2 := Real.cos_sq_add_sin_sq ((φ - Real.pi) / 2)
    nlinarith
  linear_combination A ^ 2 * hsc + 2 * A * B * hhalf

/-- Exact trigonometric factorization of the cross squared-distance product. -/
theorem regularRing_crossProduct_trig_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (θ₁ θ₂ : ℝ) :
    let g := Nat.gcd m₁ m₂
    let L := Nat.lcm m₁ m₂
    ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂ =
      (r₁ ^ L + r₂ ^ L) ^ (2 * g) *
        (1 - phaseEta (r₁ ^ L) (r₂ ^ L) *
          Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2) ^ g := by
  intro g L
  rw [regularRing_crossProduct_eq hm₁ hm₂]
  have hfac :
      (r₁ : ℂ) ^ L * Complex.exp (((L : ℝ) * θ₁ : ℝ) * Complex.I) -
      (r₂ : ℂ) ^ L * Complex.exp (((L : ℝ) * θ₂ : ℝ) * Complex.I) =
      Complex.exp (((L : ℝ) * θ₂ : ℝ) * Complex.I) *
        (((r₁ ^ L : ℝ) : ℂ) * Complex.exp ((((L : ℝ) * (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I) -
         ((r₂ ^ L : ℝ) : ℂ)) := by
    have hexp : Complex.exp (((L : ℝ) * θ₁ : ℝ) * Complex.I) =
        Complex.exp (((L : ℝ) * θ₂ : ℝ) * Complex.I) *
          Complex.exp ((((L : ℝ) * (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  rw [hfac, Complex.normSq_mul, normSq_exp_ofReal_mul_I, one_mul,
    normSq_sub_exp_formula]
  have hsum_pos : 0 < r₁ ^ L + r₂ ^ L := by positivity
  have hinner :
      (r₁ ^ L + r₂ ^ L) ^ 2 - 4 * r₁ ^ L * r₂ ^ L *
        Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2 =
      (r₁ ^ L + r₂ ^ L) ^ 2 *
        (1 - phaseEta (r₁ ^ L) (r₂ ^ L) *
          Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2) := by
    unfold phaseEta
    field_simp [hsum_pos.ne']
  rw [hinner, mul_pow, ← pow_mul]

/-- Pairwise phase-relaxation upper bound and exact equality characterization
    (`CONTINUOUS_PHASES.md`, Section 1). -/
theorem regularRing_crossProduct_le_and_eq_iff {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (θ₁ θ₂ : ℝ) :
    let g := Nat.gcd m₁ m₂
    let L := Nat.lcm m₁ m₂
    ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂ ≤ (r₁ ^ L + r₂ ^ L) ^ (2 * g) ∧
    (ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂ = (r₁ ^ L + r₂ ^ L) ^ (2 * g) ↔
      ∃ k : ℤ, (L : ℝ) * (θ₁ - θ₂) = (2 * (k : ℝ) + 1) * Real.pi) := by
  intro g L
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂ hm₁
  have hA_pos : 0 < r₁ ^ L := pow_pos hr₁ L
  have hB_pos : 0 < r₂ ^ L := pow_pos hr₂ L
  have hη_pos : 0 < phaseEta (r₁ ^ L) (r₂ ^ L) := phaseEta_pos hA_pos hB_pos
  have hη_le : phaseEta (r₁ ^ L) (r₂ ^ L) ≤ 1 := by
    unfold phaseEta
    rw [div_le_one (sq_pos_of_pos (by linarith))]
    nlinarith [sq_nonneg (r₁ ^ L - r₂ ^ L)]
  set s := Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2)
  have hs_le : s ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hbase_nonneg : 0 ≤ 1 - phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2 := by nlinarith [sq_nonneg s]
  have hbase_le : 1 - phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have htrig := regularRing_crossProduct_trig_eq hm₁ hm₂ hr₁ hr₂ θ₁ θ₂
  dsimp only at htrig
  have hU_pos : 0 < (r₁ ^ L + r₂ ^ L) ^ (2 * g) := by positivity
  constructor
  · rw [htrig]
    have hpow_le : (1 - phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2) ^ g ≤ 1 :=
      pow_le_one₀ hbase_nonneg hbase_le
    nlinarith
  · rw [htrig]
    constructor
    · intro heq
      have hpow_eq : (1 - phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2) ^ g = 1 := by
        have h1 : (r₁ ^ L + r₂ ^ L) ^ (2 * g) *
            ((1 - phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2) ^ g - 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hU_pos.ne')
      have hbase_eq : 1 - phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2 = 1 :=
        (pow_left_inj₀ hbase_nonneg zero_le_one hg_pos.ne').mp (by simpa using hpow_eq)
      have hs2_eq : s ^ 2 = 0 := by
        have h1 : phaseEta (r₁ ^ L) (r₂ ^ L) * s ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left hη_pos.ne'
      have hs0 : Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) = 0 := sq_eq_zero_iff.mp hs2_eq
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs0
      refine ⟨k, ?_⟩
      linarith
    · rintro ⟨k, hk⟩
      have hs0 : Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) = 0 := by
        rw [hk, show ((2 * (k : ℝ) + 1) * Real.pi - Real.pi) / 2 = (k : ℝ) * Real.pi by ring]
        exact Real.sin_int_mul_pi k
      change (r₁ ^ L + r₂ ^ L) ^ (2 * g) * (1 - phaseEta (r₁ ^ L) (r₂ ^ L) *
        Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2) ^ g = (r₁ ^ L + r₂ ^ L) ^ (2 * g)
      rw [hs0]
      simp

/-! ## Section 2: Complete 2-adic Classification (Theorem 1) -/

/-- A multi-ring population tuple is continuously phase-compatible if there exist rotation
    angles `θ_i` maximizing every pairwise cross-product simultaneously. -/
def PhaseCompatible {K : ℕ} (m : Fin K → ℕ) : Prop :=
  ∃ θ : Fin K → ℝ, ∀ i j : Fin K, i ≠ j →
    ∃ k : ℤ, ((Nat.lcm (m i) (m j) : ℕ) : ℝ) * (θ i - θ j) = (2 * (k : ℝ) + 1) * Real.pi

/-- Binary phase-compatibility: every ring constant `c_i = r_i^{m_i} e^{i m_i θ_i}` is real
    (`m_i θ_i ∈ {0, π}`), and every pairwise cross-product is simultaneously maximized. -/
def BinaryPhaseCompatible {K : ℕ} (m : Fin K → ℕ) : Prop :=
  ∃ θ : Fin K → ℝ,
    (∀ i : Fin K, (m i : ℝ) * θ i = 0 ∨ (m i : ℝ) * θ i = Real.pi) ∧
    ∀ i j : Fin K, i ≠ j →
      ∃ k : ℤ, ((Nat.lcm (m i) (m j) : ℕ) : ℝ) * (θ i - θ j) = (2 * (k : ℝ) + 1) * Real.pi

/-- The 2-adic valuation criterion of Theorem 1: the minimum 2-adic valuation occurs at most
    twice and every strictly larger 2-adic valuation occurs at most once. -/
def TwoAdicCompatible {K : ℕ} (m : Fin K → ℕ) : Prop :=
  (∀ i : Fin K,
    (∀ j : Fin K, padicValNat 2 (m i) ≤ padicValNat 2 (m j)) →
    (Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i))).card ≤ 2) ∧
  (∀ i : Fin K,
    (∃ j : Fin K, padicValNat 2 (m j) < padicValNat 2 (m i)) →
    (Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i))).card ≤ 1)

private lemma padicValNat_two_eq_factorization (n : ℕ) :
    padicValNat 2 n = n.factorization 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact (Nat.factorization_def n Nat.prime_two).symm

private lemma padicValNat_two_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (Nat.lcm a b) = max (padicValNat 2 a) (padicValNat 2 b) := by
  simp only [padicValNat_two_eq_factorization, Nat.factorization_lcm ha hb, Finsupp.sup_apply]

private lemma padicValNat_two_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (Nat.gcd a b) = min (padicValNat 2 a) (padicValNat 2 b) := by
  simp only [padicValNat_two_eq_factorization, Nat.factorization_gcd ha hb, Finsupp.inf_apply]

private lemma odd_iff_padicValNat_two_eq_zero {n : ℕ} (hn : n ≠ 0) :
    Odd n ↔ padicValNat 2 n = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ∣ n ↔ 1 ≤ padicValNat 2 n := by
    simpa [pow_one] using (padicValNat_dvd_iff_le (p := 2) (n := 1) hn)
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, h1]
  omega

private lemma padicValNat_two_div {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : b ∣ a) :
    padicValNat 2 (a / b) = padicValNat 2 a - padicValNat 2 b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul : b * (a / b) = a := Nat.mul_div_cancel' hdvd
  have hq : a / b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact ha hmul.symm
  have hadd : padicValNat 2 a = padicValNat 2 b + padicValNat 2 (a / b) := by
    conv_lhs => rw [← hmul]
    exact padicValNat.mul hb hq
  omega

private lemma odd_div_iff_padicValNat_two_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : b ∣ a) :
    Odd (a / b) ↔ padicValNat 2 b = padicValNat 2 a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul : b * (a / b) = a := Nat.mul_div_cancel' hdvd
  have hq : a / b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact ha hmul.symm
  have hle : padicValNat 2 b ≤ padicValNat 2 a := by
    rw [← hmul, padicValNat.mul hb hq]; omega
  rw [odd_iff_padicValNat_two_eq_zero hq, padicValNat_two_div ha hb hdvd]
  omega

/-- An incompatible triangle of positive ring populations: the maximum 2-adic valuation occurs
    at least twice among `{m₁, m₂, m₃}`. -/
def IncompatibleTriangle (m₁ m₂ m₃ : ℕ) : Prop :=
  0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧
  let e₁ := padicValNat 2 m₁
  let e₂ := padicValNat 2 m₂
  let e₃ := padicValNat 2 m₃
  (e₁ = e₂ ∧ e₃ ≤ e₁) ∨ (e₂ = e₃ ∧ e₁ ≤ e₂) ∨ (e₃ = e₁ ∧ e₂ ≤ e₃)

/-- On every incompatible triangle, all three lcm ratios `L / L₁₂`, `L / L₂₃`, `L / L₃₁` are odd. -/
lemma incompatible_triangle_odd_multipliers {m₁ m₂ m₃ : ℕ}
    (hT : IncompatibleTriangle m₁ m₂ m₃) :
    let L₁₂ := Nat.lcm m₁ m₂
    let L₂₃ := Nat.lcm m₂ m₃
    let L₃₁ := Nat.lcm m₃ m₁
    let L := Nat.lcm L₁₂ m₃
    Odd (L / L₁₂) ∧ Odd (L / L₂₃) ∧ Odd (L / L₃₁) := by
  rcases hT with ⟨h1, h2, h3, hval⟩
  intro L₁₂ L₂₃ L₃₁ L
  have hL12_ne : L₁₂ ≠ 0 := Nat.lcm_ne_zero h1.ne' h2.ne'
  have hL23_ne : L₂₃ ≠ 0 := Nat.lcm_ne_zero h2.ne' h3.ne'
  have hL31_ne : L₃₁ ≠ 0 := Nat.lcm_ne_zero h3.ne' h1.ne'
  have hL_ne : L ≠ 0 := Nat.lcm_ne_zero hL12_ne h3.ne'
  have hdvd12 : L₁₂ ∣ L := Nat.dvd_lcm_left _ _
  have hdvd23 : L₂₃ ∣ L := Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_right m₁ m₂) (Nat.dvd_lcm_left _ _))
    (Nat.dvd_lcm_right _ _)
  have hdvd31 : L₃₁ ∣ L := Nat.lcm_dvd (Nat.dvd_lcm_right _ _)
    (dvd_trans (Nat.dvd_lcm_left m₁ m₂) (Nat.dvd_lcm_left _ _))
  have hv12 : padicValNat 2 L₁₂ = max (padicValNat 2 m₁) (padicValNat 2 m₂) :=
    padicValNat_two_lcm h1.ne' h2.ne'
  have hv23 : padicValNat 2 L₂₃ = max (padicValNat 2 m₂) (padicValNat 2 m₃) :=
    padicValNat_two_lcm h2.ne' h3.ne'
  have hv31 : padicValNat 2 L₃₁ = max (padicValNat 2 m₃) (padicValNat 2 m₁) :=
    padicValNat_two_lcm h3.ne' h1.ne'
  have hvL : padicValNat 2 L = max (max (padicValNat 2 m₁) (padicValNat 2 m₂)) (padicValNat 2 m₃) := by
    rw [padicValNat_two_lcm hL12_ne h3.ne', hv12]
  rw [odd_div_iff_padicValNat_two_eq hL_ne hL12_ne hdvd12,
    odd_div_iff_padicValNat_two_eq hL_ne hL23_ne hdvd23,
    odd_div_iff_padicValNat_two_eq hL_ne hL31_ne hdvd31,
    hv12, hv23, hv31, hvL]
  dsimp only at hval
  rcases hval with ⟨heq, hle⟩ | ⟨heq, hle⟩ | ⟨heq, hle⟩ <;> omega

/-- An incompatible triangle cannot simultaneously satisfy all three pairwise phase equalities. -/
lemma incompatible_triangle_not_compatible {m₁ m₂ m₃ : ℕ}
    (hT : IncompatibleTriangle m₁ m₂ m₃) (θ₁ θ₂ θ₃ : ℝ) :
    ¬ ((∃ k₁ : ℤ, ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * (θ₁ - θ₂) = (2 * (k₁ : ℝ) + 1) * Real.pi) ∧
       (∃ k₂ : ℤ, ((Nat.lcm m₂ m₃ : ℕ) : ℝ) * (θ₂ - θ₃) = (2 * (k₂ : ℝ) + 1) * Real.pi) ∧
       (∃ k₃ : ℤ, ((Nat.lcm m₃ m₁ : ℕ) : ℝ) * (θ₃ - θ₁) = (2 * (k₃ : ℝ) + 1) * Real.pi)) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩⟩
  obtain ⟨hodd1, hodd2, hodd3⟩ := incompatible_triangle_odd_multipliers hT
  rcases hT with ⟨h1, h2, h3, _⟩
  let L₁₂ := Nat.lcm m₁ m₂
  let L₂₃ := Nat.lcm m₂ m₃
  let L₃₁ := Nat.lcm m₃ m₁
  let L := Nat.lcm L₁₂ m₃
  let a₁ := L / L₁₂
  let a₂ := L / L₂₃
  let a₃ := L / L₃₁
  have hmul1 : a₁ * L₁₂ = L := Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)
  have hmul2 : a₂ * L₂₃ = L := Nat.div_mul_cancel
    (Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_right m₁ m₂) (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))
  have hmul3 : a₃ * L₃₁ = L := Nat.div_mul_cancel
    (Nat.lcm_dvd (Nat.dvd_lcm_right _ _) (dvd_trans (Nat.dvd_lcm_left m₁ m₂) (Nat.dvd_lcm_left _ _)))
  have hmul1R : (a₁ : ℝ) * (L₁₂ : ℝ) = (L : ℝ) := by exact_mod_cast hmul1
  have hmul2R : (a₂ : ℝ) * (L₂₃ : ℝ) = (L : ℝ) := by exact_mod_cast hmul2
  have hmul3R : (a₃ : ℝ) * (L₃₁ : ℝ) = (L : ℝ) := by exact_mod_cast hmul3
  have hsum :
      ((a₁ : ℤ) * (2 * k₁ + 1) + (a₂ : ℤ) * (2 * k₂ + 1) + (a₃ : ℤ) * (2 * k₃ + 1) : ℤ) *
        Real.pi = 0 := by
    push_cast
    linear_combination -(a₁ : ℝ) * hk₁ - (a₂ : ℝ) * hk₂ - (a₃ : ℝ) * hk₃ +
      (θ₁ - θ₂) * hmul1R + (θ₂ - θ₃) * hmul2R + (θ₃ - θ₁) * hmul3R
  have hzeroZ : (a₁ : ℤ) * (2 * k₁ + 1) + (a₂ : ℤ) * (2 * k₂ + 1) + (a₃ : ℤ) * (2 * k₃ + 1) = 0 := by
    have hzeroR : (((a₁ : ℤ) * (2 * k₁ + 1) + (a₂ : ℤ) * (2 * k₂ + 1) +
        (a₃ : ℤ) * (2 * k₃ + 1) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right Real.pi_ne_zero
    exact_mod_cast hzeroR
  rcases hodd1 with ⟨b₁, hb₁⟩
  rcases hodd2 with ⟨b₂, hb₂⟩
  rcases hodd3 with ⟨b₃, hb₃⟩
  have ha1 : (a₁ : ℤ) = 2 * (b₁ : ℤ) + 1 := by exact_mod_cast hb₁
  have ha2 : (a₂ : ℤ) = 2 * (b₂ : ℤ) + 1 := by exact_mod_cast hb₂
  have ha3 : (a₃ : ℤ) = 2 * (b₃ : ℤ) + 1 := by exact_mod_cast hb₃
  rw [ha1, ha2, ha3] at hzeroZ
  have hmod2 : ((2 * (b₁ : ℤ) + 1) * (2 * k₁ + 1) + (2 * (b₂ : ℤ) + 1) * (2 * k₂ + 1) +
      (2 * (b₃ : ℤ) + 1) * (2 * k₃ + 1)) % 2 = 1 := by
    have : (2 * (b₁ : ℤ) + 1) * (2 * k₁ + 1) + (2 * (b₂ : ℤ) + 1) * (2 * k₂ + 1) +
        (2 * (b₃ : ℤ) + 1) * (2 * k₃ + 1) =
        2 * (2 * (b₁ : ℤ) * k₁ + (b₁ : ℤ) + k₁ + 2 * (b₂ : ℤ) * k₂ + (b₂ : ℤ) + k₂ +
          2 * (b₃ : ℤ) * k₃ + (b₃ : ℤ) + k₃ + 1) + 1 := by ring
    omega
  rw [hzeroZ] at hmod2
  omega

/-- **Theorem 1** (`CONTINUOUS_PHASES.md`): Complete 2-adic valuation classification of
    continuous multi-ring phase compatibility, together with equivalence to binary `{0, π}` phases. -/
theorem continuous_phase_compatible_iff {K : ℕ} {m : Fin K → ℕ} (hm : ∀ i, 0 < m i) :
    (PhaseCompatible m ↔ TwoAdicCompatible m) ∧
    (PhaseCompatible m ↔ BinaryPhaseCompatible m) := by
  have h1 : PhaseCompatible m → TwoAdicCompatible m := by
    rintro ⟨θ, hθ⟩
    constructor
    · intro i hmin
      by_contra hgt
      have hcard : 3 ≤ (Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i))).card := by
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h12, h13, h23⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i))).card)
      have he1 := (Finset.mem_filter.mp hj₁).2
      have he2 := (Finset.mem_filter.mp hj₂).2
      have he3 := (Finset.mem_filter.mp hj₃).2
      have hT : IncompatibleTriangle (m j₁) (m j₂) (m j₃) :=
        ⟨hm j₁, hm j₂, hm j₃, Or.inl ⟨he1.trans he2.symm, by omega⟩⟩
      exact incompatible_triangle_not_compatible hT (θ j₁) (θ j₂) (θ j₃)
        ⟨hθ j₁ j₂ h12, hθ j₂ j₃ h23, hθ j₃ j₁ h13.symm⟩
    · intro i ⟨j₀, hj₀⟩
      by_contra hgt
      obtain ⟨j₁, hj₁, j₂, hj₂, h12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i))).card)
      have he1 := (Finset.mem_filter.mp hj₁).2
      have he2 := (Finset.mem_filter.mp hj₂).2
      have h10 : j₁ ≠ j₀ := by intro h; subst h; omega
      have h20 : j₂ ≠ j₀ := by intro h; subst h; omega
      have hT : IncompatibleTriangle (m j₁) (m j₂) (m j₀) :=
        ⟨hm j₁, hm j₂, hm j₀, Or.inl ⟨he1.trans he2.symm, by omega⟩⟩
      exact incompatible_triangle_not_compatible hT (θ j₁) (θ j₂) (θ j₀)
        ⟨hθ j₁ j₂ h12, hθ j₂ j₀ h20, hθ j₀ j₁ h10.symm⟩
  have h2 : TwoAdicCompatible m → BinaryPhaseCompatible m := by
    intro ⟨hmin_card, hgt_card⟩
    by_cases hK : K = 0
    · refine ⟨fun i => (hK ▸ i).elim0, fun i => (hK ▸ i).elim0, fun i => (hK ▸ i).elim0⟩
    · have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hK⟩, Finset.mem_univ _⟩
      obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ (fun i => padicValNat 2 (m i)) hne
      have hiMin_le : ∀ j : Fin K, padicValNat 2 (m iMin) ≤ padicValNat 2 (m j) :=
        fun j => hiMin j (Finset.mem_univ j)
      let minSet := Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m iMin))
      -- Assign `θ iMin = 0` and `θ j = π / m j` for all `j ≠ iMin`.
      let θ : Fin K → ℝ := fun j => if j = iMin then 0 else Real.pi / (m j : ℝ)
      refine ⟨θ, ?_, ?_⟩
      · intro i
        by_cases hi : i = iMin
        · left; simp [θ, hi]
        · right; simp only [θ, if_neg hi]
          have hmR : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
          field_simp [hmR]
      · intro i j hij
        let g := Nat.gcd (m i) (m j)
        let L := Nat.lcm (m i) (m j)
        let p := m i / g
        let q := m j / g
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (m j) (hm i)
        have hp_mul : m i * q = L := by
          have hgl := Nat.gcd_mul_lcm (m i) (m j)
          have h1 : g * (m i * q) = g * L := by
            calc g * (m i * q) = m i * (g * q) := by ring
              _ = m i * m j := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right (m i) (m j))]
              _ = g * L := hgl.symm
          exact Nat.eq_of_mul_eq_mul_left hg_pos h1
        have hq_mul : m j * p = L := by
          have hgl := Nat.gcd_mul_lcm (m i) (m j)
          have h1 : g * (m j * p) = g * L := by
            calc g * (m j * p) = (g * p) * m j := by ring
              _ = m i * m j := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (m i) (m j))]
              _ = g * L := hgl.symm
          exact Nat.eq_of_mul_eq_mul_left hg_pos h1
        have hp_mulR : (L : ℝ) = (q : ℝ) * (m i : ℝ) := by exact_mod_cast hp_mul.symm.trans (mul_comm _ _)
        have hq_mulR : (L : ℝ) = (p : ℝ) * (m j : ℝ) := by exact_mod_cast hq_mul.symm.trans (mul_comm _ _)
        have hLdiff : (L : ℝ) * (θ i - θ j) = (q : ℝ) * ((m i : ℝ) * θ i) - (p : ℝ) * ((m j : ℝ) * θ j) := by
          rw [mul_sub]
          conv_lhs => rw [hp_mulR]
          conv_lhs => rhs; rw [← hp_mulR, hq_mulR]
          ring
        have hmiθ (x : Fin K) : (m x : ℝ) * θ x = if x = iMin then 0 else Real.pi := by
          by_cases hx : x = iMin
          · simp [θ, hx]
          · simp only [θ, if_neg hx]
            have hmR : (m x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm x).ne'
            field_simp [hmR]
        have hvg : padicValNat 2 g = min (padicValNat 2 (m i)) (padicValNat 2 (m j)) :=
          padicValNat_two_gcd (hm i).ne' (hm j).ne'
        have hp_odd_iff : Odd p ↔ padicValNat 2 (m i) ≤ padicValNat 2 (m j) := by
          rw [odd_div_iff_padicValNat_two_eq (hm i).ne' hg_pos.ne' (Nat.gcd_dvd_left _ _), hvg]
          omega
        have hq_odd_iff : Odd q ↔ padicValNat 2 (m j) ≤ padicValNat 2 (m i) := by
          rw [odd_div_iff_padicValNat_two_eq (hm j).ne' hg_pos.ne' (Nat.gcd_dvd_right _ _), hvg]
          omega
        rw [hLdiff, hmiθ i, hmiθ j]
        rcases lt_trichotomy (padicValNat 2 (m i)) (padicValNat 2 (m j)) with hlt | heq | hgt
        · -- `e_i < e_j`: `p` is odd, `q` is even, and `j ≠ iMin`.
          have hj_ne : j ≠ iMin := by
            intro hj; subst hj; have := hiMin_le i; omega
          have hp_odd : Odd p := hp_odd_iff.mpr hlt.le
          have hq_even : Even q := Nat.not_odd_iff_even.mp (fun h => by have := hq_odd_iff.mp h; omega)
          rcases hp_odd with ⟨a, ha⟩
          rcases hq_even with ⟨b, hb⟩
          rw [if_neg hj_ne]
          by_cases hi : i = iMin
          · rw [if_pos hi, mul_zero, zero_sub]
            refine ⟨-((a : ℤ) + 1), ?_⟩
            have haR : (p : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast ha
            rw [haR]; push_cast; ring
          · rw [if_neg hi]
            refine ⟨(b : ℤ) - (a : ℤ) - 1, ?_⟩
            have haR : (p : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast ha
            have hbR : (q : ℝ) = (b : ℝ) + (b : ℝ) := by exact_mod_cast hb
            rw [haR, hbR]; push_cast; ring
        · -- `e_i = e_j`: both must lie in `minSet`, and since `minSet.card ≤ 2`, one is `iMin`.
          have hcard_le : minSet.card ≤ 2 := hmin_card iMin hiMin_le
          have hi_eq_min : padicValNat 2 (m i) = padicValNat 2 (m iMin) := by
            by_contra hne_min
            have hlt_min : padicValNat 2 (m iMin) < padicValNat 2 (m i) := by
              have := hiMin_le i; omega
            have hle1 := hgt_card i ⟨iMin, hlt_min⟩
            have hpair : ({i, j} : Finset (Fin K)) ⊆
                Finset.univ.filter (fun x : Fin K => padicValNat 2 (m x) = padicValNat 2 (m i)) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hx with rfl | rfl
              · rfl
              · exact heq.symm
            have h2le : 2 ≤ (Finset.univ.filter (fun x : Fin K => padicValNat 2 (m x) = padicValNat 2 (m i))).card := by
              calc 2 = ({i, j} : Finset (Fin K)).card := (Finset.card_pair hij).symm
                _ ≤ _ := Finset.card_le_card hpair
            omega
          have hor_min : i = iMin ∨ j = iMin := by
            by_contra hneither
            push_neg at hneither
            have htri : ({iMin, i, j} : Finset (Fin K)) ⊆ minSet := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hx with rfl | rfl | rfl
              · rfl
              · exact hi_eq_min
              · exact heq.symm.trans hi_eq_min
            have h3 : ({iMin, i, j} : Finset (Fin K)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hij]
              simp [hneither.1.symm, hneither.2.symm]
            have h3le : 3 ≤ minSet.card := h3 ▸ Finset.card_le_card htri
            omega
          have hp_odd : Odd p := hp_odd_iff.mpr heq.le
          have hq_odd : Odd q := hq_odd_iff.mpr heq.symm.le
          rcases hp_odd with ⟨a, ha⟩
          rcases hq_odd with ⟨b, hb⟩
          rcases hor_min with rfl | rfl
          · rw [if_pos rfl, if_neg hij.symm, mul_zero, zero_sub]
            refine ⟨-((a : ℤ) + 1), ?_⟩
            have haR : (p : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast ha
            rw [haR]; push_cast; ring
          · rw [if_neg hij, if_pos rfl, mul_zero, sub_zero]
            refine ⟨(b : ℤ), ?_⟩
            have hbR : (q : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast hb
            rw [hbR]; push_cast; ring
        · -- `e_j < e_i`: `q` is odd, `p` is even, and `i ≠ iMin`.
          have hi_ne : i ≠ iMin := by
            intro hi; subst hi; have := hiMin_le j; omega
          have hq_odd : Odd q := hq_odd_iff.mpr hgt.le
          have hp_even : Even p := Nat.not_odd_iff_even.mp (fun h => by have := hp_odd_iff.mp h; omega)
          rcases hp_even with ⟨a, ha⟩
          rcases hq_odd with ⟨b, hb⟩
          rw [if_neg hi_ne]
          by_cases hj : j = iMin
          · rw [if_pos hj, mul_zero, sub_zero]
            refine ⟨(b : ℤ), ?_⟩
            have hbR : (q : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast hb
            rw [hbR]; push_cast; ring
          · rw [if_neg hj]
            refine ⟨(b : ℤ) - (a : ℤ), ?_⟩
            have haR : (p : ℝ) = (a : ℝ) + (a : ℝ) := by exact_mod_cast ha
            have hbR : (q : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast hb
            rw [haR, hbR]; push_cast; ring
  have h3 : BinaryPhaseCompatible m → PhaseCompatible m := fun ⟨θ, _, hθ⟩ => ⟨θ, hθ⟩
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

/-! ## Section 3: Explicit Positive Deficit on Incompatible Triangles & Packing Bound (Theorem 2) -/

/-- The logarithmic deficit of one pair of concentric regular rings relative to its
    phase-relaxation upper bound `(r₁^L + r₂^L)^{2g}`. -/
def edgeLogDeficit (m₁ m₂ : ℕ) (r₁ r₂ θ₁ θ₂ : ℝ) : ℝ :=
  let g := Nat.gcd m₁ m₂
  let L := Nat.lcm m₁ m₂
  Real.log (((r₁ ^ L + r₂ ^ L) ^ (2 * g)) / ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂)

/-- The explicit strictly positive triangle constant
    `Γ_T = (a₁₂² / (g₁₂ η₁₂) + a₂₃² / (g₂₃ η₂₃) + a₃₁² / (g₃₁ η₃₁))⁻¹` (`CONTINUOUS_PHASES.md`, Theorem 2). -/
def triangleGamma (m₁ m₂ m₃ : ℕ) (r₁ r₂ r₃ : ℝ) : ℝ :=
  let g₁₂ := Nat.gcd m₁ m₂
  let g₂₃ := Nat.gcd m₂ m₃
  let g₃₁ := Nat.gcd m₃ m₁
  let L₁₂ := Nat.lcm m₁ m₂
  let L₂₃ := Nat.lcm m₂ m₃
  let L₃₁ := Nat.lcm m₃ m₁
  let L := Nat.lcm L₁₂ m₃
  let a₁₂ := L / L₁₂
  let a₂₃ := L / L₂₃
  let a₃₁ := L / L₃₁
  let η₁₂ := phaseEta (r₁ ^ L₁₂) (r₂ ^ L₁₂)
  let η₂₃ := phaseEta (r₂ ^ L₂₃) (r₃ ^ L₂₃)
  let η₃₁ := phaseEta (r₃ ^ L₃₁) (r₁ ^ L₃₁)
  (((a₁₂ : ℝ) ^ 2 / ((g₁₂ : ℝ) * η₁₂)) +
   ((a₂₃ : ℝ) ^ 2 / ((g₂₃ : ℝ) * η₂₃)) +
   ((a₃₁ : ℝ) ^ 2 / ((g₃₁ : ℝ) * η₃₁)))⁻¹

lemma edgeLogDeficit_nonneg {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) (θ₁ θ₂ : ℝ) :
    0 ≤ edgeLogDeficit m₁ m₂ r₁ r₂ θ₁ θ₂ := by
  unfold edgeLogDeficit
  dsimp only
  set g := Nat.gcd m₁ m₂
  set L := Nat.lcm m₁ m₂
  have htrig := regularRing_crossProduct_trig_eq hm₁ hm₂ hr₁ hr₂ θ₁ θ₂
  dsimp only at htrig
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm₁.ne' hm₂.ne')
  have hA_ne : r₁ ^ L ≠ r₂ ^ L := fun h =>
    hne ((pow_left_inj₀ hr₁.le hr₂.le hL_pos.ne').mp h)
  have hη_lt : phaseEta (r₁ ^ L) (r₂ ^ L) < 1 :=
    phaseEta_lt_one (pow_pos hr₁ L) (pow_pos hr₂ L) hA_ne
  have hη_pos : 0 < phaseEta (r₁ ^ L) (r₂ ^ L) :=
    phaseEta_pos (pow_pos hr₁ L) (pow_pos hr₂ L)
  have hs_le : Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hbase_pos : 0 < 1 - phaseEta (r₁ ^ L) (r₂ ^ L) *
      Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2 := by nlinarith
  have hbase_le : 1 - phaseEta (r₁ ^ L) (r₂ ^ L) *
      Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2))]
  have hU_pos : 0 < (r₁ ^ L + r₂ ^ L) ^ (2 * g) := by positivity
  have hX_pos : 0 < ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂ := by
    rw [htrig]; exact mul_pos hU_pos (pow_pos hbase_pos g)
  have hX_le : ringCrossProduct m₁ m₂ r₁ r₂ θ₁ θ₂ ≤ (r₁ ^ L + r₂ ^ L) ^ (2 * g) :=
    (regularRing_crossProduct_le_and_eq_iff hm₁ hm₂ hr₁ hr₂ θ₁ θ₂).1
  exact Real.log_nonneg ((one_le_div hX_pos).mpr hX_le)

private lemma edgeLogDeficit_ge_quadratic {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) (θ₁ θ₂ : ℝ) :
    let g := Nat.gcd m₁ m₂
    let L := Nat.lcm m₁ m₂
    let η := phaseEta (r₁ ^ L) (r₂ ^ L)
    ∃ k : ℤ,
      let e := (L : ℝ) * (θ₁ - θ₂) - Real.pi - 2 * (k : ℝ) * Real.pi
      |e| ≤ Real.pi ∧
      ((g : ℝ) * η / Real.pi ^ 2) * e ^ 2 ≤ edgeLogDeficit m₁ m₂ r₁ r₂ θ₁ θ₂ := by
  intro g L η
  let y : ℝ := ((L : ℝ) * (θ₁ - θ₂) - Real.pi) / (2 * Real.pi)
  let k : ℤ := round y
  let e : ℝ := (L : ℝ) * (θ₁ - θ₂) - Real.pi - 2 * (k : ℝ) * Real.pi
  refine ⟨k, ?_, ?_⟩
  · have hround : |y - (k : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have he_eq : e = 2 * Real.pi * (y - (k : ℝ)) := by
      simp only [e, y]; field_simp [Real.pi_ne_zero]
    change |e| ≤ Real.pi
    rw [he_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  · have hround : |y - (k : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have he_eq : e = 2 * Real.pi * (y - (k : ℝ)) := by
      simp only [e, y]; field_simp [Real.pi_ne_zero]
    have he_le : |e| ≤ Real.pi := by
      rw [he_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm₁.ne' hm₂.ne')
    have hA_ne : r₁ ^ L ≠ r₂ ^ L := fun h =>
      hne ((pow_left_inj₀ hr₁.le hr₂.le hL_pos.ne').mp h)
    have hη_pos : 0 < η := phaseEta_pos (pow_pos hr₁ L) (pow_pos hr₂ L)
    have hη_lt : η < 1 := phaseEta_lt_one (pow_pos hr₁ L) (pow_pos hr₂ L) hA_ne
    -- Relate `sin ((L(θ₁ - θ₂) - π)/2)^2` to `sin (e / 2)^2`.
    have hsin_sq_eq : Real.sin (((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2 = Real.sin (e / 2) ^ 2 := by
      have harg : ((L : ℝ) * (θ₁ - θ₂) - Real.pi) / 2 = e / 2 + (k : ℝ) * Real.pi := by
        simp only [e]; ring
      rw [harg, Real.sin_add_int_mul_pi, mul_pow]
      have hpm : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast]
        norm_num
      rw [hpm, one_mul]
    -- Use `|e| / π ≤ |sin (e / 2)|` on `|e| ≤ π`.
    have hsin_lower : e ^ 2 / Real.pi ^ 2 ≤ Real.sin (e / 2) ^ 2 := by
      have hhalf_nonneg : 0 ≤ |e| / 2 := by positivity
      have hhalf_le : |e| / 2 ≤ Real.pi / 2 := by linarith
      have hml := Real.mul_le_sin hhalf_nonneg hhalf_le
      have h1 : |e| / Real.pi ≤ Real.sin (|e| / 2) := by
        have : 2 / Real.pi * (|e| / 2) = |e| / Real.pi := by field_simp [Real.pi_ne_zero]
        linarith
      have h2 : Real.sin (|e| / 2) = |Real.sin (e / 2)| := by
        rcases le_or_gt 0 e with he0 | he0
        · rw [abs_of_nonneg he0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg he0 ▸ he_le]))]
        · rw [abs_of_neg he0, neg_div, Real.sin_neg, abs_of_neg]
          have hpos : 0 < Real.sin (-e / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by
            have : -e ≤ Real.pi := by linarith [abs_of_neg he0 ▸ he_le]
            linarith [Real.pi_pos])
          rw [neg_div, Real.sin_neg] at hpos
          linarith
      rw [h2] at h1
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |e| / Real.pi) h1 2
      rw [div_pow, sq_abs, sq_abs] at hsq
      exact hsq
    -- Express `edgeLogDeficit` as `-g * log (1 - η * sin^2)` and apply `-log (1 - x) ≥ x`.
    set x := η * Real.sin (e / 2) ^ 2
    have hx_lt : x < 1 := by
      have hs1 : Real.sin (e / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have hlog_eq : edgeLogDeficit m₁ m₂ r₁ r₂ θ₁ θ₂ = -(g : ℝ) * Real.log (1 - x) := by
      unfold edgeLogDeficit
      dsimp only
      have htrig := regularRing_crossProduct_trig_eq hm₁ hm₂ hr₁ hr₂ θ₁ θ₂
      dsimp only at htrig
      rw [htrig, hsin_sq_eq]
      have hU_pos : 0 < (r₁ ^ L + r₂ ^ L) ^ (2 * g) := by positivity
      have hdiv : (r₁ ^ L + r₂ ^ L) ^ (2 * g) /
          ((r₁ ^ L + r₂ ^ L) ^ (2 * g) * (1 - x) ^ g) = ((1 - x) ^ g)⁻¹ := by
        field_simp [hU_pos.ne', (pow_pos h1mx_pos g).ne']
      rw [hdiv, Real.log_inv, Real.log_pow]
      ring
    have hlog_bound : x ≤ -Real.log (1 - x) := by
      have h := Real.log_le_sub_one_of_pos h1mx_pos
      linarith
    have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    rw [hlog_eq]
    have hstep1 : (g : ℝ) * x ≤ -(g : ℝ) * Real.log (1 - x) := by nlinarith
    have hstep2 : (g : ℝ) * η / Real.pi ^ 2 * e ^ 2 ≤ (g : ℝ) * x := by
      have : (g : ℝ) * η / Real.pi ^ 2 * e ^ 2 = (g : ℝ) * η * (e ^ 2 / Real.pi ^ 2) := by ring
      rw [this]
      change (g : ℝ) * η * (e ^ 2 / Real.pi ^ 2) ≤ (g : ℝ) * (η * Real.sin (e / 2) ^ 2)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsin_lower (mul_nonneg hg_nonneg hη_pos.le)
    linarith

lemma triangleGamma_pos {m₁ m₂ m₃ : ℕ} (hT : IncompatibleTriangle m₁ m₂ m₃)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) :
    0 < triangleGamma m₁ m₂ m₃ r₁ r₂ r₃ := by
  obtain ⟨hodd1, hodd2, hodd3⟩ := incompatible_triangle_odd_multipliers hT
  rcases hT with ⟨h1, h2, h3, _⟩
  unfold triangleGamma
  dsimp only
  have hg1 : (0 : ℝ) < (Nat.gcd m₁ m₂ : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ h1)
  have hg2 : (0 : ℝ) < (Nat.gcd m₂ m₃ : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ h2)
  have hg3 : (0 : ℝ) < (Nat.gcd m₃ m₁ : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ h3)
  have hη1 : 0 < phaseEta (r₁ ^ Nat.lcm m₁ m₂) (r₂ ^ Nat.lcm m₁ m₂) :=
    phaseEta_pos (pow_pos hr₁ _) (pow_pos hr₂ _)
  have hη2 : 0 < phaseEta (r₂ ^ Nat.lcm m₂ m₃) (r₃ ^ Nat.lcm m₂ m₃) :=
    phaseEta_pos (pow_pos hr₂ _) (pow_pos hr₃ _)
  have hη3 : 0 < phaseEta (r₃ ^ Nat.lcm m₃ m₁) (r₁ ^ Nat.lcm m₃ m₁) :=
    phaseEta_pos (pow_pos hr₃ _) (pow_pos hr₁ _)
  have ha1 : (0 : ℝ) < ((Nat.lcm (Nat.lcm m₁ m₂) m₃ / Nat.lcm m₁ m₂ : ℕ) : ℝ) := by
    rcases hodd1 with ⟨k, hk⟩
    exact Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 <
      ((Nat.lcm (Nat.lcm m₁ m₂) m₃ / Nat.lcm m₁ m₂ : ℕ) : ℝ) ^ 2 /
        ((Nat.gcd m₁ m₂ : ℝ) * phaseEta (r₁ ^ Nat.lcm m₁ m₂) (r₂ ^ Nat.lcm m₁ m₂)) +
      ((Nat.lcm (Nat.lcm m₁ m₂) m₃ / Nat.lcm m₂ m₃ : ℕ) : ℝ) ^ 2 /
        ((Nat.gcd m₂ m₃ : ℝ) * phaseEta (r₂ ^ Nat.lcm m₂ m₃) (r₃ ^ Nat.lcm m₂ m₃)) +
      ((Nat.lcm (Nat.lcm m₁ m₂) m₃ / Nat.lcm m₃ m₁ : ℕ) : ℝ) ^ 2 /
        ((Nat.gcd m₃ m₁ : ℝ) * phaseEta (r₃ ^ Nat.lcm m₃ m₁) (r₁ ^ Nat.lcm m₃ m₁)) := by
    positivity
  exact inv_pos.mpr hden_pos

/-- **Theorem 2** (`CONTINUOUS_PHASES.md`): Every incompatible triangle of distinct-radius
    concentric regular rings pays an explicit strictly positive logarithmic deficit
    `δ₁₂ + δ₂₃ + δ₃₁ ≥ Γ_T > 0` for ALL continuous phases `θ₁, θ₂, θ₃`. -/
theorem incompatible_triangle_log_deficit {m₁ m₂ m₃ : ℕ}
    (hT : IncompatibleTriangle m₁ m₂ m₃)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃) (h31 : r₃ ≠ r₁)
    (θ₁ θ₂ θ₃ : ℝ) :
    triangleGamma m₁ m₂ m₃ r₁ r₂ r₃ ≤
      edgeLogDeficit m₁ m₂ r₁ r₂ θ₁ θ₂ +
      edgeLogDeficit m₂ m₃ r₂ r₃ θ₂ θ₃ +
      edgeLogDeficit m₃ m₁ r₃ r₁ θ₃ θ₁ := by
  obtain ⟨hodd1, hodd2, hodd3⟩ := incompatible_triangle_odd_multipliers hT
  rcases hT with ⟨hm1, hm2, hm3, _⟩
  obtain ⟨k₁, _, hδ₁⟩ := edgeLogDeficit_ge_quadratic hm1 hm2 hr₁ hr₂ h12 θ₁ θ₂
  obtain ⟨k₂, _, hδ₂⟩ := edgeLogDeficit_ge_quadratic hm2 hm3 hr₂ hr₃ h23 θ₂ θ₃
  obtain ⟨k₃, _, hδ₃⟩ := edgeLogDeficit_ge_quadratic hm3 hm1 hr₃ hr₁ h31 θ₃ θ₁
  set g₁ := Nat.gcd m₁ m₂
  set g₂ := Nat.gcd m₂ m₃
  set g₃ := Nat.gcd m₃ m₁
  set L₁ := Nat.lcm m₁ m₂
  set L₂ := Nat.lcm m₂ m₃
  set L₃ := Nat.lcm m₃ m₁
  set L := Nat.lcm L₁ m₃
  set a₁ := L / L₁
  set a₂ := L / L₂
  set a₃ := L / L₃
  set η₁ := phaseEta (r₁ ^ L₁) (r₂ ^ L₁)
  set η₂ := phaseEta (r₂ ^ L₂) (r₃ ^ L₂)
  set η₃ := phaseEta (r₃ ^ L₃) (r₁ ^ L₃)
  set e₁ := (L₁ : ℝ) * (θ₁ - θ₂) - Real.pi - 2 * (k₁ : ℝ) * Real.pi
  set e₂ := (L₂ : ℝ) * (θ₂ - θ₃) - Real.pi - 2 * (k₂ : ℝ) * Real.pi
  set e₃ := (L₃ : ℝ) * (θ₃ - θ₁) - Real.pi - 2 * (k₃ : ℝ) * Real.pi
  -- The weighted cycle sum `a₁ e₁ + a₂ e₂ + a₃ e₃` is an odd multiple of `π`.
  have hmul1R : (a₁ : ℝ) * (L₁ : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left L₁ m₃)
  have hmul2R : (a₂ : ℝ) * (L₂ : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel
      (Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_right m₁ m₂) (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))
  have hmul3R : (a₃ : ℝ) * (L₃ : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel
      (Nat.lcm_dvd (Nat.dvd_lcm_right _ _) (dvd_trans (Nat.dvd_lcm_left m₁ m₂) (Nat.dvd_lcm_left _ _)))
  set N : ℤ := -((a₁ : ℤ) * (2 * k₁ + 1) + (a₂ : ℤ) * (2 * k₂ + 1) + (a₃ : ℤ) * (2 * k₃ + 1))
  have hcycle : (a₁ : ℝ) * e₁ + (a₂ : ℝ) * e₂ + (a₃ : ℝ) * e₃ = (N : ℝ) * Real.pi := by
    simp only [N, e₁, e₂, e₃]
    push_cast
    linear_combination (θ₁ - θ₂) * hmul1R + (θ₂ - θ₃) * hmul2R + (θ₃ - θ₁) * hmul3R
  have hN_ne : N ≠ 0 := by
    intro h0
    rcases hodd1 with ⟨b₁, hb₁⟩
    rcases hodd2 with ⟨b₂, hb₂⟩
    rcases hodd3 with ⟨b₃, hb₃⟩
    have ha1 : (a₁ : ℤ) = 2 * (b₁ : ℤ) + 1 := by exact_mod_cast hb₁
    have ha2 : (a₂ : ℤ) = 2 * (b₂ : ℤ) + 1 := by exact_mod_cast hb₂
    have ha3 : (a₃ : ℤ) = 2 * (b₃ : ℤ) + 1 := by exact_mod_cast hb₃
    have hsum0 : (a₁ : ℤ) * (2 * k₁ + 1) + (a₂ : ℤ) * (2 * k₂ + 1) + (a₃ : ℤ) * (2 * k₃ + 1) = 0 := by
      simp only [N] at h0; omega
    rw [ha1, ha2, ha3] at hsum0
    have hmod2 : ((2 * (b₁ : ℤ) + 1) * (2 * k₁ + 1) + (2 * (b₂ : ℤ) + 1) * (2 * k₂ + 1) +
        (2 * (b₃ : ℤ) + 1) * (2 * k₃ + 1)) % 2 = 1 := by
      have : (2 * (b₁ : ℤ) + 1) * (2 * k₁ + 1) + (2 * (b₂ : ℤ) + 1) * (2 * k₂ + 1) +
          (2 * (b₃ : ℤ) + 1) * (2 * k₃ + 1) =
          2 * (2 * (b₁ : ℤ) * k₁ + (b₁ : ℤ) + k₁ + 2 * (b₂ : ℤ) * k₂ + (b₂ : ℤ) + k₂ +
            2 * (b₃ : ℤ) * k₃ + (b₃ : ℤ) + k₃ + 1) + 1 := by ring
      omega
    rw [hsum0] at hmod2
    omega
  have hN_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ N ^ 2 := by
      rcases lt_or_gt_of_ne hN_ne with hlt | hgt <;> nlinarith
    exact_mod_cast h1
  have hcycle_sq : Real.pi ^ 2 ≤ ((a₁ : ℝ) * e₁ + (a₂ : ℝ) * e₂ + (a₃ : ℝ) * e₃) ^ 2 := by
    rw [hcycle, mul_pow]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  -- Weighted 3-term Cauchy-Schwarz inequality.
  set w₁ : ℝ := (g₁ : ℝ) * η₁
  set w₂ : ℝ := (g₂ : ℝ) * η₂
  set w₃ : ℝ := (g₃ : ℝ) * η₃
  have hw₁ : 0 < w₁ := mul_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hm1))
    (phaseEta_pos (pow_pos hr₁ _) (pow_pos hr₂ _))
  have hw₂ : 0 < w₂ := mul_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hm2))
    (phaseEta_pos (pow_pos hr₂ _) (pow_pos hr₃ _))
  have hw₃ : 0 < w₃ := mul_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hm3))
    (phaseEta_pos (pow_pos hr₃ _) (pow_pos hr₁ _))
  set C : ℝ := (a₁ : ℝ) ^ 2 / w₁ + (a₂ : ℝ) ^ 2 / w₂ + (a₃ : ℝ) ^ 2 / w₃
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by
    rcases hodd1 with ⟨b, hb⟩; exact Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C := by positivity
  have hcs : ((a₁ : ℝ) * e₁ + (a₂ : ℝ) * e₂ + (a₃ : ℝ) * e₃) ^ 2 ≤
      C * (w₁ * e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2) := by
    have hdiff : C * (w₁ * e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2) -
        ((a₁ : ℝ) * e₁ + (a₂ : ℝ) * e₂ + (a₃ : ℝ) * e₃) ^ 2 =
        ((a₁ : ℝ) * w₂ * e₂ - (a₂ : ℝ) * w₁ * e₁) ^ 2 / (w₁ * w₂) +
        ((a₂ : ℝ) * w₃ * e₃ - (a₃ : ℝ) * w₂ * e₂) ^ 2 / (w₂ * w₃) +
        ((a₃ : ℝ) * w₁ * e₁ - (a₁ : ℝ) * w₃ * e₃) ^ 2 / (w₃ * w₁) := by
      simp only [C]
      field_simp [hw₁.ne', hw₂.ne', hw₃.ne']
      ring
    have hnn : 0 ≤ ((a₁ : ℝ) * w₂ * e₂ - (a₂ : ℝ) * w₁ * e₁) ^ 2 / (w₁ * w₂) +
        ((a₂ : ℝ) * w₃ * e₃ - (a₃ : ℝ) * w₂ * e₂) ^ 2 / (w₂ * w₃) +
        ((a₃ : ℝ) * w₁ * e₁ - (a₁ : ℝ) * w₃ * e₃) ^ 2 / (w₃ * w₁) := by positivity
    linarith
  have hquad_ge : C⁻¹ ≤ (w₁ * e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2) / Real.pi ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hC_pos (sq_pos_of_pos Real.pi_pos)]
    linarith
  have hsum_δ : (w₁ * e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2) / Real.pi ^ 2 ≤
      edgeLogDeficit m₁ m₂ r₁ r₂ θ₁ θ₂ +
      edgeLogDeficit m₂ m₃ r₂ r₃ θ₂ θ₃ +
      edgeLogDeficit m₃ m₁ r₃ r₁ θ₃ θ₁ := by
    have hsplit : (w₁ * e₁ ^ 2 + w₂ * e₂ ^ 2 + w₃ * e₃ ^ 2) / Real.pi ^ 2 =
        w₁ / Real.pi ^ 2 * e₁ ^ 2 + w₂ / Real.pi ^ 2 * e₂ ^ 2 + w₃ / Real.pi ^ 2 * e₃ ^ 2 := by
      ring
    rw [hsplit]
    linarith
  change C⁻¹ ≤ _
  linarith

/-- Symmetric edge deficit on unordered distinct pairs (`edgeLogDeficit` is symmetric). -/
lemma edgeLogDeficit_symm {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (θ₁ θ₂ : ℝ) :
    edgeLogDeficit m₁ m₂ r₁ r₂ θ₁ θ₂ = edgeLogDeficit m₂ m₁ r₂ r₁ θ₂ θ₁ := by
  unfold edgeLogDeficit
  dsimp only
  rw [regularRing_crossProduct_trig_eq hm₁ hm₂ hr₁ hr₂,
    regularRing_crossProduct_trig_eq hm₂ hm₁ hr₂ hr₁]
  rw [Nat.gcd_comm m₂ m₁, Nat.lcm_comm m₂ m₁, add_comm (r₂ ^ _) (r₁ ^ _),
    phaseEta_symm (r₂ ^ _) (r₁ ^ _)]
  have hsin : Real.sin (((Nat.lcm m₁ m₂ : ℝ) * (θ₂ - θ₁) - Real.pi) / 2) ^ 2 =
      Real.sin (((Nat.lcm m₁ m₂ : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) ^ 2 := by
    have harg : ((Nat.lcm m₁ m₂ : ℝ) * (θ₂ - θ₁) - Real.pi) / 2 =
        -(((Nat.lcm m₁ m₂ : ℝ) * (θ₁ - θ₂) - Real.pi) / 2) - Real.pi := by ring
    rw [harg, Real.sin_sub_pi, Real.sin_neg, neg_neg]
  rw [hsin]

/-- Ordered pair set `{ (i, j) | i < j }` for a `K`-ring system. -/
def ringPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter (fun p : Fin K × Fin K => p.1 < p.2)

/-- The three ordered edges `(i, j), (j, k), (i, k)` of an ordered triangle `i < j < k`. -/
def triangleEdges {K : ℕ} (t : Fin K × Fin K × Fin K) : Finset (Fin K × Fin K) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)}

/-- **Fractional (and Edge-Disjoint) Triangle Packing Bound** (`CONTINUOUS_PHASES.md`, Section 3):
    given any nonnegative weights `w` on ordered incompatible triangles `T` whose total weight on
    every ring pair `(i, j)` (`i < j`) is at most `1`, the total cross squared-distance product
    satisfies `∏_{i<j} X_{ij} ≤ U_cross * exp(-Γ) ≤ U_cross / (1 + Γ)` where
    `Γ = ∑_{t ∈ T} w(t) * Γ_t`. -/
theorem fractional_triangle_packing_bound {K : ℕ}
    {m : Fin K → ℕ} {r θ : Fin K → ℝ}
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) (hr_inj : Function.Injective r)
    (T : Finset (Fin K × Fin K × Fin K)) (w : Fin K × Fin K × Fin K → ℝ)
    (hw_nonneg : ∀ t ∈ T, 0 ≤ w t)
    (hT_ord : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (hT_incomp : ∀ t ∈ T, IncompatibleTriangle (m t.1) (m t.2.1) (m t.2.2))
    (hload : ∀ e ∈ ringPairs K, (∑ t ∈ T.filter (fun t => e ∈ triangleEdges t), w t) ≤ 1) :
    let Γ := ∑ t ∈ T, w t * triangleGamma (m t.1) (m t.2.1) (m t.2.2) (r t.1) (r t.2.1) (r t.2.2)
    let Ucross := ∏ e ∈ ringPairs K,
      (r e.1 ^ Nat.lcm (m e.1) (m e.2) + r e.2 ^ Nat.lcm (m e.1) (m e.2)) ^
        (2 * Nat.gcd (m e.1) (m e.2))
    let Xcross := ∏ e ∈ ringPairs K, ringCrossProduct (m e.1) (m e.2) (r e.1) (r e.2) (θ e.1) (θ e.2)
    0 ≤ Γ ∧
    Γ ≤ (∑ e ∈ ringPairs K, edgeLogDeficit (m e.1) (m e.2) (r e.1) (r e.2) (θ e.1) (θ e.2)) ∧
    Xcross ≤ Ucross * Real.exp (-Γ) ∧
    Xcross ≤ Ucross / (1 + Γ) := by
  intro Γ Ucross Xcross
  let δ (e : Fin K × Fin K) : ℝ := edgeLogDeficit (m e.1) (m e.2) (r e.1) (r e.2) (θ e.1) (θ e.2)
  have hδ_nonneg (e : Fin K × Fin K) (he : e ∈ ringPairs K) : 0 ≤ δ e := by
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    exact edgeLogDeficit_nonneg (hm e.1) (hm e.2) (hr e.1) (hr e.2) (hr_inj.ne hlt.ne) _ _
  have hΓ_nonneg : 0 ≤ Γ :=
    Finset.sum_nonneg fun t ht =>
      mul_nonneg (hw_nonneg t ht) (triangleGamma_pos (hT_incomp t ht) (hr t.1) (hr t.2.1) (hr t.2.2)).le
  -- Sum the weighted triangle inequalities and swap summations.
  have htri_sum (t : Fin K × Fin K × Fin K) (ht : t ∈ T) :
      w t * triangleGamma (m t.1) (m t.2.1) (m t.2.2) (r t.1) (r t.2.1) (r t.2.2) ≤
        ∑ e ∈ triangleEdges t, w t * δ e := by
    obtain ⟨h12, h23⟩ := hT_ord t ht
    have h13 : t.1 < t.2.2 := lt_trans h12 h23
    have hne1 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := by
      intro h; have := congrArg Prod.fst h; exact h12.ne this
    have hne2 : (t.1, t.2.1) ≠ (t.1, t.2.2) := by
      intro h; have := congrArg Prod.snd h; exact h23.ne this
    have hne3 : (t.2.1, t.2.2) ≠ (t.1, t.2.2) := by
      intro h; have := congrArg Prod.fst h; exact h12.ne' this
    have hsum_edges : (∑ e ∈ triangleEdges t, w t * δ e) =
        w t * (δ (t.1, t.2.1) + δ (t.2.1, t.2.2) + δ (t.1, t.2.2)) := by
      unfold triangleEdges
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton]
      ring
    rw [hsum_edges]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg t ht)
    have hdef := incompatible_triangle_log_deficit (hT_incomp t ht)
      (hr t.1) (hr t.2.1) (hr t.2.2)
      (hr_inj.ne h12.ne) (hr_inj.ne h23.ne) (hr_inj.ne h13.ne')
      (θ t.1) (θ t.2.1) (θ t.2.2)
    have hsym := edgeLogDeficit_symm (hm t.2.2) (hm t.1) (hr t.2.2) (hr t.1) (θ t.2.2) (θ t.1)
    dsimp only [δ]
    linarith
  have hΓ_le_sum : Γ ≤ ∑ e ∈ ringPairs K, δ e := by
    calc Γ ≤ ∑ t ∈ T, ∑ e ∈ triangleEdges t, w t * δ e := Finset.sum_le_sum htri_sum
      _ = ∑ t ∈ T, ∑ e ∈ ringPairs K, if e ∈ triangleEdges t then w t * δ e else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e
          simp only [Finset.mem_filter, ringPairs, Finset.mem_univ, true_and, triangleEdges,
            Finset.mem_insert, Finset.mem_singleton]
          obtain ⟨h12, h23⟩ := hT_ord t ht
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨h12, Or.inl rfl⟩
            · exact ⟨h23, Or.inr (Or.inl rfl)⟩
            · exact ⟨lt_trans h12 h23, Or.inr (Or.inr rfl)⟩
          · exact fun h => h.2
      _ = ∑ e ∈ ringPairs K, ∑ t ∈ T, if e ∈ triangleEdges t then w t * δ e else 0 :=
          Finset.sum_comm
      _ = ∑ e ∈ ringPairs K, (∑ t ∈ T.filter (fun t => e ∈ triangleEdges t), w t) * δ e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_mul]
      _ ≤ ∑ e ∈ ringPairs K, 1 * δ e :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hload e he) (hδ_nonneg e he)
      _ = ∑ e ∈ ringPairs K, δ e := by simp
  -- Exponentiate the log deficit sum to obtain the multiplicative bounds.
  have hterm_pos (e : Fin K × Fin K) (he : e ∈ ringPairs K) :
      0 < ringCrossProduct (m e.1) (m e.2) (r e.1) (r e.2) (θ e.1) (θ e.2) ∧
      0 < (r e.1 ^ Nat.lcm (m e.1) (m e.2) + r e.2 ^ Nat.lcm (m e.1) (m e.2)) ^
            (2 * Nat.gcd (m e.1) (m e.2)) := by
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hU : 0 < (r e.1 ^ Nat.lcm (m e.1) (m e.2) + r e.2 ^ Nat.lcm (m e.1) (m e.2)) ^
        (2 * Nat.gcd (m e.1) (m e.2)) := by
      have h1 := hr e.1; have h2 := hr e.2; positivity
    have htrig := regularRing_crossProduct_trig_eq (hm e.1) (hm e.2) (hr e.1) (hr e.2) (θ e.1) (θ e.2)
    dsimp only at htrig
    have hL_pos : 0 < Nat.lcm (m e.1) (m e.2) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hm e.1).ne' (hm e.2).ne')
    have hAne : r e.1 ^ Nat.lcm (m e.1) (m e.2) ≠ r e.2 ^ Nat.lcm (m e.1) (m e.2) := fun h =>
      hr_inj.ne hlt.ne ((pow_left_inj₀ (hr e.1).le (hr e.2).le hL_pos.ne').mp h)
    have hη_lt := phaseEta_lt_one (pow_pos (hr e.1) (Nat.lcm (m e.1) (m e.2)))
      (pow_pos (hr e.2) (Nat.lcm (m e.1) (m e.2))) hAne
    have hη_pos := phaseEta_pos (pow_pos (hr e.1) (Nat.lcm (m e.1) (m e.2)))
      (pow_pos (hr e.2) (Nat.lcm (m e.1) (m e.2)))
    have hs_le : Real.sin (((Nat.lcm (m e.1) (m e.2) : ℝ) * (θ e.1 - θ e.2) - Real.pi) / 2) ^ 2 ≤ 1 :=
      Real.sin_sq_le_one _
    have hbase : 0 < 1 - phaseEta (r e.1 ^ Nat.lcm (m e.1) (m e.2)) (r e.2 ^ Nat.lcm (m e.1) (m e.2)) *
        Real.sin (((Nat.lcm (m e.1) (m e.2) : ℝ) * (θ e.1 - θ e.2) - Real.pi) / 2) ^ 2 := by
      nlinarith
    exact ⟨by rw [htrig]; exact mul_pos hU (pow_pos hbase _), hU⟩
  have hX_pos : 0 < Xcross := Finset.prod_pos fun e he => (hterm_pos e he).1
  have hU_pos : 0 < Ucross := Finset.prod_pos fun e he => (hterm_pos e he).2
  have hlog_prod : Real.log (Ucross / Xcross) = ∑ e ∈ ringPairs K, δ e := by
    have hdiv : Ucross / Xcross = ∏ e ∈ ringPairs K,
        ((r e.1 ^ Nat.lcm (m e.1) (m e.2) + r e.2 ^ Nat.lcm (m e.1) (m e.2)) ^
          (2 * Nat.gcd (m e.1) (m e.2)) /
          ringCrossProduct (m e.1) (m e.2) (r e.1) (r e.2) (θ e.1) (θ e.2)) := by
      simp only [Ucross, Xcross, Finset.prod_div_distrib]
    rw [hdiv, Real.log_prod fun e he => div_ne_zero (hterm_pos e he).2.ne' (hterm_pos e he).1.ne']
    rfl
  have hexp_bound : Xcross ≤ Ucross * Real.exp (-Γ) := by
    have h1 : Real.exp Γ ≤ Ucross / Xcross := by
      rw [← Real.exp_log (div_pos hU_pos hX_pos), hlog_prod]
      exact Real.exp_le_exp.mpr hΓ_le_sum
    have h2 : Xcross * Real.exp Γ ≤ Ucross := by
      rw [mul_comm]; exact (le_div_iff₀ hX_pos).mp h1
    have h3 : Xcross = (Xcross * Real.exp Γ) * Real.exp (-Γ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hrat_bound : Xcross ≤ Ucross / (1 + Γ) := by
    have h1 : 1 + Γ ≤ Real.exp Γ := by linarith [Real.add_one_le_exp Γ]
    have h2 : Real.exp (-Γ) ≤ (1 + Γ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    calc Xcross ≤ Ucross * Real.exp (-Γ) := hexp_bound
      _ ≤ Ucross * (1 + Γ)⁻¹ := mul_le_mul_of_nonneg_left h2 hU_pos.le
      _ = Ucross / (1 + Γ) := by rw [div_eq_mul_inv]
  exact ⟨hΓ_nonneg, hΓ_le_sum, hexp_bound, hrat_bound⟩

/-! ## Section 4: Twelve-Point Three-Square-Ring Exact Rational Witness -/

/-- Exact rational triangle deficit constant for three square rings of radii `4/5, 1, 6/5`
    (`CONTINUOUS_PHASES.md`, Section 4). -/
theorem twelve_three_squares_gamma_eq :
    triangleGamma 4 4 4 (4 / 5 : ℝ) 1 (6 / 5 : ℝ) = (207360000 : ℝ) / 216002897 ∧
    (9599 / 10000 : ℝ) < triangleGamma 4 4 4 (4 / 5 : ℝ) 1 (6 / 5 : ℝ) := by
  have hgcd : Nat.gcd 4 4 = 4 := by decide
  have hlcm : Nat.lcm 4 4 = 4 := by decide
  unfold triangleGamma phaseEta
  dsimp only
  rw [hgcd, hlcm, hlcm]
  norm_num

/-- **Twelve-Point Continuous vs. All Sign Phases** (`CONTINUOUS_PHASES.md`, Section 4):
    for three square rings `(m = (4, 4, 4))` of radii `4/5, 1, 6/5`, the continuous phase
    choice `θ = (0, π/6, π/3)` beats EVERY sign-phase assignment `c_i = ± r_i^4` (all 8 choices)
    by at least the exact rational ratio
    `52683087981963717553045822904169560038216434586857283041 /
     26289735752399568063842469449117496201774787038750390625 > 2`. -/
theorem twelve_three_squares_continuous_beats_sign_twice :
    let r₁ : ℝ := 4 / 5
    let r₂ : ℝ := 1
    let r₃ : ℝ := 6 / 5
    let Xcont : ℝ :=
      ringCrossProduct 4 4 r₁ r₂ 0 (Real.pi / 6) *
      ringCrossProduct 4 4 r₂ r₃ (Real.pi / 6) (Real.pi / 3) *
      ringCrossProduct 4 4 r₃ r₁ (Real.pi / 3) 0
    let XsignBest : ℝ :=
      ringCrossProduct 4 4 r₁ r₂ 0 (Real.pi / 4) *
      ringCrossProduct 4 4 r₂ r₃ (Real.pi / 4) 0 *
      ringCrossProduct 4 4 r₃ r₁ 0 0
    Xcont / XsignBest =
      (52683087981963717553045822904169560038216434586857283041 : ℝ) /
      (26289735752399568063842469449117496201774787038750390625 : ℝ) ∧
    (2 : ℝ) < Xcont / XsignBest ∧
    ∀ s₁ s₂ s₃ : Bool,
      let θ (b : Bool) : ℝ := if b then 0 else Real.pi / 4
      ringCrossProduct 4 4 r₁ r₂ (θ s₁) (θ s₂) *
      ringCrossProduct 4 4 r₂ r₃ (θ s₂) (θ s₃) *
      ringCrossProduct 4 4 r₃ r₁ (θ s₃) (θ s₁) ≤ XsignBest := by
  intro r₁ r₂ r₃ Xcont XsignBest
  have hgcd : Nat.gcd 4 4 = 4 := by decide
  have hlcm : Nat.lcm 4 4 = 4 := by decide
  have hcross_formula (a b α β : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ringCrossProduct 4 4 a b α β =
        ((a ^ 4 + b ^ 4) ^ 2 - 4 * a ^ 4 * b ^ 4 * Real.sin ((4 * (α - β) - Real.pi) / 2) ^ 2) ^ 4 := by
    rw [regularRing_crossProduct_trig_eq (by decide) (by decide) ha hb α β]
    rw [hgcd, hlcm]
    push_cast
    have hsum : 0 < a ^ 4 + b ^ 4 := by positivity
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, ← mul_pow]
    congr 1
    unfold phaseEta
    field_simp [hsum.ne']
  -- Evaluate the three sin² terms for the continuous `(0, π/6, π/3)` choice.
  have hsin_pi6 : Real.sin ((4 * (0 - Real.pi / 6) - Real.pi) / 2) ^ 2 = 1 / 4 := by
    have h2 : (4 * (0 - Real.pi / 6) - Real.pi) / 2 = -(5 * Real.pi / 6) := by ring
    rw [h2, Real.sin_neg, neg_sq, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  have hsin_pi6' : Real.sin ((4 * (Real.pi / 6 - Real.pi / 3) - Real.pi) / 2) ^ 2 = 1 / 4 := by
    have h : (4 * (Real.pi / 6 - Real.pi / 3) - Real.pi) / 2 = -(5 * Real.pi / 6) := by ring
    rw [h, Real.sin_neg, neg_sq, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num
  have hsin_pi3 : Real.sin ((4 * (Real.pi / 3 - 0) - Real.pi) / 2) ^ 2 = 1 / 4 := by
    have h : (4 * (Real.pi / 3 - 0) - Real.pi) / 2 = Real.pi / 6 := by ring
    rw [h, Real.sin_pi_div_six]
    norm_num
  -- Evaluate the sign-phase sin² terms.
  have hsin_same : Real.sin ((4 * (0 - 0) - Real.pi) / 2) ^ 2 = 1 := by
    rw [show (4 * (0 - 0) - Real.pi) / 2 = -(Real.pi / 2) by ring, Real.sin_neg, neg_sq,
      Real.sin_pi_div_two]; norm_num
  have hsin_same2 : Real.sin ((4 * (Real.pi / 4 - Real.pi / 4) - Real.pi) / 2) ^ 2 = 1 := by
    rw [show (4 * (Real.pi / 4 - Real.pi / 4) - Real.pi) / 2 = -(Real.pi / 2) by ring,
      Real.sin_neg, neg_sq, Real.sin_pi_div_two]; norm_num
  have hsin_diff1 : Real.sin ((4 * (0 - Real.pi / 4) - Real.pi) / 2) ^ 2 = 0 := by
    rw [show (4 * (0 - Real.pi / 4) - Real.pi) / 2 = -Real.pi by ring, Real.sin_neg, neg_sq,
      Real.sin_pi]; norm_num
  have hsin_diff2 : Real.sin ((4 * (Real.pi / 4 - 0) - Real.pi) / 2) ^ 2 = 0 := by
    rw [show (4 * (Real.pi / 4 - 0) - Real.pi) / 2 = 0 by ring, Real.sin_zero]; norm_num
  have hr1 : 0 < r₁ := by norm_num [r₁]
  have hr2 : 0 < r₂ := by norm_num [r₂]
  have hr3 : 0 < r₃ := by norm_num [r₃]
  have hXcont_eq : Xcont =
      (((r₁ ^ 4 + r₂ ^ 4) ^ 2 - r₁ ^ 4 * r₂ ^ 4) *
       ((r₂ ^ 4 + r₃ ^ 4) ^ 2 - r₂ ^ 4 * r₃ ^ 4) *
       ((r₃ ^ 4 + r₁ ^ 4) ^ 2 - r₃ ^ 4 * r₁ ^ 4)) ^ 4 := by
    simp only [Xcont, hcross_formula r₁ r₂ _ _ hr1 hr2, hcross_formula r₂ r₃ _ _ hr2 hr3,
      hcross_formula r₃ r₁ _ _ hr3 hr1, hsin_pi6, hsin_pi6', hsin_pi3]
    ring
  have hXsign_eq : XsignBest =
      ((r₁ ^ 4 + r₂ ^ 4) ^ 2 * (r₂ ^ 4 + r₃ ^ 4) ^ 2 * (r₃ ^ 4 - r₁ ^ 4) ^ 2) ^ 4 := by
    simp only [XsignBest, hcross_formula r₁ r₂ _ _ hr1 hr2, hcross_formula r₂ r₃ _ _ hr2 hr3,
      hcross_formula r₃ r₁ _ _ hr3 hr1, hsin_diff1, hsin_diff2, hsin_same]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hXcont_eq, hXsign_eq]
    norm_num [r₁, r₂, r₃]
  · rw [hXcont_eq, hXsign_eq]
    norm_num [r₁, r₂, r₃]
  · intro s₁ s₂ s₃
    dsimp only
    have hsin_bool (a b : Bool) :
        Real.sin ((4 * ((if a then (0 : ℝ) else Real.pi / 4) -
          (if b then (0 : ℝ) else Real.pi / 4)) - Real.pi) / 2) ^ 2 =
        if a = b then 1 else 0 := by
      cases a <;> cases b
      · simpa using hsin_same2
      · simpa using hsin_diff2
      · simpa using hsin_diff1
      · simpa using hsin_same
    rw [hXsign_eq, hcross_formula r₁ r₂ _ _ hr1 hr2, hcross_formula r₂ r₃ _ _ hr2 hr3,
      hcross_formula r₃ r₁ _ _ hr3 hr1, hsin_bool s₁ s₂, hsin_bool s₂ s₃, hsin_bool s₃ s₁]
    cases s₁ <;> cases s₂ <;> cases s₃ <;> norm_num [r₁, r₂, r₃]

/-! ## Section 5: Universal All-`n` Layer Lower Bound (`RING_POPULATION.md`) -/

/-- Any `m ≥ 2` points on a circle of squared radius `q_l > 0` contain a pair at squared
    distance at most `4 π² q_l / m²` (no equal-spacing or symmetry assumption). -/
lemma circle_min_distanceSq_le {n : ℕ} (z : Configuration n) {S : Finset (Fin n)}
    (hm : 2 ≤ S.card) {ql : ℝ} (hql : 0 < ql)
    (hcirc : ∀ i ∈ S, Complex.normSq (z i) = ql) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ distanceSq z i j ≤ 4 * Real.pi ^ 2 * ql / (S.card : ℝ) ^ 2 := by
  by_cases harg_inj : Set.InjOn (fun i => Complex.arg (z i)) S
  · -- All points in `S` have distinct arguments in `(-π, π]`.
    let m := S.card
    let A : Finset ℝ := S.image (fun i => Complex.arg (z i))
    have hA_card : A.card = m := Finset.card_image_of_injOn harg_inj
    let α : Fin m ↪o ℝ := A.orderEmbOfFin hA_card
    have hα_mem (k : Fin m) : α k ∈ A := Finset.orderEmbOfFin_mem A hA_card k
    have hα_bounds (k : Fin m) : -Real.pi < α k ∧ α k ≤ Real.pi := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hα_mem k)
      rw [← hi]
      exact ⟨Complex.neg_pi_lt_arg (z i), Complex.arg_le_pi (z i)⟩
    have hm_pos : 0 < m := by omega
    let nextIdx (k : Fin m) : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    let gap (k : Fin m) : ℝ :=
      if h : k.val + 1 < m then α ⟨k.val + 1, h⟩ - α k
      else α ⟨0, hm_pos⟩ + 2 * Real.pi - α k
    have hgap_nonneg (k : Fin m) : 0 ≤ gap k := by
      dsimp only [gap]
      split_ifs with h
      · have hlt : α k < α ⟨k.val + 1, h⟩ := α.strictMono (show k < ⟨k.val + 1, h⟩ by simp [Fin.lt_def])
        linarith
      · have h0 := (hα_bounds ⟨0, hm_pos⟩).1
        have hk := (hα_bounds k).2
        linarith
    have hgap_sum : (∑ k : Fin m, gap k) = 2 * Real.pi := by
      -- Telescope `∑_{k < m} gap k`.
      have hsplit : (∑ k : Fin m, gap k) =
          (∑ k : Fin (m - 1), (α ⟨k.val + 1, by omega⟩ - α ⟨k.val, by omega⟩)) +
          (α ⟨0, hm_pos⟩ + 2 * Real.pi - α ⟨m - 1, by omega⟩) := by
        let last : Fin m := ⟨m - 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        have hlast : gap last = α ⟨0, hm_pos⟩ + 2 * Real.pi - α ⟨m - 1, by omega⟩ := by
          dsimp only [gap, last]; rw [dif_neg (by omega)]
        rw [hlast, add_comm]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k.val, by
          have hne : k ≠ last := (Finset.mem_erase.mp hk).1
          have hval : k.val ≠ m - 1 := fun h => hne (Fin.ext h)
          have hlt := k.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x _ y _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val (n := m - 1)) h)
        · intro k _
          refine ⟨⟨k.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
          intro h; have := congrArg Fin.val h; dsimp [last] at this; have := k.isLt; omega
        · intro k hk
          have hne : k ≠ last := (Finset.mem_erase.mp hk).1
          have hval : k.val ≠ m - 1 := fun h => hne (Fin.ext h)
          have hlt : k.val + 1 < m := by have := k.isLt; omega
          dsimp only [gap]; rw [dif_pos hlt]
      rw [hsplit]
      have htel : ∀ t : ℕ, (ht : t < m) →
          (∑ k : Fin t, (α ⟨k.val + 1, by omega⟩ - α ⟨k.val, by omega⟩)) =
            α ⟨t, ht⟩ - α ⟨0, hm_pos⟩ := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]
          ring
      rw [htel (m - 1) (by omega)]
      ring
    -- By pigeonhole, some gap is `≤ 2π / m`.
    have hex_gap : ∃ k : Fin m, gap k ≤ 2 * Real.pi / (m : ℝ) := by
      by_contra hall
      push_neg at hall
      have hgt : (∑ _k : Fin m, (2 * Real.pi / (m : ℝ))) < ∑ k : Fin m, gap k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun k _ => hall k)
      rw [hgap_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [mul_div_cancel₀ _ hmR] at hgt
      linarith
    obtain ⟨k, hgk⟩ := hex_gap
    have hidx_ne : k ≠ nextIdx k := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [nextIdx] at hval
      by_cases hlt : k.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hkm : k.val + 1 = m := by omega
        rw [hkm, Nat.mod_self] at hval; omega
    obtain ⟨i, hiS, hi_arg⟩ := Finset.mem_image.mp (hα_mem k)
    obtain ⟨j, hjS, hj_arg⟩ := Finset.mem_image.mp (hα_mem (nextIdx k))
    have hij : i ≠ j := by
      intro h; subst h
      exact hidx_ne (α.injective (hi_arg.symm.trans hj_arg))
    refine ⟨i, hiS, j, hjS, hij, ?_⟩
    -- Express `z i` and `z j` in polar form `√ql * exp(i arg)`.
    have hr_pos : 0 < Real.sqrt ql := Real.sqrt_pos.mpr hql
    have hpolar (x : Fin n) (hx : x ∈ S) :
        z x = (Real.sqrt ql : ℂ) * Complex.exp ((Complex.arg (z x) : ℂ) * Complex.I) := by
      have hnorm : ‖z x‖ = Real.sqrt ql := by
        rw [← Real.sqrt_sq (norm_nonneg (z x)), ← Complex.normSq_eq_norm_sq, hcirc x hx]
      have h := Complex.norm_mul_exp_arg_mul_I (z x)
      rw [hnorm] at h
      exact h.symm
    have hdist_eq : distanceSq z i j = 4 * ql * Real.sin (gap k / 2) ^ 2 := by
      unfold distanceSq
      rw [hpolar i hiS, hpolar j hjS, hi_arg, hj_arg]
      have hsub : (Real.sqrt ql : ℂ) * Complex.exp ((α k : ℂ) * Complex.I) -
          (Real.sqrt ql : ℂ) * Complex.exp ((α (nextIdx k) : ℂ) * Complex.I) =
          (Real.sqrt ql : ℂ) * Complex.exp ((α k : ℂ) * Complex.I) *
            (1 - Complex.exp (((α (nextIdx k) - α k : ℝ) : ℂ) * Complex.I)) := by
        push_cast; rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
        congr 2; congr 1; ring
      rw [hsub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt hql.le, normSq_exp_ofReal_mul_I, mul_one]
      have h1m : Complex.normSq (1 - Complex.exp (((α (nextIdx k) - α k : ℝ) : ℂ) * Complex.I)) =
          4 * Real.sin ((α (nextIdx k) - α k) / 2) ^ 2 := by
        rw [Complex.exp_mul_I]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_im]
        simp only [mul_zero, add_zero, zero_add, sub_zero, mul_one]
        have hsc := Real.cos_sq_add_sin_sq (α (nextIdx k) - α k)
        have hcos := Real.cos_two_mul ((α (nextIdx k) - α k) / 2)
        rw [show 2 * ((α (nextIdx k) - α k) / 2) = α (nextIdx k) - α k by ring] at hcos
        have hsc2 := Real.cos_sq_add_sin_sq ((α (nextIdx k) - α k) / 2)
        nlinarith
      rw [h1m]
      have hsin_eq : Real.sin ((α (nextIdx k) - α k) / 2) ^ 2 = Real.sin (gap k / 2) ^ 2 := by
        dsimp only [gap, nextIdx]
        split_ifs with h
        · have hmod : (⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨k.val + 1, h⟩ :=
            Fin.ext (Nat.mod_eq_of_lt h)
          rw [hmod]
        · have hkm : k.val + 1 = m := by omega
          have hmod : (⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
            Fin.ext (show (k.val + 1) % m = 0 by rw [hkm, Nat.mod_self])
          rw [hmod, show (α ⟨0, hm_pos⟩ + 2 * Real.pi - α k) / 2 =
            (α ⟨0, hm_pos⟩ - α k) / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq]
      rw [hsin_eq]; ring
    rw [hdist_eq]
    have hsin_le : Real.sin (gap k / 2) ^ 2 ≤ (gap k / 2) ^ 2 := by
      have h0 : 0 ≤ gap k / 2 := by linarith [hgap_nonneg k]
      have hle : Real.sin (gap k / 2) ≤ gap k / 2 := Real.sin_le h0
      have hge : -(gap k / 2) ≤ Real.sin (gap k / 2) := by
        have := Real.sin_le (by linarith : 0 ≤ gap k / 2)
        have hneg : -Real.sin (gap k / 2) ≤ gap k / 2 := by
          have := Real.abs_sin_le_abs (x := gap k / 2)
          rw [abs_of_nonneg h0] at this
          linarith [(abs_le.mp this).1]
        linarith
      nlinarith
    have hsq_gap : (gap k / 2) ^ 2 ≤ (Real.pi / (m : ℝ)) ^ 2 := by
      have h0 : 0 ≤ gap k / 2 := by linarith [hgap_nonneg k]
      have h1 : gap k / 2 ≤ Real.pi / (m : ℝ) := by
        linarith [show (2 * Real.pi / (m : ℝ)) / 2 = Real.pi / (m : ℝ) by ring]
      exact pow_le_pow_left₀ h0 h1 2
    calc 4 * ql * Real.sin (gap k / 2) ^ 2
        ≤ 4 * ql * (gap k / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_le (by positivity)
      _ ≤ 4 * ql * (Real.pi / (m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq_gap (by positivity)
      _ = 4 * Real.pi ^ 2 * ql / (m : ℝ) ^ 2 := by rw [div_pow]; ring
  · -- Two distinct points in `S` share the same argument and the same radius ⇒ they coincide!
    unfold Set.InjOn at harg_inj
    push_neg at harg_inj
    obtain ⟨i, hiS, j, hjS, harg, hij⟩ := harg_inj
    refine ⟨i, hiS, j, hjS, hij, ?_⟩
    have hnorm_eq : ‖z i‖ = ‖z j‖ := by
      have hsq : ‖z i‖ ^ 2 = ‖z j‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hcirc i hiS, hcirc j hjS]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    have hzij : z i = z j := by
      rw [← Complex.norm_mul_exp_arg_mul_I (z i), ← Complex.norm_mul_exp_arg_mul_I (z j),
        hnorm_eq, harg]
    simp only [distanceSq, hzij, sub_self, map_zero]
    positivity

/-- **All-`n` Cubic Layer Budget** (`studies/collective-stability/RING_POPULATION.md`):
    for every `n ≥ 3` and every global maximizer `IsMaximizer q z` (`q > 0`), the populations
    `m_l` of all multi-point radial layers (`m_l ≥ 2`) satisfy `∑ m_l³ < π² n (n - 1)`. -/
theorem maximizer_layer_cubic_budget {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 2 < n) (hq : 0 < q) (hz : IsMaximizer q z) :
    let radii : Finset ℝ := Finset.univ.image (fun i : Fin n => Complex.normSq (z i))
    let layerPop (r : ℝ) : ℕ := (Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r)).card
    (∑ r ∈ radii.filter (fun r => 2 ≤ layerPop r), (layerPop r : ℝ) ^ 3) <
      Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by
  intro radii layerPop
  let multi := radii.filter (fun r => 2 ≤ layerPop r)
  have hlayer_bound (r : ℝ) (hr : r ∈ multi) :
      (layerPop r : ℝ) ^ 3 * q / (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1)) <
        (layerPop r : ℝ) * r := by
    have hm : 2 ≤ layerPop r := (Finset.mem_filter.mp hr).2
    let S := Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r)
    have hS_circ : ∀ i ∈ S, Complex.normSq (z i) = r := fun i hi => (Finset.mem_filter.mp hi).2
    have hr_pos : 0 < r := by
      have hScard : S.card = layerPop r := rfl
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hdist := min_distanceSq_of_maximizer hn hq hz hij
      by_contra hle
      have hr0 : r = 0 := le_antisymm (not_lt.mp hle) (hS_circ i hi ▸ Complex.normSq_nonneg _)
      have hzi : z i = 0 := Complex.normSq_eq_zero.mp (hr0 ▸ hS_circ i hi)
      have hzj : z j = 0 := Complex.normSq_eq_zero.mp (hr0 ▸ hS_circ j hj)
      rw [distanceSq, hzi, hzj, sub_self, map_zero] at hdist
      have hn1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
        have : (2 : ℝ) < n := by exact_mod_cast hn
        nlinarith
      have hpos : 0 < 4 * q / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
      linarith
    obtain ⟨i, hiS, j, hjS, hij, hdist_le⟩ := circle_min_distanceSq_le z hm hr_pos hS_circ
    have hdist_gt := min_distanceSq_of_maximizer hn hq hz hij
    have hlt : 4 * q / ((n : ℝ) * ((n : ℝ) - 1)) < 4 * Real.pi ^ 2 * r / (layerPop r : ℝ) ^ 2 :=
      lt_of_lt_of_le hdist_gt hdist_le
    have hm_pos : (0 : ℝ) < (layerPop r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn2R : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hden_pos : 0 < Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1) :=
      mul_pos (mul_pos hpi2 (by linarith)) (by linarith)
    rw [div_lt_div_iff₀ hn1 (sq_pos_of_pos hm_pos)] at hlt
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hsum_le_q : (∑ r ∈ multi, (layerPop r : ℝ) * r) ≤ q := by
    have hall : (∑ r ∈ radii, (layerPop r : ℝ) * r) = q := by
      have hmass : (∑ i : Fin n, Complex.normSq (z i)) = q := hz.1
      rw [← hmass]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n => Complex.normSq (z i))
        (fun i _ => Finset.mem_image_of_mem (fun i : Fin n => Complex.normSq (z i)) (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : (∑ i ∈ Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r),
          Complex.normSq (z i)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r), r :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [← hall]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  have hn2R : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (by linarith)) (by linarith)
  by_cases hmulti : multi.Nonempty
  · have hsum_lt : (∑ r ∈ multi, (layerPop r : ℝ) ^ 3 * q / (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1))) <
        ∑ r ∈ multi, (layerPop r : ℝ) * r :=
      Finset.sum_lt_sum_of_nonempty hmulti hlayer_bound
    have hfactor : (∑ r ∈ multi, (layerPop r : ℝ) ^ 3 * q / (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1))) =
        (∑ r ∈ multi, (layerPop r : ℝ) ^ 3) * (q / (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfactor] at hsum_lt
    have hlt_q : (∑ r ∈ multi, (layerPop r : ℝ) ^ 3) * (q / (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1))) < q :=
      lt_of_lt_of_le hsum_lt hsum_le_q
    have h1 : (∑ r ∈ multi, (layerPop r : ℝ) ^ 3) * q < q * (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1)) := by
      have hmul := (mul_lt_mul_iff_left₀ hden_pos).mpr hlt_q
      have hl : (∑ r ∈ multi, (layerPop r : ℝ) ^ 3) * (q / (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1))) *
          (Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1)) = (∑ r ∈ multi, (layerPop r : ℝ) ^ 3) * q := by
        rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
      linarith
    nlinarith
  · change (∑ r ∈ multi, (layerPop r : ℝ) ^ 3) < _
    rw [Finset.not_nonempty_iff_eq_empty.mp hmulti, Finset.sum_empty]
    exact hden_pos

private lemma sum_cube_ge_div_card_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 3 ≤ (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 3) := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hm : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    let μ : ℝ := (∑ i ∈ s, f i) / (s.card : ℝ)
    have hμ : 0 ≤ μ := div_nonneg (Finset.sum_nonneg hf) hm.le
    have hsum_f : (∑ i ∈ s, f i) = (s.card : ℝ) * μ := by
      simp only [μ]; field_simp [hm.ne']
    have hpt (i : ι) (hi : i ∈ s) : 3 * μ ^ 2 * (f i - μ) + μ ^ 3 ≤ f i ^ 3 := by
      have hdiff : f i ^ 3 - (3 * μ ^ 2 * (f i - μ) + μ ^ 3) = (f i - μ) ^ 2 * (f i + 2 * μ) := by
        ring
      have hnn : 0 ≤ (f i - μ) ^ 2 * (f i + 2 * μ) := mul_nonneg (sq_nonneg _) (by linarith [hf i hi])
      linarith
    have hsum_le := Finset.sum_le_sum hpt
    have hlhs : (∑ i ∈ s, (3 * μ ^ 2 * (f i - μ) + μ ^ 3)) = (s.card : ℝ) * μ ^ 3 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hsum_f]
      ring
    rw [hlhs] at hsum_le
    rw [hsum_f, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg (s.card : ℝ))
    nlinarith

private lemma singleton_monotone_step {A B : ℝ} (hB : 1 ≤ B) (hAB : 3 * B ≤ 2 * A) :
    A ^ 3 * (B - 1) ^ 2 ≤ (A - 1) ^ 3 * B ^ 2 := by
  set d : ℝ := 2 * A - 3 * B
  have hd : 0 ≤ d := by linarith
  have h2A : 2 * A = 3 * B + d := by linarith
  have h8 : 8 * ((A - 1) ^ 3 * B ^ 2 - A ^ 3 * (B - 1) ^ 2) =
      B ^ 2 * (9 * B - 8) + 3 * B ^ 2 * (6 * B - 5) * d +
      3 * B * (4 * B - 3) * d ^ 2 + (2 * B - 1) * d ^ 3 := by
    have hA : A = (3 * B + d) / 2 := by linarith
    rw [hA]; ring
  have hpos : 0 ≤ B ^ 2 * (9 * B - 8) + 3 * B ^ 2 * (6 * B - 5) * d +
      3 * B * (4 * B - 3) * d ^ 2 + (2 * B - 1) * d ^ 3 := by
    have h1 : 0 ≤ B ^ 2 * (9 * B - 8) := by nlinarith
    have h2 : 0 ≤ 3 * B ^ 2 * (6 * B - 5) * d := by nlinarith
    have h3 : 0 ≤ 3 * B * (4 * B - 3) * d ^ 2 := by nlinarith
    have h4 : 0 ≤ (2 * B - 1) * d ^ 3 := mul_nonneg (by linarith) (pow_nonneg hd 3)
    linarith
  linarith

/-- **Universal All-`n` Distinct-Radii Lower Bound** (`studies/collective-stability/RING_POPULATION.md`):
    for EVERY `n ≥ 2` and EVERY positive-mass global maximizer `IsMaximizer q z` (with no
    symmetry or equal-spacing assumption), the number of distinct radii `K` satisfies
    `K > n / (π √(n - 1)) > √n / π`. -/
theorem maximizer_distinct_radii_gt {n : ℕ} {q : ℝ} {z : Configuration n}
    (hn : 2 ≤ n) (hq : 0 < q) (hz : IsMaximizer q z) :
    let K := (Finset.univ.image (fun i : Fin n => Complex.normSq (z i))).card
    (n : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - 1)) < (K : ℝ) ∧
    Real.sqrt (n : ℝ) / Real.pi < (K : ℝ) := by
  intro K
  have hfirst : (n : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - 1)) < (K : ℝ) := by
    by_cases hn2 : n = 2
    · subst hn2
      have hK_pos : 1 ≤ K := Finset.card_pos.mpr ⟨Complex.normSq (z ⟨0, by decide⟩),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      norm_num
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    · have hn3 : 2 < n := by omega
      have hK_pos : 0 < K := Finset.card_pos.mpr ⟨Complex.normSq (z ⟨0, by omega⟩),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have h2n : (2 : ℝ) < n := by exact_mod_cast hn3
        linarith
      have hden_pos : 0 < Real.pi * Real.sqrt ((n : ℝ) - 1) :=
        mul_pos Real.pi_pos (Real.sqrt_pos.mpr hn1_pos)
      by_cases h3K : 3 * K ≤ 2 * n
      · let radii : Finset ℝ := Finset.univ.image (fun i : Fin n => Complex.normSq (z i))
        let layerPop (r : ℝ) : ℕ :=
          (Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r)).card
        let multi := radii.filter (fun r => 2 ≤ layerPop r)
        let single := radii.filter (fun r => ¬ 2 ≤ layerPop r)
        have hpart : multi.card + single.card = K :=
          Finset.card_filter_add_card_filter_not (fun r => 2 ≤ layerPop r)
        have hpop_pos (r : ℝ) (hr : r ∈ radii) : 1 ≤ layerPop r := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hsingle_eq (r : ℝ) (hr : r ∈ single) : layerPop r = 1 := by
          have h1 := hpop_pos r (Finset.mem_filter.mp hr).1
          have h2 := (Finset.mem_filter.mp hr).2
          omega
        have hsum_all : (∑ r ∈ radii, layerPop r) = n := by
          have h := Finset.card_biUnion (s := radii)
            (t := fun r => Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r))
            (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun i h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          have hunion : radii.biUnion (fun r => Finset.univ.filter (fun i : Fin n => Complex.normSq (z i) = r)) =
              Finset.univ := by
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨Complex.normSq (z i), Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
          rw [hunion, Finset.card_univ, Fintype.card_fin] at h
          exact h.symm
        have hsum_split : (∑ r ∈ multi, layerPop r) + single.card = n := by
          have h1 := Finset.sum_filter_add_sum_filter_not radii (fun r => 2 ≤ layerPop r) layerPop
          have h2 : (∑ r ∈ single, layerPop r) = single.card := by
            calc (∑ r ∈ single, layerPop r) = ∑ _r ∈ single, 1 := Finset.sum_congr rfl hsingle_eq
              _ = single.card := by simp
          change (∑ r ∈ multi, layerPop r) + ∑ r ∈ single, layerPop r = _ at h1
          omega
        let S := single.card
        have hS_lt_K : S < K := by
          by_contra hge
          have hmulti0 : multi.card = 0 := by omega
          rw [Finset.card_eq_zero.mp hmulti0, Finset.sum_empty, zero_add] at hsum_split
          omega
        have hmulti_card : multi.card = K - S := by omega
        have hmulti_sum : (∑ r ∈ multi, (layerPop r : ℝ)) = (n : ℝ) - (S : ℝ) := by
          have hN : (∑ r ∈ multi, layerPop r) = n - S := by omega
          have hSn : S ≤ n := by omega
          rw [← Nat.cast_sum, hN, Nat.cast_sub hSn]
        have hcube := sum_cube_ge_div_card_sq multi (fun r => (layerPop r : ℝ))
          (fun _ _ => Nat.cast_nonneg _)
        rw [hmulti_sum, hmulti_card, Nat.cast_sub hS_lt_K.le] at hcube
        have hbudget := maximizer_layer_cubic_budget hn3 hq hz
        dsimp only at hbudget
        have hKS_pos : 0 < (K : ℝ) - (S : ℝ) := by
          have : (S : ℝ) < (K : ℝ) := by exact_mod_cast hS_lt_K
          linarith
        have hstep_ind : ∀ s : ℕ, s < K →
            (n : ℝ) ^ 3 / (K : ℝ) ^ 2 ≤ ((n : ℝ) - (s : ℝ)) ^ 3 / ((K : ℝ) - (s : ℝ)) ^ 2 := by
          intro s
          induction s with
          | zero => intro _; simp
          | succ s ih =>
            intro hs
            have hprev := ih (by omega)
            have hB : 1 ≤ (K : ℝ) - (s : ℝ) := by
              have : s + 1 ≤ K := by omega
              have hR : (s : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
              linarith
            have hAB : 3 * ((K : ℝ) - (s : ℝ)) ≤ 2 * ((n : ℝ) - (s : ℝ)) := by
              have h3KR : 3 * (K : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h3K
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
              linarith
            have hstep := singleton_monotone_step hB hAB
            have hKs : (0 : ℝ) < (K : ℝ) - (s : ℝ) := by linarith
            have hKs1 : (0 : ℝ) < (K : ℝ) - ((s + 1 : ℕ) : ℝ) := by
              have : (s + 1 : ℝ) < (K : ℝ) := by exact_mod_cast hs
              push_cast; linarith
            have hfrac : ((n : ℝ) - (s : ℝ)) ^ 3 / ((K : ℝ) - (s : ℝ)) ^ 2 ≤
                ((n : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 3 / ((K : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hKs) (sq_pos_of_pos hKs1)]
              push_cast
              linarith
            exact le_trans hprev hfrac
        have hmono := hstep_ind S hS_lt_K
        have hlt_pi : (n : ℝ) ^ 3 / (K : ℝ) ^ 2 < Real.pi ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by
          have h1 : ((n : ℝ) - (S : ℝ)) ^ 3 / ((K : ℝ) - (S : ℝ)) ^ 2 ≤
              ∑ r ∈ multi, (layerPop r : ℝ) ^ 3 :=
            (div_le_iff₀ (sq_pos_of_pos hKS_pos)).mpr (by linarith)
          exact lt_of_le_of_lt (le_trans hmono h1) hbudget
        have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsq_lt : (n : ℝ) ^ 2 < (K : ℝ) ^ 2 * (Real.pi * Real.sqrt ((n : ℝ) - 1)) ^ 2 := by
          rw [div_lt_iff₀ (sq_pos_of_pos hK_posR)] at hlt_pi
          rw [mul_pow, Real.sq_sqrt hn1_pos.le]
          have h1 : (n : ℝ) * ((n : ℝ) ^ 2 - (K : ℝ) ^ 2 * (Real.pi ^ 2 * ((n : ℝ) - 1))) < 0 := by
            nlinarith
          nlinarith
        rw [div_lt_iff₀ hden_pos]
        have hprod_pos : 0 < (K : ℝ) * (Real.pi * Real.sqrt ((n : ℝ) - 1)) :=
          mul_pos hK_posR hden_pos
        nlinarith
      · -- `2n < 3K`: direct from `π > 3` and `√(n - 1) > 1`.
        have hKR : 2 * (n : ℝ) < 3 * (K : ℝ) := by exact_mod_cast (by omega : 2 * n < 3 * K)
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hsq1 : (1 : ℝ) < Real.sqrt ((n : ℝ) - 1) := by
          rw [Real.lt_sqrt zero_le_one]
          have h2n : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn3
          linarith
        rw [div_lt_iff₀ hden_pos]
        have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        have h3_lt : (3 : ℝ) < Real.pi * Real.sqrt ((n : ℝ) - 1) := by nlinarith
        nlinarith
  refine ⟨hfirst, lt_trans ?_ hfirst⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq_lt : Real.sqrt ((n : ℝ) - 1) < Real.sqrt (n : ℝ) :=
    Real.sqrt_lt_sqrt hn1_pos.le (by linarith)
  rw [div_lt_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hn1_pos))]
  have h1 : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 1) < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_lt_mul_of_pos_left hsq_lt (Real.sqrt_pos.mpr hn_pos)
  rw [Real.mul_self_sqrt hn_pos.le] at h1
  nlinarith [Real.pi_pos]

/-! ## Section 6: Exponential Population Lower Bound & `n ≥ 4096` Impossibility -/

private lemma two_pow_padicValNat_le {m : ℕ} (hm : 0 < m) : 2 ^ padicValNat 2 m ≤ m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Nat.le_of_dvd hm pow_padicValNat_dvd

private lemma sum_two_pow_range (t : ℕ) : (∑ j ∈ Finset.range t, 2 ^ j) = 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    omega

private lemma sum_two_pow_strictMono {t : ℕ} {f : Fin t → ℕ} (hf : StrictMono f) (k : ℕ)
    (hk : ∀ i, k ≤ f i) :
    2 ^ k * (2 ^ t - 1) ≤ ∑ i : Fin t, 2 ^ f i := by
  have hge_nat : ∀ (j : ℕ) (hj : j < t), k + j ≤ f ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; simpa using hk ⟨0, hj⟩
    | succ j ih =>
      intro hj
      have hlt : f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ :=
        hf (show (⟨j, by omega⟩ : Fin t) < ⟨j + 1, hj⟩ by simp [Fin.lt_def])
      have hprev := ih (by omega)
      omega
  have hge (i : Fin t) : k + i.val ≤ f i := hge_nat i.val i.isLt
  have h1 : (∑ i : Fin t, 2 ^ (k + i.val)) ≤ ∑ i : Fin t, 2 ^ f i :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (hge i)
  have hgeom : (∑ i : Fin t, 2 ^ (k + i.val)) = 2 ^ k * (2 ^ t - 1) := by
    have h2 : (∑ i : Fin t, 2 ^ (k + i.val)) = 2 ^ k * ∑ i : Fin t, 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => pow_add 2 k i.val
    rw [h2, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j), sum_two_pow_range]
  omega

/-- **Exponential Population Lower Bound** (`CONTINUOUS_PHASES.md`, Section 5):
    any `K ≥ 3` phase-compatible regular rings with populations `m_i ≥ 2` satisfy
    `2^{K-1} + 4 ≤ ∑ m_i`. -/
theorem compatible_rings_total_pop_ge {K : ℕ} (hK : 3 ≤ K) {m : Fin K → ℕ}
    (hm : ∀ i, 2 ≤ m i) (hcompat : TwoAdicCompatible m) :
    2 ^ (K - 1) + 4 ≤ ∑ i : Fin K, m i := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ (fun i => padicValNat 2 (m i)) hne
  have hiMin_le : ∀ j : Fin K, padicValNat 2 (m iMin) ≤ padicValNat 2 (m j) :=
    fun j => hiMin j (Finset.mem_univ j)
  let eMin := padicValNat 2 (m iMin)
  let minSet := Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = eMin)
  let rest := Finset.univ.filter (fun j : Fin K => eMin < padicValNat 2 (m j))
  have hpart : minSet ∪ rest = Finset.univ ∧ Disjoint minSet rest := by
    constructor
    · ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        minSet, rest]
      have := hiMin_le j; omega
    · rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  have hcard_sum : minSet.card + rest.card = K := by
    rw [← Finset.card_union_of_disjoint hpart.2, hpart.1, Finset.card_univ, Fintype.card_fin]
  have hsum_split : (∑ i : Fin K, m i) = (∑ i ∈ minSet, m i) + ∑ i ∈ rest, m i := by
    rw [← Finset.sum_union hpart.2, hpart.1]
  -- On `rest`, `padicValNat 2 ∘ m` is injective and takes values `≥ eMin + 1`.
  have hrest_inj : Set.InjOn (fun j => padicValNat 2 (m j)) rest := by
    intro a ha b hb heq
    by_contra hne_ab
    have hgt : eMin < padicValNat 2 (m a) := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hle1 := hcompat.2 a ⟨iMin, hgt⟩
    have hpair : ({a, b} : Finset (Fin K)) ⊆
        Finset.univ.filter (fun x : Fin K => padicValNat 2 (m x) = padicValNat 2 (m a)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl
      · rfl
      · exact heq.symm
    have h2 : 2 ≤ (Finset.univ.filter (fun x : Fin K => padicValNat 2 (m x) = padicValNat 2 (m a))).card := by
      calc 2 = ({a, b} : Finset (Fin K)).card := (Finset.card_pair hne_ab).symm
        _ ≤ _ := Finset.card_le_card hpair
    omega
  have hrest_lower : 2 ^ (eMin + 1) * (2 ^ rest.card - 1) ≤ ∑ i ∈ rest, m i := by
    let vals : Finset ℕ := rest.image (fun j => padicValNat 2 (m j))
    have hvals_card : vals.card = rest.card := Finset.card_image_of_injOn hrest_inj
    let f : Fin rest.card ↪o ℕ := vals.orderEmbOfFin hvals_card
    have hf_ge (t : Fin rest.card) : eMin + 1 ≤ f t := by
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem vals hvals_card t)
      have hgt := (Finset.mem_filter.mp hj).2
      change eMin + 1 ≤ (vals.orderEmbOfFin hvals_card) t
      omega
    have hsum_pow : (∑ t : Fin rest.card, 2 ^ f t) ≤ ∑ i ∈ rest, m i := by
      have h1 : (∑ t : Fin rest.card, 2 ^ f t) = ∑ v ∈ vals, 2 ^ v := by
        rw [← Finset.sum_coe_sort vals]
        exact Fintype.sum_equiv (Finset.orderIsoOfFin vals hvals_card) _ _ (fun _ => rfl)
      rw [h1, Finset.sum_image hrest_inj]
      exact Finset.sum_le_sum fun i _ => two_pow_padicValNat_le (by have := hm i; omega)
    exact le_trans (sum_two_pow_strictMono f.strictMono (eMin + 1) hf_ge) hsum_pow
  have hmin_ge1 : 1 ≤ minSet.card :=
    Finset.card_pos.mpr ⟨iMin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hmin_le2 : minSet.card ≤ 2 := hcompat.1 iMin hiMin_le
  have hmin_cases : minSet.card = 1 ∨ minSet.card = 2 := by omega
  rcases hmin_cases with hc1 | hc2
  · -- Unique minimum valuation: `rest.card = K - 1`.
    have hrc : rest.card = K - 1 := by omega
    rw [hrc] at hrest_lower
    have hmin_sum : 2 ≤ ∑ i ∈ minSet, m i := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      rw [hx, Finset.sum_singleton]; exact hm x
    have hpow_ge : 2 ≤ 2 ^ (eMin + 1) := by
      have : 1 ≤ 2 ^ eMin := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h2K : 2 ^ (K - 1) + 2 ≤ 2 ^ (eMin + 1) * (2 ^ (K - 1) - 1) := by
      have h4 : 4 ≤ 2 ^ (K - 1) := by
        have h2 : 2 ≤ K - 1 := by omega
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) h2
      have hmul : 2 * (2 ^ (K - 1) - 1) ≤ 2 ^ (eMin + 1) * (2 ^ (K - 1) - 1) :=
        Nat.mul_le_mul_right _ hpow_ge
      omega
    omega
  · -- Repeated minimum valuation: `rest.card = K - 2`.
    have hrc : rest.card = K - 2 := by omega
    rw [hrc] at hrest_lower
    by_cases he0 : eMin = 0
    · -- Both minimum-valuation rings are odd and `≥ 2`, hence `≥ 3`!
      have hmin_ge3 (i : Fin K) (hi : i ∈ minSet) : 3 ≤ m i := by
        have hmi := hm i
        have heq0 : padicValNat 2 (m i) = 0 := (Finset.mem_filter.mp hi).2.trans he0
        have hodd : Odd (m i) := (odd_iff_padicValNat_two_eq_zero (by omega)).mpr heq0
        rcases hodd with ⟨t, ht⟩
        omega
      have hmin_sum : 6 ≤ ∑ i ∈ minSet, m i := by
        calc 6 = minSet.card * 3 := by omega
          _ = ∑ _i ∈ minSet, 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ minSet, m i := Finset.sum_le_sum hmin_ge3
      rw [he0, zero_add, pow_one] at hrest_lower
      have hpow_eq : 2 * (2 ^ (K - 2) - 1) = 2 ^ (K - 1) - 2 := by
        have h1 : 1 ≤ 2 ^ (K - 2) := Nat.one_le_two_pow
        have h2 : 2 * 2 ^ (K - 2) = 2 ^ (K - 1) := by
          rw [← pow_succ', show K - 2 + 1 = K - 1 by omega]
        omega
      omega
    · -- `eMin ≥ 1`: `minSet` contributes `≥ 2 * 2^{eMin}`, `rest` contributes `≥ 2^{eMin+1} * (2^{K-2} - 1)`.
      have hmin_sum : 2 * 2 ^ eMin ≤ ∑ i ∈ minSet, m i := by
        calc 2 * 2 ^ eMin = minSet.card * 2 ^ eMin := by rw [hc2]
          _ = ∑ _i ∈ minSet, 2 ^ eMin := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ minSet, m i := Finset.sum_le_sum fun i hi => by
              rw [← (Finset.mem_filter.mp hi).2]
              exact two_pow_padicValNat_le (by have := hm i; omega)
      have hge1 : 1 ≤ eMin := by omega
      have h2e : 4 ≤ 2 ^ (eMin + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (eMin + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_ge : 2 ^ (K - 1) + 4 ≤ 2 * 2 ^ eMin + 2 ^ (eMin + 1) * (2 ^ (K - 2) - 1) := by
        have h1 : 1 ≤ 2 ^ (K - 2) := Nat.one_le_two_pow
        have h2 : 2 * 2 ^ eMin = 2 ^ (eMin + 1) := by rw [pow_succ, mul_comm]
        have h3 : 2 ^ (eMin + 1) + 2 ^ (eMin + 1) * (2 ^ (K - 2) - 1) =
            2 ^ (eMin + 1) * 2 ^ (K - 2) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have : 2 ^ (eMin + 1) ≤ 2 ^ (eMin + 1) * 2 ^ (K - 2) := Nat.le_mul_of_pos_right _ h1
          omega
        have h4 : 4 * 2 ^ (K - 2) ≤ 2 ^ (eMin + 1) * 2 ^ (K - 2) := Nat.mul_le_mul_right _ h2e
        have h5 : 4 * 2 ^ (K - 2) = 2 * 2 ^ (K - 1) := by
          have : 2 * 2 ^ (K - 2) = 2 ^ (K - 1) := by
            rw [← pow_succ', show K - 2 + 1 = K - 1 by omega]
          omega
        have h6 : 4 ≤ 2 ^ (K - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega

/-- Exact tightness of `2^{K-1} + 4`: achieved by `3, 3, 2, 4, ..., 2^{K-2}`. -/
theorem compatible_rings_total_pop_tight {K : ℕ} (hK : 3 ≤ K) :
    ∃ m : Fin K → ℕ, (∀ i, 2 ≤ m i) ∧ PhaseCompatible m ∧
      (∑ i : Fin K, m i) = 2 ^ (K - 1) + 4 := by
  let m : Fin K → ℕ := fun i =>
    if i.val < 2 then 3 else 2 ^ (i.val - 1)
  have hm_ge (i : Fin K) : 2 ≤ m i := by
    dsimp only [m]
    split_ifs with h
    · omega
    · have : 1 ≤ i.val - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i.val - 1) := Nat.pow_le_pow_right (by decide) this
  have hval (i : Fin K) : padicValNat 2 (m i) = if i.val < 2 then 0 else i.val - 1 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    dsimp only [m]
    split_ifs with h
    · exact (odd_iff_padicValNat_two_eq_zero (by decide)).mp ⟨1, by norm_num⟩
    · exact padicValNat.prime_pow _
  have hcompat : TwoAdicCompatible m := by
    constructor
    · intro i hmin
      have h0 : padicValNat 2 (m i) = 0 := by
        have hle := hmin ⟨0, by omega⟩
        rw [hval ⟨0, by omega⟩] at hle
        simp only [show (0 : ℕ) < 2 by decide, ite_true] at hle
        omega
      have hsub : Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i)) ⊆
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        intro j hj
        have hv := (Finset.mem_filter.mp hj).2
        rw [h0, hval j] at hv
        have hj2 : j.val < 2 := by
          by_contra hge
          rw [if_neg hge] at hv; omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have : j.val = 0 ∨ j.val = 1 := by omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · intro i ⟨j₀, hj₀⟩
      have hi2 : ¬ i.val < 2 := by
        intro hlt; rw [hval i, if_pos hlt] at hj₀; omega
      have hsub : Finset.univ.filter (fun j : Fin K => padicValNat 2 (m j) = padicValNat 2 (m i)) ⊆ {i} := by
        intro j hj
        have hv := (Finset.mem_filter.mp hj).2
        rw [hval j, hval i, if_neg hi2] at hv
        have hj2 : ¬ j.val < 2 := by intro hlt; rw [if_pos hlt] at hv; omega
        rw [if_neg hj2] at hv
        exact Finset.mem_singleton.mpr (Fin.ext (by omega))
      exact (Finset.card_le_card hsub).trans (by simp)
  have hsum : (∑ i : Fin K, m i) = 2 ^ (K - 1) + 4 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < 2 then 3 else 2 ^ (k - 1))]
    have hsplit : ∀ t : ℕ, 2 ≤ t →
        (∑ k ∈ Finset.range t, (if k < 2 then 3 else 2 ^ (k - 1))) = 2 ^ (t - 1) + 4 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simp [Finset.sum_range_succ]
      | succ t ht ih =>
        rw [Finset.sum_range_succ, ih, if_neg (by omega : ¬ t < 2)]
        have h1 : t + 1 - 1 = (t - 1) + 1 := by omega
        rw [h1, pow_succ]
        omega
    exact hsplit K (by omega)
  exact ⟨m, hm_ge, (continuous_phase_compatible_iff (fun i => by have := hm_ge i; omega)).1.mpr hcompat, hsum⟩

private lemma sixteen_sq_lt_two_pow {K : ℕ} (hK : 13 ≤ K) :
    16 * (K + 1) ^ 2 < 2 ^ (K - 1) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have hpow : 2 ^ (K + 1 - 1) = 2 * 2 ^ (K - 1) := by
      rw [show K + 1 - 1 = (K - 1) + 1 by omega, pow_succ'];
    rw [hpow]
    nlinarith

/-- **Large-`n` Impossibility of Phase-Compatible Regular Multi-Ring Maximizers**
    (`CONTINUOUS_PHASES.md`, Section 5): for EVERY `n ≥ 4096` (and in fact every `n ≥ 2704`),
    no global maximizer `IsMaximizer q z` (`q > 0`) whose points lie on `K` concentric regular
    rings of populations `m_i ≥ 2` plus `h ≤ 1` origin points can be phase-compatible. -/
theorem compatible_rings_impossible_large_n {n K h : ℕ} (hn : 4096 ≤ n) (hh : h ≤ 1)
    {q : ℝ} (hq : 0 < q) {z : Configuration n} (hz : IsMaximizer q z)
    {m : Fin K → ℕ} (hm : ∀ i, 2 ≤ m i)
    {r : Fin K → ℝ}
    (hpart_n : h + (∑ i : Fin K, m i) = n)
    (hlay : ∀ p : Fin n, Complex.normSq (z p) = 0 ∨ ∃ i : Fin K, Complex.normSq (z p) = r i ^ 2) :
    ¬ PhaseCompatible m := by
  intro hcompat
  have htwo := (continuous_phase_compatible_iff (fun i => by have := hm i; omega)).1.mp hcompat
  -- The number of distinct radii is at most `K + 1`.
  let radii := Finset.univ.image (fun p : Fin n => Complex.normSq (z p))
  have hradii_le : radii.card ≤ K + 1 := by
    have hsub : radii ⊆ insert (0 : ℝ) (Finset.univ.image (fun i : Fin K => r i ^ 2)) := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      rcases hlay p with h0 | ⟨i, hi⟩
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert.mpr (Or.inr (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    calc radii.card ≤ (insert (0 : ℝ) (Finset.univ.image (fun i : Fin K => r i ^ 2))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (fun i : Fin K => r i ^ 2)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin K)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = K + 1 := by simp
  -- Universal layer bound `√n / π < radii.card`, hence `n < 16 (K + 1)²`.
  have hlayer := (maximizer_distinct_radii_gt (by omega : 2 ≤ n) hq hz).2
  have hrad_leR : (radii.card : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast hradii_le
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsq_lt : Real.sqrt (n : ℝ) < 4 * ((K : ℝ) + 1) := by
    have h1 : Real.sqrt (n : ℝ) / 4 < Real.sqrt (n : ℝ) / Real.pi :=
      div_lt_div_of_pos_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) Real.pi_pos hpi4
    have h2 : Real.sqrt (n : ℝ) / 4 < (K : ℝ) + 1 := lt_of_lt_of_le (lt_trans h1 hlayer) hrad_leR
    linarith
  have hn_lt : n < 16 * (K + 1) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hsq_lt (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    have hR : (n : ℝ) < ((16 * (K + 1) ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  -- If `K ≤ 12`, `16 * (K + 1)² ≤ 2704 < 4096 ≤ n`; if `K ≥ 13`, `16 * (K + 1)² < 2^{K-1} < n`.
  by_cases hK13 : 13 ≤ K
  · have hpop := compatible_rings_total_pop_ge (by omega : 3 ≤ K) hm htwo
    have hexp := sixteen_sq_lt_two_pow hK13
    omega
  · have hK12 : K + 1 ≤ 13 := by omega
    have hle : 16 * (K + 1) ^ 2 ≤ 16 * 13 ^ 2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hK12 2)
    omega

end Mordell
