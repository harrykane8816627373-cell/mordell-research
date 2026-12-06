import Mordell.LogBounds
import Mordell.GramCertificate
import Mathlib.Analysis.Calculus.MeanValue

/-! Local contact box certification: the local cubic log majorant, interior Hessian-convex
    contact boxes, Gram-boundary contact boxes, and ten-point antipodal contact boxes. -/

open scoped BigOperators Matrix

noncomputable section

namespace Mordell

/-! ### Local cubic logarithm upper bound `log (1 + s) ≤ s - s²/2 + s³/3` -/

private def localCubicLogGap (s : ℝ) : ℝ :=
  s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)

private lemma localCubicLogGap_hasDerivAt {s : ℝ} (hs : -1 < s) :
    HasDerivAt localCubicLogGap (s ^ 3 / (1 + s)) s := by
  have h1s : 1 + s ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
  have h := ((((hasDerivAt_id s).sub (((hasDerivAt_id s).pow 2).div_const 2)).add
    (((hasDerivAt_id s).pow 3).div_const 3)).sub
    ((Real.hasDerivAt_log h1s).comp s hlin))
  convert h using 1
  simp only [id_eq]
  field_simp [h1s]
  ring

/-- For every `s > -1`, `log (1 + s) ≤ s - s² / 2 + s³ / 3`, with equality at `s = 0`. -/
theorem log_one_add_le_cubic {s : ℝ} (hs : -1 < s) :
    Real.log (1 + s) ≤ s - s ^ 2 / 2 + s ^ 3 / 3 := by
  have h0 : localCubicLogGap 0 = 0 := by simp [localCubicLogGap]
  suffices h : 0 ≤ localCubicLogGap s by
    unfold localCubicLogGap at h
    linarith
  rcases le_or_gt 0 s with hpos | hneg
  · have hm : MonotoneOn localCubicLogGap (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x hx => (localCubicLogGap_hasDerivAt (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
      · exact fun x hx => (localCubicLogGap_hasDerivAt (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := interior_subset hx
        have hx1 : -1 < x := by linarith
        rw [(localCubicLogGap_hasDerivAt hx1).deriv]
        exact div_nonneg (pow_nonneg hx0 3) (by linarith)
    rw [← h0]
    exact hm Set.self_mem_Ici hpos hpos
  · have ha : AntitoneOn localCubicLogGap (Set.Ioc (-1) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0)
      · exact fun x hx => (localCubicLogGap_hasDerivAt hx.1).continuousAt.continuousWithinAt
      · exact fun x hx => (localCubicLogGap_hasDerivAt (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(localCubicLogGap_hasDerivAt hx'.1).deriv]
        have hnum : x ^ 3 ≤ 0 := by
          have : x ^ 3 = x * x ^ 2 := by ring
          rw [this]
          exact mul_nonpos_of_nonpos_of_nonneg hx'.2 (sq_nonneg x)
        exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hx'.1])
    rw [← h0]
    exact ha ⟨hs, hneg.le⟩ ⟨by norm_num, le_rfl⟩ hneg.le

/-- Centered cubic log upper bound about any positive contact distance `d₀`. -/
theorem log_le_cubic_at_contact {d d₀ : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀) :
    Real.log d ≤ Real.log d₀ + (d - d₀) / d₀ - (d - d₀) ^ 2 / (2 * d₀ ^ 2) +
      (d - d₀) ^ 3 / (3 * d₀ ^ 3) := by
  let s := (d - d₀) / d₀
  have hs : -1 < s := by
    have : 0 < d / d₀ := div_pos hd hd₀
    have he : 1 + s = d / d₀ := by dsimp [s]; field_simp [hd₀.ne']; ring
    linarith
  have h1s : 1 + s = d / d₀ := by dsimp [s]; field_simp [hd₀.ne']; ring
  have h := log_one_add_le_cubic hs
  rw [h1s, Real.log_div hd.ne' hd₀.ne'] at h
  have hsq : s ^ 2 / 2 = (d - d₀) ^ 2 / (2 * d₀ ^ 2) := by dsimp [s]; ring
  have hcu : s ^ 3 / 3 = (d - d₀) ^ 3 / (3 * d₀ ^ 3) := by dsimp [s]; ring
  rw [hsq, hcu] at h
  linarith

/-! ### 1D second-derivative convexity criterion -/

/-- If `φ` vanishes to first order at `0` and has nonnegative second derivative on `[0, 1]`,
    then `φ 1 ≥ 0`. -/
theorem nonneg_at_one_of_second_deriv_nonneg {φ φ' φ'' : ℝ → ℝ}
    (h0 : φ 0 = 0) (hd0 : φ' 0 = 0)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ'' t) :
    0 ≤ φ 1 := by
  have hφ'_mono : MonotoneOn φ' (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (h2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h2 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(h2 t ht').deriv]
      exact hnn t ht'
  have hφ'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ' t := by
    intro t ht
    rw [← hd0]
    exact hφ'_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(h1 t ht').deriv]
      exact hφ'_nonneg t ht'
  rw [← h0]
  exact hφ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

/-! ### Multivariate interior contact box certified by a `GramCertificate` Hessian box -/

/-- **Interior Contact Box Theorem (general PosDef Hessian)**: if `P` vanishes to first order
    at `x₀` along every segment in a convex set `S`, and its Hessian `H` is positive definite
    throughout `S`, then `P x ≥ 0` for all `x ∈ S`. -/
theorem interior_contact_box_nonneg_of_posDef {m : ℕ} {S : Set (Fin m → ℝ)} (hS : Convex ℝ S)
    {P : (Fin m → ℝ) → ℝ} {grad : (Fin m → ℝ) → Fin m → ℝ}
    {hess : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ S)
    (hval : P x₀ = 0) (hgrad0 : grad x₀ = 0)
    (hderiv1 : ∀ x ∈ S, ∀ d : Fin m → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (x₀ + t • d) ∈ S →
      HasDerivAt (fun s => P (x₀ + s • d)) (d ⬝ᵥ grad (x₀ + t • d)) t)
    (hderiv2 : ∀ x ∈ S, ∀ d : Fin m → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (x₀ + t • d) ∈ S →
      HasDerivAt (fun s => d ⬝ᵥ grad (x₀ + s • d)) (d ⬝ᵥ (hess (x₀ + t • d) *ᵥ d)) t)
    (hpos : ∀ y ∈ S, (hess y).PosDef) :
    ∀ x ∈ S, 0 ≤ P x := by
  intro x hx
  let d : Fin m → ℝ := x - x₀
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x₀ + t • d ∈ S := by
    have he : x₀ + t • d = (1 - t) • x₀ + t • x := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, d]
      ring
    rw [he]
    exact hS hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h1 := nonneg_at_one_of_second_deriv_nonneg
    (φ := fun s => P (x₀ + s • d))
    (φ' := fun s => d ⬝ᵥ grad (x₀ + s • d))
    (φ'' := fun s => d ⬝ᵥ (hess (x₀ + s • d) *ᵥ d))
    (by simp [hval])
    (by simp [hgrad0])
    (fun t ht => hderiv1 x hx d t ht (hseg t ht))
    (fun t ht => hderiv2 x hx d t ht (hseg t ht))
    (fun t ht => (hpos _ (hseg t ht)).posSemidef.dotProduct_mulVec_nonneg d)
  have hx_eq : x₀ + d = x := by
    funext i
    simp [d]
  simpa [hx_eq] using h1

/-- **Interior Contact Box Theorem**: if `P` vanishes to first order at `x₀` along every segment
    in a convex set `S`, and its Hessian `H` lies inside a checked `GramCertificate m` box
    throughout `S`, then `P x ≥ 0` for all `x ∈ S`. -/
theorem interior_contact_box_nonneg {m : ℕ} {S : Set (Fin m → ℝ)} (hS : Convex ℝ S)
    {P : (Fin m → ℝ) → ℝ} {grad : (Fin m → ℝ) → Fin m → ℝ}
    {hess : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ S)
    (hval : P x₀ = 0) (hgrad0 : grad x₀ = 0)
    (hderiv1 : ∀ x ∈ S, ∀ d : Fin m → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (x₀ + t • d) ∈ S →
      HasDerivAt (fun s => P (x₀ + s • d)) (d ⬝ᵥ grad (x₀ + t • d)) t)
    (hderiv2 : ∀ x ∈ S, ∀ d : Fin m → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (x₀ + t • d) ∈ S →
      HasDerivAt (fun s => d ⬝ᵥ grad (x₀ + s • d)) (d ⬝ᵥ (hess (x₀ + t • d) *ᵥ d)) t)
    (cert : GramCertificate m) (hw : cert.widthsOK) (hr : ∀ i, cert.rowOK i)
    (hsym : ∀ y ∈ S, (hess y).IsHermitian)
    (hbox : ∀ y ∈ S, ∀ i j, (cert.lower i j : ℝ) ≤ hess y i j ∧ hess y i j ≤ (cert.upper i j : ℝ)) :
    ∀ x ∈ S, 0 ≤ P x :=
  interior_contact_box_nonneg_of_posDef hS hx₀ hval hgrad0 hderiv1 hderiv2
    (fun y hy => cert.sound hw hr (hsym y hy) (hbox y hy))

/-! ### Gram-boundary contact box theorem (`t ≥ -√(u v)`) -/

/-- **Gram-Boundary Contact Box Theorem**: if `P(u, v, -√(u v)) ≥ 0` on the boundary face
    and `∂_t P ≥ 0` on the vertical segment `[-√(u v), t]`, then `P(u, v, t) ≥ 0` for every
    Gram-feasible point `t² ≤ u v` (`u, v ≥ 0`). -/
theorem boundary_contact_box_nonneg {P Pt : (Fin 3 → ℝ) → ℝ}
    {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hgram : t ^ 2 ≤ u * v)
    (hface : 0 ≤ P ![u, v, -Real.sqrt (u * v)])
    (hderiv : ∀ τ ∈ Set.Icc (-Real.sqrt (u * v)) t,
      HasDerivAt (fun s => P ![u, v, s]) (Pt ![u, v, τ]) τ)
    (hPt : ∀ τ ∈ Set.Icc (-Real.sqrt (u * v)) t, 0 ≤ Pt ![u, v, τ]) :
    0 ≤ P ![u, v, t] := by
  have ht_ge : -Real.sqrt (u * v) ≤ t := by
    have hsq : t ^ 2 ≤ (Real.sqrt (u * v)) ^ 2 := by
      rwa [Real.sq_sqrt (mul_nonneg hu hv)]
    have habs : |t| ≤ Real.sqrt (u * v) := by
      have h1 : |t| ^ 2 ≤ (Real.sqrt (u * v)) ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg t, Real.sqrt_nonneg (u * v)]
    linarith [(abs_le.mp habs).1]
  have hm : MonotoneOn (fun s => P ![u, v, s]) (Set.Icc (-Real.sqrt (u * v)) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt
    · exact fun τ hτ => (hderiv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτ' := interior_subset hτ
      rw [(hderiv τ hτ').deriv]
      exact hPt τ hτ'
  exact hface.trans (hm (Set.left_mem_Icc.mpr ht_ge) (Set.right_mem_Icc.mpr ht_ge) ht_ge)

/-! ### Ten-point near-antipodal `(x, y, e)` contact box theorem -/

/-- **Ten-Point Antipodal Contact Box Theorem**: in coordinates `x = p + q`, `y = q - p ≥ 0`,
    `e = t + p q ≥ 0` with `d = x² - 2 e > 0`, if `P(x, 0, 0) ≥ 2 x⁴ log x` along the
    `y = e = 0` diagonal, `P(x, y, 0) ≥ P(x, 0, 0)` (from the nonnegative even-in-`y`
    quotient), and `d P_e + 4 P + 2 d² ≥ 0` along `[0, e]`, then `d² log d ≤ P(x, y, e)`. -/
theorem antipodal_contact_box_nonneg {P Pe : ℝ → ℝ → ℝ → ℝ}
    {x y e : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hd : 0 < x ^ 2 - 2 * e)
    (hdiag : 2 * x ^ 4 * Real.log x ≤ P x 0 0)
    (heven : P x 0 0 ≤ P x y 0)
    (hderiv : ∀ τ ∈ Set.Icc 0 e, HasDerivAt (fun s => P x y s) (Pe x y τ) τ)
    (hinward : ∀ τ ∈ Set.Icc 0 e,
      0 ≤ (x ^ 2 - 2 * τ) * Pe x y τ + 4 * P x y τ + 2 * (x ^ 2 - 2 * τ) ^ 2) :
    (x ^ 2 - 2 * e) ^ 2 * Real.log (x ^ 2 - 2 * e) ≤ P x y e := by
  let d (τ : ℝ) : ℝ := x ^ 2 - 2 * τ
  let G (τ : ℝ) : ℝ := P x y τ / d τ ^ 2 - Real.log (d τ)
  have hd_pos (τ : ℝ) (hτ : τ ∈ Set.Icc 0 e) : 0 < d τ := by
    dsimp [d]
    linarith [hτ.2]
  have hG_deriv (τ : ℝ) (hτ : τ ∈ Set.Icc 0 e) :
      HasDerivAt G ((d τ * Pe x y τ + 4 * P x y τ + 2 * d τ ^ 2) / d τ ^ 3) τ := by
    have hd0 : d τ ≠ 0 := (hd_pos τ hτ).ne'
    have hdd : HasDerivAt d (-2) τ := by
      have h := (hasDerivAt_const τ (x ^ 2)).sub ((hasDerivAt_id τ).const_mul 2)
      convert h using 1
      ring
    have hdsq : HasDerivAt (fun s => d s ^ 2) (-4 * d τ) τ := by
      convert hdd.pow 2 using 1
      ring
    have hdiv := (hderiv τ hτ).div hdsq (pow_ne_zero 2 hd0)
    have hlog := (Real.hasDerivAt_log hd0).comp τ hdd
    convert hdiv.sub hlog using 1
    field_simp [hd0]
    ring
  have hG_mono : MonotoneOn G (Set.Icc 0 e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 e)
    · exact fun τ hτ => (hG_deriv τ hτ).continuousAt.continuousWithinAt
    · exact fun τ hτ => (hG_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτ' := interior_subset hτ
      rw [(hG_deriv τ hτ').deriv]
      exact div_nonneg (hinward τ hτ') (pow_nonneg (hd_pos τ hτ').le 3)
  have hG0 : 0 ≤ G 0 := by
    dsimp [G, d]
    rw [mul_zero, sub_zero, Real.log_pow, Nat.cast_ofNat]
    have hx4 : 0 < x ^ 4 := pow_pos hx 4
    have hxsq : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [hxsq, sub_nonneg, le_div_iff₀ hx4]
    have h1 : 2 * Real.log x * x ^ 4 = 2 * x ^ 4 * Real.log x := by ring
    rw [h1]
    exact hdiag.trans heven
  have hGe : 0 ≤ G e := hG0.trans (hG_mono (Set.left_mem_Icc.mpr he) (Set.right_mem_Icc.mpr he) he)
  dsimp [G, d] at hGe
  have hd2 : 0 < (x ^ 2 - 2 * e) ^ 2 := pow_pos hd 2
  have hle := (le_div_iff₀ hd2).mp (sub_nonneg.mp hGe)
  linarith

/-! ### Exact 2×2 and 3×3 rational interval LDLᵀ positive-definiteness certificates -/

private lemma sq_le_max_sq {b lo hi : ℝ} (hlo : lo ≤ b) (hhi : b ≤ hi) :
    b ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
  rcases le_or_gt 0 b with hb | hb
  · have : b ^ 2 ≤ hi ^ 2 := by nlinarith
    exact this.trans (le_max_right _ _)
  · have : b ^ 2 ≤ lo ^ 2 := by nlinarith
    exact this.trans (le_max_left _ _)

private lemma mul_in_corners {b c bLo bHi cLo cHi : ℝ}
    (hb1 : bLo ≤ b) (hb2 : b ≤ bHi) (hc1 : cLo ≤ c) (hc2 : c ≤ cHi) :
    min (min (bLo * cLo) (bLo * cHi)) (min (bHi * cLo) (bHi * cHi)) ≤ b * c ∧
      b * c ≤ max (max (bLo * cLo) (bLo * cHi)) (max (bHi * cLo) (bHi * cHi)) := by
  constructor
  · rcases le_or_gt 0 c with hc | hc
    · have h1 : bLo * c ≤ b * c := by nlinarith
      rcases le_or_gt 0 bLo with hbl | hbl
      · have h2 : bLo * cLo ≤ bLo * c := by nlinarith
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : bLo * cHi ≤ bLo * c := by nlinarith
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (h2.trans h1))
    · have h1 : bHi * c ≤ b * c := by nlinarith
      rcases le_or_gt 0 bHi with hbh | hbh
      · have h2 : bHi * cLo ≤ bHi * c := by nlinarith
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : bHi * cHi ≤ bHi * c := by nlinarith
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (h2.trans h1))
  · rcases le_or_gt 0 c with hc | hc
    · have h1 : b * c ≤ bHi * c := by nlinarith
      rcases le_or_gt 0 bHi with hbh | hbh
      · have h2 : bHi * c ≤ bHi * cHi := by nlinarith
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h2 : bHi * c ≤ bHi * cLo := by nlinarith
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : b * c ≤ bLo * c := by nlinarith
      rcases le_or_gt 0 bLo with hbl | hbl
      · have h2 : bLo * c ≤ bLo * cHi := by nlinarith
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have h2 : bLo * c ≤ bLo * cLo := by nlinarith
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma div_in_bounds {x xLo xHi a aLo aHi : ℝ}
    (hx1 : xLo ≤ x) (hx2 : x ≤ xHi) (ha0 : 0 < aLo) (ha1 : aLo ≤ a) (ha2 : a ≤ aHi) :
    min (xLo / aLo) (xLo / aHi) ≤ x / a ∧ x / a ≤ max (xHi / aLo) (xHi / aHi) := by
  have ha : 0 < a := lt_of_lt_of_le ha0 ha1
  have haHi : 0 < aHi := lt_of_lt_of_le ha ha2
  constructor
  · have h1 : xLo / a ≤ x / a := div_le_div_of_nonneg_right hx1 ha.le
    rcases le_or_gt 0 xLo with hxl | hxl
    · have h2 : xLo / aHi ≤ xLo / a := by rw [div_le_div_iff₀ haHi ha]; nlinarith
      exact (min_le_right _ _).trans (h2.trans h1)
    · have h2 : xLo / aLo ≤ xLo / a := by rw [div_le_div_iff₀ ha0 ha]; nlinarith
      exact (min_le_left _ _).trans (h2.trans h1)
  · have h1 : x / a ≤ xHi / a := div_le_div_of_nonneg_right hx2 ha.le
    rcases le_or_gt 0 xHi with hxh | hxh
    · have h2 : xHi / a ≤ xHi / aLo := by rw [div_le_div_iff₀ ha ha0]; nlinarith
      exact (h1.trans h2).trans (le_max_left _ _)
    · have h2 : xHi / a ≤ xHi / aHi := by rw [div_le_div_iff₀ ha haHi]; nlinarith
      exact (h1.trans h2).trans (le_max_right _ _)

/-- Exact rational interval box for a 2×2 real symmetric matrix, certified positive definite via LDLᵀ. -/
structure IntervalLDL2 where
  lower : Fin 2 → Fin 2 → ℚ
  upper : Fin 2 → Fin 2 → ℚ

def dyadicLDL2 (bits : ℕ) (lo hi : Fin 2 → Fin 2 → ℤ) : IntervalLDL2 where
  lower i j := (lo i j : ℚ) / 2 ^ bits
  upper i j := (hi i j : ℚ) / 2 ^ bits

def IntervalLDL2.d1Lower (c : IntervalLDL2) : ℚ :=
  c.lower 1 1 - max (c.lower 0 1 ^ 2) (c.upper 0 1 ^ 2) / c.lower 0 0

def IntervalLDL2.ok (c : IntervalLDL2) : Prop :=
  0 < c.lower 0 0 ∧ 0 < c.d1Lower

instance (c : IntervalLDL2) : Decidable c.ok :=
  inferInstanceAs (Decidable (0 < c.lower 0 0 ∧ 0 < c.d1Lower))

/-- Every 2×2 real symmetric matrix enclosed by a checked `IntervalLDL2` box is positive definite. -/
theorem IntervalLDL2.sound (c : IntervalLDL2) (hok : c.ok) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : H.IsHermitian)
    (hb : ∀ i j, (c.lower i j : ℝ) ≤ H i j ∧ H i j ≤ (c.upper i j : ℝ)) :
    H.PosDef := by
  have haLo : (0 : ℝ) < c.lower 0 0 := by exact_mod_cast hok.1
  have hd1Lo : (0 : ℝ) < c.d1Lower := by exact_mod_cast hok.2
  have ha : 0 < H 0 0 := lt_of_lt_of_le haLo (hb 0 0).1
  have hbSq : H 0 1 ^ 2 ≤ max ((c.lower 0 1 : ℝ) ^ 2) ((c.upper 0 1 : ℝ) ^ 2) :=
    sq_le_max_sq (hb 0 1).1 (hb 0 1).2
  have hdiv : H 0 1 ^ 2 / H 0 0 ≤
      max ((c.lower 0 1 : ℝ) ^ 2) ((c.upper 0 1 : ℝ) ^ 2) / (c.lower 0 0 : ℝ) := by
    rw [div_le_div_iff₀ ha haLo]
    have hnn : 0 ≤ H 0 1 ^ 2 := sq_nonneg _
    nlinarith [(hb 0 0).1]
  have hd1 : 0 < H 1 1 - H 0 1 ^ 2 / H 0 0 := by
    have hcast : (c.d1Lower : ℝ) = (c.lower 1 1 : ℝ) -
        max ((c.lower 0 1 : ℝ) ^ 2) ((c.upper 0 1 : ℝ) ^ 2) / (c.lower 0 0 : ℝ) := by
      simp [IntervalLDL2.d1Lower]
    linarith [(hb 1 1).1]
  have hsym10 : H 1 0 = H 0 1 := by simpa using hs.apply 0 1
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro x hx
  have hform : star x ⬝ᵥ (H *ᵥ x) =
      H 0 0 * (x 0 + (H 0 1 / H 0 0) * x 1) ^ 2 + (H 1 1 - H 0 1 ^ 2 / H 0 0) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, hsym10]
    field_simp [ha.ne']
    ring
  rw [hform]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> simp [h0, hx1]
    simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_pos ha (sq_pos_of_ne_zero hx0)
  · have t1 : 0 ≤ H 0 0 * (x 0 + (H 0 1 / H 0 0) * x 1) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have t2 : 0 < (H 1 1 - H 0 1 ^ 2 / H 0 0) * x 1 ^ 2 := mul_pos hd1 (sq_pos_of_ne_zero hx1)
    linarith

/-- Exact rational interval box for a 3×3 real symmetric matrix, certified positive definite via LDLᵀ. -/
structure IntervalLDL3 where
  lower : Fin 3 → Fin 3 → ℚ
  upper : Fin 3 → Fin 3 → ℚ

def dyadicLDL3 (bits : ℕ) (lo hi : Fin 3 → Fin 3 → ℤ) : IntervalLDL3 where
  lower i j := (lo i j : ℚ) / 2 ^ bits
  upper i j := (hi i j : ℚ) / 2 ^ bits

def IntervalLDL3.d1Lower (c : IntervalLDL3) : ℚ :=
  c.lower 1 1 - max (c.lower 0 1 ^ 2) (c.upper 0 1 ^ 2) / c.lower 0 0

def IntervalLDL3.bcLo (c : IntervalLDL3) : ℚ :=
  min (min (c.lower 0 1 * c.lower 0 2) (c.lower 0 1 * c.upper 0 2))
      (min (c.upper 0 1 * c.lower 0 2) (c.upper 0 1 * c.upper 0 2))

def IntervalLDL3.bcHi (c : IntervalLDL3) : ℚ :=
  max (max (c.lower 0 1 * c.lower 0 2) (c.lower 0 1 * c.upper 0 2))
      (max (c.upper 0 1 * c.lower 0 2) (c.upper 0 1 * c.upper 0 2))

def IntervalLDL3.qLo (c : IntervalLDL3) : ℚ :=
  min (c.bcLo / c.lower 0 0) (c.bcLo / c.upper 0 0)

def IntervalLDL3.qHi (c : IntervalLDL3) : ℚ :=
  max (c.bcHi / c.lower 0 0) (c.bcHi / c.upper 0 0)

def IntervalLDL3.numLo (c : IntervalLDL3) : ℚ := c.lower 1 2 - c.qHi
def IntervalLDL3.numHi (c : IntervalLDL3) : ℚ := c.upper 1 2 - c.qLo

def IntervalLDL3.d2Lower (c : IntervalLDL3) : ℚ :=
  c.lower 2 2 - max (c.lower 0 2 ^ 2) (c.upper 0 2 ^ 2) / c.lower 0 0 -
    max (c.numLo ^ 2) (c.numHi ^ 2) / c.d1Lower

def IntervalLDL3.ok (c : IntervalLDL3) : Prop :=
  0 < c.lower 0 0 ∧ c.lower 0 0 ≤ c.upper 0 0 ∧ 0 < c.d1Lower ∧ 0 < c.d2Lower

instance (c : IntervalLDL3) : Decidable c.ok :=
  inferInstanceAs (Decidable (0 < c.lower 0 0 ∧ c.lower 0 0 ≤ c.upper 0 0 ∧ 0 < c.d1Lower ∧ 0 < c.d2Lower))

private lemma ldl3_identity (a b c d e f x0 x1 x2 : ℝ) (ha : a ≠ 0)
    (hd1 : d - b ^ 2 / a ≠ 0) :
    let d1 := d - b ^ 2 / a
    let num := e - b * c / a
    let d2 := f - c ^ 2 / a - num ^ 2 / d1
    x0 * (a * x0 + b * x1 + c * x2) + x1 * (b * x0 + d * x1 + e * x2) +
        x2 * (c * x0 + e * x1 + f * x2) =
      a * (x0 + (b / a) * x1 + (c / a) * x2) ^ 2 +
        d1 * (x1 + (num / d1) * x2) ^ 2 + d2 * x2 ^ 2 := by
  intro d1 num d2
  have h1 : a * (x0 + (b / a) * x1 + (c / a) * x2) ^ 2 =
      a * x0 ^ 2 + 2 * b * x0 * x1 + 2 * c * x0 * x2 + (b ^ 2 / a) * x1 ^ 2 +
        2 * (b * c / a) * x1 * x2 + (c ^ 2 / a) * x2 ^ 2 := by
    field_simp [ha]; ring
  have h2 : d1 * (x1 + (num / d1) * x2) ^ 2 =
      d1 * x1 ^ 2 + 2 * num * x1 * x2 + (num ^ 2 / d1) * x2 ^ 2 := by
    have hd1' : d1 ≠ 0 := hd1
    field_simp [hd1']; ring
  rw [h1, h2]
  dsimp [d2, num, d1]
  ring

/-- Every 3×3 real symmetric matrix enclosed by a checked `IntervalLDL3` box is positive definite. -/
theorem IntervalLDL3.sound (c : IntervalLDL3) (hok : c.ok) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hs : H.IsHermitian)
    (hb : ∀ i j, (c.lower i j : ℝ) ≤ H i j ∧ H i j ≤ (c.upper i j : ℝ)) :
    H.PosDef := by
  obtain ⟨h1, h2, h3, h4⟩ := hok
  have haLo : (0 : ℝ) < c.lower 0 0 := by exact_mod_cast h1
  have hd1Lo : (0 : ℝ) < c.d1Lower := by exact_mod_cast h3
  have hd2Lo : (0 : ℝ) < c.d2Lower := by exact_mod_cast h4
  have ha : 0 < H 0 0 := lt_of_lt_of_le haLo (hb 0 0).1
  have hbSq : H 0 1 ^ 2 ≤ max ((c.lower 0 1 : ℝ) ^ 2) ((c.upper 0 1 : ℝ) ^ 2) :=
    sq_le_max_sq (hb 0 1).1 (hb 0 1).2
  have hcSq : H 0 2 ^ 2 ≤ max ((c.lower 0 2 : ℝ) ^ 2) ((c.upper 0 2 : ℝ) ^ 2) :=
    sq_le_max_sq (hb 0 2).1 (hb 0 2).2
  have hdivB : H 0 1 ^ 2 / H 0 0 ≤
      max ((c.lower 0 1 : ℝ) ^ 2) ((c.upper 0 1 : ℝ) ^ 2) / (c.lower 0 0 : ℝ) := by
    rw [div_le_div_iff₀ ha haLo]
    nlinarith [sq_nonneg (H 0 1), (hb 0 0).1]
  have hdivC : H 0 2 ^ 2 / H 0 0 ≤
      max ((c.lower 0 2 : ℝ) ^ 2) ((c.upper 0 2 : ℝ) ^ 2) / (c.lower 0 0 : ℝ) := by
    rw [div_le_div_iff₀ ha haLo]
    nlinarith [sq_nonneg (H 0 2), (hb 0 0).1]
  let d1 : ℝ := H 1 1 - H 0 1 ^ 2 / H 0 0
  have hd1_ge : (c.d1Lower : ℝ) ≤ d1 := by
    have hcast : (c.d1Lower : ℝ) = (c.lower 1 1 : ℝ) -
        max ((c.lower 0 1 : ℝ) ^ 2) ((c.upper 0 1 : ℝ) ^ 2) / (c.lower 0 0 : ℝ) := by
      simp only [IntervalLDL3.d1Lower, Rat.cast_sub, Rat.cast_div, Rat.cast_max, Rat.cast_pow]
    dsimp [d1]
    linarith [(hb 1 1).1]
  have hd1 : 0 < d1 := lt_of_lt_of_le hd1Lo hd1_ge
  have hbc : (c.bcLo : ℝ) ≤ H 0 1 * H 0 2 ∧ H 0 1 * H 0 2 ≤ (c.bcHi : ℝ) := by
    have h := mul_in_corners (hb 0 1).1 (hb 0 1).2 (hb 0 2).1 (hb 0 2).2
    simpa only [IntervalLDL3.bcLo, IntervalLDL3.bcHi, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using h
  have hq : (c.qLo : ℝ) ≤ H 0 1 * H 0 2 / H 0 0 ∧ H 0 1 * H 0 2 / H 0 0 ≤ (c.qHi : ℝ) := by
    have h := div_in_bounds hbc.1 hbc.2 haLo (hb 0 0).1 (hb 0 0).2
    simpa only [IntervalLDL3.qLo, IntervalLDL3.qHi, Rat.cast_min, Rat.cast_max, Rat.cast_div] using h
  let num : ℝ := H 1 2 - H 0 1 * H 0 2 / H 0 0
  have hnum : (c.numLo : ℝ) ≤ num ∧ num ≤ (c.numHi : ℝ) := by
    have hnl : (c.numLo : ℝ) = (c.lower 1 2 : ℝ) - (c.qHi : ℝ) := by
      simp only [IntervalLDL3.numLo, Rat.cast_sub]
    have hnh : (c.numHi : ℝ) = (c.upper 1 2 : ℝ) - (c.qLo : ℝ) := by
      simp only [IntervalLDL3.numHi, Rat.cast_sub]
    dsimp [num]
    exact ⟨by linarith [(hb 1 2).1, hq.2], by linarith [(hb 1 2).2, hq.1]⟩
  have hnumSq : num ^ 2 ≤ max ((c.numLo : ℝ) ^ 2) ((c.numHi : ℝ) ^ 2) := sq_le_max_sq hnum.1 hnum.2
  have hdivNum : num ^ 2 / d1 ≤ max ((c.numLo : ℝ) ^ 2) ((c.numHi : ℝ) ^ 2) / (c.d1Lower : ℝ) := by
    rw [div_le_div_iff₀ hd1 hd1Lo]
    nlinarith [sq_nonneg num, hd1_ge]
  let d2 : ℝ := H 2 2 - H 0 2 ^ 2 / H 0 0 - num ^ 2 / d1
  have hd2 : 0 < d2 := by
    have hcast : (c.d2Lower : ℝ) = (c.lower 2 2 : ℝ) -
        max ((c.lower 0 2 : ℝ) ^ 2) ((c.upper 0 2 : ℝ) ^ 2) / (c.lower 0 0 : ℝ) -
        max ((c.numLo : ℝ) ^ 2) ((c.numHi : ℝ) ^ 2) / (c.d1Lower : ℝ) := by
      simp only [IntervalLDL3.d2Lower, Rat.cast_sub, Rat.cast_div, Rat.cast_max, Rat.cast_pow]
    dsimp [d2]
    linarith [(hb 2 2).1]
  have h10 : H 1 0 = H 0 1 := by simpa using hs.apply 0 1
  have h20 : H 2 0 = H 0 2 := by simpa using hs.apply 0 2
  have h21 : H 2 1 = H 1 2 := by simpa using hs.apply 1 2
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro x hx
  have hform : star x ⬝ᵥ (H *ᵥ x) =
      H 0 0 * (x 0 + (H 0 1 / H 0 0) * x 1 + (H 0 2 / H 0 0) * x 2) ^ 2 +
      d1 * (x 1 + (num / d1) * x 2) ^ 2 + d2 * x 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      h10, h20, h21]
    exact ldl3_identity (H 0 0) (H 0 1) (H 0 2) (H 1 1) (H 1 2) (H 2 2) (x 0) (x 1) (x 2)
      ha.ne' hd1.ne'
  rw [hform]
  by_cases hx2 : x 2 = 0
  · by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1, hx2]
      simp only [hx1, hx2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_pos ha (sq_pos_of_ne_zero hx0)
    · simp only [hx2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have t1 : 0 ≤ H 0 0 * (x 0 + H 0 1 / H 0 0 * x 1) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have t2 : 0 < d1 * x 1 ^ 2 := mul_pos hd1 (sq_pos_of_ne_zero hx1)
      linarith
  · have t1 : 0 ≤ H 0 0 * (x 0 + (H 0 1 / H 0 0) * x 1 + (H 0 2 / H 0 0) * x 2) ^ 2 :=
      mul_nonneg ha.le (sq_nonneg _)
    have t2 : 0 ≤ d1 * (x 1 + (num / d1) * x 2) ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
    have t3 : 0 < d2 * x 2 ^ 2 := mul_pos hd2 (sq_pos_of_ne_zero hx2)
    linarith

end Mordell
