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
  have hpos (y : Fin m → ℝ) (hy : y ∈ S) : (hess y).PosDef :=
    cert.sound hw hr (hsym y hy) (hbox y hy)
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

end Mordell
