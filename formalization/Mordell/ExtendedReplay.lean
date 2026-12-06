import Mordell.GridBernsteinReplay

/-! Extended Bernstein replay supporting quadratic log-deficit leaves (`Q`),
    certified local contact box leaves (`a..n`), and ten-point cleared-cubic leaves. -/

open scoped BigOperators

noncomputable section

namespace Mordell

/-! ### Quadratic log-deficit leaf (`Q` action of the twelve-point sharp cover) -/

/-- Exact degree-2 polynomial expansion of `upper - s - s² / 2` where `s = 1 - d / a`
    and `d = x₀ + x₁ - 2 x₂`. -/
def quadraticLogTerms (a upper : ℚ) : PowerTerms 3 ℚ :=
  [ (![0, 0, 0], upper - 3 / 2),
    (![1, 0, 0], 2 / a),
    (![0, 1, 0], 2 / a),
    (![0, 0, 1], -4 / a),
    (![2, 0, 0], -1 / (2 * a ^ 2)),
    (![0, 2, 0], -1 / (2 * a ^ 2)),
    (![0, 0, 2], -2 / a ^ 2),
    (![1, 1, 0], -1 / a ^ 2),
    (![1, 0, 1], 2 / a ^ 2),
    (![0, 1, 1], 2 / a ^ 2) ]

theorem quadraticLogTerms_degree (a upper : ℚ) (d : Fin 3 → ℕ) (hd : ∀ j, 2 ≤ d j) :
    ∀ t ∈ quadraticLogTerms a upper, ∀ j, t.1 j ≤ d j := by
  intro t ht j
  simp only [quadraticLogTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases j <;> dsimp only <;> exact le_trans (by decide) (hd _)

theorem quadraticLogTerms_eval {a upper : ℚ} (ha : 0 < a) (x : Fin 3 → ℝ) :
    powerEval (castPowerTerms (quadraticLogTerms a upper)) x =
      (upper : ℝ) - (1 - gapDistance x / (a : ℝ)) - (1 - gapDistance x / (a : ℝ)) ^ 2 / 2 := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [powerEval, castPowerTerms, quadraticLogTerms, Fin.prod_univ_three, gapDistance]
  field_simp [ha0]
  ring

/-- Decidable check for a quadratic log-deficit leaf (`Q` action) on packed Bernstein controls. -/
def gridQuadraticOK (terms : ℕ) (d : Fin 3 → ℕ) (b : RationalBox 3) (packed : ℕ) (upper : ℚ) : Prop :=
  let a := maxDistance b
  0 < a ∧ logUpperRat terms a ≤ upper ∧
    ∀ i, powerControls d b.lower b.upper (quadraticLogTerms a upper) i ≤ gridControls d packed i

instance (terms : ℕ) (d : Fin 3 → ℕ) (b : RationalBox 3) (packed : ℕ) (upper : ℚ) :
    Decidable (gridQuadraticOK terms d b packed upper) :=
  inferInstanceAs (Decidable (0 < maxDistance b ∧ logUpperRat terms (maxDistance b) ≤ upper ∧
    ∀ i, powerControls d b.lower b.upper (quadraticLogTerms (maxDistance b) upper) i ≤
      gridControls d packed i))

theorem gridQuadraticOK_sound {terms : ℕ} {d : Fin 3 → ℕ} (hd : ∀ j, 2 ≤ d j)
    {b : RationalBox 3} {packed : ℕ} {upper : ℚ}
    (h : gridQuadraticOK terms d b packed upper) {H : (Fin 3 → ℝ) → ℝ}
    (henv : GridEnvelope d b packed H) {x : Fin 3 → ℝ} (hx : b.Contains x) (hdx : 0 < gapDistance x) :
    Real.log (gapDistance x) ≤ H x := by
  obtain ⟨ha, hu, hc⟩ := h
  have hle_max : gapDistance x ≤ (maxDistance b : ℝ) := by
    simp only [gapDistance, maxDistance, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have h0 : x 0 ≤ (b.upper 0 : ℝ) := (hx 0).2
    have h1 : x 1 ≤ (b.upper 1 : ℝ) := (hx 1).2
    have h2 : (b.lower 2 : ℝ) ≤ x 2 := (hx 2).1
    linarith
  have hlog := log_deficit_quadratic_rat ha hdx hle_max terms
  have hu' : (logUpperRat terms (maxDistance b) : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hu
  have hpoly := power_le_of_lower_controls d b (quadraticLogTerms (maxDistance b) upper)
    (gridControls d packed) H (quadraticLogTerms_degree _ _ d hd) hc henv x hx
  rw [quadraticLogTerms_eval ha] at hpoly
  linarith

/-! ### Cleared-cubic log upper bound leaf (ten-point `R = d² h` cover) -/

/-- Exact degree-3 polynomial expansion of the cleared-cubic log majorant
    `d³ / (3 a) + (upper + 1/2) d² - a d + a² / 6` in `(x₀, x₁, x₂)`. -/
def clearedCubicLogTerms (a upper : ℚ) : PowerTerms 3 ℚ :=
  let c2 := upper + 1 / 2
  let c3 := 1 / (3 * a)
  [ (![0, 0, 0], a ^ 2 / 6),
    (![1, 0, 0], -a),
    (![0, 1, 0], -a),
    (![0, 0, 1], 2 * a),
    (![2, 0, 0], c2),
    (![0, 2, 0], c2),
    (![0, 0, 2], 4 * c2),
    (![1, 1, 0], 2 * c2),
    (![1, 0, 1], -4 * c2),
    (![0, 1, 1], -4 * c2),
    (![3, 0, 0], c3),
    (![0, 3, 0], c3),
    (![0, 0, 3], -8 * c3),
    (![2, 1, 0], 3 * c3),
    (![1, 2, 0], 3 * c3),
    (![2, 0, 1], -6 * c3),
    (![0, 2, 1], -6 * c3),
    (![1, 0, 2], 12 * c3),
    (![0, 1, 2], 12 * c3),
    (![1, 1, 1], -12 * c3) ]

theorem clearedCubicLogTerms_degree (a upper : ℚ) (d : Fin 3 → ℕ) (hd : ∀ j, 3 ≤ d j) :
    ∀ t ∈ clearedCubicLogTerms a upper, ∀ j, t.1 j ≤ d j := by
  intro t ht j
  simp only [clearedCubicLogTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases j <;> dsimp only <;> exact le_trans (by decide) (hd _)

theorem clearedCubicLogTerms_eval {a upper : ℚ} (ha : 0 < a) (x : Fin 3 → ℝ) :
    powerEval (castPowerTerms (clearedCubicLogTerms a upper)) x =
      ((upper : ℝ) + 3 / 2) * gapDistance x ^ 2 - 2 * (a : ℝ) * gapDistance x +
        (a : ℝ) ^ 2 / 2 + (gapDistance x - (a : ℝ)) ^ 3 / (3 * (a : ℝ)) := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [powerEval, castPowerTerms, clearedCubicLogTerms, Fin.prod_univ_three, gapDistance]
  field_simp [ha0]
  ring

/-- Soundness of the ten-point cleared-cubic Bernstein leaf rule on `R = d² h`. -/
theorem clearedCubic_controls_sound (terms : ℕ) {a upper : ℚ} (ha : 0 < a)
    (hu : logUpperRat terms a ≤ upper) (d : Fin 3 → ℕ) (hd : ∀ j, 3 ≤ d j)
    (b : RationalBox 3) (c : GridIndex d → ℚ) (R : (Fin 3 → ℝ) → ℝ)
    (hc : ∀ i, powerControls d b.lower b.upper (clearedCubicLogTerms a upper) i ≤ c i)
    (hR : ∀ u, (∀ j, 0 ≤ u j ∧ u j ≤ 1) →
      tensorBernstein d (fun i => (c i : ℝ)) u ≤
        R (fun j => (b.lower j : ℝ) + ((b.upper j : ℝ) - b.lower j) * u j)) :
    ∀ x, b.Contains x → 0 < gapDistance x → gapDistance x ^ 2 * Real.log (gapDistance x) ≤ R x := by
  intro x hx hdx
  have hlog := cleared_cubic_log_rat ha hdx terms
  have hu' : (logUpperRat terms a : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hu
  have hpoly := power_le_of_lower_controls d b (clearedCubicLogTerms a upper) c R
    (clearedCubicLogTerms_degree a upper d hd) hc hR x hx
  rw [clearedCubicLogTerms_eval ha] at hpoly
  have hmul : (logUpperRat terms a : ℝ) * gapDistance x ^ 2 ≤ (upper : ℝ) * gapDistance x ^ 2 :=
    mul_le_mul_of_nonneg_right hu' (sq_nonneg _)
  nlinarith

/-! ### Full five-action replay tree (`P`, `A`, `Q`, `a..n`, `0/1/2`) -/

/-- Extended Bernstein prefix tree supporting all five leaf/branch rules of the sharp
    twelve-point cover (`P` prune, `A` tangent, `Q` quadratic, `a..n` local contact box,
    and `0/1/2` bisection). -/
inductive ExtendedTree where
  | pruned
  | tangent (log : LogKnot)
  | quadratic (upper : ℚ)
  | localBox (index : ℕ)
  | split (axis : Fin 3) (leftPacked : ℕ) (left : ExtendedTree) (rightPacked : ℕ) (right : ExtendedTree)

def ExtendedTree.traceCode : ExtendedTree → List Char
  | .pruned => ['P']
  | .tangent _ => ['A']
  | .quadratic _ => ['Q']
  | .localBox idx => [Char.ofNat ('a'.toNat + idx)]
  | .split a _ left _ right => Char.ofNat ('0'.toNat + a.val) :: (left.traceCode ++ right.traceCode)

def GridTree.toExtended : GridTree → ExtendedTree
  | .pruned => .pruned
  | .tangent log => .tangent log
  | .split a ml left mr right => .split a ml left.toExtended mr right.toExtended

def ExtendedTree.accept (terms : ℕ) (d : Fin 3 → ℕ) (minDistance : ℚ) (ordered : Bool)
    (localBoxes : List (RationalBox 3)) (b : RationalBox 3) (packed : ℕ) : ExtendedTree → Bool
  | .pruned => gramPrune minDistance ordered b
  | .tangent log => decide (gridLogOK terms d b packed log)
  | .quadratic upper => decide (gridQuadraticOK terms d b packed upper)
  | .localBox idx =>
      match localBoxes[idx]? with
      | some box => box.includes b
      | none => false
  | .split a ml left mr right =>
      decide (gridSplitOK d a false packed ml) &&
      left.accept terms d minDistance ordered localBoxes (b.left a) ml &&
      decide (gridSplitOK d a true packed mr) &&
      right.accept terms d minDistance ordered localBoxes (b.right a) mr

theorem ExtendedTree.accept_split {terms : ℕ} {d : Fin 3 → ℕ} {minDistance : ℚ} {ordered : Bool}
    {localBoxes : List (RationalBox 3)} {b : RationalBox 3} {packed ml mr : ℕ} {a : Fin 3}
    {left right : ExtendedTree}
    (hl : gridSplitOK d a false packed ml)
    (hlt : left.accept terms d minDistance ordered localBoxes (b.left a) ml = true)
    (hr : gridSplitOK d a true packed mr)
    (hrt : right.accept terms d minDistance ordered localBoxes (b.right a) mr = true) :
    (ExtendedTree.split a ml left mr right).accept terms d minDistance ordered localBoxes b packed = true := by
  simp only [ExtendedTree.accept, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨⟨⟨hl, hlt⟩, hr⟩, hrt⟩

/-- **Full Five-Action Replay Soundness Theorem**: if an `ExtendedTree` is accepted on root box `b`
    with lower Bernstein envelope `H` and every listed local contact box satisfies `log d ≤ H`,
    then `log d ≤ H` holds on the entire physical domain inside `b`. -/
theorem ExtendedTree.sound {terms : ℕ} {d : Fin 3 → ℕ} (hd : ∀ j, 2 ≤ d j)
    {minDistance : ℚ} (hmin : 0 < minDistance) {ordered : Bool}
    {localBoxes : List (RationalBox 3)} {H : (Fin 3 → ℝ) → ℝ}
    (hlocal : ∀ (idx : ℕ) (box : RationalBox 3), localBoxes[idx]? = some box →
      ∀ x, box.Contains x → gramPairDomain (minDistance : ℝ) ordered x →
        Real.log (gapDistance x) ≤ H x)
    (tree : ExtendedTree) {b : RationalBox 3} {packed : ℕ}
    (h : tree.accept terms d minDistance ordered localBoxes b packed = true)
    (henv : GridEnvelope d b packed H) :
    ∀ x, b.Contains x → gramPairDomain (minDistance : ℝ) ordered x →
      Real.log (gapDistance x) ≤ H x := by
  induction tree generalizing b packed with
  | pruned => exact fun _ hx hp => (gramPrune_sound h hx hp).elim
  | tangent log =>
    intro x hx hp
    have h₀ : (0 : ℝ) < (minDistance : ℝ) := by exact_mod_cast hmin
    have hd1 : ∀ j, 1 ≤ d j := fun j => le_trans (by decide) (hd j)
    exact gridLogOK_sound hd1 (of_decide_eq_true h) henv hx (h₀.trans_le hp.2.2.2.1)
  | quadratic upper =>
    intro x hx hp
    have h₀ : (0 : ℝ) < (minDistance : ℝ) := by exact_mod_cast hmin
    exact gridQuadraticOK_sound hd (of_decide_eq_true h) henv hx (h₀.trans_le hp.2.2.2.1)
  | localBox idx =>
    intro x hx hp
    simp only [accept] at h
    cases hbox : localBoxes[idx]? with
    | none => simp [hbox] at h
    | some box =>
      simp only [hbox] at h
      exact hlocal idx box hbox x (RationalBox.includes_sound h hx) hp
  | split a ml left mr right lh rh =>
    simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hlt⟩, hr⟩, hrt⟩ := h
    intro x hx hp
    rcases RationalBox.contained_in_children hx a with hxl | hxr
    · exact lh hlt (gridEnvelope_half henv hl) x hxl hp
    · exact rh hrt (gridEnvelope_half henv hr) x hxr hp

end Mordell
