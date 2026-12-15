import Mordell.BernsteinInit
import Mordell.ExtendedReplay

/-! General kernel-verified SWAR (SIMD-within-a-register) 3D packed-lane Bernstein replay engine.

    Stores an entire `(d₀+1) × (d₁+1) × (d₂+1)` tensor of fixed-point lower Bernstein control
    values inside a single `ℕ` with `W`-bit lanes, using constant-count bit-parallel de Casteljau
    midpoint subdivision, fast 4-multiplication linear ramp tangent checks, fixed-point 96-bit
    logarithm upper bounds, dyadic box coordinates, and path-chained streaming prefix-tree replay. -/

open scoped BigOperators

namespace Mordell
namespace PackedSWAR

/-! ### Part 1: Bit-level SWAR lane algebra -/

/-- Extract the `k`-th `W`-bit lane from a packed natural number `x`. -/
def lane (W k x : ℕ) : ℕ := (x >>> (W * k)) % 2 ^ W

/-- `x` stores `N` lanes of width `W`, each strictly below `bound`, with all higher bits zero. -/
def LanesBelow (W N bound x : ℕ) : Prop :=
  (∀ k < N, lane W k x < bound) ∧ x < 2 ^ (W * N)

lemma lane_lt_two_pow (W k x : ℕ) : lane W k x < 2 ^ W :=
  Nat.mod_lt _ (by positivity)

lemma lane_eq_div_mod (W k x : ℕ) : lane W k x = (x / 2 ^ (W * k)) % 2 ^ W := by
  simp [lane, Nat.shiftRight_eq_div_pow]

lemma testBit_lane (W k x j : ℕ) (hj : j < W) :
    (lane W k x).testBit j = x.testBit (W * k + j) := by
  simp only [lane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and, Nat.testBit_shiftRight]

lemma testBit_lane_ge (W k x j : ℕ) (hj : W ≤ j) :
    (lane W k x).testBit j = false :=
  Nat.testBit_lt_two_pow ((lane_lt_two_pow W k x).trans_le (Nat.pow_le_pow_right (by decide) hj))

lemma lane_eq_zero_of_lt {W N k x : ℕ} (hx : x < 2 ^ (W * N)) (hk : N ≤ k) :
    lane W k x = 0 := by
  rw [lane_eq_div_mod]
  have hle : 2 ^ (W * N) ≤ 2 ^ (W * k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hk)
  rw [Nat.div_eq_of_lt (hx.trans_le hle), Nat.zero_mod]

lemma lanesBelow_mono {W N b₁ b₂ x : ℕ} (h : b₁ ≤ b₂) (hx : LanesBelow W N b₁ x) :
    LanesBelow W N b₂ x :=
  ⟨fun k hk => (hx.1 k hk).trans_le h, hx.2⟩

lemma eq_of_lane_eq {W N x y : ℕ} (hW : 0 < W) (hx : x < 2 ^ (W * N)) (hy : y < 2 ^ (W * N))
    (h : ∀ k < N, lane W k x = lane W k y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W * N
  · have hq : b / W < N := Nat.div_lt_of_lt_mul hb
    have hr : b % W < W := Nat.mod_lt b hW
    have hdiv : W * (b / W) + b % W = b := Nat.div_add_mod b W
    rw [← hdiv, ← testBit_lane W (b / W) x (b % W) hr, ← testBit_lane W (b / W) y (b % W) hr, h _ hq]
  · have hge : W * N ≤ b := Nat.le_of_not_lt hb
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hge)),
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hge))]

lemma lane_and (W k x y : ℕ) : lane W k (x &&& y) = lane W k x &&& lane W k y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < W
  · rw [testBit_lane W k _ j hj, testBit_lane W k x j hj, testBit_lane W k y j hj, Nat.testBit_and]
  · have hge : W ≤ j := Nat.le_of_not_lt hj
    rw [testBit_lane_ge W k _ j hge, testBit_lane_ge W k x j hge, testBit_lane_ge W k y j hge]; rfl

lemma lane_or (W k x y : ℕ) : lane W k (x ||| y) = lane W k x ||| lane W k y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  by_cases hj : j < W
  · rw [testBit_lane W k _ j hj, testBit_lane W k x j hj, testBit_lane W k y j hj, Nat.testBit_or]
  · have hge : W ≤ j := Nat.le_of_not_lt hj
    rw [testBit_lane_ge W k _ j hge, testBit_lane_ge W k x j hge, testBit_lane_ge W k y j hge]; rfl

lemma and_lt_two_pow_left {x y m : ℕ} (hx : x < 2 ^ m) : x &&& y < 2 ^ m :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma and_lt_two_pow_right {x y m : ℕ} (hy : y < 2 ^ m) : x &&& y < 2 ^ m :=
  lt_of_le_of_lt Nat.and_le_right hy

lemma or_lt_two_pow {x y m : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) : x ||| y < 2 ^ m :=
  Nat.or_lt_two_pow hx hy

lemma lane_shiftRight_lanes (W s k x : ℕ) : lane W k (x >>> (W * s)) = lane W (k + s) x := by
  simp only [lane_eq_div_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

lemma lane_shiftLeft_lanes (W s k x : ℕ) :
    lane W k (x <<< (W * s)) = if s ≤ k then lane W (k - s) x else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · rw [testBit_lane W k _ j hj, Nat.testBit_shiftLeft]
    by_cases hsk : s ≤ k
    · rw [if_pos hsk, testBit_lane W (k - s) x j hj]
      have hge : W * s ≤ W * k + j := le_trans (Nat.mul_le_mul_left W hsk) (Nat.le_add_right _ _)
      have hsub : W * k + j - W * s = W * (k - s) + j := by
        rw [Nat.sub_add_comm (Nat.mul_le_mul_left W hsk), Nat.mul_sub_left_distrib]
      simp [hge, hsub]
    · rw [if_neg hsk, Nat.zero_testBit]
      have hlt : W * k + j < W * s := by
        have hk1 : k + 1 ≤ s := by omega
        have := Nat.mul_le_mul_left W hk1
        linarith
      simp [Nat.not_le_of_gt hlt]
  · have hge : W ≤ j := Nat.le_of_not_lt hj
    rw [testBit_lane_ge W k _ j hge]
    split_ifs
    · rw [testBit_lane_ge W _ x j hge]
    · simp

lemma lane_shiftRight_one_mod (W k x : ℕ) (hW : 1 ≤ W) :
    lane W k (x >>> 1) % 2 ^ (W - 1) = lane W k x / 2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two]
  by_cases hj : j < W - 1
  · have hjW : j < W := by omega
    have hj1W : j + 1 < W := by omega
    rw [decide_eq_true hj, Bool.true_and, testBit_lane W k _ j hjW, Nat.testBit_shiftRight,
      testBit_lane W k x (j + 1) hj1W]
    congr 1; omega
  · rw [decide_eq_false hj, Bool.false_and]
    have hge : W ≤ j + 1 := by omega
    rw [testBit_lane_ge W k x (j + 1) hge]

lemma lane_shiftRight_one_and_low (W k x : ℕ) (hW : 1 ≤ W) :
    lane W k (x >>> 1) &&& (2 ^ (W - 1) - 1) = lane W k x / 2 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, lane_shiftRight_one_mod W k x hW]

private lemma lane_zero (W x : ℕ) : lane W 0 x = x % 2 ^ W := by
  simp [lane]

private lemma lane_succ_eq_div (W k x : ℕ) : lane W (k + 1) x = lane W k (x / 2 ^ W) := by
  simp only [lane_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

private lemma div_two_pow_lt {W N x : ℕ} (hx : x < 2 ^ (W * (N + 1))) :
    x / 2 ^ W < 2 ^ (W * N) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  simpa [Nat.mul_add, Nat.add_comm] using hx

/-- No-carry SWAR addition across `N` lanes of width `W`. -/
lemma lane_add {W N a b : ℕ} (ha : a < 2 ^ (W * N)) (hb : b < 2 ^ (W * N))
    (hsum : ∀ k < N, lane W k a + lane W k b < 2 ^ W) :
    (∀ k < N, lane W k (a + b) = lane W k a + lane W k b) ∧ a + b < 2 ^ (W * N) := by
  induction N generalizing a b with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at ha hb
    subst ha hb
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp⟩
  | succ N ih =>
    have h0 : a % 2 ^ W + b % 2 ^ W < 2 ^ W := by simpa [lane_zero] using hsum 0 (Nat.zero_lt_succ N)
    have ha_eq : a = a % 2 ^ W + 2 ^ W * (a / 2 ^ W) := (Nat.mod_add_div a (2 ^ W)).symm
    have hb_eq : b = b % 2 ^ W + 2 ^ W * (b / 2 ^ W) := (Nat.mod_add_div b (2 ^ W)).symm
    have hab_eq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
      conv_lhs => rw [ha_eq, hb_eq]
      ring
    have hmod : (a + b) % 2 ^ W = a % 2 ^ W + b % 2 ^ W := by
      rw [hab_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
      rw [hab_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, Nat.zero_add]
    have ⟨ih_lane, ih_lt⟩ := ih (div_two_pow_lt ha) (div_two_pow_lt hb) fun k hk => by
      simpa only [lane_succ_eq_div] using hsum (k + 1) (Nat.succ_lt_succ hk)
    constructor
    · intro k hk
      cases k with
      | zero => simpa [lane_zero] using hmod
      | succ k =>
        rw [lane_succ_eq_div, hdiv, ih_lane k (Nat.lt_of_succ_lt_succ hk),
          ← lane_succ_eq_div, ← lane_succ_eq_div]
    · rw [hab_eq]
      have hpow : 2 ^ (W * (N + 1)) = 2 ^ W * 2 ^ (W * N) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
      rw [hpow]
      have h1 : a / 2 ^ W + b / 2 ^ W + 1 ≤ 2 ^ (W * N) := ih_lt
      nlinarith [show 0 < 2 ^ W by positivity]

/-- No-borrow SWAR subtraction across `N` lanes of width `W`. -/
lemma lane_sub {W N a b : ℕ} (ha : a < 2 ^ (W * N)) (hb : b < 2 ^ (W * N))
    (hle : ∀ k < N, lane W k b ≤ lane W k a) :
    (∀ k < N, lane W k (a - b) = lane W k a - lane W k b) ∧ a - b < 2 ^ (W * N) ∧ b ≤ a := by
  induction N generalizing a b with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at ha hb
    subst ha hb
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp, le_rfl⟩
  | succ N ih =>
    have h0 : b % 2 ^ W ≤ a % 2 ^ W := by simpa [lane_zero] using hle 0 (Nat.zero_lt_succ N)
    have ⟨ih_lane, ih_lt, ih_le⟩ := ih (div_two_pow_lt ha) (div_two_pow_lt hb) fun k hk => by
      simpa only [lane_succ_eq_div] using hle (k + 1) (Nat.succ_lt_succ hk)
    have ha_eq : a = a % 2 ^ W + 2 ^ W * (a / 2 ^ W) := (Nat.mod_add_div a (2 ^ W)).symm
    have hb_eq : b = b % 2 ^ W + 2 ^ W * (b / 2 ^ W) := (Nat.mod_add_div b (2 ^ W)).symm
    have hba : b ≤ a := by
      have : 2 ^ W * (b / 2 ^ W) ≤ 2 ^ W * (a / 2 ^ W) := Nat.mul_le_mul_left _ ih_le
      omega
    have hsub_eq : a - b = (a % 2 ^ W - b % 2 ^ W) + 2 ^ W * (a / 2 ^ W - b / 2 ^ W) := by
      have hmul : 2 ^ W * (a / 2 ^ W - b / 2 ^ W) = 2 ^ W * (a / 2 ^ W) - 2 ^ W * (b / 2 ^ W) :=
        Nat.mul_sub_left_distrib _ _ _
      have hle_m : 2 ^ W * (b / 2 ^ W) ≤ 2 ^ W * (a / 2 ^ W) := Nat.mul_le_mul_left _ ih_le
      omega
    have h0lt : a % 2 ^ W - b % 2 ^ W < 2 ^ W := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by positivity))
    have hmod : (a - b) % 2 ^ W = a % 2 ^ W - b % 2 ^ W := by
      rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0lt]
    have hdiv : (a - b) / 2 ^ W = a / 2 ^ W - b / 2 ^ W := by
      rw [hsub_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0lt, Nat.zero_add]
    refine ⟨?_, lt_of_le_of_lt (Nat.sub_le a b) ha, hba⟩
    intro k hk
    cases k with
    | zero => simpa [lane_zero] using hmod
    | succ k =>
      rw [lane_succ_eq_div, hdiv, ih_lane k (Nat.lt_of_succ_lt_succ hk),
        ← lane_succ_eq_div, ← lane_succ_eq_div]

/-- No-carry SWAR scalar multiplication across `N` lanes of width `W`. -/
lemma lane_mul_scalar {W N c m : ℕ} (hm : m < 2 ^ (W * N))
    (hprod : ∀ k < N, c * lane W k m < 2 ^ W) :
    (∀ k < N, lane W k (c * m) = c * lane W k m) ∧ c * m < 2 ^ (W * N) := by
  induction N generalizing m with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at hm
    subst hm
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp⟩
  | succ N ih =>
    have h0 : c * (m % 2 ^ W) < 2 ^ W := by simpa [lane_zero] using hprod 0 (Nat.zero_lt_succ N)
    have hm_eq : m = m % 2 ^ W + 2 ^ W * (m / 2 ^ W) := (Nat.mod_add_div m (2 ^ W)).symm
    have hcm_eq : c * m = c * (m % 2 ^ W) + 2 ^ W * (c * (m / 2 ^ W)) := by
      conv_lhs => rw [hm_eq]
      ring
    have hmod : (c * m) % 2 ^ W = c * (m % 2 ^ W) := by
      rw [hcm_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (c * m) / 2 ^ W = c * (m / 2 ^ W) := by
      rw [hcm_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, Nat.zero_add]
    have ⟨ih_lane, ih_lt⟩ := ih (div_two_pow_lt hm) fun k hk => by
      simpa only [lane_succ_eq_div] using hprod (k + 1) (Nat.succ_lt_succ hk)
    constructor
    · intro k hk
      cases k with
      | zero => simpa [lane_zero] using hmod
      | succ k =>
        rw [lane_succ_eq_div, hdiv, ih_lane k (Nat.lt_of_succ_lt_succ hk), ← lane_succ_eq_div]
    · rw [hcm_eq, Nat.mul_add, Nat.mul_one, pow_add]
      have h1 : c * (m / 2 ^ W) + 1 ≤ 2 ^ (W * N) := ih_lt
      nlinarith [show 0 < 2 ^ W by positivity]

/-- **Soundness of the SWAR sentinel-bit lanewise comparison `((A + high - T) &&& high) = high`**:
    if every lane of `A` and `T` is `< 2^(W - 1)` and every lane of `high` is `2^(W - 1)`, then
    survival of all sentinel bits implies `lane W k T ≤ lane W k A` for every `k < N`. -/
theorem lane_compare_sound {W N A T high : ℕ} (hW : 2 ≤ W)
    (hA : LanesBelow W N (2 ^ (W - 1)) A)
    (hT : LanesBelow W N (2 ^ (W - 1)) T)
    (hhi_lt : high < 2 ^ (W * N))
    (hhi : ∀ k < N, lane W k high = 2 ^ (W - 1))
    (hcmp : ((A + high - T) &&& high) = high) :
    ∀ k < N, lane W k T ≤ lane W k A := by
  have h2W : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
    have : 2 * 2 ^ (W - 1) = 2 ^ ((W - 1) + 1) := by rw [pow_succ, Nat.mul_comm]
    rw [show (W - 1) + 1 = W by omega] at this; omega
  have hAh := lane_add hA.2 hhi_lt fun k hk => by
    rw [hhi k hk]; linarith [hA.1 k hk]
  have hAhT := lane_sub hAh.2 hT.2 fun k hk => by
    rw [hAh.1 k hk, hhi k hk]; linarith [hT.1 k hk]
  intro k hk
  have hlane_and := congrArg (lane W k) hcmp
  rw [lane_and, hhi k hk] at hlane_and
  have hbit := congrArg (fun n => n.testBit (W - 1)) hlane_and
  dsimp only at hbit
  rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hge : 2 ^ (W - 1) ≤ lane W k (A + high - T) := by
    by_contra hlt
    have hlt' : lane W k (A + high - T) < 2 ^ (W - 1) := Nat.lt_of_not_ge hlt
    rw [Nat.testBit_lt_two_pow hlt'] at hbit
    exact Bool.false_ne_true hbit
  rw [hAhT.1 k hk, hAh.1 k hk, hhi k hk] at hge
  have hltT := hT.1 k hk
  omega

/-! ### Part 2: Closed-form SWAR masks and their exact lane formulas -/

/-- `rep w n = ∑_{k < n} 2^(w * k) = (2^(w * n) - 1) / (2^w - 1)`. -/
def rep (w n : ℕ) : ℕ := (2 ^ (w * n) - 1) / (2 ^ w - 1)

lemma rep_eq_sum {w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    rep w n = ∑ k ∈ Finset.range n, 2 ^ (w * k) := by
  have hden : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
    omega
  have hmul : (2 ^ w - 1) * (∑ k ∈ Finset.range n, 2 ^ (w * k)) = 2 ^ (w * n) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have hterm : (2 ^ w - 1) * 2 ^ (w * n) = 2 ^ (w * (n + 1)) - 2 ^ (w * n) := by
        rw [Nat.sub_mul, Nat.one_mul, ← pow_add, show w + w * n = w * (n + 1) by ring]
      have hle1 : 1 ≤ 2 ^ (w * n) := Nat.one_le_pow _ _ (by decide)
      have hle2 : 2 ^ (w * n) ≤ 2 ^ (w * (n + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (Nat.le_succ n))
      omega
  unfold rep
  rw [← hmul, Nat.mul_div_cancel_left _ hden]

lemma rep_lt {w : ℕ} (hw : 1 ≤ w) (n : ℕ) : rep w n < 2 ^ (w * n) := by
  have hden : 1 ≤ 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
    omega
  calc rep w n = (2 ^ (w * n) - 1) / (2 ^ w - 1) := rfl
    _ ≤ 2 ^ (w * n) - 1 := Nat.div_le_self _ _
    _ < 2 ^ (w * n) := Nat.sub_lt (by positivity) (by decide)

lemma lane_rep {W : ℕ} (hW : 1 ≤ W) (N : ℕ) :
    (∀ k < N, lane W k (rep W N) = 1) ∧ rep W N < 2 ^ (W * N) := by
  refine ⟨?_, rep_lt hW N⟩
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    have hsplit : rep W (N + 1) = 1 + 2 ^ W * rep W N := by
      rw [rep_eq_sum hW, rep_eq_sum hW, Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.mul_zero, pow_zero, Nat.add_comm 1]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_add]; congr 1; ring
    have h1lt : 1 < 2 ^ W := by
      have : 2 ≤ 2 ^ W := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hW)
      omega
    intro k hk
    cases k with
    | zero =>
      rw [lane_zero, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
    | succ k =>
      rw [lane_succ_eq_div, hsplit, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h1lt, Nat.zero_add]
      exact ih k (Nat.lt_of_succ_lt_succ hk)

/-- Block-repeating indicator mask: sets lane `k < outer * group` to `1` iff `k % group < s`. -/
def blockIndicator (W s group outer : ℕ) : ℕ := rep (W * group) outer * rep W s

lemma blockIndicator_eq_sum {W s group outer : ℕ} (hW : 1 ≤ W) (hg : 1 ≤ group) :
    blockIndicator W s group outer =
      ∑ o ∈ Finset.range outer, 2 ^ (W * group * o) * rep W s := by
  unfold blockIndicator
  rw [rep_eq_sum (by nlinarith : 1 ≤ W * group), Finset.sum_mul]

lemma lane_blockIndicator {W s group outer : ℕ} (hW : 1 ≤ W) (hg : 1 ≤ group) (hs : s ≤ group) :
    (∀ k < outer * group, lane W k (blockIndicator W s group outer) = if k % group < s then 1 else 0) ∧
    blockIndicator W s group outer < 2 ^ (W * (outer * group)) := by
  induction outer with
  | zero =>
    simp [blockIndicator, rep]
  | succ outer ih =>
    have hsplit : blockIndicator W s group (outer + 1) =
        rep W s + 2 ^ (W * group) * blockIndicator W s group outer := by
      rw [blockIndicator_eq_sum hW hg, blockIndicator_eq_sum hW hg, Finset.sum_range_succ',
        Finset.mul_sum, Nat.add_comm]
      simp only [Nat.mul_zero, pow_zero, Nat.one_mul]
      congr 1
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← Nat.mul_assoc, ← pow_add]; congr 2; ring
    have hrs_lt : rep W s < 2 ^ (W * group) :=
      (rep_lt hW s).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hs))
    have hlt_all : blockIndicator W s group (outer + 1) < 2 ^ (W * ((outer + 1) * group)) := by
      rw [hsplit, show W * ((outer + 1) * group) = W * group + W * (outer * group) by ring, pow_add]
      have h1 : blockIndicator W s group outer + 1 ≤ 2 ^ (W * (outer * group)) := ih.2
      nlinarith [show 0 < 2 ^ (W * group) by positivity]
    refine ⟨?_, hlt_all⟩
    intro k hk
    by_cases hkg : k < group
    · have hmod_g : k % group = k := Nat.mod_eq_of_lt hkg
      have hdiv : blockIndicator W s group (outer + 1) / 2 ^ (W * k) =
          rep W s / 2 ^ (W * k) + 2 ^ (W * (group - k)) * blockIndicator W s group outer := by
        rw [hsplit]
        have hpow : 2 ^ (W * group) = 2 ^ (W * k) * 2 ^ (W * (group - k)) := by
          rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hkg.le]
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      rw [lane_eq_div_mod, hdiv]
      have hmul_mod : 2 ^ W ∣ 2 ^ (W * (group - k)) :=
        pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (Nat.sub_pos_of_lt hkg))
      obtain ⟨q, hq⟩ := hmul_mod
      rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left, ← lane_eq_div_mod, hmod_g]
      by_cases hks : k < s
      · rw [if_pos hks, (lane_rep hW s).1 k hks]
      · rw [if_neg hks, lane_eq_zero_of_lt (rep_lt hW s) (Nat.le_of_not_lt hks)]
    · have hge : group ≤ k := Nat.le_of_not_lt hkg
      have hks_lt : k - group < outer * group := by
        have : (outer + 1) * group = outer * group + group := by ring
        omega
      have hdiv : blockIndicator W s group (outer + 1) / 2 ^ (W * k) =
          blockIndicator W s group outer / 2 ^ (W * (k - group)) := by
        have hpow : 2 ^ (W * k) = 2 ^ (W * group) * 2 ^ (W * (k - group)) := by
          rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hge]
        rw [hpow, ← Nat.div_div_eq_div_mul, hsplit, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hrs_lt, Nat.zero_add]
      rw [lane_eq_div_mod, hdiv, ← lane_eq_div_mod, ih.1 (k - group) hks_lt]
      have hmod_eq : (k - group) % group = k % group := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]
      rw [hmod_eq]

lemma lane_blockIndicator_shift {W s group outer d : ℕ} (hW : 1 ≤ W) (hg : 1 ≤ group)
    (hs : s ≤ group) (hd : d + s ≤ group) :
    (∀ k < outer * group,
      lane W k (blockIndicator W s group outer <<< (W * d)) =
        if d ≤ k % group ∧ k % group < d + s then 1 else 0) ∧
    blockIndicator W s group outer <<< (W * d) < 2 ^ (W * (outer * group)) := by
  have hbi := lane_blockIndicator (outer := outer) hW hg hs
  have hlt_shift : blockIndicator W s group outer <<< (W * d) < 2 ^ (W * (outer * group)) := by
    rw [Nat.shiftLeft_eq]
    cases outer with
    | zero => simp [blockIndicator, rep]
    | succ outer =>
      have hbi_eq : blockIndicator W s group (outer + 1) =
          ∑ o ∈ Finset.range (outer + 1), 2 ^ (W * group * o) * rep W s := blockIndicator_eq_sum hW hg
      have hterm_lt : ∀ o ∈ Finset.range (outer + 1),
          (2 ^ (W * group * o) * rep W s) * 2 ^ (W * d) <
            2 ^ (W * group * o) * 2 ^ (W * (d + s)) := by
        intro o _
        rw [Nat.mul_assoc, mul_comm (rep W s), ← Nat.mul_assoc]
        have h1 : rep W s * 2 ^ (W * d) < 2 ^ (W * s) * 2 ^ (W * d) :=
          Nat.mul_lt_mul_of_pos_right (rep_lt hW s) (by positivity)
        have h2 : 2 ^ (W * s) * 2 ^ (W * d) = 2 ^ (W * (d + s)) := by
          rw [← pow_add]; congr 1; ring
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (by rwa [mul_comm, h2] at h1) (by positivity)
      -- Even simpler: bound `blockIndicator * 2^(W*d)` directly by the last block!
      have hmax : blockIndicator W s group (outer + 1) <
          2 ^ (W * (outer * group + s)) := by
        have hsum_le : ∑ o ∈ Finset.range outer, 2 ^ (W * group * o) * rep W s <
            2 ^ (W * (outer * group)) := by
          rw [← blockIndicator_eq_sum hW hg]; exact (lane_blockIndicator hW hg hs).2
        rw [hbi_eq, Finset.sum_range_succ]
        have hr_le : rep W s + 1 ≤ 2 ^ (W * s) := rep_lt hW s
        have hpow : 2 ^ (W * (outer * group + s)) = 2 ^ (W * group * outer) * 2 ^ (W * s) := by
          rw [← pow_add]; congr 1; ring
        rw [hpow]
        have hmul1 : 2 ^ (W * group * outer) * rep W s + 2 ^ (W * (outer * group)) ≤
            2 ^ (W * group * outer) * 2 ^ (W * s) := by
          rw [show W * (outer * group) = W * group * outer by ring]
          calc 2 ^ (W * group * outer) * rep W s + 2 ^ (W * group * outer)
              = 2 ^ (W * group * outer) * (rep W s + 1) := by ring
            _ ≤ 2 ^ (W * group * outer) * 2 ^ (W * s) := Nat.mul_le_mul_left _ hr_le
        omega
      calc blockIndicator W s group (outer + 1) * 2 ^ (W * d)
          < 2 ^ (W * (outer * group + s)) * 2 ^ (W * d) :=
            Nat.mul_lt_mul_of_pos_right hmax (by positivity)
        _ = 2 ^ (W * (outer * group + (d + s))) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (W * ((outer + 1) * group)) := by
            apply Nat.pow_le_pow_right (by decide)
            apply Nat.mul_le_mul_left
            calc outer * group + (d + s) ≤ outer * group + group := Nat.add_le_add_left hd _
              _ = (outer + 1) * group := by ring
  refine ⟨?_, hlt_shift⟩
  intro k hk
  rw [lane_shiftLeft_lanes]
  by_cases hdk : d ≤ k
  · rw [if_pos hdk, hbi.1 (k - d) (lt_of_le_of_lt (Nat.sub_le k d) hk)]
    by_cases hmod_ge : d ≤ k % group
    · have hsub_mod : (k - d) % group = k % group - d := by
        have hq := Nat.div_add_mod k group
        have hkd : k - d = group * (k / group) + (k % group - d) := by omega
        rw [hkd, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt k (by omega)))]
      rw [hsub_mod]
      by_cases hlt : k % group < d + s
      · rw [if_pos (by omega), if_pos ⟨hmod_ge, hlt⟩]
      · rw [if_neg (by omega), if_neg (by omega)]
    · have hsub_mod : (k - d) % group = group + k % group - d := by
        have hq := Nat.div_add_mod k group
        have hq_pos : 1 ≤ k / group := by
          rcases Nat.eq_zero_or_pos (k / group) with hq0 | hpos
          · rw [hq0, Nat.mul_zero, Nat.zero_add] at hq
            exact (hmod_ge (by omega)).elim
          · exact hpos
        have hkd : k - d = group * (k / group - 1) + (group + k % group - d) := by
          have : group * (k / group - 1) + group = group * (k / group) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
          omega
        rw [hkd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hsub_mod, if_neg (by omega), if_neg (fun h => hmod_ge h.1)]
  · rw [if_neg hdk, if_neg]
    have hkg : k < group := by omega
    rw [Nat.mod_eq_of_lt hkg]; omega

/-! ### Part 3: 3D Tensor SWAR Configuration, Precomputed Masks, and De Casteljau Split -/

/-- Parameters of a 3D bit-packed SWAR Bernstein tensor of shape `(d0+1) × (d1+1) × (d2+1)`. -/
structure SWARConfig where
  W : ℕ
  hW : 3 ≤ W
  S_bits : ℕ
  biasBits : ℕ
  hbias : biasBits + 2 ≤ W
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  hd0 : 1 ≤ d0
  hd1 : 1 ≤ d1
  hd2 : 1 ≤ d2
  hdim : max (d0 + 1) (max (d1 + 1) (d2 + 1)) < 2 ^ (W - 2)

namespace SWARConfig

def deg (cfg : SWARConfig) : Fin 3 → ℕ := ![cfg.d0, cfg.d1, cfg.d2]

def dim (cfg : SWARConfig) (ax : Fin 3) : ℕ := cfg.deg ax + 1

def numLanes (cfg : SWARConfig) : ℕ := (cfg.d0 + 1) * (cfg.d1 + 1) * (cfg.d2 + 1)

def stride (cfg : SWARConfig) : Fin 3 → ℕ
  | ⟨0, _⟩ => (cfg.d1 + 1) * (cfg.d2 + 1)
  | ⟨1, _⟩ => cfg.d2 + 1
  | ⟨2, _⟩ => 1

def group (cfg : SWARConfig) (ax : Fin 3) : ℕ := cfg.dim ax * cfg.stride ax

def outer (cfg : SWARConfig) : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => cfg.d0 + 1
  | ⟨2, _⟩ => (cfg.d0 + 1) * (cfg.d1 + 1)

lemma outer_mul_group (cfg : SWARConfig) (ax : Fin 3) :
    cfg.outer ax * cfg.group ax = cfg.numLanes := by
  fin_cases ax <;> simp [outer, group, dim, deg, stride, numLanes] <;> ring

lemma stride_pos (cfg : SWARConfig) (ax : Fin 3) : 0 < cfg.stride ax := by
  fin_cases ax <;> simp [stride]

lemma group_pos (cfg : SWARConfig) (ax : Fin 3) : 0 < cfg.group ax :=
  Nat.mul_pos (Nat.succ_pos _) (cfg.stride_pos ax)

lemma flatIdx_lt (cfg : SWARConfig) (i : GridIndex cfg.deg) :
    gridIndex cfg.deg i < cfg.numLanes := by
  have h0 : (i 0).val < cfg.d0 + 1 := (i 0).isLt
  have h1 : (i 1).val < cfg.d1 + 1 := (i 1).isLt
  have h2 : (i 2).val < cfg.d2 + 1 := (i 2).isLt
  unfold gridIndex numLanes
  change ((i 0).val * (cfg.d1 + 1) + (i 1).val) * (cfg.d2 + 1) + (i 2).val <
    (cfg.d0 + 1) * (cfg.d1 + 1) * (cfg.d2 + 1)
  have h01 : (i 0).val * (cfg.d1 + 1) + (i 1).val + 1 ≤ (cfg.d0 + 1) * (cfg.d1 + 1) := by nlinarith
  nlinarith

lemma flatIdx_axis_coord (cfg : SWARConfig) (ax : Fin 3) (i : GridIndex cfg.deg) :
    (gridIndex cfg.deg i / cfg.stride ax) % cfg.dim ax = (i ax).val := by
  have h0 : (i 0).val < cfg.d0 + 1 := (i 0).isLt
  have h1 : (i 1).val < cfg.d1 + 1 := (i 1).isLt
  have h2 : (i 2).val < cfg.d2 + 1 := (i 2).isLt
  fin_cases ax
  · change ((((i 0).val * (cfg.d1 + 1) + (i 1).val) * (cfg.d2 + 1) + (i 2).val) /
        ((cfg.d1 + 1) * (cfg.d2 + 1))) % (cfg.d0 + 1) = (i 0).val
    have hrem : (i 1).val * (cfg.d2 + 1) + (i 2).val < (cfg.d1 + 1) * (cfg.d2 + 1) := by nlinarith
    have hrew : ((i 0).val * (cfg.d1 + 1) + (i 1).val) * (cfg.d2 + 1) + (i 2).val =
        ((i 1).val * (cfg.d2 + 1) + (i 2).val) + ((cfg.d1 + 1) * (cfg.d2 + 1)) * (i 0).val := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, Nat.zero_add,
      Nat.mod_eq_of_lt h0]
  · change ((((i 0).val * (cfg.d1 + 1) + (i 1).val) * (cfg.d2 + 1) + (i 2).val) /
        (cfg.d2 + 1)) % (cfg.d1 + 1) = (i 1).val
    have hrew : ((i 0).val * (cfg.d1 + 1) + (i 1).val) * (cfg.d2 + 1) + (i 2).val =
        (i 2).val + (cfg.d2 + 1) * ((i 0).val * (cfg.d1 + 1) + (i 1).val) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h2, Nat.zero_add,
      Nat.mul_comm (i 0).val, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  · change ((((i 0).val * (cfg.d1 + 1) + (i 1).val) * (cfg.d2 + 1) + (i 2).val) / 1) %
        (cfg.d2 + 1) = (i 2).val
    rw [Nat.div_one, Nat.mul_comm _ (cfg.d2 + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

lemma flatIdx_mod_group_div_stride (cfg : SWARConfig) (ax : Fin 3) (k : ℕ) :
    (k % cfg.group ax) / cfg.stride ax = (k / cfg.stride ax) % cfg.dim ax := by
  unfold group
  rw [Nat.mul_comm (cfg.dim ax), Nat.mod_mul_right_div_self]

lemma flatIdx_update (cfg : SWARConfig) (ax : Fin 3) (i : GridIndex cfg.deg)
    (v : Fin (cfg.deg ax + 1)) :
    gridIndex cfg.deg (Function.update i ax v) + (i ax).val * cfg.stride ax =
      gridIndex cfg.deg i + v.val * cfg.stride ax := by
  fin_cases ax <;>
    simp [gridIndex, stride, deg, Function.update] <;> ring

lemma flatIdx_step (cfg : SWARConfig) (ax : Fin 3) (i : GridIndex cfg.deg)
    (h : (i ax).val + 1 < cfg.deg ax + 1) :
    gridIndex cfg.deg i + cfg.stride ax =
      gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h⟩) := by
  have hu := flatIdx_update cfg ax i ⟨(i ax).val + 1, h⟩
  dsimp only at hu
  linarith

lemma flatIdx_sub_step (cfg : SWARConfig) (ax : Fin 3) (i : GridIndex cfg.deg)
    (j : ℕ) (hj : j ≤ (i ax).val) :
    gridIndex cfg.deg (Function.update i ax ⟨(i ax).val - j, by omega⟩) + j * cfg.stride ax =
      gridIndex cfg.deg i := by
  have hu := flatIdx_update cfg ax i ⟨(i ax).val - j, by omega⟩
  dsimp only at hu
  have h1 : (i ax).val * cfg.stride ax = ((i ax).val - j) * cfg.stride ax + j * cfg.stride ax := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  omega

/-- Bijection between `k < numLanes` and `GridIndex cfg.deg`. -/
def unflatIdx (cfg : SWARConfig) (k : ℕ) (hk : k < cfg.numLanes) : GridIndex cfg.deg :=
  fun j => match j with
  | ⟨0, _⟩ => ⟨k / ((cfg.d1 + 1) * (cfg.d2 + 1)), by
      have : k < (cfg.d0 + 1) * ((cfg.d1 + 1) * (cfg.d2 + 1)) := by
        unfold numLanes at hk; linarith
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  | ⟨1, _⟩ => ⟨(k / (cfg.d2 + 1)) % (cfg.d1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  | ⟨2, _⟩ => ⟨k % (cfg.d2 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma gridIndex_unflatIdx (cfg : SWARConfig) (k : ℕ) (hk : k < cfg.numLanes) :
    gridIndex cfg.deg (cfg.unflatIdx k hk) = k := by
  unfold gridIndex unflatIdx deg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : k / ((cfg.d1 + 1) * (cfg.d2 + 1)) * (cfg.d1 + 1) + (k / (cfg.d2 + 1)) % (cfg.d1 + 1) =
      k / (cfg.d2 + 1) := by
    rw [Nat.mul_comm (cfg.d1 + 1), ← Nat.div_div_eq_div_mul, Nat.mul_comm _ (cfg.d1 + 1),
      Nat.div_add_mod]
  rw [h1, Nat.mul_comm _ (cfg.d2 + 1), Nat.div_add_mod]

/-! #### Canonical masks for a `SWARConfig` -/

def onesMask (cfg : SWARConfig) : ℕ := rep cfg.W cfg.numLanes

def highMask (cfg : SWARConfig) : ℕ := cfg.onesMask <<< (cfg.W - 1)

def full0Mask (cfg : SWARConfig) (ax : Fin 3) : ℕ :=
  (2 ^ cfg.W - 1) * blockIndicator cfg.W (cfg.stride ax) (cfg.group ax) (cfg.outer ax)

def validMask (cfg : SWARConfig) (ax : Fin 3) (j : ℕ) : ℕ :=
  (2 ^ (cfg.W - 1) - 1) *
    blockIndicator cfg.W ((cfg.dim ax - j) * cfg.stride ax) (cfg.group ax) (cfg.outer ax)

def fullMaskAt (cfg : SWARConfig) (ax : Fin 3) (i : ℕ) : ℕ :=
  cfg.full0Mask ax <<< (i * cfg.W * cfg.stride ax)

def validList (cfg : SWARConfig) (ax : Fin 3) : List ℕ :=
  (List.range (cfg.deg ax)).map fun j => cfg.validMask ax (j + 1)

def rightMaskList (cfg : SWARConfig) (ax : Fin 3) : List ℕ :=
  (List.range (cfg.deg ax)).map fun j => cfg.fullMaskAt ax (cfg.deg ax - 1 - j)

def rampMaskAux (cfg : SWARConfig) (ax : Fin 3) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    cfg.rampMaskAux ax n +
      n * (blockIndicator cfg.W (cfg.stride ax) (cfg.group ax) (cfg.outer ax) <<< (cfg.W * (n * cfg.stride ax)))

def rampMask (cfg : SWARConfig) (ax : Fin 3) : ℕ := cfg.rampMaskAux ax (cfg.dim ax)

lemma lane_onesMask (cfg : SWARConfig) :
    (∀ k < cfg.numLanes, lane cfg.W k cfg.onesMask = 1) ∧ cfg.onesMask < 2 ^ (cfg.W * cfg.numLanes) :=
  lane_rep (by have := cfg.hW; omega) cfg.numLanes

lemma lane_highMask (cfg : SWARConfig) :
    (∀ k < cfg.numLanes, lane cfg.W k cfg.highMask = 2 ^ (cfg.W - 1)) ∧
    cfg.highMask < 2 ^ (cfg.W * cfg.numLanes) := by
  have h1 := cfg.lane_onesMask
  have hpow : cfg.highMask = 2 ^ (cfg.W - 1) * cfg.onesMask := by
    unfold highMask; rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hpow]
  have hmul := lane_mul_scalar h1.2 fun k hk => by
    have hW3 := cfg.hW
    rw [h1.1 k hk, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show cfg.W - 1 < cfg.W by omega)
  exact ⟨fun k hk => by rw [hmul.1 k hk, h1.1 k hk, Nat.mul_one], hmul.2⟩

lemma lane_full0Mask (cfg : SWARConfig) (ax : Fin 3) :
    (∀ k < cfg.numLanes, lane cfg.W k (cfg.full0Mask ax) =
      if (k / cfg.stride ax) % cfg.dim ax = 0 then 2 ^ cfg.W - 1 else 0) ∧
    cfg.full0Mask ax < 2 ^ (cfg.W * cfg.numLanes) := by
  have hbi := lane_blockIndicator (W := cfg.W) (outer := cfg.outer ax)
    (by have := cfg.hW; omega) (cfg.group_pos ax)
    (show cfg.stride ax ≤ cfg.group ax by unfold group; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [cfg.outer_mul_group ax] at hbi
  have hmul := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := 2 ^ cfg.W - 1) hbi.2 fun k hk => by
    rw [hbi.1 k hk]
    split_ifs
    · rw [Nat.mul_one]; exact Nat.sub_lt (Nat.two_pow_pos cfg.W) (by decide)
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos cfg.W
  refine ⟨fun k hk => ?_, hmul.2⟩
  rw [full0Mask, hmul.1 k hk, hbi.1 k hk]
  have hiff : k % cfg.group ax < cfg.stride ax ↔ (k / cfg.stride ax) % cfg.dim ax = 0 := by
    rw [← cfg.flatIdx_mod_group_div_stride ax k]
    exact ⟨fun h => Nat.div_eq_of_lt h, fun h => by
      have hdm := Nat.div_add_mod (k % cfg.group ax) (cfg.stride ax)
      rw [h, Nat.mul_zero, Nat.zero_add] at hdm
      rw [← hdm]; exact Nat.mod_lt _ (cfg.stride_pos ax)⟩
  by_cases hc : (k / cfg.stride ax) % cfg.dim ax = 0
  · rw [if_pos (hiff.mpr hc), if_pos hc, Nat.mul_one]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, Nat.mul_zero]

private lemma div_eq_iff_bounds {n s i : ℕ} (hs : 0 < s) :
    (i * s ≤ n ∧ n < i * s + s) ↔ n / s = i := by
  have hdm := Nat.div_add_mod n s
  have hrm := Nat.mod_lt n hs
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by linarith)
  · intro heq
    have hmul : s * i = i * s := Nat.mul_comm s i
    rw [heq, hmul] at hdm
    omega

lemma lane_fullMaskAt (cfg : SWARConfig) (ax : Fin 3) {i : ℕ} (hi : i < cfg.dim ax) :
    (∀ k < cfg.numLanes, lane cfg.W k (cfg.fullMaskAt ax i) =
      if (k / cfg.stride ax) % cfg.dim ax = i then 2 ^ cfg.W - 1 else 0) ∧
    cfg.fullMaskAt ax i < 2 ^ (cfg.W * cfg.numLanes) := by
  have hd_le : i * cfg.stride ax + cfg.stride ax ≤ cfg.group ax := by
    unfold group
    calc i * cfg.stride ax + cfg.stride ax = (i + 1) * cfg.stride ax := by ring
      _ ≤ cfg.dim ax * cfg.stride ax := Nat.mul_le_mul_right _ hi
  have hbi := lane_blockIndicator_shift (W := cfg.W) (outer := cfg.outer ax)
    (by have := cfg.hW; omega) (cfg.group_pos ax)
    (show cfg.stride ax ≤ cfg.group ax by unfold group; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    hd_le
  rw [cfg.outer_mul_group ax] at hbi
  have hrew : cfg.fullMaskAt ax i =
      (2 ^ cfg.W - 1) * (blockIndicator cfg.W (cfg.stride ax) (cfg.group ax) (cfg.outer ax) <<<
        (cfg.W * (i * cfg.stride ax))) := by
    unfold fullMaskAt full0Mask
    simp only [Nat.shiftLeft_eq]
    rw [Nat.mul_assoc]; congr 2; ring
  rw [hrew]
  have hmul := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := 2 ^ cfg.W - 1) hbi.2 fun k hk => by
    rw [hbi.1 k hk]
    split_ifs
    · rw [Nat.mul_one]; exact Nat.sub_lt (Nat.two_pow_pos cfg.W) (by decide)
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos cfg.W
  refine ⟨fun k hk => ?_, hmul.2⟩
  rw [hmul.1 k hk, hbi.1 k hk]
  have hiff : (i * cfg.stride ax ≤ k % cfg.group ax ∧ k % cfg.group ax < i * cfg.stride ax + cfg.stride ax) ↔
      (k / cfg.stride ax) % cfg.dim ax = i := by
    rw [← cfg.flatIdx_mod_group_div_stride ax k]
    exact div_eq_iff_bounds (cfg.stride_pos ax)
  by_cases hc : (k / cfg.stride ax) % cfg.dim ax = i
  · rw [if_pos (hiff.mpr hc), if_pos hc, Nat.mul_one]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, Nat.mul_zero]

lemma lane_validMask (cfg : SWARConfig) (ax : Fin 3) {j : ℕ} (_hj : j ≤ cfg.dim ax) :
    (∀ k < cfg.numLanes, lane cfg.W k (cfg.validMask ax j) =
      if (k / cfg.stride ax) % cfg.dim ax < cfg.dim ax - j then 2 ^ (cfg.W - 1) - 1 else 0) ∧
    cfg.validMask ax j < 2 ^ (cfg.W * cfg.numLanes) := by
  have hs_le : (cfg.dim ax - j) * cfg.stride ax ≤ cfg.group ax :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hbi := lane_blockIndicator (W := cfg.W) (outer := cfg.outer ax)
    (by have := cfg.hW; omega) (cfg.group_pos ax) hs_le
  rw [cfg.outer_mul_group ax] at hbi
  have hmul := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := 2 ^ (cfg.W - 1) - 1) hbi.2 fun k hk => by
    rw [hbi.1 k hk]
    split_ifs
    · rw [Nat.mul_one]
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos (cfg.W - 1)) (by decide))
        (Nat.pow_le_pow_right (by decide) (show cfg.W - 1 ≤ cfg.W by omega))
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos cfg.W
  refine ⟨fun k hk => ?_, hmul.2⟩
  rw [validMask, hmul.1 k hk, hbi.1 k hk]
  have hiff : k % cfg.group ax < (cfg.dim ax - j) * cfg.stride ax ↔
      (k / cfg.stride ax) % cfg.dim ax < cfg.dim ax - j := by
    rw [← cfg.flatIdx_mod_group_div_stride ax k, Nat.div_lt_iff_lt_mul (cfg.stride_pos ax)]
  by_cases hc : (k / cfg.stride ax) % cfg.dim ax < cfg.dim ax - j
  · rw [if_pos (hiff.mpr hc), if_pos hc, Nat.mul_one]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, Nat.mul_zero]

lemma lane_rampMaskAux (cfg : SWARConfig) (ax : Fin 3) {m : ℕ} (hm : m ≤ cfg.dim ax) :
    (∀ k < cfg.numLanes, lane cfg.W k (cfg.rampMaskAux ax m) =
      if (k / cfg.stride ax) % cfg.dim ax < m then (k / cfg.stride ax) % cfg.dim ax else 0) ∧
    cfg.rampMaskAux ax m < 2 ^ (cfg.W * cfg.numLanes) := by
  induction m with
  | zero =>
    exact ⟨fun k _ => by simp [rampMaskAux, lane], by simp [rampMaskAux]⟩
  | succ m ih =>
    have hm' : m < cfg.dim ax := hm
    have ⟨ih_lane, ih_lt⟩ := ih (Nat.le_of_lt hm')
    have hd_le : m * cfg.stride ax + cfg.stride ax ≤ cfg.group ax := by
      unfold group
      calc m * cfg.stride ax + cfg.stride ax = (m + 1) * cfg.stride ax := by ring
        _ ≤ cfg.dim ax * cfg.stride ax := Nat.mul_le_mul_right _ hm'
    have hbi := lane_blockIndicator_shift (W := cfg.W) (outer := cfg.outer ax)
      (by have := cfg.hW; omega) (cfg.group_pos ax)
      (show cfg.stride ax ≤ cfg.group ax by unfold group; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      hd_le
    rw [cfg.outer_mul_group ax] at hbi
    have hm_lt_W : m < 2 ^ cfg.W := by
      have hdim_lt : cfg.dim ax < 2 ^ (cfg.W - 2) := by
        have := cfg.hdim
        fin_cases ax <;> simp [dim, deg] at this ⊢ <;> omega
      exact lt_trans hm' (lt_of_lt_of_le hdim_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hmul := lane_mul_scalar hbi.2 fun k hk => by
      rw [hbi.1 k hk]
      split_ifs
      · rwa [Nat.mul_one]
      · rw [Nat.mul_zero]; positivity
    have hiff (k : ℕ) : (m * cfg.stride ax ≤ k % cfg.group ax ∧
        k % cfg.group ax < m * cfg.stride ax + cfg.stride ax) ↔
        (k / cfg.stride ax) % cfg.dim ax = m := by
      rw [← cfg.flatIdx_mod_group_div_stride ax k]
      exact div_eq_iff_bounds (cfg.stride_pos ax)
    have hadd := lane_add ih_lt hmul.2 fun k hk => by
      rw [ih_lane k hk, hmul.1 k hk, hbi.1 k hk]
      by_cases hc : (k / cfg.stride ax) % cfg.dim ax < m
      · rw [if_pos hc, if_neg (by rw [hiff]; omega), Nat.mul_zero, Nat.add_zero]
        exact lt_trans hc hm_lt_W
      · rw [if_neg hc, Nat.zero_add]
        split_ifs
        · rwa [Nat.mul_one]
        · rw [Nat.mul_zero]; positivity
    refine ⟨fun k hk => ?_, hadd.2⟩
    rw [rampMaskAux, hadd.1 k hk, ih_lane k hk, hmul.1 k hk, hbi.1 k hk]
    by_cases hlt : (k / cfg.stride ax) % cfg.dim ax < m
    · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg (by rw [hiff]; omega), Nat.mul_zero,
        Nat.add_zero]
    · by_cases heq : (k / cfg.stride ax) % cfg.dim ax = m
      · rw [if_neg hlt, if_pos (hiff k |>.mpr heq), if_pos (by omega), heq, Nat.mul_one, Nat.zero_add]
      · rw [if_neg hlt, if_neg (by rw [hiff]; exact heq), if_neg (by omega), Nat.mul_zero, Nat.add_zero]

lemma lane_rampMask (cfg : SWARConfig) (ax : Fin 3) :
    (∀ k < cfg.numLanes, lane cfg.W k (cfg.rampMask ax) = (k / cfg.stride ax) % cfg.dim ax) ∧
    cfg.rampMask ax < 2 ^ (cfg.W * cfg.numLanes) := by
  have h := cfg.lane_rampMaskAux ax le_rfl
  refine ⟨fun k hk => ?_, h.2⟩
  have hpos : 0 < cfg.dim ax := Nat.succ_pos _
  rw [rampMask, h.1 k hk, if_pos (Nat.mod_lt _ hpos)]

/-! #### Precomputed mask bundle (fast in kernel, proven equal to canonical masks) -/

/-- Precomputed masks passed into fast SWAR replay functions. -/
structure SWARMasks where
  ones : ℕ
  high : ℕ
  full0_0 : ℕ
  full0_1 : ℕ
  full0_2 : ℕ
  fullEnd_0 : ℕ
  fullEnd_1 : ℕ
  fullEnd_2 : ℕ
  v0 : List ℕ
  r0 : List ℕ
  v1 : List ℕ
  r1 : List ℕ
  v2 : List ℕ
  r2 : List ℕ
  ramp0 : ℕ
  ramp1 : ℕ
  ramp2 : ℕ

def canonicalMasks (cfg : SWARConfig) : SWARMasks where
  ones := cfg.onesMask
  high := cfg.highMask
  full0_0 := cfg.full0Mask 0
  full0_1 := cfg.full0Mask 1
  full0_2 := cfg.full0Mask 2
  fullEnd_0 := cfg.fullMaskAt 0 cfg.d0
  fullEnd_1 := cfg.fullMaskAt 1 cfg.d1
  fullEnd_2 := cfg.fullMaskAt 2 cfg.d2
  v0 := cfg.validList 0
  r0 := cfg.rightMaskList 0
  v1 := cfg.validList 1
  r1 := cfg.rightMaskList 1
  v2 := cfg.validList 2
  r2 := cfg.rightMaskList 2
  ramp0 := cfg.rampMask 0
  ramp1 := cfg.rampMask 1
  ramp2 := cfg.rampMask 2

/-! ### Part 4: SWAR de Casteljau Midpoint Subdivision and Soundness -/

def splitLoop (shift full0 : ℕ) (A l r : ℕ) : List ℕ → List ℕ → ℕ → ℕ × ℕ
  | [], _, _ => (l, r)
  | vm :: vms, rm :: rms, kshift =>
    let A' := ((A + (A >>> shift)) >>> 1) &&& vm
    splitLoop shift full0 A'
      (l ||| ((A' &&& full0) <<< kshift))
      (r ||| (A' &&& rm))
      vms rms (kshift + shift)
  | _, _, _ => (l, r)

def swarSplitAxis (cfg : SWARConfig) (m : SWARMasks) (ax : Fin 3) (B : ℕ) : ℕ × ℕ :=
  match ax with
  | ⟨0, _⟩ =>
    let sh := cfg.W * cfg.stride 0
    splitLoop sh m.full0_0 B (B &&& m.full0_0) (B &&& m.fullEnd_0) m.v0 m.r0 sh
  | ⟨1, _⟩ =>
    let sh := cfg.W * cfg.stride 1
    splitLoop sh m.full0_1 B (B &&& m.full0_1) (B &&& m.fullEnd_1) m.v1 m.r1 sh
  | ⟨2, _⟩ =>
    let sh := cfg.W * cfg.stride 2
    splitLoop sh m.full0_2 B (B &&& m.full0_2) (B &&& m.fullEnd_2) m.v2 m.r2 sh

/-- Real control value decoded from a packed SWAR tensor at grid index `i`. -/
noncomputable def swarControls (cfg : SWARConfig) (ctrl : ℕ) (i : GridIndex cfg.deg) : ℝ :=
  ((lane cfg.W (gridIndex cfg.deg i) ctrl : ℝ) - (2 ^ cfg.biasBits : ℝ)) / (2 ^ cfg.S_bits : ℝ)

/-- A packed `ℕ` tensor is a valid SWAR lower Bernstein envelope of `H` on `b`. -/
def SWAREnvelope (cfg : SWARConfig) (b : RationalBox 3) (ctrl : ℕ) (H : (Fin 3 → ℝ) → ℝ) : Prop :=
  LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) ctrl ∧
    ∀ u, (∀ j, 0 ≤ u j ∧ u j ≤ 1) →
      tensorBernstein cfg.deg (swarControls cfg ctrl) u ≤
        H (fun j => (b.lower j : ℝ) + ((b.upper j : ℝ) - b.lower j) * u j)

/-- Exact real de Casteljau midpoint iterates along axis `ax`. -/
private noncomputable def dcIter (d : Fin 3 → ℕ) (ax : Fin 3) :
    ℕ → (GridIndex d → ℝ) → (GridIndex d → ℝ)
  | 0, c => c
  | j + 1, c => fun i =>
    if h : (i ax).val + 1 < d ax + 1 then
      (dcIter d ax j c i + dcIter d ax j c (Function.update i ax ⟨(i ax).val + 1, h⟩)) / 2
    else 0

private lemma dcIter_eq_binom (d : Fin 3 → ℕ) (ax : Fin 3) (c : GridIndex d → ℝ) :
    ∀ j (i : GridIndex d), (i ax).val + j ≤ d ax →
      dcIter d ax j c i =
        (∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℝ) / 2 ^ j) *
            if h : (i ax).val + r < d ax + 1 then
              c (Function.update i ax ⟨(i ax).val + r, h⟩)
            else 0) := by
  intro j
  induction j with
  | zero =>
    intro i _
    rw [dcIter, show 0 + 1 = 1 from rfl, Finset.sum_range_one]
    simp; intro h; have := (i ax).isLt; omega
  | succ j ih =>
    intro i hij
    have h1 : (i ax).val + 1 < d ax + 1 := by omega
    have hi_le : (i ax).val + j ≤ d ax := by omega
    dsimp only [dcIter]
    rw [dif_pos h1, ih i hi_le, ih (Function.update i ax ⟨(i ax).val + 1, h1⟩) (by simp; omega)]
    let f (r : ℕ) : ℝ :=
      if h : (i ax).val + r < d ax + 1 then c (Function.update i ax ⟨(i ax).val + r, h⟩) else 0
    have hf_shift (r : ℕ) :
        (if h : (Function.update i ax ⟨(i ax).val + 1, h1⟩ ax).val + r < d ax + 1 then
          c (Function.update (Function.update i ax ⟨(i ax).val + 1, h1⟩) ax
            ⟨(Function.update i ax ⟨(i ax).val + 1, h1⟩ ax).val + r, h⟩) else 0) = f (r + 1) := by
      simp only [Function.update_self, Function.update_idem, f]
      have heq : (i ax).val + 1 + r = (i ax).val + (r + 1) := by omega
      split_ifs with ha hb hb
      · congr 1; funext k; by_cases hk : k = ax
        · subst hk; simp [heq]
        · simp [Function.update_of_ne hk]
      · omega
      · omega
      · rfl
    simp_rw [hf_shift]
    change ((∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) / 2 ^ j * f r) +
        (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) / 2 ^ j * f (r + 1))) / 2 =
      ∑ r ∈ Finset.range (j + 2), ((j + 1).choose r : ℝ) / 2 ^ (j + 1) * f r
    have hsplit1 : (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) / 2 ^ j * f r) =
        ((j.choose 0 : ℝ) / 2 ^ j * f 0) +
          ∑ r ∈ Finset.range j, (j.choose (r + 1) : ℝ) / 2 ^ j * f (r + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hsplit2 : (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) / 2 ^ j * f (r + 1)) =
        (∑ r ∈ Finset.range j, (j.choose r : ℝ) / 2 ^ j * f (r + 1)) +
          ((j.choose j : ℝ) / 2 ^ j * f (j + 1)) := by
      rw [Finset.sum_range_succ]
    have hrhs : (∑ r ∈ Finset.range (j + 2), ((j + 1).choose r : ℝ) / 2 ^ (j + 1) * f r) =
        (((j + 1).choose 0 : ℝ) / 2 ^ (j + 1) * f 0) +
          (∑ r ∈ Finset.range j, ((j + 1).choose (r + 1) : ℝ) / 2 ^ (j + 1) * f (r + 1)) +
          (((j + 1).choose (j + 1) : ℝ) / 2 ^ (j + 1) * f (j + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    rw [hsplit1, hsplit2, hrhs]
    have hmid : (∑ r ∈ Finset.range j, (j.choose (r + 1) : ℝ) / 2 ^ j * f (r + 1) +
        ∑ r ∈ Finset.range j, (j.choose r : ℝ) / 2 ^ j * f (r + 1)) / 2 =
        ∑ r ∈ Finset.range j, ((j + 1).choose (r + 1) : ℝ) / 2 ^ (j + 1) * f (r + 1) := by
      rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpas : ((j + 1).choose (r + 1) : ℝ) = (j.choose r : ℝ) + (j.choose (r + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ j r
      rw [hpas, pow_succ]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [← hmid, pow_succ]
    ring

private lemma dcIter_eq_splitControls_left (d : Fin 3 → ℕ) (ax : Fin 3) (c : GridIndex d → ℝ)
    (i : GridIndex d) :
    dcIter d ax (i ax).val c (Function.update i ax ⟨0, Nat.succ_pos _⟩) =
      splitControls d c ax false i := by
  have hle : (Function.update i ax ⟨0, Nat.succ_pos _⟩ ax).val + (i ax).val ≤ d ax := by
    simp; exact Nat.le_of_lt_succ (i ax).isLt
  rw [dcIter_eq_binom d ax c (i ax).val _ hle]
  unfold splitControls midpointWeight
  simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, Nat.zero_add, Function.update_idem]
  have hsum_eq : (∑ k : Fin (d ax + 1), ((i ax).val.choose k.val : ℝ) / 2 ^ (i ax).val *
      c (Function.update i ax k)) =
      ∑ k ∈ Finset.range (d ax + 1),
        if h : k < d ax + 1 then ((i ax).val.choose k : ℝ) / 2 ^ (i ax).val *
          c (Function.update i ax ⟨k, h⟩) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  rw [hsum_eq]
  -- Compare range ((i ax).val + 1) vs range (d ax + 1)
  have hlt : (i ax).val + 1 ≤ d ax + 1 := (i ax).isLt
  symm
  have hrange_eq : Finset.range (d ax + 1) =
      Finset.range ((i ax).val + 1 + (d ax + 1 - ((i ax).val + 1))) := by
    congr 1; omega
  rw [hrange_eq, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (d ax + 1 - ((i ax).val + 1)),
      if h : (i ax).val + 1 + x < d ax + 1 then
        ((i ax).val.choose ((i ax).val + 1 + x) : ℝ) / 2 ^ (i ax).val *
          c (Function.update i ax ⟨(i ax).val + 1 + x, h⟩)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rfl
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < d ax + 1 := lt_of_lt_of_le (Finset.mem_range.mp hr) hlt
  simp [hrlt]

private lemma dcIter_eq_splitControls_right (d : Fin 3 → ℕ) (ax : Fin 3) (c : GridIndex d → ℝ)
    (i : GridIndex d) :
    dcIter d ax (d ax - (i ax).val) c i = splitControls d c ax true i := by
  have hile : (i ax).val ≤ d ax := Nat.le_of_lt_succ (i ax).isLt
  have hle : (i ax).val + (d ax - (i ax).val) ≤ d ax := by omega
  rw [dcIter_eq_binom d ax c (d ax - (i ax).val) i hle]
  unfold splitControls midpointWeight
  simp only [↓reduceIte]
  have hsum_eq : (∑ k : Fin (d ax + 1),
      ((i ax).rev.val.choose k.rev.val : ℝ) / 2 ^ (i ax).rev.val *
        c (Function.update i ax k)) =
      ∑ k ∈ Finset.range (d ax + 1),
        if h : k < d ax + 1 then
          ((i ax).rev.val.choose (Fin.rev ⟨k, h⟩).val : ℝ) / 2 ^ (i ax).rev.val *
            c (Function.update i ax ⟨k, h⟩)
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  rw [hsum_eq]
  have hrev_i : (i ax).rev.val = d ax - (i ax).val := by rw [Fin.val_rev]; omega
  symm
  have hrange_eq : Finset.range (d ax + 1) =
      Finset.range ((i ax).val + (d ax - (i ax).val + 1)) := by
    congr 1; omega
  rw [hrange_eq, Finset.sum_range_add]
  have hhead : (∑ k ∈ Finset.range (i ax).val,
      if h : k < d ax + 1 then
        ((i ax).rev.val.choose (Fin.rev ⟨k, h⟩).val : ℝ) / 2 ^ (i ax).rev.val *
          c (Function.update i ax ⟨k, h⟩)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < (i ax).val := Finset.mem_range.mp hk
    split_ifs with h
    · have hrev_k : (Fin.rev ⟨k, h⟩).val = d ax - k := by rw [Fin.val_rev]; dsimp; omega
      rw [hrev_i, hrev_k, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rfl
  rw [hhead, zero_add]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < d ax - (i ax).val + 1 := Finset.mem_range.mp hr
  have hkr : (i ax).val + r < d ax + 1 := by omega
  have hrev_k : (Fin.rev ⟨(i ax).val + r, hkr⟩).val = d ax - (i ax).val - r := by
    rw [Fin.val_rev]; dsimp; omega
  rw [dif_pos hkr, dif_pos hkr, hrev_i, hrev_k, Nat.choose_symm (by omega)]

/-- One-step soundness of `splitLoop`: maintains both `LanesBelow (2^(W-2))` and the exact
    de Casteljau lower-control invariants for `A`, `l`, and `r`. -/
private lemma splitLoop_invariant (cfg : SWARConfig) (ax : Fin 3) (B : ℕ)
    (_hB : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) B) :
    ∀ (steps j A l r : ℕ),
      j + steps = cfg.deg ax →
      LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) A →
      (∀ i : GridIndex cfg.deg, (i ax).val + j ≤ cfg.deg ax →
        swarControls cfg A i ≤ dcIter cfg.deg ax j (swarControls cfg B) i) →
      LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) l →
      (∀ i : GridIndex cfg.deg, (i ax).val ≤ j →
        swarControls cfg l i ≤
          dcIter cfg.deg ax (i ax).val (swarControls cfg B) (Function.update i ax ⟨0, Nat.succ_pos _⟩)) →
      (∀ k < cfg.numLanes, j < (k / cfg.stride ax) % cfg.dim ax → lane cfg.W k l = 0) →
      LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) r →
      (∀ i : GridIndex cfg.deg, cfg.deg ax - j ≤ (i ax).val →
        swarControls cfg r i ≤ dcIter cfg.deg ax (cfg.deg ax - (i ax).val) (swarControls cfg B) i) →
      (∀ k < cfg.numLanes, (k / cfg.stride ax) % cfg.dim ax < cfg.deg ax - j → lane cfg.W k r = 0) →
      let res := splitLoop (cfg.W * cfg.stride ax) (cfg.full0Mask ax) A l r
        ((List.range steps).map fun t => cfg.validMask ax (j + t + 1))
        ((List.range steps).map fun t => cfg.fullMaskAt ax (cfg.deg ax - (j + t + 1)))
        ((j + 1) * (cfg.W * cfg.stride ax))
      LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) res.1 ∧
      LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) res.2 ∧
      (∀ i : GridIndex cfg.deg,
        swarControls cfg res.1 i ≤ splitControls cfg.deg (swarControls cfg B) ax false i) ∧
      (∀ i : GridIndex cfg.deg,
        swarControls cfg res.2 i ≤ splitControls cfg.deg (swarControls cfg B) ax true i) := by
  intro steps
  induction steps with
  | zero =>
    intro j A l r hj hA hAdc hl hldc _ hr hrdc _
    have hjd : j = cfg.deg ax := by omega
    subst hjd
    refine ⟨hl, hr, fun i => ?_, fun i => ?_⟩
    · rw [← dcIter_eq_splitControls_left]
      exact hldc i (Nat.le_of_lt_succ (i ax).isLt)
    · rw [← dcIter_eq_splitControls_right]
      exact hrdc i (by simp)
  | succ steps ih =>
    intro j A l r hj hA hAdc hl hldc hl0 hr hrdc hr0
    have hmap_v : (List.range (steps + 1)).map (fun t => cfg.validMask ax (j + t + 1)) =
        cfg.validMask ax (j + 1) ::
          (List.range steps).map (fun t => cfg.validMask ax ((j + 1) + t + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro t _; dsimp [Function.comp_def]; congr 1; omega
    have hmap_r : (List.range (steps + 1)).map (fun t => cfg.fullMaskAt ax (cfg.deg ax - (j + t + 1))) =
        cfg.fullMaskAt ax (cfg.deg ax - (j + 1)) ::
          (List.range steps).map (fun t => cfg.fullMaskAt ax (cfg.deg ax - ((j + 1) + t + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro t _; dsimp [Function.comp_def]; congr 1; omega
    dsimp only
    rw [hmap_v, hmap_r, splitLoop]
    have hW3 := cfg.hW
    let sh := cfg.W * cfg.stride ax
    let vm := cfg.validMask ax (j + 1)
    let rm := cfg.fullMaskAt ax (cfg.deg ax - (j + 1))
    let A' := ((A + (A >>> sh)) >>> 1) &&& vm
    let l' := l ||| ((A' &&& cfg.full0Mask ax) <<< ((j + 1) * sh))
    let r' := r ||| (A' &&& rm)
    -- Step 1: lane formula for A + (A >>> sh)
    have hAsh_lt : A >>> sh < 2 ^ (cfg.W * cfg.numLanes) := by
      rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hA.2
    have hAsh_below : ∀ k < cfg.numLanes, lane cfg.W k (A >>> sh) < 2 ^ (cfg.W - 2) := by
      intro k hk
      rw [lane_shiftRight_lanes]
      by_cases hks : k + cfg.stride ax < cfg.numLanes
      · exact hA.1 _ hks
      · rw [lane_eq_zero_of_lt hA.2 (Nat.le_of_not_lt hks)]; positivity
    have h2_bound : 2 ^ (cfg.W - 2) + 2 ^ (cfg.W - 2) ≤ 2 ^ cfg.W := by
      have : 2 * 2 ^ (cfg.W - 2) = 2 ^ ((cfg.W - 2) + 1) := by rw [pow_succ, Nat.mul_comm]
      have : 2 ^ ((cfg.W - 2) + 1) ≤ 2 ^ cfg.W := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsum := lane_add hA.2 hAsh_lt fun k hk => by
      linarith [hA.1 k hk, hAsh_below k hk, h2_bound]
    -- Step 2: lane formula for A'
    have hvm := cfg.lane_validMask ax (show j + 1 ≤ cfg.dim ax by unfold dim; omega)
    have hA'_lane (k : ℕ) (hk : k < cfg.numLanes) :
        lane cfg.W k A' =
          if (k / cfg.stride ax) % cfg.dim ax < cfg.dim ax - (j + 1) then
            (lane cfg.W k A + lane cfg.W (k + cfg.stride ax) A) / 2
          else 0 := by
      dsimp only [A', vm]
      rw [lane_and, hvm.1 k hk]
      split_ifs with hc
      · rw [lane_shiftRight_one_and_low cfg.W k _ (by omega), hsum.1 k hk, lane_shiftRight_lanes]
      · simp
    have hA'_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) A' := by
      refine ⟨fun k hk => ?_, and_lt_two_pow_right hvm.2⟩
      rw [hA'_lane k hk]
      split_ifs
      · have h1 := hA.1 k hk
        have h2 : lane cfg.W (k + cfg.stride ax) A < 2 ^ (cfg.W - 2) := by
          by_cases hks : k + cfg.stride ax < cfg.numLanes
          · exact hA.1 _ hks
          · rw [lane_eq_zero_of_lt hA.2 (Nat.le_of_not_lt hks)]; positivity
        omega
      · positivity
    -- Step 3: de Casteljau inequality for A'
    have hA'_dc : ∀ i : GridIndex cfg.deg, (i ax).val + (j + 1) ≤ cfg.deg ax →
        swarControls cfg A' i ≤ dcIter cfg.deg ax (j + 1) (swarControls cfg B) i := by
      intro i hi
      have h1 : (i ax).val + 1 < cfg.deg ax + 1 := by omega
      have hdim_sub : cfg.dim ax - (j + 1) = cfg.deg ax - j := by unfold dim; omega
      have hcoord : (gridIndex cfg.deg i / cfg.stride ax) % cfg.dim ax < cfg.dim ax - (j + 1) := by
        rw [cfg.flatIdx_axis_coord ax i, hdim_sub]; omega
      have hlane := hA'_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i)
      rw [if_pos hcoord, cfg.flatIdx_step ax i h1] at hlane
      have hdiv_le : (((lane cfg.W (gridIndex cfg.deg i) A +
          lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A) / 2 : ℕ) : ℝ) ≤
          ((lane cfg.W (gridIndex cfg.deg i) A : ℝ) +
            lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A) / 2 := by
        have h2 : 2 * ((lane cfg.W (gridIndex cfg.deg i) A +
            lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A) / 2) ≤
            lane cfg.W (gridIndex cfg.deg i) A +
            lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A :=
          Nat.mul_div_le _ 2
        have h2r : (2 : ℝ) * (((lane cfg.W (gridIndex cfg.deg i) A +
            lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A) / 2 : ℕ) : ℝ) ≤
            (lane cfg.W (gridIndex cfg.deg i) A : ℝ) +
            (lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A : ℝ) := by
          exact_mod_cast h2
        linarith
      have hstep1 := hAdc i (by omega)
      have hstep2 := hAdc (Function.update i ax ⟨(i ax).val + 1, h1⟩) (by simp; omega)
      dsimp only [dcIter]
      rw [dif_pos h1]
      unfold swarControls at hstep1 hstep2 ⊢
      rw [hlane]
      have hSpos : (0 : ℝ) < (2 ^ cfg.S_bits : ℝ) := by positivity
      have havg : ((((lane cfg.W (gridIndex cfg.deg i) A +
          lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A) / 2 : ℕ) : ℝ) -
          (2 ^ cfg.biasBits : ℝ)) / (2 ^ cfg.S_bits : ℝ) ≤
          (((lane cfg.W (gridIndex cfg.deg i) A : ℝ) - (2 ^ cfg.biasBits : ℝ)) / (2 ^ cfg.S_bits : ℝ) +
           ((lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A : ℝ) -
             (2 ^ cfg.biasBits : ℝ)) / (2 ^ cfg.S_bits : ℝ)) / 2 := by
        rw [div_le_iff₀ hSpos]
        have : (((lane cfg.W (gridIndex cfg.deg i) A : ℝ) - (2 ^ cfg.biasBits : ℝ)) / (2 ^ cfg.S_bits : ℝ) +
           ((lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A : ℝ) -
             (2 ^ cfg.biasBits : ℝ)) / (2 ^ cfg.S_bits : ℝ)) / 2 * (2 ^ cfg.S_bits : ℝ) =
           ((lane cfg.W (gridIndex cfg.deg i) A : ℝ) +
             lane cfg.W (gridIndex cfg.deg (Function.update i ax ⟨(i ax).val + 1, h1⟩)) A) / 2 -
             (2 ^ cfg.biasBits : ℝ) := by
          field_simp [hSpos.ne']; ring
        linarith
      linarith
    -- Step 4: lane formulas for l' and r'
    have hf0 := cfg.lane_full0Mask ax
    have hrm := cfg.lane_fullMaskAt ax (show cfg.deg ax - (j + 1) < cfg.dim ax by unfold dim; omega)
    have hA'_f0_lane (k : ℕ) (hk : k < cfg.numLanes) :
        lane cfg.W k (A' &&& cfg.full0Mask ax) =
          if (k / cfg.stride ax) % cfg.dim ax = 0 then lane cfg.W k A' else 0 := by
      rw [lane_and, hf0.1 k hk]
      split_ifs
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt_two_pow _ _ _)]
      · simp
    have hshift_eq : (j + 1) * sh = cfg.W * ((j + 1) * cfg.stride ax) := by dsimp [sh]; ring
    have hA'_f0_lt : (A' &&& cfg.full0Mask ax) <<< ((j + 1) * sh) < 2 ^ (cfg.W * cfg.numLanes) := by
      -- Every lane k of (A' &&& full0) is zero unless (k / stride) % dim = 0, so it is
      -- ≤ full0Mask ax, whose shift by (j+1)*sh equals fullMaskAt ax (j+1) < 2^(W*numLanes)!
      have hle_f0 : A' &&& cfg.full0Mask ax ≤ cfg.full0Mask ax := Nat.and_le_right
      have hfull_j1 := cfg.lane_fullMaskAt ax (show j + 1 < cfg.dim ax by unfold dim; omega)
      have hsh_eq : cfg.full0Mask ax <<< ((j + 1) * sh) = cfg.fullMaskAt ax (j + 1) := by
        unfold fullMaskAt; congr 1; dsimp [sh]; ring
      rw [Nat.shiftLeft_eq]
      calc (A' &&& cfg.full0Mask ax) * 2 ^ ((j + 1) * sh)
          ≤ cfg.full0Mask ax * 2 ^ ((j + 1) * sh) := Nat.mul_le_mul_right _ hle_f0
        _ = cfg.fullMaskAt ax (j + 1) := by rw [← Nat.shiftLeft_eq, hsh_eq]
        _ < 2 ^ (cfg.W * cfg.numLanes) := hfull_j1.2
    have hA'_f0_sh_lane (k : ℕ) (hk : k < cfg.numLanes) :
        lane cfg.W k ((A' &&& cfg.full0Mask ax) <<< ((j + 1) * sh)) =
          if (k / cfg.stride ax) % cfg.dim ax = j + 1 then
            lane cfg.W (k - (j + 1) * cfg.stride ax) A'
          else 0 := by
      rw [hshift_eq, lane_shiftLeft_lanes]
      by_cases hcoord : (k / cfg.stride ax) % cfg.dim ax = j + 1
      · have hge : (j + 1) * cfg.stride ax ≤ k := by
          have h1 : j + 1 ≤ k / cfg.stride ax := hcoord ▸ Nat.mod_le _ _
          calc (j + 1) * cfg.stride ax ≤ (k / cfg.stride ax) * cfg.stride ax :=
                Nat.mul_le_mul_right _ h1
            _ ≤ k := Nat.div_mul_le_self k _
        have hlt_sub : k - (j + 1) * cfg.stride ax < cfg.numLanes := lt_of_le_of_lt (Nat.sub_le _ _) hk
        rw [if_pos hge, if_pos hcoord, hA'_f0_lane _ hlt_sub]
        have hsub_coord : ((k - (j + 1) * cfg.stride ax) / cfg.stride ax) % cfg.dim ax = 0 := by
          have hdiv_sub : (k - (j + 1) * cfg.stride ax) / cfg.stride ax = k / cfg.stride ax - (j + 1) := by
            have hdm := Nat.div_add_mod k (cfg.stride ax)
            have h1 : j + 1 ≤ k / cfg.stride ax := hcoord ▸ Nat.mod_le _ _
            have hrew : k - (j + 1) * cfg.stride ax =
                k % cfg.stride ax + cfg.stride ax * (k / cfg.stride ax - (j + 1)) := by
              have hm : cfg.stride ax * (k / cfg.stride ax - (j + 1)) =
                  cfg.stride ax * (k / cfg.stride ax) - cfg.stride ax * (j + 1) :=
                Nat.mul_sub_left_distrib _ _ _
              have hm2 : cfg.stride ax * (j + 1) = (j + 1) * cfg.stride ax := Nat.mul_comm _ _
              have hle2 : (j + 1) * cfg.stride ax ≤ cfg.stride ax * (k / cfg.stride ax) := by
                rw [← hm2]; exact Nat.mul_le_mul_left _ h1
              omega
            rw [hrew, Nat.add_mul_div_left _ _ (cfg.stride_pos ax),
              Nat.div_eq_of_lt (Nat.mod_lt k (cfg.stride_pos ax)), Nat.zero_add]
          rw [hdiv_sub]
          have hq := Nat.div_add_mod (k / cfg.stride ax) (cfg.dim ax)
          rw [hcoord] at hq
          have hrew : k / cfg.stride ax - (j + 1) = cfg.dim ax * ((k / cfg.stride ax) / cfg.dim ax) := by omega
          rw [hrew, Nat.mul_mod_right]
        rw [if_pos hsub_coord]
      · rw [if_neg hcoord]
        split_ifs with hge
        · have hlt_sub : k - (j + 1) * cfg.stride ax < cfg.numLanes := lt_of_le_of_lt (Nat.sub_le _ _) hk
          rw [hA'_f0_lane _ hlt_sub, if_neg]
          intro hzero
          have hdiv_sub : (k - (j + 1) * cfg.stride ax) / cfg.stride ax = k / cfg.stride ax - (j + 1) := by
            have hdm := Nat.div_add_mod k (cfg.stride ax)
            have h1 : j + 1 ≤ k / cfg.stride ax := by
              by_contra hlt_q
              have hlt_q' : k / cfg.stride ax ≤ j := by omega
              have : cfg.stride ax * (k / cfg.stride ax) + k % cfg.stride ax < (j + 1) * cfg.stride ax := by
                have := Nat.mod_lt k (cfg.stride_pos ax); nlinarith
              omega
            have hrew : k - (j + 1) * cfg.stride ax =
                k % cfg.stride ax + cfg.stride ax * (k / cfg.stride ax - (j + 1)) := by
              have hm : cfg.stride ax * (k / cfg.stride ax - (j + 1)) =
                  cfg.stride ax * (k / cfg.stride ax) - cfg.stride ax * (j + 1) :=
                Nat.mul_sub_left_distrib _ _ _
              have hm2 : cfg.stride ax * (j + 1) = (j + 1) * cfg.stride ax := Nat.mul_comm _ _
              have hle2 : (j + 1) * cfg.stride ax ≤ cfg.stride ax * (k / cfg.stride ax) := by
                rw [← hm2]; exact Nat.mul_le_mul_left _ h1
              omega
            rw [hrew, Nat.add_mul_div_left _ _ (cfg.stride_pos ax),
              Nat.div_eq_of_lt (Nat.mod_lt k (cfg.stride_pos ax)), Nat.zero_add]
          rw [hdiv_sub] at hzero
          have hq := Nat.div_add_mod (k / cfg.stride ax - (j + 1)) (cfg.dim ax)
          rw [hzero, Nat.add_zero] at hq
          have h1 : j + 1 ≤ k / cfg.stride ax := by
            by_contra hlt_q
            have hlt_q' : k / cfg.stride ax ≤ j := by omega
            have := Nat.mod_lt k (cfg.stride_pos ax)
            have := Nat.div_add_mod k (cfg.stride ax)
            nlinarith
          have hk_eq : k / cfg.stride ax = cfg.dim ax * ((k / cfg.stride ax - (j + 1)) / cfg.dim ax) + (j + 1) := by omega
          have hmod_eq : (k / cfg.stride ax) % cfg.dim ax = j + 1 := by
            rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (show j + 1 < cfg.dim ax by unfold dim; omega)]
          exact hcoord hmod_eq
        · rfl
    have hl'_lane (k : ℕ) (hk : k < cfg.numLanes) :
        lane cfg.W k l' =
          if (k / cfg.stride ax) % cfg.dim ax = j + 1 then
            lane cfg.W (k - (j + 1) * cfg.stride ax) A'
          else lane cfg.W k l := by
      dsimp only [l']
      rw [lane_or, hA'_f0_sh_lane k hk]
      split_ifs with hc
      · rw [hl0 k hk (by omega), Nat.zero_or]
      · rw [Nat.or_zero]
    have hr'_lane (k : ℕ) (hk : k < cfg.numLanes) :
        lane cfg.W k r' =
          if (k / cfg.stride ax) % cfg.dim ax = cfg.deg ax - (j + 1) then
            lane cfg.W k A'
          else lane cfg.W k r := by
      dsimp only [r', rm]
      rw [lane_or, lane_and, hrm.1 k hk]
      split_ifs with hc
      · rw [hr0 k hk (by omega), Nat.zero_or, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (lane_lt_two_pow _ _ _)]
      · simp
    -- Step 5: verify invariants for (j+1, A', l', r') and apply IH!
    have hl'_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) l' := by
      refine ⟨fun k hk => ?_, or_lt_two_pow hl.2 hA'_f0_lt⟩
      rw [hl'_lane k hk]
      split_ifs
      · exact hA'_below.1 _ (lt_of_le_of_lt (Nat.sub_le _ _) hk)
      · exact hl.1 k hk
    have hr'_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) r' := by
      refine ⟨fun k hk => ?_, or_lt_two_pow hr.2 (and_lt_two_pow_right hrm.2)⟩
      rw [hr'_lane k hk]
      split_ifs
      · exact hA'_below.1 k hk
      · exact hr.1 k hk
    have hl'_dc : ∀ i : GridIndex cfg.deg, (i ax).val ≤ j + 1 →
        swarControls cfg l' i ≤
          dcIter cfg.deg ax (i ax).val (swarControls cfg B) (Function.update i ax ⟨0, Nat.succ_pos _⟩) := by
      intro i hi
      by_cases heq : (i ax).val = j + 1
      · unfold swarControls
        rw [hl'_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i),
          if_pos (by rw [cfg.flatIdx_axis_coord ax i, heq])]
        have hsub := cfg.flatIdx_sub_step ax i (j + 1) (by omega)
        have hzero_upd : Function.update i ax ⟨(i ax).val - (j + 1), by omega⟩ =
            Function.update i ax ⟨0, Nat.succ_pos _⟩ := by
          funext k; by_cases hk : k = ax
          · subst hk; simp [heq]
          · simp [Function.update_of_ne hk]
        have hidx_eq : gridIndex cfg.deg i - (j + 1) * cfg.stride ax =
            gridIndex cfg.deg (Function.update i ax ⟨0, Nat.succ_pos _⟩) := by
          rw [← hzero_upd]; omega
        rw [hidx_eq, heq]
        exact hA'_dc (Function.update i ax ⟨0, Nat.succ_pos _⟩) (by simp; omega)
      · unfold swarControls
        rw [hl'_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i),
          if_neg (by rw [cfg.flatIdx_axis_coord ax i]; exact heq)]
        exact hldc i (by omega)
    have hr'_dc : ∀ i : GridIndex cfg.deg, cfg.deg ax - (j + 1) ≤ (i ax).val →
        swarControls cfg r' i ≤ dcIter cfg.deg ax (cfg.deg ax - (i ax).val) (swarControls cfg B) i := by
      intro i hi
      by_cases heq : (i ax).val = cfg.deg ax - (j + 1)
      · unfold swarControls
        rw [hr'_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i),
          if_pos (by rw [cfg.flatIdx_axis_coord ax i, heq])]
        have hsub : cfg.deg ax - (i ax).val = j + 1 := by omega
        rw [hsub]
        exact hA'_dc i (by omega)
      · unfold swarControls
        rw [hr'_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i),
          if_neg (by rw [cfg.flatIdx_axis_coord ax i]; exact heq)]
        exact hrdc i (by omega)
    have hl'_0 : ∀ k < cfg.numLanes, j + 1 < (k / cfg.stride ax) % cfg.dim ax → lane cfg.W k l' = 0 := by
      intro k hk hgt
      rw [hl'_lane k hk, if_neg (by omega)]
      exact hl0 k hk (by omega)
    have hr'_0 : ∀ k < cfg.numLanes, (k / cfg.stride ax) % cfg.dim ax < cfg.deg ax - (j + 1) →
        lane cfg.W k r' = 0 := by
      intro k hk hlt
      rw [hr'_lane k hk, if_neg (by omega)]
      exact hr0 k hk (by omega)
    have hnext := ih (j + 1) A' l' r' (by omega) hA'_below hA'_dc hl'_below hl'_dc hl'_0
      hr'_below hr'_dc hr'_0
    have hks : (j + 1) * sh + sh = (j + 1 + 1) * sh := by ring
    simpa only [sh, vm, rm, A', l', r', hks] using hnext

/-- **Main SWAR Midpoint Split Soundness Theorem**: bit-parallel `swarSplitAxis` preserves
    `SWAREnvelope` for BOTH the left child (`b.left ax`) and the right child (`b.right ax`). -/
theorem swarSplitAxis_sound (cfg : SWARConfig) (ax : Fin 3) {b : RationalBox 3} {B : ℕ}
    {H : (Fin 3 → ℝ) → ℝ} (henv : SWAREnvelope cfg b B H) :
    let (lc, rc) := swarSplitAxis cfg cfg.canonicalMasks ax B
    SWAREnvelope cfg (b.left ax) lc H ∧ SWAREnvelope cfg (b.right ax) rc H := by
  obtain ⟨hB, hBern⟩ := henv
  have hf0 := cfg.lane_full0Mask ax
  have hfE := cfg.lane_fullMaskAt ax (show cfg.deg ax < cfg.dim ax by unfold dim; omega)
  let l0 := B &&& cfg.full0Mask ax
  let r0 := B &&& cfg.fullMaskAt ax (cfg.deg ax)
  have hl0_lane (k : ℕ) (hk : k < cfg.numLanes) :
      lane cfg.W k l0 = if (k / cfg.stride ax) % cfg.dim ax = 0 then lane cfg.W k B else 0 := by
    dsimp [l0]; rw [lane_and, hf0.1 k hk]
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt_two_pow _ _ _)]
    · simp
  have hr0_lane (k : ℕ) (hk : k < cfg.numLanes) :
      lane cfg.W k r0 = if (k / cfg.stride ax) % cfg.dim ax = cfg.deg ax then lane cfg.W k B else 0 := by
    dsimp [r0]; rw [lane_and, hfE.1 k hk]
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt_two_pow _ _ _)]
    · simp
  have hl0_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) l0 :=
    ⟨fun k hk => by rw [hl0_lane k hk]; split_ifs; exact hB.1 k hk; positivity,
      and_lt_two_pow_right hf0.2⟩
  have hr0_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) r0 :=
    ⟨fun k hk => by rw [hr0_lane k hk]; split_ifs; exact hB.1 k hk; positivity,
      and_lt_two_pow_right hfE.2⟩
  have hinv := splitLoop_invariant cfg ax B hB (cfg.deg ax) 0 B l0 r0 (by omega)
    hB (fun i _ => le_rfl)
    hl0_below
    (fun i hi => by
      have hi0 : (i ax).val = 0 := Nat.eq_zero_of_le_zero hi
      have hupd : Function.update i ax ⟨0, Nat.succ_pos _⟩ = i := by
        funext k; by_cases hk : k = ax
        · subst hk; simp [Fin.ext_iff, hi0]
        · simp [Function.update_of_ne hk]
      unfold swarControls
      rw [hl0_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i),
        if_pos (by rw [cfg.flatIdx_axis_coord ax i, hi0]), hi0, dcIter, hupd])
    (fun k hk hgt => by rw [hl0_lane k hk, if_neg (by omega)])
    hr0_below
    (fun i hi => by
      have hid : (i ax).val = cfg.deg ax := by have := (i ax).isLt; omega
      unfold swarControls
      rw [hr0_lane (gridIndex cfg.deg i) (cfg.flatIdx_lt i),
        if_pos (by rw [cfg.flatIdx_axis_coord ax i, hid]),
        show cfg.deg ax - (i ax).val = 0 by omega, dcIter])
    (fun k hk hlt => by rw [hr0_lane k hk, if_neg (by omega)])
  have hres_eq : swarSplitAxis cfg cfg.canonicalMasks ax B =
      splitLoop (cfg.W * cfg.stride ax) (cfg.full0Mask ax) B l0 r0
        ((List.range (cfg.deg ax)).map fun t => cfg.validMask ax (0 + t + 1))
        ((List.range (cfg.deg ax)).map fun t => cfg.fullMaskAt ax (cfg.deg ax - (0 + t + 1)))
        ((0 + 1) * (cfg.W * cfg.stride ax)) := by
    have hv_eq : cfg.validList ax =
        (List.range (cfg.deg ax)).map fun t => cfg.validMask ax (0 + t + 1) := by
      unfold validList; apply List.map_congr_left; intro t _; simp
    have hr_eq : cfg.rightMaskList ax =
        (List.range (cfg.deg ax)).map fun t => cfg.fullMaskAt ax (cfg.deg ax - (0 + t + 1)) := by
      unfold rightMaskList; apply List.map_congr_left; intro t _; congr 1; omega
    fin_cases ax <;>
      simp only [swarSplitAxis, canonicalMasks, l0, r0, deg, Nat.zero_add, Nat.one_mul]
    · simpa [deg] using congrArg₂ (fun u v => splitLoop (cfg.W * cfg.stride 0) (cfg.full0Mask 0) B
        (B &&& cfg.full0Mask 0) (B &&& cfg.fullMaskAt 0 cfg.d0) u v (cfg.W * cfg.stride 0)) hv_eq hr_eq
    · simpa [deg] using congrArg₂ (fun u v => splitLoop (cfg.W * cfg.stride 1) (cfg.full0Mask 1) B
        (B &&& cfg.full0Mask 1) (B &&& cfg.fullMaskAt 1 cfg.d1) u v (cfg.W * cfg.stride 1)) hv_eq hr_eq
    · simpa [deg] using congrArg₂ (fun u v => splitLoop (cfg.W * cfg.stride 2) (cfg.full0Mask 2) B
        (B &&& cfg.full0Mask 2) (B &&& cfg.fullMaskAt 2 cfg.d2) u v (cfg.W * cfg.stride 2)) hv_eq hr_eq
  rw [hres_eq]
  obtain ⟨hlb, hrb, hlc, hrc⟩ := hinv
  have hhalf (right : Bool) (child : ℕ) (hcb : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) child)
      (hcc : ∀ i, swarControls cfg child i ≤ splitControls cfg.deg (swarControls cfg B) ax right i) :
      SWAREnvelope cfg (boxHalf b ax right) child H := by
    refine ⟨hcb, fun u hu => ?_⟩
    let v := Function.update u ax (midpointParameter right (u ax))
    have hv (j : Fin 3) : 0 ≤ v j ∧ v j ≤ 1 := by
      by_cases hj : j = ax
      · subst j
        have ha := hu ax
        cases right <;>
          simp only [v, Function.update_self, midpointParameter, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith [ha.1, ha.2]
      · simpa only [v, Function.update_of_ne hj] using hu j
    have haff : (fun j => ((boxHalf b ax right).lower j : ℝ) +
        (((boxHalf b ax right).upper j : ℝ) - (boxHalf b ax right).lower j) * u j) =
        fun j => (b.lower j : ℝ) + ((b.upper j : ℝ) - b.lower j) * v j := by
      funext j
      cases right <;> by_cases hj : j = ax
      all_goals first
        | (subst j; simp [boxHalf, RationalBox.left, RationalBox.right, RationalBox.midpoint,
            v, midpointParameter]; ring)
        | simp [boxHalf, RationalBox.left, RationalBox.right, v, Function.update_of_ne hj]
    rw [haff]
    exact (splitControls_lower cfg.deg _ _ ax right hu hcc).trans (hBern v hv)
  exact ⟨hhalf false _ hlb hlc, hhalf true _ hrb hrc⟩

/-! ### Part 5: Fast Fixed-Point 96-bit Logarithm Upper Bound (`logUpperLanes`) -/

def logGrid : ℕ := 2 ^ 96

def ceilDivNat (p q : ℕ) : ℕ := (p + q - 1) / q

lemma ceilDivNat_ge {p q : ℕ} (hq : 0 < q) : (p : ℝ) / q ≤ (ceilDivNat p q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have hz : p ≤ ceilDivNat p q * q := by
    unfold ceilDivNat
    have hdm := Nat.div_add_mod (p + q - 1) q
    have hrm := Nat.mod_lt (p + q - 1) hq
    rw [Nat.mul_comm] at hdm
    omega
  exact_mod_cast hz

def logSeriesLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, pu, hi => hi + 3 * pu
  | k + 1, j, zu, pu, hi =>
    let hi' := hi + ceilDivNat (2 * pu) (2 * j + 1)
    let pu' := ceilDivNat (pu * zu) logGrid
    logSeriesLoop k (j + 1) zu pu' hi'

def logSeriesHi (n d : ℕ) : ℕ :=
  let pu := ceilDivNat (logGrid * (n - d)) (n + d)
  let zu := ceilDivNat (pu * pu) logGrid
  logSeriesLoop 24 0 zu pu 0

def log2Lo96 : ℕ := 54916777467707473351141471128
def log2Hi96 : ℕ := 54916777467707473351141471129

private theorem log2_rat_lo : (log2Lo96 : ℚ) / (logGrid : ℚ) ≤ logSeriesRat 35 2 := by
  decide +kernel

private theorem log2_rat_hi :
    logSeriesRat 35 2 + logSeriesErrorRat 35 2 ≤ (log2Hi96 : ℚ) / (logGrid : ℚ) := by
  decide +kernel

theorem log2_bounds96 :
    (log2Lo96 : ℝ) / (logGrid : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi96 : ℝ) / (logGrid : ℝ) := by
  have hb := logSeriesRat_bounds (y := 2) (by decide) 35
  have hlo : ((log2Lo96 : ℚ) / (logGrid : ℚ) : ℝ) ≤ (logSeriesRat 35 2 : ℝ) := by
    exact_mod_cast log2_rat_lo
  have hhi : ((logSeriesRat 35 2 + logSeriesErrorRat 35 2 : ℚ) : ℝ) ≤
      ((log2Hi96 : ℚ) / (logGrid : ℚ) : ℝ) := by
    exact_mod_cast log2_rat_hi
  simp only [Rat.cast_natCast, Rat.cast_ofNat] at hlo hhi hb
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

private lemma logSeriesLoop_ge {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1 / 3) :
    ∀ (k j zu pu hi : ℕ),
      t ^ 2 ≤ (zu : ℝ) / (logGrid : ℝ) →
      t ^ (2 * j + 1) ≤ (pu : ℝ) / (logGrid : ℝ) →
      (hi : ℝ) / (logGrid : ℝ) +
        (∑ r ∈ Finset.range k, 2 * t ^ (2 * (j + r) + 1) / (2 * ((j + r : ℕ) : ℝ) + 1)) +
        3 * t ^ (2 * (j + k) + 1) ≤
      (logSeriesLoop k j zu pu hi : ℝ) / (logGrid : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro j zu pu hi _ hpu
    simp only [logSeriesLoop, Finset.range_zero, Finset.sum_empty, add_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
    linarith
  | succ k ih =>
    intro j zu pu hi hzu hpu
    have hG : (0 : ℝ) < (logGrid : ℝ) := by norm_num [logGrid]
    have hpu' : t ^ (2 * (j + 1) + 1) ≤ (ceilDivNat (pu * zu) logGrid : ℝ) / (logGrid : ℝ) := by
      have h1 : (pu : ℝ) * (zu : ℝ) / (logGrid : ℝ) ≤ (ceilDivNat (pu * zu) logGrid : ℝ) := by
        simpa [Nat.cast_mul] using ceilDivNat_ge (p := pu * zu) (q := logGrid) (by norm_num [logGrid])
      have h2 : t ^ (2 * (j + 1) + 1) = t ^ (2 * j + 1) * t ^ 2 := by ring
      rw [h2]
      calc t ^ (2 * j + 1) * t ^ 2
          ≤ ((pu : ℝ) / (logGrid : ℝ)) * ((zu : ℝ) / (logGrid : ℝ)) :=
            mul_le_mul hpu hzu (sq_nonneg t) (div_nonneg (Nat.cast_nonneg _) hG.le)
        _ = ((pu : ℝ) * (zu : ℝ) / (logGrid : ℝ)) / (logGrid : ℝ) := by ring
        _ ≤ (ceilDivNat (pu * zu) logGrid : ℝ) / (logGrid : ℝ) :=
            div_le_div_of_nonneg_right h1 hG.le
    have hstep := ih (j + 1) zu (ceilDivNat (pu * zu) logGrid)
      (hi + ceilDivNat (2 * pu) (2 * j + 1)) hzu hpu'
    have hterm : 2 * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
        (ceilDivNat (2 * pu) (2 * j + 1) : ℝ) / (logGrid : ℝ) := by
      have hc := ceilDivNat_ge (p := 2 * pu) (q := 2 * j + 1) (Nat.succ_pos _)
      have hden_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
      have hc' : 2 * (pu : ℝ) / (2 * (j : ℝ) + 1) ≤ (ceilDivNat (2 * pu) (2 * j + 1) : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hc
      calc 2 * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
          ≤ 2 * ((pu : ℝ) / (logGrid : ℝ)) / (2 * (j : ℝ) + 1) := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpu (by norm_num)) hden_pos.le
        _ = (2 * (pu : ℝ) / (2 * (j : ℝ) + 1)) / (logGrid : ℝ) := by ring
        _ ≤ (ceilDivNat (2 * pu) (2 * j + 1) : ℝ) / (logGrid : ℝ) :=
            div_le_div_of_nonneg_right hc' hG.le
    have hsum_split :
        (∑ r ∈ Finset.range (k + 1), 2 * t ^ (2 * (j + r) + 1) / (2 * ((j + r : ℕ) : ℝ) + 1)) =
        2 * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        (∑ r ∈ Finset.range k, 2 * t ^ (2 * (j + 1 + r) + 1) / (2 * ((j + 1 + r : ℕ) : ℝ) + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : j + (r + 1) = j + 1 + r := by omega
      simp [heq]
    have hcast_hi : ((hi + ceilDivNat (2 * pu) (2 * j + 1) : ℕ) : ℝ) / (logGrid : ℝ) =
        (hi : ℝ) / (logGrid : ℝ) + (ceilDivNat (2 * pu) (2 * j + 1) : ℝ) / (logGrid : ℝ) := by
      push_cast; ring
    have hjk : j + 1 + k = j + (k + 1) := by omega
    rw [hjk, hcast_hi] at hstep
    rw [logSeriesLoop, hsum_split]
    linarith

theorem logSeriesHi_sound {n d : ℕ} (hd : 0 < d) (hlo : d ≤ n) (hhi : n ≤ 2 * d) :
    Real.log ((n : ℝ) / d) ≤ (logSeriesHi n d : ℝ) / (logGrid : ℝ) := by
  let y : ℚ := (n : ℚ) / d
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hy1 : 1 ≤ y := (one_le_div hdQ).2 (by exact_mod_cast hlo)
  have hb := (logSeriesRat_bounds hy1 24).2
  have hyR : (y : ℝ) = (n : ℝ) / d := by simp [y]
  rw [hyR] at hb
  let t : ℝ := ((n : ℝ) - d) / ((n : ℝ) + d)
  have hnd : (0 : ℝ) < (n : ℝ) + d := by positivity
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)) hnd.le
  have ht1 : t ≤ 1 / 3 := by
    rw [div_le_iff₀ hnd]
    have hhiR : (n : ℝ) ≤ 2 * d := by exact_mod_cast hhi
    linarith
  have ht_eq : ((y : ℝ) - 1) / ((y : ℝ) + 1) = t := by
    rw [hyR]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp [t]; field_simp [hdR]
  have hG : (0 : ℝ) < (logGrid : ℝ) := by norm_num [logGrid]
  let pu := ceilDivNat (logGrid * (n - d)) (n + d)
  let zu := ceilDivNat (pu * pu) logGrid
  have hpu : t ^ (2 * 0 + 1) ≤ (pu : ℝ) / (logGrid : ℝ) := by
    rw [pow_one]
    have hc := ceilDivNat_ge (p := logGrid * (n - d)) (q := n + d) (by omega)
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - d := Nat.cast_sub hlo
    have hc' : (logGrid : ℝ) * ((n : ℝ) - d) / ((n : ℝ) + d) ≤ (pu : ℝ) := by
      simpa [pu, Nat.cast_mul, Nat.cast_add, hsub] using hc
    dsimp [t]
    rw [le_div_iff₀ hG]
    linarith [show ((n : ℝ) - d) / ((n : ℝ) + d) * (logGrid : ℝ) =
      (logGrid : ℝ) * ((n : ℝ) - d) / ((n : ℝ) + d) by ring]
  have hzu : t ^ 2 ≤ (zu : ℝ) / (logGrid : ℝ) := by
    have hc := ceilDivNat_ge (p := pu * pu) (q := logGrid) (by norm_num [logGrid])
    have hc' : (pu : ℝ) * (pu : ℝ) / (logGrid : ℝ) ≤ (zu : ℝ) := by
      simpa [zu, Nat.cast_mul] using hc
    have hpu' : t ≤ (pu : ℝ) / (logGrid : ℝ) := by simpa using hpu
    calc t ^ 2 = t * t := sq t
      _ ≤ ((pu : ℝ) / (logGrid : ℝ)) * ((pu : ℝ) / (logGrid : ℝ)) :=
          mul_le_mul hpu' hpu' ht0 (div_nonneg (Nat.cast_nonneg _) hG.le)
      _ = ((pu : ℝ) * (pu : ℝ) / (logGrid : ℝ)) / (logGrid : ℝ) := by ring
      _ ≤ (zu : ℝ) / (logGrid : ℝ) := div_le_div_of_nonneg_right hc' hG.le
  have hloop := logSeriesLoop_ge ht0 ht1 24 0 zu pu 0 hzu hpu
  simp only [Nat.cast_zero, zero_div, zero_add] at hloop
  have herr : 2 * t ^ 49 / (1 - t ^ 2) ≤ 3 * t ^ 49 := by
    have hden : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
    have ht49 : 0 ≤ t ^ 49 := pow_nonneg ht0 49
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hrat_eq : ((logSeriesRat 24 y + logSeriesErrorRat 24 y : ℚ) : ℝ) =
      (∑ r ∈ Finset.range 24, 2 * t ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) +
      2 * t ^ 49 / (1 - t ^ 2) := by
    simp only [Rat.cast_add, logSeriesRat, logSeriesErrorRat, List.sum_ofFn, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
      Rat.cast_natCast, ht_eq]
    rw [Fin.sum_univ_eq_sum_range (fun r => t ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) 24,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrat_eq] at hb
  change Real.log ((n : ℝ) / d) ≤ (logSeriesLoop 24 0 zu pu 0 : ℝ) / (logGrid : ℝ)
  linarith

def logNormPos (n d : ℕ) (k : ℤ) : ℕ → ℤ × ℕ × ℕ
  | 0 => (k, n, d)
  | fuel + 1 =>
    if n < d then logNormPos (2 * n) d (k - 1) fuel
    else if n ≥ 2 * d then logNormPos n (2 * d) (k + 1) fuel
    else (k, n, d)

private lemma logNormPos_invariant :
    ∀ fuel (n d : ℕ) (k : ℤ), 0 < n → 0 < d →
      let res := logNormPos n d k fuel
      0 < res.2.1 ∧ 0 < res.2.2 ∧
        Real.log ((n : ℝ) / d) + (k : ℝ) * Real.log 2 =
          Real.log ((res.2.1 : ℝ) / res.2.2) + (res.1 : ℝ) * Real.log 2 := by
  intro fuel
  induction fuel with
  | zero => intro n d k hn hd; exact ⟨hn, hd, rfl⟩
  | succ fuel ih =>
    intro n d k hn hd
    dsimp only [logNormPos]
    split_ifs with h1 h2
    · have hrec := ih (2 * n) d (k - 1) (by omega) hd
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [← hrec.2.2]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hlog : Real.log (((2 * n : ℕ) : ℝ) / d) = Real.log 2 + Real.log ((n : ℝ) / d) := by
        push_cast
        rw [mul_div_assoc, Real.log_mul (by norm_num) (div_ne_zero hnR hdR)]
      rw [hlog, Int.cast_sub, Int.cast_one]; ring
    · have hrec := ih n (2 * d) (k + 1) hn (by omega)
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [← hrec.2.2]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hlog : Real.log ((n : ℝ) / ((2 * d : ℕ) : ℝ)) = Real.log ((n : ℝ) / d) - Real.log 2 := by
        have hrew : (n : ℝ) / ((2 * d : ℕ) : ℝ) = ((n : ℝ) / d) / 2 := by push_cast; ring
        rw [hrew, Real.log_div (div_ne_zero hnR hdR) (by norm_num)]
      rw [hlog, Int.cast_add, Int.cast_one]; ring
    · exact ⟨hn, hd, rfl⟩

/-- Integer ceiling division `⌈p / q⌉` for `q > 0`, matching Python `-((-p) // q)`. -/
def ceilDivInt (p q : ℤ) : ℤ := Int.neg ((Int.neg p) / q)

lemma ceilDivInt_ge (p : ℤ) {q : ℤ} (hq : 0 < q) : (p : ℝ) / q ≤ (ceilDivInt p q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have hmul : q * ((-p) / q) ≤ -p := by
    have h1 := Int.mul_ediv_add_emod (-p) q
    have h2 := Int.emod_nonneg (-p) hq.ne'
    omega
  have hz : p ≤ ceilDivInt p q * q := by
    unfold ceilDivInt
    have heq : Int.neg ((Int.neg p) / q) * q = -(q * ((-p) / q)) := by
      change -((-p) / q) * q = -(q * ((-p) / q)); ring
    rw [heq]; omega
  exact_mod_cast hz

lemma floorDivInt_le (p : ℤ) {q : ℤ} (hq : 0 < q) : ((p / q : ℤ) : ℝ) ≤ (p : ℝ) / q := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqR]
  have h1 := Int.mul_ediv_add_emod p q
  have h2 := Int.emod_nonneg p hq.ne'
  have hz : (p / q) * q ≤ p := by rw [Int.mul_comm]; omega
  exact_mod_cast hz

/-- Fixed-point upper bound on `2^S_bits * log(n / d)`, returning `none` if normalization
    did not reach `[1, 2]`. -/
def logUpperLanesOpt (S_bits n d : ℕ) : Option ℤ :=
  if n == 0 || d == 0 then none
  else
    let (k, n', d') := logNormPos n d 0 64
    if d' ≤ n' && n' ≤ 2 * d' then
      let hi : ℤ := (logSeriesHi n' d' : ℤ) +
        (if k ≥ 0 then k * (log2Hi96 : ℤ) else k * (log2Lo96 : ℤ))
      some (if S_bits ≤ 96 then ceilDivInt hi (2 ^ (96 - S_bits) : ℤ)
            else hi * (2 ^ (S_bits - 96) : ℤ))
    else none

theorem logUpperLanesOpt_sound {S_bits n d : ℕ} {val : ℤ}
    (h : logUpperLanesOpt S_bits n d = some val) :
    Real.log ((n : ℝ) / d) ≤ (val : ℝ) / (2 ^ S_bits : ℝ) := by
  unfold logUpperLanesOpt at h
  by_cases h0 : (n == 0 || d == 0) = true
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
  have hn : 0 < n := Nat.pos_of_ne_zero h0.1
  have hd : 0 < d := Nat.pos_of_ne_zero h0.2
  have hinv := logNormPos_invariant 64 n d 0 hn hd
  rcases hres : logNormPos n d 0 64 with ⟨k, n', d'⟩
  rw [hres] at h hinv
  dsimp only at h hinv
  by_cases hrange : (decide (d' ≤ n') && decide (n' ≤ 2 * d')) = true
  · rw [if_pos hrange] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    obtain ⟨hd', hle'⟩ := hrange
    obtain ⟨_, hd'_pos, hlog_eq⟩ := hinv
    simp only [Int.cast_zero, zero_mul, add_zero] at hlog_eq
    have hs := logSeriesHi_sound hd'_pos hd' hle'
    have hlog2 := log2_bounds96
    have hk_bound : (k : ℝ) * Real.log 2 ≤
        ((if k ≥ 0 then k * (log2Hi96 : ℤ) else k * (log2Lo96 : ℤ) : ℤ) : ℝ) / (logGrid : ℝ) := by
      split_ifs with hk
      · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((log2Hi96 : ℝ) / (logGrid : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog2.2 hkR
          _ = ((k * (log2Hi96 : ℤ) : ℤ) : ℝ) / (logGrid : ℝ) := by push_cast; ring
      · have hkR : (k : ℝ) ≤ 0 := by
          have : k ≤ 0 := by omega
          exact_mod_cast this
        calc (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((log2Lo96 : ℝ) / (logGrid : ℝ)) :=
              mul_le_mul_of_nonpos_left hlog2.1 hkR
          _ = ((k * (log2Lo96 : ℤ) : ℤ) : ℝ) / (logGrid : ℝ) := by push_cast; ring
    let hi : ℤ := (logSeriesHi n' d' : ℤ) +
      (if k ≥ 0 then k * (log2Hi96 : ℤ) else k * (log2Lo96 : ℤ))
    have hhi_bound : Real.log ((n : ℝ) / d) ≤ (hi : ℝ) / (logGrid : ℝ) := by
      rw [hlog_eq]
      have hhi_cast : (hi : ℝ) / (logGrid : ℝ) =
          (logSeriesHi n' d' : ℝ) / (logGrid : ℝ) +
          ((if k ≥ 0 then k * (log2Hi96 : ℤ) else k * (log2Lo96 : ℤ) : ℤ) : ℝ) / (logGrid : ℝ) := by
        simp only [hi, Int.cast_add, Int.cast_natCast, add_div]
      linarith
    simp only [Option.some.injEq] at h
    rw [← h]
    have hlg : (logGrid : ℝ) = (2 : ℝ) ^ 96 := by norm_num [logGrid]
    by_cases hS : S_bits ≤ 96
    · rw [if_pos hS]
      have hc := ceilDivInt_ge hi (q := (2 ^ (96 - S_bits) : ℤ)) (by positivity)
      have hpow : (logGrid : ℝ) = (2 ^ S_bits : ℝ) * (2 ^ (96 - S_bits) : ℝ) := by
        rw [hlg, ← pow_add, Nat.add_sub_of_le hS]
      have hSpos : (0 : ℝ) < 2 ^ S_bits := by positivity
      calc Real.log ((n : ℝ) / d)
          ≤ (hi : ℝ) / (logGrid : ℝ) := hhi_bound
        _ = ((hi : ℝ) / ((2 ^ (96 - S_bits) : ℤ) : ℝ)) / (2 ^ S_bits : ℝ) := by
            rw [hpow]; push_cast; ring
        _ ≤ (ceilDivInt hi (2 ^ (96 - S_bits) : ℤ) : ℝ) / (2 ^ S_bits : ℝ) :=
            div_le_div_of_nonneg_right hc hSpos.le
    · rw [if_neg hS]
      have hSge : 96 ≤ S_bits := by omega
      have hpow : (2 ^ S_bits : ℝ) = (logGrid : ℝ) * (2 ^ (S_bits - 96) : ℝ) := by
        rw [hlg, ← pow_add, Nat.add_sub_of_le hSge]
      have hGpos : (0 : ℝ) < (logGrid : ℝ) := by norm_num [logGrid]
      have hEpos : (0 : ℝ) < (2 ^ (S_bits - 96) : ℝ) := by positivity
      calc Real.log ((n : ℝ) / d)
          ≤ (hi : ℝ) / (logGrid : ℝ) := hhi_bound
        _ = ((hi * (2 ^ (S_bits - 96) : ℤ) : ℤ) : ℝ) / (2 ^ S_bits : ℝ) := by
            rw [hpow]; push_cast; field_simp [hGpos.ne', hEpos.ne']
  · rw [if_neg hrange] at h; cases h

/-! ### Part 6: Dyadic Box (`DBox`), Pruning, Fast 4-Mul Ramp Tangent Check, and Replay -/

/-- Dyadic box with exact integer numerators over `baseDen * 2^s` on each axis. -/
structure DBox where
  ul : ℤ
  uh : ℤ
  su : ℕ
  vl : ℤ
  vh : ℤ
  sv : ℕ
  tl : ℤ
  th : ℤ
  st : ℕ

namespace DBox

def left0 (b : DBox) : DBox := { b with ul := 2 * b.ul, uh := b.ul + b.uh, su := b.su + 1 }
def right0 (b : DBox) : DBox := { b with ul := b.ul + b.uh, uh := 2 * b.uh, su := b.su + 1 }
def left1 (b : DBox) : DBox := { b with vl := 2 * b.vl, vh := b.vl + b.vh, sv := b.sv + 1 }
def right1 (b : DBox) : DBox := { b with vl := b.vl + b.vh, vh := 2 * b.vh, sv := b.sv + 1 }
def left2 (b : DBox) : DBox := { b with tl := 2 * b.tl, th := b.tl + b.th, st := b.st + 1 }
def right2 (b : DBox) : DBox := { b with tl := b.tl + b.th, th := 2 * b.th, st := b.st + 1 }

def child (b : DBox) (ax : Fin 3) (right : Bool) : DBox :=
  match ax, right with
  | ⟨0, _⟩, false => b.left0
  | ⟨0, _⟩, true  => b.right0
  | ⟨1, _⟩, false => b.left1
  | ⟨1, _⟩, true  => b.right1
  | ⟨2, _⟩, false => b.left2
  | ⟨2, _⟩, true  => b.right2

def toRatBox (baseDen : ℕ) (b : DBox) : RationalBox 3 where
  lower := ![(b.ul : ℚ) / (baseDen * 2 ^ b.su), (b.vl : ℚ) / (baseDen * 2 ^ b.sv),
             (b.tl : ℚ) / (baseDen * 2 ^ b.st)]
  upper := ![(b.uh : ℚ) / (baseDen * 2 ^ b.su), (b.vh : ℚ) / (baseDen * 2 ^ b.sv),
             (b.th : ℚ) / (baseDen * 2 ^ b.st)]

lemma child_toRatBox (baseDen : ℕ) (b : DBox) (ax : Fin 3) (right : Bool) :
    (b.child ax right).toRatBox baseDen = boxHalf (b.toRatBox baseDen) ax right := by
  fin_cases ax <;> cases right <;>
    simp only [child, left0, right0, left1, right1, left2, right2, boxHalf,
      RationalBox.left, RationalBox.right, RationalBox.midpoint, toRatBox,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    congr 1 <;> funext j <;> fin_cases j <;>
      simp [Function.update, pow_succ] <;> ring

def aligned (b : DBox) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ :=
  let s := max b.su (max b.sv b.st)
  let fu : ℤ := (2 ^ (s - b.su) : ℕ)
  let fv : ℤ := (2 ^ (s - b.sv) : ℕ)
  let ft : ℤ := (2 ^ (s - b.st) : ℕ)
  (b.ul * fu, b.uh * fu, b.vl * fv, b.vh * fv, b.tl * ft, b.th * ft, s)

lemma aligned_rat (baseDen : ℕ) (hb : 0 < baseDen) (b : DBox) :
    let (ul, uh, vl, vh, tl, th, s) := b.aligned
    let den : ℚ := (baseDen : ℚ) * (2 ^ s : ℚ)
    (b.toRatBox baseDen).lower 0 = (ul : ℚ) / den ∧
    (b.toRatBox baseDen).upper 0 = (uh : ℚ) / den ∧
    (b.toRatBox baseDen).lower 1 = (vl : ℚ) / den ∧
    (b.toRatBox baseDen).upper 1 = (vh : ℚ) / den ∧
    (b.toRatBox baseDen).lower 2 = (tl : ℚ) / den ∧
    (b.toRatBox baseDen).upper 2 = (th : ℚ) / den := by
  dsimp only [aligned, toRatBox]
  set s := max b.su (max b.sv b.st)
  have hu : b.su ≤ s := le_max_left _ _
  have hv : b.sv ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht : b.st ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hden : (baseDen : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpu : (2 ^ s : ℚ) = (2 ^ b.su : ℚ) * (2 ^ (s - b.su) : ℚ) := by
    rw [← pow_add, Nat.add_sub_of_le hu]
  have hpv : (2 ^ s : ℚ) = (2 ^ b.sv : ℚ) * (2 ^ (s - b.sv) : ℚ) := by
    rw [← pow_add, Nat.add_sub_of_le hv]
  have hpt : (2 ^ s : ℚ) = (2 ^ b.st : ℚ) * (2 ^ (s - b.st) : ℚ) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  have h2u : (2 ^ (s - b.su) : ℚ) ≠ 0 := by positivity
  have h2v : (2 ^ (s - b.sv) : ℚ) ≠ 0 := by positivity
  have h2t : (2 ^ (s - b.st) : ℚ) ≠ 0 := by positivity
  have h2su : (2 ^ b.su : ℚ) ≠ 0 := by positivity
  have h2sv : (2 ^ b.sv : ℚ) ≠ 0 := by positivity
  have h2st : (2 ^ b.st : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero]; push_cast; rw [hpu]; field_simp [hden, h2u, h2su]
  · simp only [Matrix.cons_val_zero]; push_cast; rw [hpu]; field_simp [hden, h2u, h2su]
  · simp only [Matrix.cons_val_one]; push_cast; rw [hpv]; field_simp [hden, h2v, h2sv]
  · simp only [Matrix.cons_val_one]; push_cast; rw [hpv]; field_simp [hden, h2v, h2sv]
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; rw [hpt]; field_simp [hden, h2t, h2st]
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; rw [hpt]; field_simp [hden, h2t, h2st]

end DBox

/-- Fast integer pruning check matching `gramPrune (minDistNum / minDistDen) ordered`. -/
def swarPrune (baseDen minDistNum minDistDen : ℕ) (ordered : Bool) (b : DBox) : Bool :=
  let (ul, uh, _vl, vh, tl, th, s) := b.aligned
  let minabs : ℤ := if tl > 0 then tl else if th < 0 then -th else 0
  let dmax : ℤ := uh + vh - 2 * tl
  let den : ℤ := (baseDen : ℤ) * (2 ^ s : ℕ)
  (ordered && decide (ul > vh)) ||
    decide (minabs * minabs > uh * vh) ||
    decide ((minDistDen : ℤ) * dmax < (minDistNum : ℤ) * den)

theorem swarPrune_sound {baseDen minDistNum minDistDen : ℕ} (hb : 0 < baseDen)
    (hmd : 0 < minDistDen) {ordered : Bool} {b : DBox}
    (h : swarPrune baseDen minDistNum minDistDen ordered b = true)
    {x : Fin 3 → ℝ} (hx : (b.toRatBox baseDen).Contains x) :
    ¬ gramPairDomain ((minDistNum : ℚ) / minDistDen : ℚ) ordered x := by
  have har := b.aligned_rat baseDen hb
  dsimp only [swarPrune] at h
  rcases h_al : b.aligned with ⟨ul, uh, vl, vh, tl, th, s⟩
  rw [h_al] at h har
  dsimp only at h har
  obtain ⟨hul, huh, hvl, hvh, htl, hth⟩ := har
  have hdenQ : (0 : ℚ) < (baseDen : ℚ) * (2 ^ s : ℚ) := by positivity
  have hdenR : (0 : ℝ) < ((baseDen : ℤ) * (2 ^ s : ℕ) : ℤ) := by positivity
  apply gramPrune_sound (b := b.toRatBox baseDen) _ hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [gramPrune, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    minimumAbs, maxDistance, hul, huh, hvh, htl, hth]
  rcases h with (⟨hord, hsep⟩ | hgram) | hdist
  · left; left; refine ⟨hord, ?_⟩
    rw [div_lt_div_iff_of_pos_right hdenQ]
    exact_mod_cast hsep
  · left; right
    have hmin_ge : ((if tl > 0 then tl else if th < 0 then -th else 0 : ℤ) : ℚ) /
        ((baseDen : ℚ) * (2 ^ s : ℚ)) ≤
        max 0 (max ((tl : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ)))
          (-((th : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ))))) := by
      split_ifs
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [Int.cast_neg, neg_div]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · simp
    have hmin_nn : 0 ≤ ((if tl > 0 then tl else if th < 0 then -th else 0 : ℤ) : ℚ) /
        ((baseDen : ℚ) * (2 ^ s : ℚ)) := by
      apply div_nonneg _ hdenQ.le
      split_ifs with h1 h2
      · exact_mod_cast h1.le
      · exact_mod_cast (show (0 : ℤ) ≤ -th by omega)
      · simp
    have hsq_le : (((if tl > 0 then tl else if th < 0 then -th else 0 : ℤ) : ℚ) /
        ((baseDen : ℚ) * (2 ^ s : ℚ))) ^ 2 ≤
        max 0 (max ((tl : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ)))
          (-((th : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ))))) ^ 2 :=
      pow_le_pow_left₀ hmin_nn hmin_ge 2
    have hgt : (uh : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ)) * ((vh : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ))) <
        (((if tl > 0 then tl else if th < 0 then -th else 0 : ℤ) : ℚ) /
          ((baseDen : ℚ) * (2 ^ s : ℚ))) ^ 2 := by
      rw [div_mul_div_comm, div_pow, ← sq, div_lt_div_iff_of_pos_right (sq_pos_of_pos hdenQ)]
      rw [sq]
      exact_mod_cast hgram
    exact lt_of_lt_of_le hgt hsq_le
  · right
    have hmdQ : (0 : ℚ) < (minDistDen : ℚ) := by exact_mod_cast hmd
    have hrew : (uh : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ)) +
        (vh : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ)) -
        2 * ((tl : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ))) =
        ((uh + vh - 2 * tl : ℤ) : ℚ) / ((baseDen : ℚ) * (2 ^ s : ℚ)) := by
      push_cast; ring
    rw [hrew, div_lt_div_iff₀ hdenQ hmdQ]
    have hcast : ((minDistDen : ℤ) * (uh + vh - 2 * tl) : ℚ) <
        ((minDistNum : ℤ) * ((baseDen : ℤ) * (2 ^ s : ℕ)) : ℚ) := by exact_mod_cast hdist
    push_cast at hcast ⊢
    linarith

/-- Fast 4-multiplication linear-ramp SWAR tangent leaf check (`A` action). -/
def swarDominates (cfg : SWARConfig) (m : SWARMasks) (baseDen minDistNum minDistDen : ℕ)
    (ctrl : ℕ) (b : DBox) : Bool :=
  let (ul, uh, vl, vh, tl, th, s) := b.aligned
  let den : ℤ := (baseDen : ℤ) * (2 ^ s : ℕ)
  let dlo_m : ℤ := (minDistDen : ℤ) * (ul + vl - 2 * th)
  let dlo_c : ℤ := if dlo_m ≥ (minDistNum : ℤ) * den then dlo_m else (minDistNum : ℤ) * den
  let dhi_m : ℤ := (minDistDen : ℤ) * (uh + vh - 2 * tl)
  let a_num : ℤ := dlo_c + dhi_m
  let a_den : ℤ := 2 * (minDistDen : ℤ) * den
  if a_num ≤ 0 || a_den ≤ 0 then false
  else
    match logUpperLanesOpt cfg.S_bits a_num.toNat a_den.toNat with
    | none => false
    | some logU =>
      let S_int : ℤ := (2 ^ cfg.S_bits : ℕ)
      let d0 : ℤ := ul + vl - 2 * tl
      let base : ℤ := (2 ^ cfg.biasBits : ℕ) +
        ceilDivInt (S_int * (2 * (minDistDen : ℤ) * d0 - a_num)) a_num + logU
      let r0 : ℤ := ceilDivInt (S_int * 2 * (minDistDen : ℤ) * (uh - ul)) ((cfg.d0 : ℤ) * a_num)
      let r1 : ℤ := ceilDivInt (S_int * 2 * (minDistDen : ℤ) * (vh - vl)) ((cfg.d1 : ℤ) * a_num)
      let r2 : ℤ := (S_int * 4 * (minDistDen : ℤ) * (th - tl)) / ((cfg.d2 : ℤ) * a_num)
      let lo : ℤ := base - r2 * (cfg.d2 : ℤ)
      let hi : ℤ := base + r0 * (cfg.d0 : ℤ) + r1 * (cfg.d1 : ℤ)
      if lo < 0 || hi ≥ (2 ^ (cfg.W - 2) : ℕ) || r0 < 0 || r1 < 0 || r2 < 0 then false
      else
        let T : ℕ := base.toNat * m.ones + r0.toNat * m.ramp0 + r1.toNat * m.ramp1 - r2.toNat * m.ramp2
        ((ctrl + m.high - T) &&& m.high) == m.high

/-- **Soundness of the 4-multiplication SWAR ramp tangent leaf rule (`swarDominates`)**. -/
theorem swarDominates_sound (cfg : SWARConfig) {baseDen minDistNum minDistDen : ℕ}
    (hb : 0 < baseDen) (hmd : 0 < minDistDen)
    {ctrl : ℕ} {b : DBox} {H : (Fin 3 → ℝ) → ℝ}
    (hok : swarDominates cfg cfg.canonicalMasks baseDen minDistNum minDistDen ctrl b = true)
    (henv : SWAREnvelope cfg (b.toRatBox baseDen) ctrl H)
    {x : Fin 3 → ℝ} (hx : (b.toRatBox baseDen).Contains x) (hdx : 0 < gapDistance x) :
    Real.log (gapDistance x) ≤ H x := by
  have har := b.aligned_rat baseDen hb
  dsimp only [swarDominates] at hok
  rcases h_al : b.aligned with ⟨ul, uh, vl, vh, tl, th, s⟩
  rw [h_al] at hok har
  dsimp only at hok har
  obtain ⟨hul, huh, hvl, hvh, htl, hth⟩ := har
  set den : ℤ := (baseDen : ℤ) * (2 ^ s : ℕ)
  set dlo_m : ℤ := (minDistDen : ℤ) * (ul + vl - 2 * th)
  set dlo_c : ℤ := if dlo_m ≥ (minDistNum : ℤ) * den then dlo_m else (minDistNum : ℤ) * den
  set dhi_m : ℤ := (minDistDen : ℤ) * (uh + vh - 2 * tl)
  set a_num : ℤ := dlo_c + dhi_m
  set a_den : ℤ := 2 * (minDistDen : ℤ) * den
  by_cases hpos : (decide (a_num ≤ 0) || decide (a_den ≤ 0)) = true
  · rw [if_pos hpos] at hok; cases hok
  rw [if_neg hpos] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hpos
  obtain ⟨ha_num_pos, ha_den_pos⟩ := hpos
  cases hlog : logUpperLanesOpt cfg.S_bits a_num.toNat a_den.toNat with
  | none => rw [hlog] at hok; cases hok
  | some logU =>
    rw [hlog] at hok
    dsimp only at hok
    set S_int : ℤ := ((2 ^ cfg.S_bits : ℕ) : ℤ)
    set d0 : ℤ := ul + vl - 2 * tl
    set base : ℤ := (2 ^ cfg.biasBits : ℕ) +
      ceilDivInt (S_int * (2 * (minDistDen : ℤ) * d0 - a_num)) a_num + logU
    set r0 : ℤ := ceilDivInt (S_int * 2 * (minDistDen : ℤ) * (uh - ul)) ((cfg.d0 : ℤ) * a_num)
    set r1 : ℤ := ceilDivInt (S_int * 2 * (minDistDen : ℤ) * (vh - vl)) ((cfg.d1 : ℤ) * a_num)
    set r2 : ℤ := (S_int * 4 * (minDistDen : ℤ) * (th - tl)) / ((cfg.d2 : ℤ) * a_num)
    set lo : ℤ := base - r2 * (cfg.d2 : ℤ)
    set hi : ℤ := base + r0 * (cfg.d0 : ℤ) + r1 * (cfg.d1 : ℤ)
    by_cases hbounds : (decide (lo < 0) || decide (hi ≥ (2 ^ (cfg.W - 2) : ℕ)) ||
        decide (r0 < 0) || decide (r1 < 0) || decide (r2 < 0)) = true
    · rw [if_pos hbounds] at hok; cases hok
    rw [if_neg hbounds] at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbounds
    obtain ⟨⟨⟨⟨hlo_nn, hhi_lt⟩, hr0_nn⟩, hr1_nn⟩, hr2_nn⟩ := hbounds
    have hbase_nn : 0 ≤ base := by
      have : 0 ≤ r2 * (cfg.d2 : ℤ) := mul_nonneg hr2_nn (Nat.cast_nonneg _)
      omega
    have hcmp : ((ctrl + cfg.canonicalMasks.high -
        (base.toNat * cfg.canonicalMasks.ones + r0.toNat * cfg.canonicalMasks.ramp0 +
          r1.toNat * cfg.canonicalMasks.ramp1 - r2.toNat * cfg.canonicalMasks.ramp2)) &&&
        cfg.canonicalMasks.high) = cfg.canonicalMasks.high := by
      simpa using hok
    -- Compute exact lane values of T
    have hW3 := cfg.hW
    have hones := cfg.lane_onesMask
    have hhigh := cfg.lane_highMask
    have hramp0 := cfg.lane_rampMask 0
    have hramp1 := cfg.lane_rampMask 1
    have hramp2 := cfg.lane_rampMask 2
    have h2_lt_W : 2 ^ (cfg.W - 2) < 2 ^ (cfg.W - 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have h2_lt_W' : 2 ^ (cfg.W - 1) < 2 ^ cfg.W :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hbase_toNat : (base.toNat : ℤ) = base := Int.toNat_of_nonneg hbase_nn
    have hr0_toNat : (r0.toNat : ℤ) = r0 := Int.toNat_of_nonneg hr0_nn
    have hr1_toNat : (r1.toNat : ℤ) = r1 := Int.toNat_of_nonneg hr1_nn
    have hr2_toNat : (r2.toNat : ℤ) = r2 := Int.toNat_of_nonneg hr2_nn
    have hhi_nat : base.toNat + r0.toNat * cfg.d0 + r1.toNat * cfg.d1 < 2 ^ (cfg.W - 2) := by
      have : ((base.toNat + r0.toNat * cfg.d0 + r1.toNat * cfg.d1 : ℕ) : ℤ) <
          ((2 ^ (cfg.W - 2) : ℕ) : ℤ) := by
        push_cast; rw [hbase_toNat, hr0_toNat, hr1_toNat]; exact hhi_lt
      exact_mod_cast this
    have hlo_nat : r2.toNat * cfg.d2 ≤ base.toNat := by
      have : ((r2.toNat * cfg.d2 : ℕ) : ℤ) ≤ (base.toNat : ℤ) := by
        push_cast; rw [hbase_toNat, hr2_toNat]; dsimp only [lo] at hlo_nn; omega
      exact_mod_cast this
    have hM_base := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := base.toNat) hones.2 fun k hk => by
      rw [hones.1 k hk, Nat.mul_one]; omega
    have hM_r0 := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := r0.toNat) hramp0.2 fun k hk => by
      rw [hramp0.1 k hk]
      have hcoord : (k / cfg.stride 0) % cfg.dim 0 ≤ cfg.d0 := by
        have := Nat.mod_lt (k / cfg.stride 0) (Nat.succ_pos cfg.d0); unfold dim deg at *; simp at *; omega
      have : r0.toNat * ((k / cfg.stride 0) % cfg.dim 0) ≤ r0.toNat * cfg.d0 := Nat.mul_le_mul_left _ hcoord
      omega
    have hM_r1 := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := r1.toNat) hramp1.2 fun k hk => by
      rw [hramp1.1 k hk]
      have hcoord : (k / cfg.stride 1) % cfg.dim 1 ≤ cfg.d1 := by
        have := Nat.mod_lt (k / cfg.stride 1) (Nat.succ_pos cfg.d1); unfold dim deg at *; simp at *; omega
      have : r1.toNat * ((k / cfg.stride 1) % cfg.dim 1) ≤ r1.toNat * cfg.d1 := Nat.mul_le_mul_left _ hcoord
      omega
    have hM_r2 := lane_mul_scalar (W := cfg.W) (N := cfg.numLanes) (c := r2.toNat) hramp2.2 fun k hk => by
      rw [hramp2.1 k hk]
      have hcoord : (k / cfg.stride 2) % cfg.dim 2 ≤ cfg.d2 := by
        have := Nat.mod_lt (k / cfg.stride 2) (Nat.succ_pos cfg.d2); unfold dim deg at *; simp at *; omega
      have : r2.toNat * ((k / cfg.stride 2) % cfg.dim 2) ≤ r2.toNat * cfg.d2 := Nat.mul_le_mul_left _ hcoord
      omega
    have hA1 := lane_add hM_base.2 hM_r0.2 fun k hk => by
      rw [hM_base.1 k hk, hones.1 k hk, Nat.mul_one, hM_r0.1 k hk, hramp0.1 k hk]
      have hcoord : (k / cfg.stride 0) % cfg.dim 0 ≤ cfg.d0 := by
        have := Nat.mod_lt (k / cfg.stride 0) (Nat.succ_pos cfg.d0); unfold dim deg at *; simp at *; omega
      have : r0.toNat * ((k / cfg.stride 0) % cfg.dim 0) ≤ r0.toNat * cfg.d0 := Nat.mul_le_mul_left _ hcoord
      omega
    have hA2 := lane_add hA1.2 hM_r1.2 fun k hk => by
      rw [hA1.1 k hk, hM_base.1 k hk, hones.1 k hk, Nat.mul_one, hM_r0.1 k hk, hramp0.1 k hk,
        hM_r1.1 k hk, hramp1.1 k hk]
      have hc0 : (k / cfg.stride 0) % cfg.dim 0 ≤ cfg.d0 := by
        have := Nat.mod_lt (k / cfg.stride 0) (Nat.succ_pos cfg.d0); unfold dim deg at *; simp at *; omega
      have hc1 : (k / cfg.stride 1) % cfg.dim 1 ≤ cfg.d1 := by
        have := Nat.mod_lt (k / cfg.stride 1) (Nat.succ_pos cfg.d1); unfold dim deg at *; simp at *; omega
      have : r0.toNat * ((k / cfg.stride 0) % cfg.dim 0) ≤ r0.toNat * cfg.d0 := Nat.mul_le_mul_left _ hc0
      have : r1.toNat * ((k / cfg.stride 1) % cfg.dim 1) ≤ r1.toNat * cfg.d1 := Nat.mul_le_mul_left _ hc1
      omega
    have hTsub := lane_sub hA2.2 hM_r2.2 fun k hk => by
      rw [hA2.1 k hk, hA1.1 k hk, hM_base.1 k hk, hones.1 k hk, Nat.mul_one, hM_r2.1 k hk, hramp2.1 k hk]
      have hc2 : (k / cfg.stride 2) % cfg.dim 2 ≤ cfg.d2 := by
        have := Nat.mod_lt (k / cfg.stride 2) (Nat.succ_pos cfg.d2); unfold dim deg at *; simp at *; omega
      have : r2.toNat * ((k / cfg.stride 2) % cfg.dim 2) ≤ r2.toNat * cfg.d2 := Nat.mul_le_mul_left _ hc2
      omega
    let T := base.toNat * cfg.onesMask + r0.toNat * cfg.rampMask 0 +
      r1.toNat * cfg.rampMask 1 - r2.toNat * cfg.rampMask 2
    have hT_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 1)) T := by
      refine ⟨fun k hk => ?_, hTsub.2.1⟩
      dsimp only [T]
      rw [hTsub.1 k hk, hA2.1 k hk, hA1.1 k hk, hM_base.1 k hk, hones.1 k hk, Nat.mul_one,
        hM_r0.1 k hk, hramp0.1 k hk, hM_r1.1 k hk, hramp1.1 k hk]
      have hc0 : (k / cfg.stride 0) % cfg.dim 0 ≤ cfg.d0 := by
        have := Nat.mod_lt (k / cfg.stride 0) (Nat.succ_pos cfg.d0); unfold dim deg at *; simp at *; omega
      have hc1 : (k / cfg.stride 1) % cfg.dim 1 ≤ cfg.d1 := by
        have := Nat.mod_lt (k / cfg.stride 1) (Nat.succ_pos cfg.d1); unfold dim deg at *; simp at *; omega
      have : r0.toNat * ((k / cfg.stride 0) % cfg.dim 0) ≤ r0.toNat * cfg.d0 := Nat.mul_le_mul_left _ hc0
      have : r1.toNat * ((k / cfg.stride 1) % cfg.dim 1) ≤ r1.toNat * cfg.d1 := Nat.mul_le_mul_left _ hc1
      omega
    have hctrl_below : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 1)) ctrl :=
      lanesBelow_mono h2_lt_W.le henv.1
    have hlane_le := lane_compare_sound (by omega) hctrl_below hT_below hhigh.2 hhigh.1 hcmp
    -- Now connect to `log_tangent_majorant` via `tensorBernstein_mono`!
    let aQ : ℚ := (a_num : ℚ) / (a_den : ℚ)
    have haQ : 0 < aQ := div_pos (by exact_mod_cast ha_num_pos) (by exact_mod_cast ha_den_pos)
    have haR : (0 : ℝ) < (aQ : ℝ) := by exact_mod_cast haQ
    have hlog_bound : Real.log (aQ : ℝ) ≤ (logU : ℝ) / (2 ^ cfg.S_bits : ℝ) := by
      have ha_eq : (aQ : ℝ) = (a_num.toNat : ℝ) / (a_den.toNat : ℝ) := by
        have h1 : (a_num.toNat : ℤ) = a_num := Int.toNat_of_nonneg ha_num_pos.le
        have h2 : (a_den.toNat : ℤ) = a_den := Int.toNat_of_nonneg ha_den_pos.le
        simp only [aQ, Rat.cast_div, Rat.cast_intCast]
        rw [← h1, ← h2]; push_cast; rfl
      rw [ha_eq]
      exact logUpperLanesOpt_sound hlog
    let uQ : ℚ := (logU : ℚ) / (2 ^ cfg.S_bits : ℚ)
    have hknot_le : ∀ i : GridIndex cfg.deg,
        ((powerControls (R := ℚ) cfg.deg (b.toRatBox baseDen).lower (b.toRatBox baseDen).upper
          (affineLogTerms aQ uQ) i : ℚ) : ℝ) ≤ swarControls cfg ctrl i := by
      intro i
      rw [affineLogControls_eq]
      have hk := hlane_le (gridIndex cfg.deg i) (cfg.flatIdx_lt i)
      have hTi : lane cfg.W (gridIndex cfg.deg i) T =
          base.toNat + r0.toNat * (i 0).val + r1.toNat * (i 1).val - r2.toNat * (i 2).val := by
        dsimp only [T]
        rw [hTsub.1 _ (cfg.flatIdx_lt i), hA2.1 _ (cfg.flatIdx_lt i), hA1.1 _ (cfg.flatIdx_lt i),
          hM_base.1 _ (cfg.flatIdx_lt i), hones.1 _ (cfg.flatIdx_lt i), Nat.mul_one,
          hM_r0.1 _ (cfg.flatIdx_lt i), hramp0.1 _ (cfg.flatIdx_lt i), cfg.flatIdx_axis_coord 0 i,
          hM_r1.1 _ (cfg.flatIdx_lt i), hramp1.1 _ (cfg.flatIdx_lt i), cfg.flatIdx_axis_coord 1 i,
          hM_r2.1 _ (cfg.flatIdx_lt i), hramp2.1 _ (cfg.flatIdx_lt i), cfg.flatIdx_axis_coord 2 i]
      rw [hTi] at hk
      have hsub_ok : r2.toNat * (i 2).val ≤ base.toNat + r0.toNat * (i 0).val + r1.toNat * (i 1).val := by
        have hc2 : (i 2).val ≤ cfg.d2 := Nat.le_of_lt_succ (i 2).isLt
        have : r2.toNat * (i 2).val ≤ r2.toNat * cfg.d2 := Nat.mul_le_mul_left _ hc2
        omega
      have hkR : (base : ℝ) + (r0 : ℝ) * ((i 0).val : ℝ) + (r1 : ℝ) * ((i 1).val : ℝ) -
          (r2 : ℝ) * ((i 2).val : ℝ) ≤ (lane cfg.W (gridIndex cfg.deg i) ctrl : ℝ) := by
        have hz : base + r0 * (i 0).val + r1 * (i 1).val - r2 * (i 2).val ≤
            (lane cfg.W (gridIndex cfg.deg i) ctrl : ℤ) := by
          have hnat : ((base.toNat + r0.toNat * (i 0).val + r1.toNat * (i 1).val -
              r2.toNat * (i 2).val : ℕ) : ℤ) ≤ (lane cfg.W (gridIndex cfg.deg i) ctrl : ℤ) := by
            exact_mod_cast hk
          rw [Int.ofNat_sub hsub_ok] at hnat
          push_cast at hnat
          rw [hbase_toNat, hr0_toNat, hr1_toNat, hr2_toNat] at hnat
          exact hnat
        exact_mod_cast hz
      have hSpos : (0 : ℝ) < (2 ^ cfg.S_bits : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (den : ℝ) := by positivity
      have ha_numR : (0 : ℝ) < (a_num : ℝ) := by exact_mod_cast ha_num_pos
      have hd0_pos : (0 : ℝ) < (cfg.d0 : ℝ) := by exact_mod_cast cfg.hd0
      have hd1_pos : (0 : ℝ) < (cfg.d1 : ℝ) := by exact_mod_cast cfg.hd1
      have hd2_pos : (0 : ℝ) < (cfg.d2 : ℝ) := by exact_mod_cast cfg.hd2
      have hbase_ge : (2 ^ cfg.biasBits : ℝ) +
          (2 ^ cfg.S_bits : ℝ) * (2 * (minDistDen : ℝ) * (d0 : ℝ) - (a_num : ℝ)) / (a_num : ℝ) +
          (logU : ℝ) ≤ (base : ℝ) := by
        have hc := ceilDivInt_ge (S_int * (2 * (minDistDen : ℤ) * d0 - a_num)) ha_num_pos
        have hc' : (2 ^ cfg.S_bits : ℝ) * (2 * (minDistDen : ℝ) * (d0 : ℝ) - (a_num : ℝ)) / (a_num : ℝ) ≤
            (ceilDivInt (S_int * (2 * (minDistDen : ℤ) * d0 - a_num)) a_num : ℝ) := by
          simpa [S_int] using hc
        dsimp only [base]; push_cast; linarith
      have hr0_ge : (2 ^ cfg.S_bits : ℝ) * 2 * (minDistDen : ℝ) * ((uh : ℝ) - ul) /
          ((cfg.d0 : ℝ) * (a_num : ℝ)) ≤ (r0 : ℝ) := by
        have hc := ceilDivInt_ge (S_int * 2 * (minDistDen : ℤ) * (uh - ul))
          (mul_pos (by have := cfg.hd0; omega : (0 : ℤ) < cfg.d0) ha_num_pos)
        simpa [r0, S_int] using hc
      have hr1_ge : (2 ^ cfg.S_bits : ℝ) * 2 * (minDistDen : ℝ) * ((vh : ℝ) - vl) /
          ((cfg.d1 : ℝ) * (a_num : ℝ)) ≤ (r1 : ℝ) := by
        have hc := ceilDivInt_ge (S_int * 2 * (minDistDen : ℤ) * (vh - vl))
          (mul_pos (by have := cfg.hd1; omega : (0 : ℤ) < cfg.d1) ha_num_pos)
        simpa [r1, S_int] using hc
      have hr2_le : (r2 : ℝ) ≤ (2 ^ cfg.S_bits : ℝ) * 4 * (minDistDen : ℝ) * ((th : ℝ) - tl) /
          ((cfg.d2 : ℝ) * (a_num : ℝ)) := by
        have hf := floorDivInt_le (S_int * 4 * (minDistDen : ℤ) * (th - tl))
          (mul_pos (by have := cfg.hd2; omega : (0 : ℤ) < cfg.d2) ha_num_pos)
        simpa [r2, S_int] using hf
      have hterm0 : (2 ^ cfg.S_bits : ℝ) * 2 * (minDistDen : ℝ) * ((uh : ℝ) - ul) /
          ((cfg.d0 : ℝ) * (a_num : ℝ)) * ((i 0).val : ℝ) ≤ (r0 : ℝ) * ((i 0).val : ℝ) :=
        mul_le_mul_of_nonneg_right hr0_ge (Nat.cast_nonneg _)
      have hterm1 : (2 ^ cfg.S_bits : ℝ) * 2 * (minDistDen : ℝ) * ((vh : ℝ) - vl) /
          ((cfg.d1 : ℝ) * (a_num : ℝ)) * ((i 1).val : ℝ) ≤ (r1 : ℝ) * ((i 1).val : ℝ) :=
        mul_le_mul_of_nonneg_right hr1_ge (Nat.cast_nonneg _)
      have hterm2 : (r2 : ℝ) * ((i 2).val : ℝ) ≤
          (2 ^ cfg.S_bits : ℝ) * 4 * (minDistDen : ℝ) * ((th : ℝ) - tl) /
          ((cfg.d2 : ℝ) * (a_num : ℝ)) * ((i 2).val : ℝ) :=
        mul_le_mul_of_nonneg_right hr2_le (Nat.cast_nonneg _)
      have hlhs_eq :
          ((uQ - 1 + gapDistance (affineKnot cfg.deg (b.toRatBox baseDen) i) / aQ : ℚ) : ℝ) =
          (((2 ^ cfg.S_bits : ℝ) * (2 * (minDistDen : ℝ) * (d0 : ℝ) - (a_num : ℝ)) / (a_num : ℝ) +
            (logU : ℝ)) +
           (2 ^ cfg.S_bits : ℝ) * 2 * (minDistDen : ℝ) * ((uh : ℝ) - ul) /
             ((cfg.d0 : ℝ) * (a_num : ℝ)) * ((i 0).val : ℝ) +
           (2 ^ cfg.S_bits : ℝ) * 2 * (minDistDen : ℝ) * ((vh : ℝ) - vl) /
             ((cfg.d1 : ℝ) * (a_num : ℝ)) * ((i 1).val : ℝ) -
           (2 ^ cfg.S_bits : ℝ) * 4 * (minDistDen : ℝ) * ((th : ℝ) - tl) /
             ((cfg.d2 : ℝ) * (a_num : ℝ)) * ((i 2).val : ℝ)) / (2 ^ cfg.S_bits : ℝ) := by
        have hbase_ne : (baseDen : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
        have hmd_ne : (minDistDen : ℝ) ≠ 0 := by exact_mod_cast hmd.ne'
        have h2s_ne : (2 ^ s : ℝ) ≠ 0 := by positivity
        simp only [gapDistance, affineKnot, hul, huh, hvl, hvh, htl, hth, uQ, aQ, a_den, den, d0,
          deg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        push_cast
        field_simp [hSpos.ne', ha_numR.ne', hd0_pos.ne', hd1_pos.ne', hd2_pos.ne',
          hbase_ne, hmd_ne, h2s_ne]
        ring
      rw [hlhs_eq]
      unfold swarControls
      apply div_le_div_of_nonneg_right _ hSpos.le
      linarith
    obtain ⟨u, hu, he⟩ := RationalBox.affineUnit_coordinates hx
    have hx' : x = fun j => ((b.toRatBox baseDen).lower j : ℝ) +
        (((b.toRatBox baseDen).upper j : ℝ) - (b.toRatBox baseDen).lower j) * u j := funext he
    have hdeg1 : ∀ j, 1 ≤ cfg.deg j := fun j => by
      fin_cases j <;> simp [SWARConfig.deg, cfg.hd0, cfg.hd1, cfg.hd2]
    have hpd : ∀ t ∈ castPowerTerms (affineLogTerms aQ uQ), ∀ j, t.1 j ≤ cfg.deg j := by
      intro t ht j
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      simp only [affineLogTerms, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hj := hdeg1 j
      rcases hq with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [SWARConfig.deg] at hj ⊢ <;> omega
    have hpoly : powerEval (castPowerTerms (affineLogTerms aQ uQ)) x ≤ H x := by
      rw [hx']
      change powerEval (castPowerTerms (affineLogTerms aQ uQ))
        (fun j => (b.toRatBox baseDen).toBox.lower j +
          ((b.toRatBox baseDen).toBox.upper j - (b.toRatBox baseDen).toBox.lower j) * u j) ≤ _
      rw [← powerControls_sound cfg.deg _ _ u _ hpd]
      refine (tensorBernstein_mono hu fun i => ?_).trans (henv.2 u hu)
      rw [← powerControls_ratCast]
      exact hknot_le i
    have heval : powerEval (castPowerTerms (affineLogTerms aQ uQ)) x =
        (uQ : ℝ) + (gapDistance x - aQ) / aQ := by
      have ha0 : (aQ : ℝ) ≠ 0 := haR.ne'
      simp [powerEval, castPowerTerms, affineLogTerms, gapDistance, Fin.prod_univ_three]
      field_simp [ha0]; ring
    rw [heval] at hpoly
    have huQ_eq : (uQ : ℝ) = (logU : ℝ) / (2 ^ cfg.S_bits : ℝ) := by simp [uQ]
    have htan := log_tangent_majorant hdx haR
    linarith

/-! ### Part 7: Fast Scaled Integer Local Boxes & Path-Chained Streaming Prefix Replay -/

/-- A 3D local box with integer numerators over a fixed positive scale `sc`. -/
structure ScaledBox3 where
  sc : ℕ
  lo0 : ℤ
  hi0 : ℤ
  lo1 : ℤ
  hi1 : ℤ
  lo2 : ℤ
  hi2 : ℤ

def ScaledBox3.toRatBox (sb : ScaledBox3) : RationalBox 3 where
  lower := ![(sb.lo0 : ℚ) / sb.sc, (sb.lo1 : ℚ) / sb.sc, (sb.lo2 : ℚ) / sb.sc]
  upper := ![(sb.hi0 : ℚ) / sb.sc, (sb.hi1 : ℚ) / sb.sc, (sb.hi2 : ℚ) / sb.sc]

def inScaledBox (baseDen : ℕ) (sb : ScaledBox3) (b : DBox) : Bool :=
  let (ul, uh, vl, vh, tl, th, s) := b.aligned
  let den : ℤ := (baseDen : ℤ) * (2 ^ s : ℕ)
  let sc : ℤ := (sb.sc : ℤ)
  decide (sb.lo0 * den ≤ ul * sc) && decide (uh * sc ≤ sb.hi0 * den) &&
  decide (sb.lo1 * den ≤ vl * sc) && decide (vh * sc ≤ sb.hi1 * den) &&
  decide (sb.lo2 * den ≤ tl * sc) && decide (th * sc ≤ sb.hi2 * den)

theorem inScaledBox_sound {baseDen : ℕ} (hb : 0 < baseDen) {sb : ScaledBox3} (hsc : 0 < sb.sc)
    {b : DBox} (h : inScaledBox baseDen sb b = true) :
    sb.toRatBox.includes (b.toRatBox baseDen) = true := by
  have har := b.aligned_rat baseDen hb
  dsimp only [inScaledBox] at h
  rcases h_al : b.aligned with ⟨ul, uh, vl, vh, tl, th, s⟩
  rw [h_al] at h har
  dsimp only at h har
  obtain ⟨hul, huh, hvl, hvh, htl, hth⟩ := har
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0l, h0h⟩, h1l⟩, h1h⟩, h2l⟩, h2h⟩ := h
  have hdenQ : (0 : ℚ) < (baseDen : ℚ) * (2 ^ s : ℚ) := by positivity
  have hscQ : (0 : ℚ) < (sb.sc : ℚ) := by exact_mod_cast hsc
  unfold RationalBox.includes
  rw [List.all_eq_true]
  intro v hv
  rw [List.mem_ofFn] at hv
  obtain ⟨j, rfl⟩ := hv
  simp only [id_eq, decide_eq_true_eq]
  fin_cases j
  · change (sb.lo0 : ℚ) / sb.sc ≤ (b.toRatBox baseDen).lower 0 ∧
        (b.toRatBox baseDen).upper 0 ≤ (sb.hi0 : ℚ) / sb.sc
    rw [hul, huh, div_le_div_iff₀ hscQ hdenQ, div_le_div_iff₀ hdenQ hscQ]
    exact ⟨by exact_mod_cast h0l, by exact_mod_cast h0h⟩
  · change (sb.lo1 : ℚ) / sb.sc ≤ (b.toRatBox baseDen).lower 1 ∧
        (b.toRatBox baseDen).upper 1 ≤ (sb.hi1 : ℚ) / sb.sc
    rw [hvl, hvh, div_le_div_iff₀ hscQ hdenQ, div_le_div_iff₀ hdenQ hscQ]
    exact ⟨by exact_mod_cast h1l, by exact_mod_cast h1h⟩
  · change (sb.lo2 : ℚ) / sb.sc ≤ (b.toRatBox baseDen).lower 2 ∧
        (b.toRatBox baseDen).upper 2 ≤ (sb.hi2 : ℚ) / sb.sc
    rw [htl, hth, div_le_div_iff₀ hscQ hdenQ, div_le_div_iff₀ hdenQ hscQ]
    exact ⟨by exact_mod_cast h2l, by exact_mod_cast h2h⟩

/-- Streaming prefix-order SWAR replay loop supporting `P` (prune), `A` (4-mul tangent),
    `a..n` (local scaled boxes), and `0/1/2` (axis midpoint splits). -/
def swarReplayLoop (cfg : SWARConfig) (m : SWARMasks) (baseDen minDistNum minDistDen : ℕ)
    (ordered : Bool) (localBoxes : List ScaledBox3) :
    List Char → List (DBox × ℕ) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | c :: cs, (b, ctrl) :: st =>
    if c == 'P' then
      if swarPrune baseDen minDistNum minDistDen ordered b then
        swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes cs st
      else false
    else if c == 'A' then
      if swarDominates cfg m baseDen minDistNum minDistDen ctrl b then
        swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes cs st
      else false
    else if c == '0' then
      let (lc, rc) := swarSplitAxis cfg m 0 ctrl
      swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes cs
        ((b.left0, lc) :: (b.right0, rc) :: st)
    else if c == '1' then
      let (lc, rc) := swarSplitAxis cfg m 1 ctrl
      swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes cs
        ((b.left1, lc) :: (b.right1, rc) :: st)
    else if c == '2' then
      let (lc, rc) := swarSplitAxis cfg m 2 ctrl
      swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes cs
        ((b.left2, lc) :: (b.right2, rc) :: st)
    else if 'a'.toNat ≤ c.toNat && c.toNat < 'a'.toNat + 26 then
      match localBoxes[c.toNat - 'a'.toNat]? with
      | some sb =>
        if inScaledBox baseDen sb b then
          swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes cs st
        else false
      | none => false
    else false

theorem swarReplayLoop_sound (cfg : SWARConfig) {baseDen minDistNum minDistDen : ℕ}
    (hb : 0 < baseDen) (hmn : 0 < minDistNum) (hmd : 0 < minDistDen)
    {ordered : Bool} {localBoxes : List ScaledBox3} {H : (Fin 3 → ℝ) → ℝ}
    (hlocal : ∀ (idx : ℕ) (sb : ScaledBox3), localBoxes[idx]? = some sb →
      0 < sb.sc ∧ ∀ x, sb.toRatBox.Contains x →
        gramPairDomain ((minDistNum : ℚ) / minDistDen : ℚ) ordered x →
          Real.log (gapDistance x) ≤ H x)
    (cs : List Char) (st : List (DBox × ℕ))
    (hok : swarReplayLoop cfg cfg.canonicalMasks baseDen minDistNum minDistDen ordered localBoxes cs st = true)
    (henv : ∀ p ∈ st, SWAREnvelope cfg (p.1.toRatBox baseDen) p.2 H) :
    ∀ p ∈ st, ∀ x, (p.1.toRatBox baseDen).Contains x →
      gramPairDomain ((minDistNum : ℚ) / minDistDen : ℚ) ordered x →
        Real.log (gapDistance x) ≤ H x := by
  induction cs generalizing st with
  | nil =>
    cases st with
    | nil => intro p hp; simp at hp
    | cons _ _ => simp [swarReplayLoop] at hok
  | cons c cs ih =>
    cases st with
    | nil => simp [swarReplayLoop] at hok
    | cons hd tl =>
      rcases hd with ⟨b, ctrl⟩
      have hhd_env : SWAREnvelope cfg (b.toRatBox baseDen) ctrl H := henv (b, ctrl) (by simp)
      have htl_env : ∀ p ∈ tl, SWAREnvelope cfg (p.1.toRatBox baseDen) p.2 H :=
        fun p hp => henv p (by simp [hp])
      have hmin_pos : (0 : ℝ) < (((minDistNum : ℚ) / minDistDen : ℚ) : ℝ) := by
        push_cast; positivity
      simp only [swarReplayLoop] at hok
      by_cases hP : (c == 'P') = true
      · rw [if_pos hP] at hok
        by_cases hP_ok : swarPrune baseDen minDistNum minDistDen ordered b = true
        · rw [if_pos hP_ok] at hok
          intro p hp x hx hdom
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact (swarPrune_sound hb hmd hP_ok hx hdom).elim
          · exact ih tl hok htl_env p hmem x hx hdom
        · rw [if_neg hP_ok] at hok; simp at hok
      · rw [if_neg hP] at hok
        by_cases hA : (c == 'A') = true
        · rw [if_pos hA] at hok
          by_cases hA_ok : swarDominates cfg cfg.canonicalMasks baseDen minDistNum minDistDen ctrl b = true
          · rw [if_pos hA_ok] at hok
            intro p hp x hx hdom
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact swarDominates_sound cfg hb hmd hA_ok hhd_env hx (hmin_pos.trans_le hdom.2.2.2.1)
            · exact ih tl hok htl_env p hmem x hx hdom
          · rw [if_neg hA_ok] at hok; simp at hok
        · rw [if_neg hA] at hok
          by_cases h0 : (c == '0') = true
          · rw [if_pos h0] at hok
            have hsp_snd := swarSplitAxis_sound cfg 0 hhd_env
            rcases hsp : swarSplitAxis cfg cfg.canonicalMasks 0 ctrl with ⟨lc, rc⟩
            rw [hsp] at hok hsp_snd
            obtain ⟨hl_env, hr_env⟩ := hsp_snd
            have hl_env' : SWAREnvelope cfg (b.left0.toRatBox baseDen) lc H := by
              change SWAREnvelope cfg ((b.child 0 false).toRatBox baseDen) lc H
              simpa [DBox.child_toRatBox, boxHalf] using hl_env
            have hr_env' : SWAREnvelope cfg (b.right0.toRatBox baseDen) rc H := by
              change SWAREnvelope cfg ((b.child 0 true).toRatBox baseDen) rc H
              simpa [DBox.child_toRatBox, boxHalf] using hr_env
            have hst_env : ∀ p ∈ ((b.left0, lc) :: (b.right0, rc) :: tl),
                SWAREnvelope cfg (p.1.toRatBox baseDen) p.2 H := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hl_env'
              · rcases List.mem_cons.mp hp' with rfl | hp''
                · exact hr_env'
                · exact htl_env p hp''
            have hsub := ih _ hok hst_env
            intro p hp x hx hdom
            rcases List.mem_cons.mp hp with rfl | hmem
            · rcases RationalBox.contained_in_children hx 0 with hxl | hxr
              · exact hsub (b.left0, lc) (by simp) x
                  (by change ((b.child 0 false).toRatBox baseDen).Contains x
                      simpa [DBox.child_toRatBox, boxHalf] using hxl) hdom
              · exact hsub (b.right0, rc) (by simp) x
                  (by change ((b.child 0 true).toRatBox baseDen).Contains x
                      simpa [DBox.child_toRatBox, boxHalf] using hxr) hdom
            · exact hsub p (by simp [hmem]) x hx hdom
          · rw [if_neg h0] at hok
            by_cases h1 : (c == '1') = true
            · rw [if_pos h1] at hok
              have hsp_snd := swarSplitAxis_sound cfg 1 hhd_env
              rcases hsp : swarSplitAxis cfg cfg.canonicalMasks 1 ctrl with ⟨lc, rc⟩
              rw [hsp] at hok hsp_snd
              obtain ⟨hl_env, hr_env⟩ := hsp_snd
              have hl_env' : SWAREnvelope cfg (b.left1.toRatBox baseDen) lc H := by
                change SWAREnvelope cfg ((b.child 1 false).toRatBox baseDen) lc H
                simpa [DBox.child_toRatBox, boxHalf] using hl_env
              have hr_env' : SWAREnvelope cfg (b.right1.toRatBox baseDen) rc H := by
                change SWAREnvelope cfg ((b.child 1 true).toRatBox baseDen) rc H
                simpa [DBox.child_toRatBox, boxHalf] using hr_env
              have hst_env : ∀ p ∈ ((b.left1, lc) :: (b.right1, rc) :: tl),
                  SWAREnvelope cfg (p.1.toRatBox baseDen) p.2 H := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hl_env'
                · rcases List.mem_cons.mp hp' with rfl | hp''
                  · exact hr_env'
                  · exact htl_env p hp''
              have hsub := ih _ hok hst_env
              intro p hp x hx hdom
              rcases List.mem_cons.mp hp with rfl | hmem
              · rcases RationalBox.contained_in_children hx 1 with hxl | hxr
                · exact hsub (b.left1, lc) (by simp) x
                    (by change ((b.child 1 false).toRatBox baseDen).Contains x
                        simpa [DBox.child_toRatBox, boxHalf] using hxl) hdom
                · exact hsub (b.right1, rc) (by simp) x
                    (by change ((b.child 1 true).toRatBox baseDen).Contains x
                        simpa [DBox.child_toRatBox, boxHalf] using hxr) hdom
              · exact hsub p (by simp [hmem]) x hx hdom
            · rw [if_neg h1] at hok
              by_cases h2 : (c == '2') = true
              · rw [if_pos h2] at hok
                have hsp_snd := swarSplitAxis_sound cfg 2 hhd_env
                rcases hsp : swarSplitAxis cfg cfg.canonicalMasks 2 ctrl with ⟨lc, rc⟩
                rw [hsp] at hok hsp_snd
                obtain ⟨hl_env, hr_env⟩ := hsp_snd
                have hl_env' : SWAREnvelope cfg (b.left2.toRatBox baseDen) lc H := by
                  change SWAREnvelope cfg ((b.child 2 false).toRatBox baseDen) lc H
                  simpa [DBox.child_toRatBox, boxHalf] using hl_env
                have hr_env' : SWAREnvelope cfg (b.right2.toRatBox baseDen) rc H := by
                  change SWAREnvelope cfg ((b.child 2 true).toRatBox baseDen) rc H
                  simpa [DBox.child_toRatBox, boxHalf] using hr_env
                have hst_env : ∀ p ∈ ((b.left2, lc) :: (b.right2, rc) :: tl),
                    SWAREnvelope cfg (p.1.toRatBox baseDen) p.2 H := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact hl_env'
                  · rcases List.mem_cons.mp hp' with rfl | hp''
                    · exact hr_env'
                    · exact htl_env p hp''
                have hsub := ih _ hok hst_env
                intro p hp x hx hdom
                rcases List.mem_cons.mp hp with rfl | hmem
                · rcases RationalBox.contained_in_children hx 2 with hxl | hxr
                  · exact hsub (b.left2, lc) (by simp) x
                      (by change ((b.child 2 false).toRatBox baseDen).Contains x
                          simpa [DBox.child_toRatBox, boxHalf] using hxl) hdom
                  · exact hsub (b.right2, rc) (by simp) x
                      (by change ((b.child 2 true).toRatBox baseDen).Contains x
                          simpa [DBox.child_toRatBox, boxHalf] using hxr) hdom
                · exact hsub p (by simp [hmem]) x hx hdom
              · rw [if_neg h2] at hok
                by_cases hloc : ('a'.toNat ≤ c.toNat && c.toNat < 'a'.toNat + 26) = true
                · rw [if_pos hloc] at hok
                  cases hsb : localBoxes[c.toNat - 'a'.toNat]? with
                  | none => rw [hsb] at hok; simp at hok
                  | some sb =>
                    rw [hsb] at hok
                    dsimp only at hok
                    by_cases hin : inScaledBox baseDen sb b = true
                    · rw [if_pos hin] at hok
                      obtain ⟨hsc_pos, hsb_bound⟩ := hlocal _ sb hsb
                      have hinc := inScaledBox_sound hb hsc_pos hin
                      intro p hp x hx hdom
                      rcases List.mem_cons.mp hp with rfl | hmem
                      · exact hsb_bound x (RationalBox.includes_sound hinc hx) hdom
                      · exact ih tl hok htl_env p hmem x hx hdom
                    · rw [if_neg hin] at hok; simp at hok
                · rw [if_neg hloc] at hok; simp at hok

/-- Walk a short path of splits from `(rootBox, rootCtrl)` to a chunk's sub-box and control. -/
def walkPath (cfg : SWARConfig) (m : SWARMasks) :
    List (Fin 3 × Bool) → DBox → ℕ → DBox × ℕ
  | [], b, c => (b, c)
  | (ax, right) :: rest, b, c =>
    let (lc, rc) := swarSplitAxis cfg m ax c
    walkPath cfg m rest (b.child ax right) (if right then rc else lc)

lemma walkPath_sound (cfg : SWARConfig) {baseDen : ℕ} {H : (Fin 3 → ℝ) → ℝ}
    (path : List (Fin 3 × Bool)) (b : DBox) (c : ℕ)
    (henv : SWAREnvelope cfg (b.toRatBox baseDen) c H) :
    let res := walkPath cfg cfg.canonicalMasks path b c
    SWAREnvelope cfg (res.1.toRatBox baseDen) res.2 H := by
  induction path generalizing b c with
  | nil => exact henv
  | cons step rest ih =>
    rcases step with ⟨ax, right⟩
    have hsp_snd := swarSplitAxis_sound cfg ax henv
    rcases hsp : swarSplitAxis cfg cfg.canonicalMasks ax c with ⟨lc, rc⟩
    rw [hsp] at hsp_snd
    obtain ⟨hl, hr⟩ := hsp_snd
    simp only [walkPath, hsp]
    apply ih
    cases right
    · simpa [DBox.child_toRatBox, boxHalf] using hl
    · simpa [DBox.child_toRatBox, boxHalf] using hr

/-- Replay a chunk `acts` starting from `(rootBox, rootCtrl)` reached along `path`. -/
def replayFromPath (cfg : SWARConfig) (m : SWARMasks) (baseDen minDistNum minDistDen : ℕ)
    (ordered : Bool) (localBoxes : List ScaledBox3)
    (acts : String) (path : List (Fin 3 × Bool)) (rootBox : DBox) (rootCtrl : ℕ) : Bool :=
  let (b', c') := walkPath cfg m path rootBox rootCtrl
  swarReplayLoop cfg m baseDen minDistNum minDistDen ordered localBoxes acts.toList [(b', c')]

/-- Path-partition tree composing independent parallel chunk proofs back to the root box. -/
inductive SWARPartition where
  | chunk (acts : String)
  | split (axis : Fin 3) (left right : SWARPartition)

def SWARPartition.trace : SWARPartition → String
  | .chunk s => s
  | .split ax l r => String.singleton (Char.ofNat ('0'.toNat + ax.val)) ++ l.trace ++ r.trace

lemma walkPath_append (cfg : SWARConfig) (m : SWARMasks)
    (p q : List (Fin 3 × Bool)) (b : DBox) (c : ℕ) :
    walkPath cfg m (p ++ q) b c =
      let (b', c') := walkPath cfg m p b c
      walkPath cfg m q b' c' := by
  induction p generalizing b c with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨ax, right⟩
    simp only [List.cons_append, walkPath]
    exact ih _ _

/-- Clean non-nested wrapper of `SWARPartition` leaf obligations. -/
def SWARPartition.AllChunksOK (cfg : SWARConfig) (m : SWARMasks)
    (baseDen minDistNum minDistDen : ℕ) (ordered : Bool) (localBoxes : List ScaledBox3)
    (rootBox : DBox) (rootCtrl : ℕ) : SWARPartition → List (Fin 3 × Bool) → Prop
  | .chunk s, p =>
    replayFromPath cfg m baseDen minDistNum minDistDen ordered localBoxes s p rootBox rootCtrl = true
  | .split ax l r, p =>
    l.AllChunksOK cfg m baseDen minDistNum minDistDen ordered localBoxes rootBox rootCtrl (p ++ [(ax, false)]) ∧
    r.AllChunksOK cfg m baseDen minDistNum minDistDen ordered localBoxes rootBox rootCtrl (p ++ [(ax, true)])

theorem swarPartition_root_sound (cfg : SWARConfig) {baseDen minDistNum minDistDen : ℕ}
    (hb : 0 < baseDen) (hmn : 0 < minDistNum) (hmd : 0 < minDistDen)
    {ordered : Bool} {localBoxes : List ScaledBox3} {H : (Fin 3 → ℝ) → ℝ}
    (hlocal : ∀ (idx : ℕ) (sb : ScaledBox3), localBoxes[idx]? = some sb →
      0 < sb.sc ∧ ∀ x, sb.toRatBox.Contains x →
        gramPairDomain ((minDistNum : ℚ) / minDistDen : ℚ) ordered x →
          Real.log (gapDistance x) ≤ H x)
    {rootBox : DBox} {rootCtrl : ℕ}
    (henv : SWAREnvelope cfg (rootBox.toRatBox baseDen) rootCtrl H)
    {part : SWARPartition}
    (hchunks : part.AllChunksOK cfg cfg.canonicalMasks baseDen minDistNum minDistDen ordered
      localBoxes rootBox rootCtrl []) :
    ∀ x, (rootBox.toRatBox baseDen).Contains x →
      gramPairDomain ((minDistNum : ℚ) / minDistDen : ℚ) ordered x →
        Real.log (gapDistance x) ≤ H x := by
  have hmain : ∀ (pt : SWARPartition) (p : List (Fin 3 × Bool)),
      pt.AllChunksOK cfg cfg.canonicalMasks baseDen minDistNum minDistDen ordered
        localBoxes rootBox rootCtrl p →
      let (b', _) := walkPath cfg cfg.canonicalMasks p rootBox rootCtrl
      ∀ x, (b'.toRatBox baseDen).Contains x →
        gramPairDomain ((minDistNum : ℚ) / minDistDen : ℚ) ordered x →
          Real.log (gapDistance x) ≤ H x := by
    intro pt
    induction pt with
    | chunk s =>
      intro p hok
      unfold SWARPartition.AllChunksOK replayFromPath at hok
      have hw := walkPath_sound cfg p rootBox rootCtrl henv
      rcases hwp : walkPath cfg cfg.canonicalMasks p rootBox rootCtrl with ⟨b', c'⟩
      rw [hwp] at hok hw
      have hrep := swarReplayLoop_sound cfg hb hmn hmd hlocal s.toList [(b', c')] hok
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hw)
      exact fun x hx hdom => hrep (b', c') (by simp) x hx hdom
    | split ax l r ihl ihr =>
      intro p ⟨hl, hr⟩
      have hwl := ihl (p ++ [(ax, false)]) hl
      have hwr := ihr (p ++ [(ax, true)]) hr
      rw [walkPath_append] at hwl hwr
      rcases hwp : walkPath cfg cfg.canonicalMasks p rootBox rootCtrl with ⟨b', c'⟩
      rw [hwp] at hwl hwr
      dsimp only [walkPath] at hwl hwr ⊢
      intro x hx hdom
      rcases RationalBox.contained_in_children hx ax with hxl | hxr
      · exact hwl x (by simpa [DBox.child_toRatBox, boxHalf] using hxl) hdom
      · exact hwr x (by simpa [DBox.child_toRatBox, boxHalf] using hxr) hdom
  simpa [walkPath] using hmain part [] hchunks

/-! ### Part 8: Verified 3-Stage Separable Root Initialization into `SWAREnvelope` -/

/-- Exact rational-to-SWAR lower-envelope bridge from a 3-stage separable integer transform. -/
theorem swarEnvelope_of_threeStage (cfg : SWARConfig) (b : RationalBox 3)
    (hb_le : ∀ j, b.lower j ≤ b.upper j)
    (den0 : ℕ) (hden0 : 0 < den0)
    (div : Fin 3 → ℕ) (hdiv : ∀ j, 0 < div j)
    (m : ∀ j : Fin 3, Fin (cfg.deg j + 1) → Fin (cfg.deg j + 1) → ℤ)
    (hm : ∀ j i k, (m j i k : ℚ) / div j = axisPowerControl ℚ (cfg.deg j) (b.lower j) (b.upper j) i.val k.val)
    (stage0 : GridIndex cfg.deg → ℤ) (rootCtrl : ℕ)
    (hlt : rootCtrl < 2 ^ (cfg.W * cfg.numLanes))
    (hlanes : ∀ i : GridIndex cfg.deg,
      lane cfg.W (gridIndex cfg.deg i) rootCtrl < 2 ^ (cfg.W - 2) ∧
      ((lane cfg.W (gridIndex cfg.deg i) rootCtrl : ℤ) - (2 ^ cfg.biasBits : ℤ)) *
        ((den0 * div 0 * div 1 * div 2 : ℕ) : ℤ) ≤
        (2 ^ cfg.S_bits : ℤ) *
          tensorAxisMap 2 (m 2) (tensorAxisMap 1 (m 1) (tensorAxisMap 0 (m 0) stage0)) i)
    {H : (Fin 3 → ℝ) → ℝ}
    (hH : ∀ x, b.Contains x → densePowerEval (realTensor den0 stage0) x ≤ H x) :
    SWAREnvelope cfg b rootCtrl H := by
  have hbelow : LanesBelow cfg.W cfg.numLanes (2 ^ (cfg.W - 2)) rootCtrl := by
    refine ⟨fun k hk => ?_, hlt⟩
    have hidx := cfg.gridIndex_unflatIdx k hk
    rw [← hidx]
    exact (hlanes (cfg.unflatIdx k hk)).1
  refine ⟨hbelow, fun u hu => ?_⟩
  let mR : ∀ j : Fin 3, Fin (cfg.deg j + 1) → Fin (cfg.deg j + 1) → ℝ :=
    fun j i k => (m j i k : ℝ) / div j
  have hmR (j : Fin 3) (i k : Fin (cfg.deg j + 1)) :
      mR j i k = axisPowerControl ℝ (cfg.deg j) (b.lower j) (b.upper j) i.val k.val := by
    rw [← axisPowerControl_ratCast, ← hm j i k]
    simp [mR]
  have hstage3 (i : GridIndex cfg.deg) :
      realTensor (den0 * div 0 * div 1 * div 2)
        (tensorAxisMap 2 (m 2) (tensorAxisMap 1 (m 1) (tensorAxisMap 0 (m 0) stage0))) i =
      rootPowerControls cfg.deg b (realTensor den0 stage0) i := by
    rw [realTensor_axisMap 2 (den0 * div 0 * div 1) (div 2) (m 2)]
    have hstep1 : realTensor (den0 * div 0 * div 1) (tensorAxisMap 1 (m 1) (tensorAxisMap 0 (m 0) stage0)) =
        tensorAxisMap 1 (mR 1) (tensorAxisMap 0 (mR 0) (realTensor den0 stage0)) := by
      funext idx
      rw [realTensor_axisMap 1 (den0 * div 0) (div 1) (m 1)]
      congr 1; funext idx'
      exact realTensor_axisMap 0 den0 (div 0) (m 0) stage0 idx'
    rw [hstep1]
    change tensorAxisMap 2 (mR 2) (tensorAxisMap 1 (mR 1) (tensorAxisMap 0 (mR 0) (realTensor den0 stage0))) i = _
    rw [tensorAxisMap_three mR (realTensor den0 stage0) i]
    unfold rootPowerControls
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun j _ => hmR j (i j) (k j)
  have hctrl_le (i : GridIndex cfg.deg) :
      swarControls cfg rootCtrl i ≤ rootPowerControls cfg.deg b (realTensor den0 stage0) i := by
    rw [← hstage3 i]
    unfold swarControls realTensor
    have hd0 : 0 < div 0 := hdiv 0
    have hd1 : 0 < div 1 := hdiv 1
    have hd2 : 0 < div 2 := hdiv 2
    have hden_pos : (0 : ℝ) < ((den0 * div 0 * div 1 * div 2 : ℕ) : ℝ) := by
      have : 0 < den0 * div 0 * div 1 * div 2 := by positivity
      exact_mod_cast this
    have hSpos : (0 : ℝ) < (2 ^ cfg.S_bits : ℝ) := by positivity
    rw [div_le_div_iff₀ hSpos hden_pos]
    have hcast : (((lane cfg.W (gridIndex cfg.deg i) rootCtrl : ℤ) - (2 ^ cfg.biasBits : ℤ)) *
        ((den0 * div 0 * div 1 * div 2 : ℕ) : ℤ) : ℝ) ≤
        ((2 ^ cfg.S_bits : ℤ) *
          tensorAxisMap 2 (m 2) (tensorAxisMap 1 (m 1) (tensorAxisMap 0 (m 0) stage0)) i : ℝ) := by
      exact_mod_cast (hlanes i).2
    push_cast at hcast ⊢
    linarith
  have hx_in : b.Contains (fun j => (b.lower j : ℝ) + ((b.upper j : ℝ) - b.lower j) * u j) := by
    intro j
    have hle : (b.lower j : ℝ) ≤ (b.upper j : ℝ) := by exact_mod_cast hb_le j
    have ⟨hu0, hu1⟩ := hu j
    simp only [RationalBox.toBox]
    constructor <;> nlinarith
  calc tensorBernstein cfg.deg (swarControls cfg rootCtrl) u
      ≤ tensorBernstein cfg.deg (rootPowerControls cfg.deg b (realTensor den0 stage0)) u :=
        tensorBernstein_mono hu hctrl_le
    _ = densePowerEval (realTensor den0 stage0)
          (fun j => (b.lower j : ℝ) + ((b.upper j : ℝ) - b.lower j) * u j) :=
        rootPowerControls_sound cfg.deg b (realTensor den0 stage0) u
    _ ≤ H _ := hH _ hx_in

end SWARConfig
end PackedSWAR
end Mordell
