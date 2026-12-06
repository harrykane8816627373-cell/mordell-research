import Mordell.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Verified preconditioned interval linear solver in the `ℓ∞` norm (Krawczyk / Neumann
    contraction), certifying unique solvability and rigorous coordinate enclosures for
    the 44×44 contact-correction linear systems of both sharp certificates. -/

open scoped BigOperators Matrix

noncomputable section

namespace Mordell

/-- Infinite-norm contraction bound for a preconditioned real linear system `M *ᵥ x = b`.
    If `‖I - P M‖_∞ ≤ q < 1` and `‖P (b - M x₀)‖_∞ ≤ r`, then `M *ᵥ x = b` has a unique
    solution `x`, and `|x i - x₀ i| ≤ r / (1 - q)` for every coordinate `i`. -/
theorem linear_system_unique_and_enclosed {m : ℕ}
    (M P : Matrix (Fin m) (Fin m) ℝ) (b x₀ : Fin m → ℝ) {q r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r)
    (hdefect : ∀ i : Fin m, (∑ j : Fin m, |(1 - P * M) i j|) ≤ q)
    (hres : ∀ i : Fin m, |(P *ᵥ (b - M *ᵥ x₀)) i| ≤ r) :
    ∃! x : Fin m → ℝ, M *ᵥ x = b ∧ ∀ i, |x i - x₀ i| ≤ r / (1 - q) := by
  let R : ℝ := r / (1 - q)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hR0 : 0 ≤ R := div_nonneg hr0 h1q.le
  -- First, show that `P * M` is injective, hence both `P` and `M` are injective (and bijective).
  have hPM_inj : Function.Injective (fun v : Fin m → ℝ => (P * M) *ᵥ v) := by
    intro u v huv
    let w := u - v
    have hPMw : (P * M) *ᵥ w = 0 := by
      simp [w, Matrix.mulVec_sub, huv]
    have hdist (i : Fin m) : |w i| ≤ q * dist w 0 := by
      have hw_eq : w i = ((1 - P * M) *ᵥ w) i := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, hPMw]
      rw [hw_eq, Matrix.mulVec, dotProduct]
      calc
        |∑ j, (1 - P * M) i j * w j|
          ≤ ∑ j, |(1 - P * M) i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |(1 - P * M) i j| * |w j| := by simp_rw [abs_mul]
        _ ≤ ∑ j, |(1 - P * M) i j| * dist w 0 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using
              (dist_pi_le_iff dist_nonneg).mp (le_rfl (a := dist w 0)) j
        _ = (∑ j, |(1 - P * M) i j|) * dist w 0 := (Finset.sum_mul _ _ _).symm
        _ ≤ q * dist w 0 := mul_le_mul_of_nonneg_right (hdefect i) dist_nonneg
    have hle : dist w 0 ≤ q * dist w 0 := by
      apply (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).mpr
      intro i
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using hdist i
    have hd0 : dist w 0 = 0 := by nlinarith [dist_nonneg (x := w) (y := 0)]
    have hw0 : w = 0 := dist_eq_zero.mp hd0
    exact sub_eq_zero.mp hw0
  have hP_inj : Function.Injective (fun v : Fin m → ℝ => P *ᵥ v) := by
    have hPM_unit : IsUnit (P * M) := Matrix.mulVec_injective_iff_isUnit.mp hPM_inj
    have hdet_unit : IsUnit (P * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hPM_unit
    rw [Matrix.det_mul] at hdet_unit
    have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_of_mul_isUnit_left hdet_unit)
    exact Matrix.mulVec_injective_iff_isUnit.mpr hP_unit
  -- Define the Krawczyk / Richardson fixed-point operator `T(v) = v + P (b - M v)` on the ball `B(x₀, R)`.
  let B : Set (Fin m → ℝ) := Metric.closedBall x₀ R
  have hB_iff (v : Fin m → ℝ) : v ∈ B ↔ ∀ i, |v i - x₀ i| ≤ R := by
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0]
    simp [Real.dist_eq]
  let T (v : Fin m → ℝ) : Fin m → ℝ := v + P *ᵥ (b - M *ᵥ v)
  have hT_sub (v w : Fin m → ℝ) : T v - T w = (1 - P * M) *ᵥ (v - w) := by
    have h1 : P *ᵥ (b - M *ᵥ v) - P *ᵥ (b - M *ᵥ w) = -((P * M) *ᵥ (v - w)) := by
      rw [← Matrix.mulVec_sub, show (b - M *ᵥ v) - (b - M *ᵥ w) = -(M *ᵥ (v - w)) by
        rw [Matrix.mulVec_sub]; abel, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have h2 : T v - T w = (v - w) - (P * M) *ᵥ (v - w) := by
      dsimp [T]
      have : (v + P *ᵥ (b - M *ᵥ v)) - (w + P *ᵥ (b - M *ᵥ w)) =
          (v - w) + (P *ᵥ (b - M *ᵥ v) - P *ᵥ (b - M *ᵥ w)) := by abel
      rw [this, h1]
      abel
    rw [h2, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hT_dist (v w : Fin m → ℝ) : dist (T v) (T w) ≤ q * dist v w := by
    apply (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).mpr
    intro i
    have hi : T v i - T w i = ((1 - P * M) *ᵥ (v - w)) i := congrFun (hT_sub v w) i
    rw [Real.dist_eq, hi, Matrix.mulVec, dotProduct]
    calc
      |∑ j, (1 - P * M) i j * (v - w) j|
        ≤ ∑ j, |(1 - P * M) i j * (v - w) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |(1 - P * M) i j| * |v j - w j| := by simp_rw [abs_mul, Pi.sub_apply]
      _ ≤ ∑ j, |(1 - P * M) i j| * dist v w := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [Real.dist_eq] using (dist_pi_le_iff dist_nonneg).mp (le_rfl (a := dist v w)) j
      _ = (∑ j, |(1 - P * M) i j|) * dist v w := (Finset.sum_mul _ _ _).symm
      _ ≤ q * dist v w := mul_le_mul_of_nonneg_right (hdefect i) dist_nonneg
  have hT_self (v : Fin m → ℝ) (hv : v ∈ B) : T v ∈ B := by
    rw [Metric.mem_closedBall] at hv ⊢
    have h0 : dist (T x₀) x₀ ≤ r := by
      apply (dist_pi_le_iff hr0).mpr
      intro i
      simpa [T, Real.dist_eq] using hres i
    calc
      dist (T v) x₀ ≤ dist (T v) (T x₀) + dist (T x₀) x₀ := dist_triangle _ _ _
      _ ≤ q * dist v x₀ + r := add_le_add (hT_dist v x₀) h0
      _ ≤ q * R + r := add_le_add (mul_le_mul_of_nonneg_left hv hq0) le_rfl
      _ = R := by
        dsimp [R]
        field_simp [h1q.ne']
        ring
  haveI : CompleteSpace B := (Metric.isClosed_closedBall : IsClosed B).isComplete.completeSpace_coe
  haveI : Nonempty B := ⟨⟨x₀, Metric.mem_closedBall_self hR0⟩⟩
  let g : B → B := fun v => ⟨T v.val, hT_self v.val v.property⟩
  let K : NNReal := ⟨q, hq0⟩
  have hg : ContractingWith K g := by
    refine ⟨hq1, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    exact hT_dist v.val w.val
  let xB := ContractingWith.fixedPoint g hg
  have hxB_fix : T xB.val = xB.val := congrArg Subtype.val hg.fixedPoint_isFixedPt
  have hxB_eq : M *ᵥ xB.val = b := by
    have hPz : P *ᵥ (b - M *ᵥ xB.val) = 0 := by
      funext i
      have hi := congrFun hxB_fix i
      dsimp [T] at hi
      change (P *ᵥ (b - M *ᵥ xB.val)) i = 0
      linarith
    have hbm : b - M *ᵥ xB.val = 0 := hP_inj (by simpa using hPz)
    exact (sub_eq_zero.mp hbm).symm
  refine ⟨xB.val, ⟨hxB_eq, (hB_iff xB.val).mp xB.property⟩, ?_⟩
  intro y ⟨hy_eq, _⟩
  have hPM_eq : (P * M) *ᵥ y = (P * M) *ᵥ xB.val := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy_eq, hxB_eq]
  exact hPM_inj hPM_eq

/-- A decidable rational certificate enclosing a linear system `M *ᵥ x = b` where every
    entry of `M` lies in `[M_lo, M_hi]` and every entry of `b` lies in `[b_lo, b_hi]`. -/
structure LinearIntervalCert (m : ℕ) where
  matLo : Fin m → Fin m → ℚ
  matHi : Fin m → Fin m → ℚ
  rhsLo : Fin m → ℚ
  rhsHi : Fin m → ℚ
  precond : Fin m → Fin m → ℚ
  x0 : Fin m → ℚ
  qBound : ℚ
  rBound : ℚ

namespace LinearIntervalCert

private def sumRat {m : ℕ} (f : Fin m → ℚ) : ℚ := (List.ofFn f).sum

private lemma sumRat_eq {m : ℕ} (f : Fin m → ℚ) : sumRat f = ∑ i, f i := by
  simp [sumRat, List.sum_ofFn]

def matMid {m : ℕ} (c : LinearIntervalCert m) (i j : Fin m) : ℚ :=
  (c.matLo i j + c.matHi i j) / 2

def matRad {m : ℕ} (c : LinearIntervalCert m) (i j : Fin m) : ℚ :=
  (c.matHi i j - c.matLo i j) / 2

def rhsMid {m : ℕ} (c : LinearIntervalCert m) (i : Fin m) : ℚ :=
  (c.rhsLo i + c.rhsHi i) / 2

def rhsRad {m : ℕ} (c : LinearIntervalCert m) (i : Fin m) : ℚ :=
  (c.rhsHi i - c.rhsLo i) / 2

/-- Upper bound on `|(I - P M)_{ij}|` valid for all `M ∈ [matLo, matHi]`. -/
def defectEntryBound {m : ℕ} (c : LinearIntervalCert m) (i j : Fin m) : ℚ :=
  |(if i = j then 1 else 0) - sumRat fun k => c.precond i k * c.matMid k j| +
    sumRat fun k => |c.precond i k| * c.matRad k j

/-- Upper bound on `|(P (b - M x₀))_i|` valid for all `M ∈ [matLo, matHi]`, `b ∈ [rhsLo, rhsHi]`. -/
def residualEntryBound {m : ℕ} (c : LinearIntervalCert m) (i : Fin m) : ℚ :=
  |sumRat fun k => c.precond i k * (c.rhsMid k - sumRat fun j => c.matMid k j * c.x0 j)| +
    sumRat fun k => |c.precond i k| * (c.rhsRad k + sumRat fun j => c.matRad k j * |c.x0 j|)

def valid {m : ℕ} (c : LinearIntervalCert m) : Prop :=
  0 ≤ c.qBound ∧ c.qBound < 1 ∧ 0 ≤ c.rBound ∧
  (∀ i j, c.matLo i j ≤ c.matHi i j) ∧
  (∀ i, c.rhsLo i ≤ c.rhsHi i) ∧
  (∀ i, (sumRat fun j => c.defectEntryBound i j) ≤ c.qBound) ∧
  (∀ i, c.residualEntryBound i ≤ c.rBound)

instance {m : ℕ} (c : LinearIntervalCert m) : Decidable c.valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- **Verified Interval Linear System Theorem**: if `c.valid` holds (decidable in the kernel),
    then for EVERY real matrix `M` and vector `b` enclosed by `c`, `M *ᵥ x = b` has a unique
    solution `x`, and `|x i - c.x0 i| ≤ c.rBound / (1 - c.qBound)` for all `i`. -/
theorem sound {m : ℕ} (c : LinearIntervalCert m) (hv : c.valid)
    {M : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hM : ∀ i j, (c.matLo i j : ℝ) ≤ M i j ∧ M i j ≤ (c.matHi i j : ℝ))
    (hb : ∀ i, (c.rhsLo i : ℝ) ≤ b i ∧ b i ≤ (c.rhsHi i : ℝ)) :
    ∃! x : Fin m → ℝ, M *ᵥ x = b ∧
      ∀ i, |x i - (c.x0 i : ℝ)| ≤ (c.rBound : ℝ) / (1 - (c.qBound : ℝ)) := by
  obtain ⟨hq0, hq1, hr0, _, _, hdef_ok, hres_ok⟩ := hv
  let P : Matrix (Fin m) (Fin m) ℝ := fun i j => (c.precond i j : ℝ)
  let x₀ : Fin m → ℝ := fun i => (c.x0 i : ℝ)
  have hM_mid (k j : Fin m) : |M k j - (c.matMid k j : ℝ)| ≤ (c.matRad k j : ℝ) := by
    obtain ⟨hlo, hhi⟩ := hM k j
    rw [abs_le]
    push_cast [matMid, matRad]
    exact ⟨by linarith, by linarith⟩
  have hb_mid (k : Fin m) : |b k - (c.rhsMid k : ℝ)| ≤ (c.rhsRad k : ℝ) := by
    obtain ⟨hlo, hhi⟩ := hb k
    rw [abs_le]
    push_cast [rhsMid, rhsRad]
    exact ⟨by linarith, by linarith⟩
  apply linear_system_unique_and_enclosed M P b x₀
    (by exact_mod_cast hq0) (by exact_mod_cast hq1) (by exact_mod_cast hr0)
  · intro i
    have hrow (j : Fin m) : |(1 - P * M) i j| ≤ (c.defectEntryBound i j : ℝ) := by
      have hsplit : (1 - P * M) i j =
          ((if i = j then (1 : ℝ) else 0) - ∑ k, P i k * (c.matMid k j : ℝ)) -
          ∑ k, P i k * (M k j - (c.matMid k j : ℝ)) := by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      have h1 : |((if i = j then (1 : ℝ) else 0) - ∑ k, P i k * (c.matMid k j : ℝ)) -
          ∑ k, P i k * (M k j - (c.matMid k j : ℝ))| ≤
          |(if i = j then (1 : ℝ) else 0) - ∑ k, P i k * (c.matMid k j : ℝ)| +
          |∑ k, P i k * (M k j - (c.matMid k j : ℝ))| := abs_sub _ _
      have h2 : |∑ k, P i k * (M k j - (c.matMid k j : ℝ))| ≤
          ∑ k, |P i k| * (c.matRad k j : ℝ) := by
        calc
          _ ≤ ∑ k, |P i k * (M k j - (c.matMid k j : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, |P i k| * |M k j - (c.matMid k j : ℝ)| := by simp_rw [abs_mul]
          _ ≤ ∑ k, |P i k| * (c.matRad k j : ℝ) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM_mid k j) (abs_nonneg _)
      have hcast : (c.defectEntryBound i j : ℝ) =
          |(if i = j then (1 : ℝ) else 0) - ∑ k, P i k * (c.matMid k j : ℝ)| +
          ∑ k, |P i k| * (c.matRad k j : ℝ) := by
        by_cases hij : i = j <;> simp [defectEntryBound, sumRat_eq, hij, P]
      linarith
    calc
      (∑ j, |(1 - P * M) i j|) ≤ ∑ j, (c.defectEntryBound i j : ℝ) :=
        Finset.sum_le_sum fun j _ => hrow j
      _ ≤ (c.qBound : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr (hdef_ok i)
        simpa [sumRat_eq, Rat.cast_sum] using h
  · intro i
    have hsplit : (P *ᵥ (b - M *ᵥ x₀)) i =
        (∑ k, P i k * ((c.rhsMid k : ℝ) - ∑ j, (c.matMid k j : ℝ) * x₀ j)) +
        (∑ k, P i k * ((b k - (c.rhsMid k : ℝ)) - ∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j)) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have htri := abs_add_le
      (∑ k, P i k * ((c.rhsMid k : ℝ) - ∑ j, (c.matMid k j : ℝ) * x₀ j))
      (∑ k, P i k * ((b k - (c.rhsMid k : ℝ)) - ∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j))
    have herr : |∑ k, P i k * ((b k - (c.rhsMid k : ℝ)) - ∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j)| ≤
        ∑ k, |P i k| * ((c.rhsRad k : ℝ) + ∑ j, (c.matRad k j : ℝ) * |x₀ j|) := by
      calc
        _ ≤ ∑ k, |P i k * ((b k - (c.rhsMid k : ℝ)) - ∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, |P i k| * |(b k - (c.rhsMid k : ℝ)) - ∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j| := by
            simp_rw [abs_mul]
        _ ≤ ∑ k, |P i k| * ((c.rhsRad k : ℝ) + ∑ j, (c.matRad k j : ℝ) * |x₀ j|) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 := abs_sub (b k - (c.rhsMid k : ℝ)) (∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j)
            have h2 : |∑ j, (M k j - (c.matMid k j : ℝ)) * x₀ j| ≤ ∑ j, (c.matRad k j : ℝ) * |x₀ j| := by
              calc
                _ ≤ ∑ j, |(M k j - (c.matMid k j : ℝ)) * x₀ j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, |M k j - (c.matMid k j : ℝ)| * |x₀ j| := by simp_rw [abs_mul]
                _ ≤ ∑ j, (c.matRad k j : ℝ) * |x₀ j| :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM_mid k j) (abs_nonneg _)
            linarith [hb_mid k]
    have hcast : (c.residualEntryBound i : ℝ) =
        |∑ k, P i k * ((c.rhsMid k : ℝ) - ∑ j, (c.matMid k j : ℝ) * x₀ j)| +
        ∑ k, |P i k| * ((c.rhsRad k : ℝ) + ∑ j, (c.matRad k j : ℝ) * |x₀ j|) := by
      simp [residualEntryBound, sumRat_eq, Rat.cast_add, Rat.cast_abs, Rat.cast_sub,
        Rat.cast_sum, Rat.cast_mul, P, x₀]
    have hok : (c.residualEntryBound i : ℝ) ≤ (c.rBound : ℝ) := (Rat.cast_le (K := ℝ)).mpr (hres_ok i)
    linarith

end LinearIntervalCert

/-- Under the same `ℓ∞` contraction hypothesis `‖I - P M‖_∞ ≤ q < 1`, the matrix `M` is
    strictly nonsingular (`IsUnit M.det`). -/
theorem linear_system_isUnit_det {m : ℕ}
    (M P : Matrix (Fin m) (Fin m) ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdefect : ∀ i : Fin m, (∑ j : Fin m, |(1 - P * M) i j|) ≤ q) :
    IsUnit M.det := by
  have hPM_inj : Function.Injective (fun v : Fin m → ℝ => (P * M) *ᵥ v) := by
    intro u v huv
    let w := u - v
    have hPMw : (P * M) *ᵥ w = 0 := by simp [w, Matrix.mulVec_sub, huv]
    have hdist (i : Fin m) : |w i| ≤ q * dist w 0 := by
      have hw_eq : w i = ((1 - P * M) *ᵥ w) i := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, hPMw]
      rw [hw_eq, Matrix.mulVec, dotProduct]
      calc
        |∑ j, (1 - P * M) i j * w j|
          ≤ ∑ j, |(1 - P * M) i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |(1 - P * M) i j| * |w j| := by simp_rw [abs_mul]
        _ ≤ ∑ j, |(1 - P * M) i j| * dist w 0 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using
              (dist_pi_le_iff dist_nonneg).mp (le_rfl (a := dist w 0)) j
        _ = (∑ j, |(1 - P * M) i j|) * dist w 0 := (Finset.sum_mul _ _ _).symm
        _ ≤ q * dist w 0 := mul_le_mul_of_nonneg_right (hdefect i) dist_nonneg
    have hle : dist w 0 ≤ q * dist w 0 := by
      apply (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).mpr
      intro i
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using hdist i
    have hd0 : dist w 0 = 0 := by nlinarith [dist_nonneg (x := w) (y := 0)]
    exact sub_eq_zero.mp (dist_eq_zero.mp hd0)
  have hPM_unit : IsUnit (P * M) := Matrix.mulVec_injective_iff_isUnit.mp hPM_inj
  have hdet_unit : IsUnit (P * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hPM_unit
  rw [Matrix.det_mul] at hdet_unit
  exact isUnit_of_mul_isUnit_right hdet_unit

/-- Fast pure-integer dyadic certificate for an `m × m` interval linear system `M *ᵥ x = b`,
    designed for kernel checking of 44×44 contact-correction systems without rational GCD overhead. -/
structure DyadicLinearCert (m : ℕ) where
  matBits : ℕ
  precBits : ℕ
  solBits : ℕ
  qBits : ℕ
  radBits : ℕ
  matRad : ℕ
  rhsRad : ℕ
  qNum : ℕ
  radNum : ℕ
  matMid : Fin m → Fin m → ℤ
  rhsMid : Fin m → ℤ
  precNum : Fin m → Fin m → ℤ
  solNum : Fin m → ℤ

namespace DyadicLinearCert

private def sumInt {m : ℕ} (f : Fin m → ℤ) : ℤ := (List.ofFn f).sum

private lemma sumInt_eq {m : ℕ} (f : Fin m → ℤ) : sumInt f = ∑ i, f i := by
  simp [sumInt, List.sum_ofFn]

def matScale {m : ℕ} (c : DyadicLinearCert m) : ℤ := (2 : ℤ) ^ c.matBits
def precScale {m : ℕ} (c : DyadicLinearCert m) : ℤ := (2 : ℤ) ^ c.precBits
def solScale {m : ℕ} (c : DyadicLinearCert m) : ℤ := (2 : ℤ) ^ c.solBits

def precRowAbs {m : ℕ} (c : DyadicLinearCert m) (i : Fin m) : ℤ :=
  sumInt fun k => |c.precNum i k|

def solAbsSum {m : ℕ} (c : DyadicLinearCert m) : ℤ :=
  sumInt fun j => |c.solNum j|

def resMid {m : ℕ} (c : DyadicLinearCert m) (k : Fin m) : ℤ :=
  c.solScale * c.rhsMid k - sumInt fun j => c.matMid k j * c.solNum j

/-- Pure integer contraction check on row `i`: certifies `∑ j, |(I - P M)_{ij}| ≤ qNum / 2^qBits`. -/
def contractionRowOK {m : ℕ} (c : DyadicLinearCert m) (i : Fin m) : Prop :=
  (sumInt fun j =>
    |(if i = j then c.precScale * c.matScale else 0) - sumInt fun k => c.precNum i k * c.matMid k j|) +
    (m : ℤ) * (c.matRad : ℤ) * c.precRowAbs i ≤
    (c.qNum : ℤ) * (2 : ℤ) ^ (c.precBits + c.matBits - c.qBits)

instance {m : ℕ} (c : DyadicLinearCert m) (i : Fin m) : Decidable (c.contractionRowOK i) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Pure integer residual check on row `i`: certifies `|(P(b - M x₀))_i| ≤ (1 - q) * (radNum / 2^radBits)`. -/
def residualRowOK {m : ℕ} (c : DyadicLinearCert m) (i : Fin m) : Prop :=
  |(sumInt fun k => c.precNum i k * c.resMid k)| +
    (c.solScale * (c.rhsRad : ℤ) + (c.matRad : ℤ) * c.solAbsSum) * c.precRowAbs i ≤
    ((2 : ℤ) ^ c.qBits - (c.qNum : ℤ)) * (c.radNum : ℤ) *
      (2 : ℤ) ^ (c.precBits + c.matBits + c.solBits - c.qBits - c.radBits)

instance {m : ℕ} (c : DyadicLinearCert m) (i : Fin m) : Decidable (c.residualRowOK i) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Soundness of the pure-integer dyadic linear certificate: certifies both nonsingularity
    `IsUnit M.det` and a unique enclosed solution `|x i - solNum i / 2^solBits| ≤ radNum / 2^radBits`. -/
theorem sound {m : ℕ} (c : DyadicLinearCert m)
    (hq_lt : c.qNum < 2 ^ c.qBits)
    (hq_bits : c.qBits ≤ c.precBits + c.matBits)
    (hr_bits : c.qBits + c.radBits ≤ c.precBits + c.matBits + c.solBits)
    (hcontr : ∀ i : Fin m, c.contractionRowOK i)
    (hres : ∀ i : Fin m, c.residualRowOK i)
    {M : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hM : ∀ i j, |M i j - (c.matMid i j : ℝ) / (2 : ℝ) ^ c.matBits| ≤ (c.matRad : ℝ) / (2 : ℝ) ^ c.matBits)
    (hb : ∀ i, |b i - (c.rhsMid i : ℝ) / (2 : ℝ) ^ c.matBits| ≤ (c.rhsRad : ℝ) / (2 : ℝ) ^ c.matBits) :
    IsUnit M.det ∧ ∃! x : Fin m → ℝ, M *ᵥ x = b ∧
      ∀ i, |x i - (c.solNum i : ℝ) / (2 : ℝ) ^ c.solBits| ≤ (c.radNum : ℝ) / (2 : ℝ) ^ c.radBits := by
  let SM : ℝ := (2 : ℝ) ^ c.matBits
  let SP : ℝ := (2 : ℝ) ^ c.precBits
  let SX : ℝ := (2 : ℝ) ^ c.solBits
  let Sq : ℝ := (2 : ℝ) ^ c.qBits
  let Sr : ℝ := (2 : ℝ) ^ c.radBits
  have hSM : 0 < SM := by positivity
  have hSP : 0 < SP := by positivity
  have hSX : 0 < SX := by positivity
  have hSq : 0 < Sq := by positivity
  have hSr : 0 < Sr := by positivity
  let P : Matrix (Fin m) (Fin m) ℝ := fun i j => (c.precNum i j : ℝ) / SP
  let x₀ : Fin m → ℝ := fun i => (c.solNum i : ℝ) / SX
  let q : ℝ := (c.qNum : ℝ) / Sq
  let R : ℝ := (c.radNum : ℝ) / Sr
  let r : ℝ := (1 - q) * R
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one hSq]
    dsimp [Sq]
    exact_mod_cast hq_lt
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hR0 : 0 ≤ R := by positivity
  have hr0 : 0 ≤ r := mul_nonneg h1q.le hR0
  have hM_scaled (k j : Fin m) : |M k j * SM - (c.matMid k j : ℝ)| ≤ (c.matRad : ℝ) := by
    have h1 := hM k j
    have hmul : |M k j * SM - (c.matMid k j : ℝ)| = |M k j - (c.matMid k j : ℝ) / SM| * SM := by
      rw [show M k j * SM - (c.matMid k j : ℝ) = (M k j - (c.matMid k j : ℝ) / SM) * SM by
        field_simp [hSM.ne'], abs_mul, abs_of_pos hSM]
    rw [hmul]
    calc
      |M k j - (c.matMid k j : ℝ) / SM| * SM ≤ ((c.matRad : ℝ) / SM) * SM :=
        mul_le_mul_of_nonneg_right h1 hSM.le
      _ = (c.matRad : ℝ) := div_mul_cancel₀ _ hSM.ne'
  have hb_scaled (k : Fin m) : |b k * SM - (c.rhsMid k : ℝ)| ≤ (c.rhsRad : ℝ) := by
    have h1 := hb k
    have hmul : |b k * SM - (c.rhsMid k : ℝ)| = |b k - (c.rhsMid k : ℝ) / SM| * SM := by
      rw [show b k * SM - (c.rhsMid k : ℝ) = (b k - (c.rhsMid k : ℝ) / SM) * SM by
        field_simp [hSM.ne'], abs_mul, abs_of_pos hSM]
    rw [hmul]
    calc
      |b k - (c.rhsMid k : ℝ) / SM| * SM ≤ ((c.rhsRad : ℝ) / SM) * SM :=
        mul_le_mul_of_nonneg_right h1 hSM.le
      _ = (c.rhsRad : ℝ) := div_mul_cancel₀ _ hSM.ne'
  have hdef : ∀ i : Fin m, (∑ j : Fin m, |(1 - P * M) i j|) ≤ q := by
    intro i
    have hSP_SM : 0 < SP * SM := mul_pos hSP hSM
    suffices h : (∑ j : Fin m, |(1 - P * M) i j|) * (SP * SM) ≤ q * (SP * SM) by
      exact le_of_mul_le_mul_right h hSP_SM
    have hrow (j : Fin m) : |(1 - P * M) i j| * (SP * SM) ≤
        |(if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)| +
        (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)| := by
      conv_lhs => rw [← abs_of_pos hSP_SM, ← abs_mul]
      have hsplit : (1 - P * M) i j * (SP * SM) =
          ((if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)) -
          ∑ k, (c.precNum i k : ℝ) * (M k j * SM - (c.matMid k j : ℝ)) := by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul]
        have h1 : (if i = j then (1 : ℝ) else 0) * (SP * SM) = if i = j then SP * SM else 0 := by
          split_ifs <;> ring
        rw [h1]
        have hsum : (∑ k, P i k * M k j * (SP * SM)) =
            (∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)) +
            (∑ k, (c.precNum i k : ℝ) * (M k j * SM - (c.matMid k j : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [P]
          field_simp [hSP.ne']
          ring
        rw [hsum]
        ring
      rw [hsplit]
      have htri := abs_sub
        ((if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ))
        (∑ k, (c.precNum i k : ℝ) * (M k j * SM - (c.matMid k j : ℝ)))
      have herr : |∑ k, (c.precNum i k : ℝ) * (M k j * SM - (c.matMid k j : ℝ))| ≤
          (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)| := by
        calc
          _ ≤ ∑ k, |(c.precNum i k : ℝ) * (M k j * SM - (c.matMid k j : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, |(c.precNum i k : ℝ)| * |M k j * SM - (c.matMid k j : ℝ)| := by simp_rw [abs_mul]
          _ ≤ ∑ k, |(c.precNum i k : ℝ)| * (c.matRad : ℝ) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM_scaled k j) (abs_nonneg _)
          _ = (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)| := by rw [← Finset.sum_mul, mul_comm]
      linarith
    have hsum_row : (∑ j : Fin m, |(1 - P * M) i j|) * (SP * SM) ≤
        (∑ j : Fin m, |(if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)|) +
        (m : ℝ) * (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)| := by
      rw [Finset.sum_mul]
      calc
        ∑ j : Fin m, |(1 - P * M) i j| * (SP * SM)
          ≤ ∑ j : Fin m, (|(if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)| +
              (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)|) := Finset.sum_le_sum fun j _ => hrow j
        _ = (∑ j : Fin m, |(if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)|) +
              (m : ℝ) * (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hcast_ok : ((∑ j : Fin m,
        |(if i = j then SP * SM else 0) - ∑ k, (c.precNum i k : ℝ) * (c.matMid k j : ℝ)|) +
        (m : ℝ) * (c.matRad : ℝ) * ∑ k, |(c.precNum i k : ℝ)|) ≤
        (c.qNum : ℝ) * (2 : ℝ) ^ (c.precBits + c.matBits - c.qBits) := by
      have h := (Int.cast_le (R := ℝ)).mpr (hcontr i)
      simp only [precRowAbs, matScale, precScale, sumInt_eq] at h
      push_cast at h
      have hite (j : Fin m) : (((if i = j then (2 : ℤ) ^ c.precBits * (2 : ℤ) ^ c.matBits else 0) : ℤ) : ℝ) =
          if i = j then SP * SM else 0 := by
        by_cases hij : i = j <;> simp [hij, SP, SM]
      simpa only [hite] using h
    have hpow : (c.qNum : ℝ) * (2 : ℝ) ^ (c.precBits + c.matBits - c.qBits) = q * (SP * SM) := by
      have hexp : (2 : ℝ) ^ (c.precBits + c.matBits - c.qBits) * Sq = SP * SM := by
        dsimp [Sq, SP, SM]
        rw [← pow_add, Nat.sub_add_cancel hq_bits, pow_add]
      dsimp [q]
      rw [← hexp]
      field_simp [hSq.ne']
    linarith
  have hres_real : ∀ i : Fin m, |(P *ᵥ (b - M *ᵥ x₀)) i| ≤ r := by
    intro i
    have hS : 0 < SP * SM * SX := mul_pos (mul_pos hSP hSM) hSX
    suffices h : |(P *ᵥ (b - M *ᵥ x₀)) i| * (SP * SM * SX) ≤ r * (SP * SM * SX) by
      exact le_of_mul_le_mul_right h hS
    conv_lhs => rw [← abs_of_pos hS, ← abs_mul]
    have hsplit : (P *ᵥ (b - M *ᵥ x₀)) i * (SP * SM * SX) =
        (∑ k, (c.precNum i k : ℝ) * (SX * (c.rhsMid k : ℝ) - ∑ j, (c.matMid k j : ℝ) * (c.solNum j : ℝ))) +
        (∑ k, (c.precNum i k : ℝ) * (SX * (b k * SM - (c.rhsMid k : ℝ)) -
          ∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ))) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_add]
      have hinner : P i k * (b k - ∑ j, M k j * x₀ j) * (SP * SM * SX) =
          (c.precNum i k : ℝ) * (SX * (b k * SM) - ∑ j, (M k j * SM) * (c.solNum j : ℝ)) := by
        dsimp [P, x₀]
        have hsum_j : (∑ j, M k j * ((c.solNum j : ℝ) / SX)) * (SM * SX) =
            ∑ j, (M k j * SM) * (c.solNum j : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hSX.ne']
        calc
          (c.precNum i k : ℝ) / SP * (b k - ∑ j, M k j * ((c.solNum j : ℝ) / SX)) * (SP * SM * SX)
            = (c.precNum i k : ℝ) * (b k * (SM * SX) - (∑ j, M k j * ((c.solNum j : ℝ) / SX)) * (SM * SX)) := by
              field_simp [hSP.ne']
          _ = (c.precNum i k : ℝ) * (SX * (b k * SM) - ∑ j, (M k j * SM) * (c.solNum j : ℝ)) := by
              rw [hsum_j]; ring
      rw [hinner]
      congr 1
      have hsub_sum : (∑ j, (c.matMid k j : ℝ) * (c.solNum j : ℝ)) +
          (∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ)) =
          ∑ j, (M k j * SM) * (c.solNum j : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hsplit]
    have htri := abs_add_le
      (∑ k, (c.precNum i k : ℝ) * (SX * (c.rhsMid k : ℝ) - ∑ j, (c.matMid k j : ℝ) * (c.solNum j : ℝ)))
      (∑ k, (c.precNum i k : ℝ) * (SX * (b k * SM - (c.rhsMid k : ℝ)) -
        ∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ)))
    have herr : |∑ k, (c.precNum i k : ℝ) * (SX * (b k * SM - (c.rhsMid k : ℝ)) -
        ∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ))| ≤
        (SX * (c.rhsRad : ℝ) + (c.matRad : ℝ) * ∑ j, |(c.solNum j : ℝ)|) *
          ∑ k, |(c.precNum i k : ℝ)| := by
      calc
        _ ≤ ∑ k, |(c.precNum i k : ℝ) * (SX * (b k * SM - (c.rhsMid k : ℝ)) -
              ∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, |(c.precNum i k : ℝ)| * |SX * (b k * SM - (c.rhsMid k : ℝ)) -
              ∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ)| := by simp_rw [abs_mul]
        _ ≤ ∑ k, |(c.precNum i k : ℝ)| *
              (SX * (c.rhsRad : ℝ) + (c.matRad : ℝ) * ∑ j, |(c.solNum j : ℝ)|) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 := abs_sub (SX * (b k * SM - (c.rhsMid k : ℝ)))
              (∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ))
            have h2 : |SX * (b k * SM - (c.rhsMid k : ℝ))| ≤ SX * (c.rhsRad : ℝ) := by
              rw [abs_mul, abs_of_pos hSX]
              exact mul_le_mul_of_nonneg_left (hb_scaled k) hSX.le
            have h3 : |∑ j, (M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ)| ≤
                (c.matRad : ℝ) * ∑ j, |(c.solNum j : ℝ)| := by
              calc
                _ ≤ ∑ j, |(M k j * SM - (c.matMid k j : ℝ)) * (c.solNum j : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, |M k j * SM - (c.matMid k j : ℝ)| * |(c.solNum j : ℝ)| := by simp_rw [abs_mul]
                _ ≤ ∑ j, (c.matRad : ℝ) * |(c.solNum j : ℝ)| :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM_scaled k j) (abs_nonneg _)
                _ = (c.matRad : ℝ) * ∑ j, |(c.solNum j : ℝ)| := (Finset.mul_sum _ _ _).symm
            linarith
        _ = (SX * (c.rhsRad : ℝ) + (c.matRad : ℝ) * ∑ j, |(c.solNum j : ℝ)|) *
              ∑ k, |(c.precNum i k : ℝ)| := by rw [← Finset.sum_mul, mul_comm]
    have hcast_ok : |∑ k, (c.precNum i k : ℝ) * (SX * (c.rhsMid k : ℝ) - ∑ j, (c.matMid k j : ℝ) * (c.solNum j : ℝ))| +
        (SX * (c.rhsRad : ℝ) + (c.matRad : ℝ) * ∑ j, |(c.solNum j : ℝ)|) * ∑ k, |(c.precNum i k : ℝ)| ≤
        (Sq - (c.qNum : ℝ)) * (c.radNum : ℝ) *
          (2 : ℝ) ^ (c.precBits + c.matBits + c.solBits - c.qBits - c.radBits) := by
      have h := (Int.cast_le (R := ℝ)).mpr (hres i)
      simp only [resMid, solAbsSum, precRowAbs, solScale, sumInt_eq] at h
      push_cast at h
      simpa only [SX, Sq] using h
    have hpow : (Sq - (c.qNum : ℝ)) * (c.radNum : ℝ) *
        (2 : ℝ) ^ (c.precBits + c.matBits + c.solBits - c.qBits - c.radBits) =
        r * (SP * SM * SX) := by
      have hsub_eq : c.precBits + c.matBits + c.solBits - c.qBits - c.radBits =
          c.precBits + c.matBits + c.solBits - (c.qBits + c.radBits) := Nat.sub_sub _ _ _
      have hexp : (2 : ℝ) ^ (c.precBits + c.matBits + c.solBits - c.qBits - c.radBits) * (Sq * Sr) =
          SP * SM * SX := by
        rw [hsub_eq]
        dsimp [Sq, Sr, SP, SM, SX]
        rw [← pow_add (2 : ℝ) c.qBits c.radBits, ← pow_add, Nat.sub_add_cancel hr_bits, pow_add, pow_add]
      dsimp [r, q, R]
      rw [← hexp]
      field_simp [hSq.ne', hSr.ne']
    linarith
  refine ⟨linear_system_isUnit_det M P hq0 hq1 hdef, ?_⟩
  have hsol := linear_system_unique_and_enclosed M P b x₀ hq0 hq1 hr0 hdef hres_real
  have hr_eq : r / (1 - q) = R := mul_div_cancel_left₀ R h1q.ne'
  simpa only [hr_eq, x₀, R] using hsol

end DyadicLinearCert

end Mordell

end

namespace Mordell

/-! ### Fast `List ℤ`-backed dyadic linear certificate for O(m³) kernel checking -/

namespace FastDyadicLinear

def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def absSumList : List ℤ → ℤ
  | a :: as => (a.natAbs : ℤ) + absSumList as
  | [] => 0

def defectSumLoop (diag : ℤ) (rowP : List ℤ) (i : ℕ) : ℕ → List (List ℤ) → ℤ
  | _, [] => 0
  | j, col :: cols =>
    (((if i == j then diag else 0) - dotList rowP col).natAbs : ℤ) +
      defectSumLoop diag rowP i (j + 1) cols

def resMidList (solScale : ℤ) (sol : List ℤ) : List ℤ → List (List ℤ) → List ℤ
  | b :: bs, row :: rows => (solScale * b - dotList row sol) :: resMidList solScale sol bs rows
  | _, _ => []

lemma dotList_eq_sum : ∀ {m : ℕ} (u v : List ℤ), u.length = m → v.length = m →
    dotList u v = ∑ k : Fin m, u.getD k.val 0 * v.getD k.val 0
  | 0, [], [], _, _ => by simp [dotList]
  | m + 1, a :: as, b :: bs, hu, hv => by
    simp only [List.length_cons, Nat.succ.injEq] at hu hv
    rw [dotList, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [dotList_eq_sum as bs hu hv]

lemma absSumList_eq_sum : ∀ {m : ℕ} (u : List ℤ), u.length = m →
    absSumList u = ∑ k : Fin m, |u.getD k.val 0|
  | 0, [], _ => by simp [absSumList]
  | m + 1, a :: as, hu => by
    simp only [List.length_cons, Nat.succ.injEq] at hu
    rw [absSumList, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Int.natCast_natAbs]
    rw [absSumList_eq_sum as hu]

private lemma defectSumLoop_eq_finset_sum (diag : ℤ) (rowP : List ℤ) (i : ℕ) :
    ∀ (k : ℕ) (cols : List (List ℤ)),
      defectSumLoop diag rowP i k cols =
        ∑ j : Fin cols.length, |(if i = k + j.val then diag else 0) - dotList rowP (cols.getD j.val [])|
  | _, [] => by simp [defectSumLoop]
  | k, col :: cols => by
    simp only [List.length_cons]
    rw [defectSumLoop, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      Int.natCast_natAbs, beq_iff_eq]
    rw [defectSumLoop_eq_finset_sum diag rowP i (k + 1) cols]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : k + 1 + j.val = k + (j.val + 1) := by omega
    rw [hk]

lemma defectSumLoop_zero_eq_sum {m : ℕ} (diag : ℤ) (rowP : List ℤ) (i : Fin m)
    (cols : List (List ℤ)) (hcols : cols.length = m) :
    defectSumLoop diag rowP i.val 0 cols =
      ∑ j : Fin m, |(if i = j then diag else 0) - dotList rowP (cols.getD j.val [])| := by
  subst hcols
  rw [defectSumLoop_eq_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : (i.val = 0 + j.val) ↔ (i = j) := by
    rw [zero_add, Fin.ext_iff]
  simp only [hiff]

lemma resMidList_length : ∀ (s : ℤ) (sol bs : List ℤ) (rows : List (List ℤ)),
    bs.length = rows.length → (resMidList s sol bs rows).length = bs.length
  | _, _, [], [], _ => rfl
  | s, sol, _ :: bs, _ :: rows, h => by
    simp only [resMidList, List.length_cons, Nat.succ.injEq] at h ⊢
    exact resMidList_length s sol bs rows h

lemma resMidList_getD : ∀ (s : ℤ) (sol bs : List ℤ) (rows : List (List ℤ)),
    bs.length = rows.length → ∀ k < bs.length,
      (resMidList s sol bs rows).getD k 0 = s * bs.getD k 0 - dotList (rows.getD k []) sol
  | _, _, [], [], _, k, hk => by simp at hk
  | s, sol, b :: bs, row :: rows, h, 0, _ => by
    simp [resMidList]
  | s, sol, b :: bs, row :: rows, h, k + 1, hk => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    simp only [resMidList, List.getD_cons_succ]
    exact resMidList_getD s sol bs rows h k hk

/-- Check that `cols` is the exact transpose of `rows` using pure list traversal. -/
def rowMatchesCols (row : List ℤ) (rIdx : ℕ) (cols : List (List ℤ)) : Bool :=
  match row, cols with
  | [], [] => true
  | x :: xs, col :: cs => (col.getD rIdx 0 == x) && rowMatchesCols xs rIdx cs
  | _, _ => false

def transposeLoop (rIdx : ℕ) (rows cols : List (List ℤ)) : Bool :=
  match rows with
  | [] => true
  | row :: rs => rowMatchesCols row rIdx cols && transposeLoop (rIdx + 1) rs cols

private lemma rowMatchesCols_spec : ∀ (row : List ℤ) (rIdx : ℕ) (cols : List (List ℤ)),
    rowMatchesCols row rIdx cols = true →
    row.length = cols.length ∧ ∀ j < row.length, (cols.getD j []).getD rIdx 0 = row.getD j 0
  | [], _, [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _, _ :: _, h => by simp [rowMatchesCols] at h
  | _ :: _, _, [], h => by simp [rowMatchesCols] at h
  | x :: xs, rIdx, col :: cs, h => by
    simp only [rowMatchesCols, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨hlen, hrest⟩ := rowMatchesCols_spec xs rIdx cs htail
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero => simpa using hhead
    | succ j' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simpa using hrest j' hj

private lemma transposeLoop_spec : ∀ (base : ℕ) (rows cols : List (List ℤ)),
    transposeLoop base rows cols = true →
    ∀ a < rows.length, (rows.getD a []).length = cols.length ∧
      ∀ j < cols.length, (cols.getD j []).getD (base + a) 0 = (rows.getD a []).getD j 0
  | _, [], _, _, a, ha => by simp at ha
  | base, row :: rs, cols, h, 0, _ => by
    simp only [transposeLoop, Bool.and_eq_true] at h
    obtain ⟨hlen, hrest⟩ := rowMatchesCols_spec row base cols h.1
    refine ⟨hlen, fun j hj => ?_⟩
    rw [add_zero]
    exact hrest j (hlen ▸ hj)
  | base, row :: rs, cols, h, a + 1, ha => by
    simp only [transposeLoop, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at ha
    obtain ⟨hlen, hrest⟩ := transposeLoop_spec (base + 1) rs cols h.2 a ha
    refine ⟨hlen, fun j hj => ?_⟩
    have hidx : base + (a + 1) = base + 1 + a := by omega
    rw [hidx]
    exact hrest j hj

/-- Fast `List ℤ`-backed structure whose kernel checking runs in O(m³) native list operations. -/
structure FastDyadicLinearCert (m : ℕ) where
  matBits : ℕ
  precBits : ℕ
  solBits : ℕ
  qBits : ℕ
  radBits : ℕ
  matRad : ℕ
  rhsRad : ℕ
  qNum : ℕ
  radNum : ℕ
  matRows : List (List ℤ)
  matCols : List (List ℤ)
  rhsMid : List ℤ
  precRows : List (List ℤ)
  solNum : List ℤ

def FastDyadicLinearCert.toDyadic {m : ℕ} (c : FastDyadicLinearCert m) : DyadicLinearCert m where
  matBits := c.matBits
  precBits := c.precBits
  solBits := c.solBits
  qBits := c.qBits
  radBits := c.radBits
  matRad := c.matRad
  rhsRad := c.rhsRad
  qNum := c.qNum
  radNum := c.radNum
  matMid := fun i j => (c.matRows.getD i.val []).getD j.val 0
  rhsMid := fun i => c.rhsMid.getD i.val 0
  precNum := fun i j => (c.precRows.getD i.val []).getD j.val 0
  solNum := fun i => c.solNum.getD i.val 0

def FastDyadicLinearCert.shapeOK {m : ℕ} (c : FastDyadicLinearCert m) : Bool :=
  (c.matRows.length == m) && (c.matCols.length == m) && (c.rhsMid.length == m) &&
  (c.precRows.length == m) && (c.solNum.length == m) &&
  c.matCols.all (fun col => col.length == m) &&
  c.precRows.all (fun row => row.length == m) &&
  transposeLoop 0 c.matRows c.matCols

def FastDyadicLinearCert.contractionRowListOK {m : ℕ} (c : FastDyadicLinearCert m) (i : ℕ) : Bool :=
  let diag : ℤ := (2 : ℤ) ^ c.precBits * (2 : ℤ) ^ c.matBits
  let rowP := c.precRows.getD i []
  let rhs : ℤ := (c.qNum : ℤ) * (2 : ℤ) ^ (c.precBits + c.matBits - c.qBits)
  decide (defectSumLoop diag rowP i 0 c.matCols + (m : ℤ) * (c.matRad : ℤ) * absSumList rowP ≤ rhs)

def FastDyadicLinearCert.allResidualsOK {m : ℕ} (c : FastDyadicLinearCert m) : Bool :=
  let sX : ℤ := (2 : ℤ) ^ c.solBits
  let rMid := resMidList sX c.solNum c.rhsMid c.matRows
  let rRad : ℤ := sX * (c.rhsRad : ℤ) + (c.matRad : ℤ) * absSumList c.solNum
  let rhs : ℤ := ((2 : ℤ) ^ c.qBits - (c.qNum : ℤ)) * (c.radNum : ℤ) *
    (2 : ℤ) ^ (c.precBits + c.matBits + c.solBits - c.qBits - c.radBits)
  c.precRows.all fun rowP =>
    decide (((dotList rowP rMid).natAbs : ℤ) + rRad * absSumList rowP ≤ rhs)

private lemma all_getD_of_all {α : Type*} (l : List α) (p : α → Bool) (d : α)
    (h : l.all p = true) {k : ℕ} (hk : k < l.length) : p (l.getD k d) = true := by
  rw [List.all_eq_true] at h
  have heq : l.getD k d = l[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [heq]
  exact h _ (List.getElem_mem hk)

theorem FastDyadicLinearCert.sound {m : ℕ} (c : FastDyadicLinearCert m)
    (hq_lt : c.qNum < 2 ^ c.qBits)
    (hq_bits : c.qBits ≤ c.precBits + c.matBits)
    (hr_bits : c.qBits + c.radBits ≤ c.precBits + c.matBits + c.solBits)
    (hshape : c.shapeOK = true)
    (hcontr : ∀ i : Fin m, c.contractionRowListOK i.val = true)
    (hres : c.allResidualsOK = true)
    {M : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hM : ∀ i j, |M i j - (((c.matRows.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (2 : ℝ) ^ c.matBits| ≤
      (c.matRad : ℝ) / (2 : ℝ) ^ c.matBits)
    (hb : ∀ i, |b i - ((c.rhsMid.getD i.val 0 : ℤ) : ℝ) / (2 : ℝ) ^ c.matBits| ≤
      (c.rhsRad : ℝ) / (2 : ℝ) ^ c.matBits) :
    IsUnit M.det ∧ ∃! x : Fin m → ℝ, M *ᵥ x = b ∧
      ∀ i, |x i - ((c.solNum.getD i.val 0 : ℤ) : ℝ) / (2 : ℝ) ^ c.solBits| ≤
        (c.radNum : ℝ) / (2 : ℝ) ^ c.radBits := by
  simp only [shapeOK, Bool.and_eq_true, beq_iff_eq] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨hRlen, hClen⟩, hBlen⟩, hPlen⟩, hSlen⟩, hColLens⟩, hPrecLens⟩, hTrans⟩ := hshape
  have hColLen (j : Fin m) : (c.matCols.getD j.val []).length = m := by
    simpa [beq_iff_eq] using all_getD_of_all c.matCols _ [] hColLens (hClen.symm ▸ j.isLt)
  have hPrecLen (i : Fin m) : (c.precRows.getD i.val []).length = m := by
    simpa [beq_iff_eq] using all_getD_of_all c.precRows _ [] hPrecLens (hPlen.symm ▸ i.isLt)
  have hMatRowLen (k : Fin m) : (c.matRows.getD k.val []).length = m := by
    have h := (transposeLoop_spec 0 c.matRows c.matCols hTrans k.val (hRlen.symm ▸ k.isLt)).1
    exact h.trans hClen
  have hColEq (k j : Fin m) : (c.matCols.getD j.val []).getD k.val 0 =
      (c.matRows.getD k.val []).getD j.val 0 := by
    have h := (transposeLoop_spec 0 c.matRows c.matCols hTrans k.val (hRlen.symm ▸ k.isLt)).2
      j.val (hClen.symm ▸ j.isLt)
    simpa using h
  apply c.toDyadic.sound hq_lt hq_bits hr_bits ?_ ?_ hM hb
  · intro i
    have hi := hcontr i
    simp only [contractionRowListOK, decide_eq_true_eq] at hi
    rw [defectSumLoop_zero_eq_sum _ _ i c.matCols hClen, absSumList_eq_sum _ (hPrecLen i)] at hi
    have hdot (j : Fin m) : dotList (c.precRows.getD i.val []) (c.matCols.getD j.val []) =
        ∑ k : Fin m, (c.precRows.getD i.val []).getD k.val 0 * (c.matRows.getD k.val []).getD j.val 0 := by
      rw [dotList_eq_sum _ _ (hPrecLen i) (hColLen j)]
      refine Finset.sum_congr rfl fun k _ => by rw [hColEq k j]
    simp_rw [hdot] at hi
    simpa only [DyadicLinearCert.contractionRowOK, DyadicLinearCert.precRowAbs,
      DyadicLinearCert.matScale, DyadicLinearCert.precScale, DyadicLinearCert.sumInt_eq,
      FastDyadicLinearCert.toDyadic] using hi
  · intro i
    have hrm_len : (resMidList ((2 : ℤ) ^ c.solBits) c.solNum c.rhsMid c.matRows).length = m := by
      rw [resMidList_length _ _ _ _ (hBlen.trans hRlen.symm), hBlen]
    simp only [allResidualsOK] at hres
    have hi := all_getD_of_all c.precRows _ [] hres (k := i.val) (by omega)
    simp only [decide_eq_true_eq, Int.natCast_natAbs] at hi
    rw [dotList_eq_sum _ _ (hPrecLen i) hrm_len, absSumList_eq_sum _ hSlen,
      absSumList_eq_sum _ (hPrecLen i)] at hi
    have hrm_eq (k : Fin m) :
        (resMidList ((2 : ℤ) ^ c.solBits) c.solNum c.rhsMid c.matRows).getD k.val 0 =
        (2 : ℤ) ^ c.solBits * c.rhsMid.getD k.val 0 -
          ∑ j : Fin m, (c.matRows.getD k.val []).getD j.val 0 * c.solNum.getD j.val 0 := by
      rw [resMidList_getD _ _ _ _ (hBlen.trans hRlen.symm) k.val (hBlen.symm ▸ k.isLt),
        dotList_eq_sum _ _ (hMatRowLen k) hSlen]
    simp_rw [hrm_eq] at hi
    simpa only [DyadicLinearCert.residualRowOK, DyadicLinearCert.resMid,
      DyadicLinearCert.solAbsSum, DyadicLinearCert.precRowAbs, DyadicLinearCert.solScale,
      DyadicLinearCert.sumInt_eq, FastDyadicLinearCert.toDyadic] using hi

end FastDyadicLinear
end Mordell
