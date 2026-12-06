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
end Mordell
