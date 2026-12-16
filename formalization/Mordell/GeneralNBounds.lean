import Mordell.GeneralNRecurrence
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-`n` Vandermonde–Hadamard Bounds, Optimal Parameter Uniqueness, and Coulomb Equivalence

This module formalizes core general-`n` upper bounds and global variational equivalences
for the planar Mordell distance-product problem (`n ≥ 2`), corresponding to
`studies/earlier-results/general_n_proof.md` (§2.2–§2.3) and `studies/asymptotics/README.md` (§1):

1. **Complex Hadamard Determinant Inequality** (proved from scratch via rectangular Gram-matrix
   Schur reduction): for every `A : Matrix (Fin n) (Fin n) ℂ`,
   `|det A|^2 ≤ ∏_i ∑_k |A_{ik}|^2`.
2. **Exact Truncated-Exponential Log-Concavity**: for every `m ≥ 1` and `x ∈ ℝ`,
   `(S_m'(x))^2 - S_m(x) S_m''(x) = (x^{m-1} / m!) ∑_{k=0}^{m-1} (m - k) x^k / k!`,
   proving strict concavity of `log S_m` on `[0, ∞)`.
3. **General-`n` Vandermonde–Hadamard Upper Bound & Unique Optimal Parameter**:
   for every `n ≥ 2` and `α > 0`,
   `M_n ≤ P_n * S_{n-1}(α)^n / α^{N_n}` where `P_n = ∏_{k=0}^{n-1} k!`,
   the closed-form bound `M_n ≤ P_n * (2 e / (n - 1))^{N_n}`, and existence & uniqueness
   of the strict global minimizer `α_n^* > 0` characterized by
   `∑_{k=0}^{n-1} (2k - (n - 1)) α^k / k! = 0`.
4. **Global Coulomb–Mordell Equivalence & Exact Finite-`n` Bridge Bounds**:
   for every `n ≥ 2`, the 2D log-gas energy `H_n(x) = -log Δ_n(x) + (n/2) Q(x)` has exact
   global minimum `E_n = A_n - log M_n` with `A_n = N_n (1 - log(1 - 1/n))`, attained
   precisely at mass `Q(x) = n - 1` rescaled Mordell maximizers, and for EVERY `n ≥ 2`:
   `-1/4 - 1/(12(n - 1)) ≤ A_n - n^2 / 2 ≤ -1/4 - 1/(12 n)`.
-/

open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace Mordell
namespace GeneralNBounds

open GeneralNRecurrence

/-! ### 1. Complex Hadamard determinant inequality via rectangular Gram-matrix Schur reduction -/

/-- Rectangular Gram-matrix Hadamard inequality: for any `m × p` complex matrix `A`,
    `Re(det (A * Aᴴ)) ≤ ∏_i ∑_k |A_{ik}|^2`.
    Proved by direct 1-step Schur reduction on `m` with fixed `p`, requiring no spectral
    theory or Gram–Schmidt bases. -/
theorem complex_gram_det_le : ∀ {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℂ),
    ((A * Aᴴ).det).re ≤ ∏ i : Fin m, ∑ k : Fin p, Complex.normSq (A i k)
  | 0, _, _ => by
      simp
  | m + 1, p, A => by
      let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := A * Aᴴ
      let N0 : ℝ := ∑ k : Fin p, Complex.normSq (A 0 k)
      have hN0_nn : 0 ≤ N0 := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      have hG_entry (i j : Fin (m + 1)) : G i j = ∑ k : Fin p, A i k * conj (A j k) := by
        simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hG_diag (i : Fin (m + 1)) : G i i = ((∑ k : Fin p, Complex.normSq (A i k) : ℝ) : ℂ) := by
        rw [hG_entry, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.mul_conj]
      have hG_herm (i j : Fin (m + 1)) : G j i = conj (G i j) := by
        rw [hG_entry, hG_entry, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      by_cases hN0_zero : N0 = 0
      · have hrow0 (k : Fin p) : A 0 k = 0 := by
          have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (A 0 j))).mp hN0_zero k (Finset.mem_univ k)
          exact Complex.normSq_eq_zero.mp hk
        have hGrow0 : G 0 = 0 := by
          ext j; rw [Pi.zero_apply, hG_entry]
          exact Finset.sum_eq_zero fun k _ => by rw [hrow0 k, zero_mul]
        have hdet0 : G.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) (fun j => congrFun hGrow0 j)
        rw [show (A * Aᴴ).det = G.det from rfl, hdet0, Complex.zero_re]
        exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      · have hN0_pos : 0 < N0 := lt_of_le_of_ne hN0_nn (Ne.symm hN0_zero)
        have hN0_neC : (N0 : ℂ) ≠ 0 := by exact_mod_cast hN0_pos.ne'
        let c : Fin m → ℂ := fun i => G i.succ 0 / (N0 : ℂ)
        let B : Matrix (Fin m) (Fin p) ℂ := fun i k => A i.succ k - c i * A 0 k
        -- Unit lower-triangular elimination matrix L clearing column 0 below the diagonal
        let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j =>
          if i = j then 1 else Fin.cases (Fin.cases 0 (fun i' => -c i') i) (fun _ => 0) j
        have hL_tri : L.BlockTriangular OrderDual.toDual := by
          intro i j hij
          have hlt : i < j := hij
          have hne : i ≠ j := ne_of_lt hlt
          have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          simp [L, hne]
        have hL_det : L.det = 1 := by
          rw [Matrix.det_of_lowerTriangular L hL_tri]
          exact Finset.prod_eq_one fun i _ => by simp [L]
        -- Compute entries of M = L * G
        let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := L * G
        have hM_row0 (j : Fin (m + 1)) : M 0 j = G 0 j := by
          simp only [M, Matrix.mul_apply]
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [L]
          · intro k _ hk
            obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
            simp [L, (Fin.succ_ne_zero k').symm]
          · simp
        have hM_succ (i : Fin m) (j : Fin (m + 1)) :
            M i.succ j = -c i * G 0 j + G i.succ j := by
          simp only [M, Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : L i.succ 0 = -c i := by simp [L, Fin.succ_ne_zero]
          have htail : (∑ k : Fin m, L i.succ k.succ * G k.succ j) = G i.succ j := by
            rw [Finset.sum_eq_single i]
            · simp [L]
            · intro k _ hki
              have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
              simp [L, hne]
            · simp
          rw [h0, htail]
        have hM_col0 (i : Fin m) : M i.succ 0 = 0 := by
          rw [hM_succ, hG_diag 0]
          change -c i * (N0 : ℂ) + G i.succ 0 = 0
          dsimp only [c]
          rw [neg_mul, div_mul_cancel₀ _ hN0_neC]; ring
        -- Identify the Schur complement M.submatrix Fin.succ Fin.succ with B * Bᴴ
        have hSchur : M.submatrix Fin.succ Fin.succ = B * Bᴴ := by
          ext i j
          rw [Matrix.submatrix_apply, hM_succ, Matrix.mul_apply]
          have hterm (k : Fin p) : B i k * (Bᴴ) k j =
              A i.succ k * conj (A j.succ k) - c i * (A 0 k * conj (A j.succ k)) -
                conj (c j) * (A i.succ k * conj (A 0 k)) + c i * conj (c j) * (A 0 k * conj (A 0 k)) := by
            simp only [B, Matrix.conjTranspose_apply, Complex.star_def, map_sub, map_mul]
            ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [← hG_entry i.succ j.succ, ← hG_entry 0 j.succ, ← hG_entry i.succ 0, ← hG_entry 0 0, hG_diag 0]
          change -c i * G 0 j.succ + G i.succ j.succ =
            G i.succ j.succ - c i * G 0 j.succ - conj (c j) * G i.succ 0 + c i * conj (c j) * (N0 : ℂ)
          have hcancel : c i * conj (c j) * (N0 : ℂ) = conj (c j) * G i.succ 0 := by
            dsimp only [c]
            rw [mul_right_comm, div_mul_cancel₀ _ hN0_neC, mul_comm]
          rw [hcancel]; ring
        -- Determinant factorization G.det = N0 * (B * Bᴴ).det via column 0 expansion of M
        have hdet_eq : G.det = (N0 : ℂ) * (B * Bᴴ).det := by
          have hMG : M.det = G.det := by rw [show M = L * G from rfl, Matrix.det_mul, hL_det, one_mul]
          rw [← hMG, Matrix.det_succ_column_zero M, Fin.sum_univ_succ]
          have hrest : (∑ i : Fin m, (-1 : ℂ) ^ (i.succ : ℕ) * M i.succ 0 *
              (M.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hM_col0 i, mul_zero, zero_mul]
          rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hM_row0 0, hG_diag 0, Fin.succAbove_zero, hSchur]
        have hre_eq : (G.det).re = N0 * ((B * Bᴴ).det).re := by
          rw [hdet_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        -- Row norms of B are bounded above by row norms of A (Pythagorean shrinkage)
        have hrow_le (i : Fin m) :
            (∑ k : Fin p, Complex.normSq (B i k)) ≤ ∑ k : Fin p, Complex.normSq (A i.succ k) := by
          have hBdiag : ((B * Bᴴ) i i).re = ∑ k : Fin p, Complex.normSq (B i k) := by
            have h1 : (B * Bᴴ) i i = ((∑ k : Fin p, Complex.normSq (B i k) : ℝ) : ℂ) := by
              rw [Matrix.mul_apply, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply, Complex.mul_conj]
            rw [h1, Complex.ofReal_re]
          have hMdiag : (B * Bᴴ) i i = G i.succ i.succ - c i * G 0 i.succ := by
            have h := congrFun (congrFun hSchur i) i
            rw [Matrix.submatrix_apply, hM_succ] at h
            linear_combination -h
          have hprod_c : c i * G 0 i.succ = ((Complex.normSq (G i.succ 0) / N0 : ℝ) : ℂ) := by
            dsimp only [c]
            rw [hG_herm i.succ 0, div_mul_eq_mul_div, Complex.mul_conj, Complex.ofReal_div]
          rw [← hBdiag, hMdiag, hG_diag i.succ, hprod_c, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
          have hsub_nn : 0 ≤ Complex.normSq (G i.succ 0) / N0 :=
            div_nonneg (Complex.normSq_nonneg _) hN0_pos.le
          linarith
        -- Apply induction hypothesis to B : Matrix (Fin m) (Fin p) ℂ
        have hIH := complex_gram_det_le B
        have hprod_le : (∏ i : Fin m, ∑ k : Fin p, Complex.normSq (B i k)) ≤
            ∏ i : Fin m, ∑ k : Fin p, Complex.normSq (A i.succ k) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)
            (fun i _ => hrow_le i)
        have hstep : ((B * Bᴴ).det).re ≤ ∏ i : Fin m, ∑ k : Fin p, Complex.normSq (A i.succ k) :=
          le_trans hIH hprod_le
        rw [show (A * Aᴴ).det = G.det from rfl, hre_eq, Fin.prod_univ_succ]
        exact mul_le_mul_of_nonneg_left hstep hN0_nn

/-- **Complex Hadamard Determinant Inequality**: for every `n × n` complex matrix `A`,
    `|det A|^2 ≤ ∏_i ∑_k |A_{ik}|^2`. -/
theorem complex_hadamard_det_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Complex.normSq A.det ≤ ∏ i : Fin n, ∑ k : Fin n, Complex.normSq (A i k) := by
  have h := complex_gram_det_le A
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h
  exact h

/-! ### 2. Truncated exponential `S_m(x)` and exact log-concavity identity -/

/-- Truncated exponential polynomial `S_m(x) = ∑_{k=0}^m x^k / k!`. -/
def truncExp (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), x ^ k / (k.factorial : ℝ)

lemma truncExp_zero (x : ℝ) : truncExp 0 x = 1 := by
  simp [truncExp]

lemma truncExp_succ (m : ℕ) (x : ℝ) :
    truncExp (m + 1) x = truncExp m x + x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  simp [truncExp, Finset.sum_range_succ]

lemma one_le_truncExp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ truncExp m x := by
  unfold truncExp
  have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  have hle := Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
    (fun k _ => div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)) h0
  simpa using hle

lemma truncExp_pos (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < truncExp m x :=
  lt_of_lt_of_le zero_lt_one (one_le_truncExp m hx)

lemma truncExp_le_exp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : truncExp m x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx (m + 1)

lemma hasDerivAt_truncExp (m : ℕ) (x : ℝ) :
    HasDerivAt (truncExp (m + 1)) (truncExp m x) x := by
  have hterm (k : ℕ) :
      HasDerivAt (fun t : ℝ => t ^ k / (k.factorial : ℝ))
        (if k = 0 then 0 else x ^ (k - 1) / ((k - 1).factorial : ℝ)) x := by
    cases k with
    | zero =>
      simpa using hasDerivAt_const x (1 : ℝ)
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h := ((hasDerivAt_id x).pow (j + 1)).div_const ((j + 1).factorial : ℝ)
      convert h using 1
      simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj1, hjf]
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (m + 2)) => hterm k
  convert hsum using 1
  rw [Finset.sum_range_succ']
  simp [truncExp]

lemma continuous_truncExp (m : ℕ) : Continuous (truncExp m) := by
  unfold truncExp
  fun_prop

/-- **Exact Truncated-Exponential Log-Concavity Identity** (`general_n_proof.md` §2.2):
    For every `m ≥ 1` and every `x ∈ ℝ`,
    `S_{m-1}(x)^2 - S_m(x) * S_{m-2}(x) = (x^{m-1} / m!) * ∑_{k=0}^{m-1} (m - k) x^k / k!`
    (with `S_{-1} := 0` when `m = 1`). -/
theorem truncExp_logConcave_identity {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    truncExp (m - 1) x ^ 2 - truncExp m x * (if m = 1 then 0 else truncExp (m - 2) x) =
      (x ^ (m - 1) / (m.factorial : ℝ)) *
        ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ) := by
  cases m with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      simp [truncExp]
    | succ q =>
      rw [if_neg (by omega : q + 1 + 1 ≠ 1)]
      have hsub1 : q + 1 + 1 - 1 = q + 1 := by omega
      have hsub2 : q + 1 + 1 - 2 = q := by omega
      have hq2eq : q + 1 + 1 = q + 2 := rfl
      rw [hsub1, hsub2, hq2eq]
      have hsucc1 : truncExp (q + 2) x = truncExp (q + 1) x + x ^ (q + 2) / ((q + 2).factorial : ℝ) :=
        truncExp_succ (q + 1) x
      have hsucc0 : truncExp (q + 1) x = truncExp q x + x ^ (q + 1) / ((q + 1).factorial : ℝ) :=
        truncExp_succ q x
      have hfact : ((q + 2).factorial : ℝ) = ((q + 2 : ℕ) : ℝ) * ((q + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hq2_ne : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hqf_ne : ((q + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + 1))
      -- Algebra: S_{q+1}^2 - S_{q+2} S_q = (x^{q+1}/(q+2)!) * ((q+2) S_{q+1} - x S_{q+1} + x^{q+2}/(q+1)!)
      have halg : truncExp (q + 1) x ^ 2 - truncExp (q + 2) x * truncExp q x =
          (x ^ (q + 1) / ((q + 2).factorial : ℝ)) *
            (((q + 2 : ℕ) : ℝ) * truncExp (q + 1) x - x * truncExp (q + 1) x +
              x ^ (q + 2) / ((q + 1).factorial : ℝ)) := by
        have hSq : truncExp q x = truncExp (q + 1) x - x ^ (q + 1) / ((q + 1).factorial : ℝ) := by
          linarith
        rw [hsucc1, hSq, hfact]
        field_simp [hq2_ne, hqf_ne]
        ring
      rw [halg]
      congr 1
      -- Show x * S_{q+1}(x) - x^{q+2}/(q+1)! = ∑_{k < q+2} k * x^k / k!
      have hxmul : x * truncExp (q + 1) x - x ^ (q + 2) / ((q + 1).factorial : ℝ) =
          ∑ k ∈ Finset.range (q + 2), (k : ℝ) * x ^ k / (k.factorial : ℝ) := by
        have hshift : (∑ k ∈ Finset.range (q + 2), (k : ℝ) * x ^ k / (k.factorial : ℝ)) =
            ∑ j ∈ Finset.range (q + 1), x ^ (j + 1) / (j.factorial : ℝ) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          field_simp [hj1, hjf]
        rw [hshift]
        unfold truncExp
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        have hterm (j : ℕ) : x * (x ^ j / (j.factorial : ℝ)) = x ^ (j + 1) / (j.factorial : ℝ) := by
          rw [pow_succ']; ring
        simp_rw [hterm]
        have htop : x * (x ^ (q + 1) / ((q + 1).factorial : ℝ)) = x ^ (q + 2) / ((q + 1).factorial : ℝ) := by
          rw [pow_succ']; ring
        linarith
      have hfull : ((q + 2 : ℕ) : ℝ) * truncExp (q + 1) x =
          ∑ k ∈ Finset.range (q + 2), ((q + 2 : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ) := by
        unfold truncExp; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsub : ((q + 2 : ℕ) : ℝ) * truncExp (q + 1) x - x * truncExp (q + 1) x +
            x ^ (q + 2) / ((q + 1).factorial : ℝ) =
          (∑ k ∈ Finset.range (q + 2), ((q + 2 : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ)) -
          (∑ k ∈ Finset.range (q + 2), (k : ℝ) * x ^ k / (k.factorial : ℝ)) := by
        linarith [hfull, hxmul]
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ q + 2 := Nat.le_of_lt (Finset.mem_range.mp hk)
      rw [Nat.cast_sub hkle]
      ring

/-- **Strict Concavity of `log S_m`** on `[0, ∞)` for every `m ≥ 1`. -/
theorem strictConcaveOn_log_truncExp {m : ℕ} (hm : 1 ≤ m) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.log (truncExp m x)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcont : ContinuousOn (fun x => Real.log (truncExp (r + 1) x)) (Set.Ici 0) :=
    fun x hx => ((continuous_truncExp (r + 1)).continuousAt.log (truncExp_pos (r + 1) hx).ne').continuousWithinAt
  have hd1 (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => Real.log (truncExp (r + 1) t)) (truncExp r x / truncExp (r + 1) x) x :=
    (hasDerivAt_truncExp r x).log (truncExp_pos (r + 1) hx.le).ne'
  have hd2 (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => truncExp r t / truncExp (r + 1) t)
        (((if r = 0 then 0 else truncExp (r - 1) x) * truncExp (r + 1) x - truncExp r x ^ 2) /
          truncExp (r + 1) x ^ 2) x := by
    have hnum : HasDerivAt (truncExp r) (if r = 0 then 0 else truncExp (r - 1) x) x := by
      cases r with
      | zero =>
        rw [if_pos rfl]
        have hz : truncExp 0 = fun _ => (1 : ℝ) := funext truncExp_zero
        rw [hz]; exact hasDerivAt_const x 1
      | succ q => simpa using hasDerivAt_truncExp q x
    have h := hnum.div (hasDerivAt_truncExp r x) (truncExp_pos (r + 1) hx.le).ne'
    convert h using 1; ring
  apply strictConcaveOn_of_deriv2_neg (convex_Ici 0) hcont
  intro x hx
  rw [interior_Ici] at hx
  have hderiv_eq : deriv (fun t => Real.log (truncExp (r + 1) t)) =ᶠ[nhds x]
      (fun t => truncExp r t / truncExp (r + 1) t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (hd1 t ht).deriv
  have hd2_val : deriv^[2] (fun t => Real.log (truncExp (r + 1) t)) x =
      ((if r = 0 then 0 else truncExp (r - 1) x) * truncExp (r + 1) x - truncExp r x ^ 2) /
        truncExp (r + 1) x ^ 2 := by
    change deriv (deriv (fun t => Real.log (truncExp (r + 1) t))) x = _
    rw [hderiv_eq.deriv_eq, (hd2 x hx).deriv]
  rw [hd2_val]
  have hid := truncExp_logConcave_identity (m := r + 1) (Nat.succ_pos r) x
  have hcond : (if r + 1 = 1 then (0 : ℝ) else truncExp (r + 1 - 2) x) =
      (if r = 0 then 0 else truncExp (r - 1) x) := by
    cases r <;> simp
  rw [hcond] at hid
  have hsum_pos : 0 < ∑ k ∈ Finset.range (r + 1), ((r + 1 - k : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have hterm0 : (0 : ℝ) < ((r + 1 - 0 : ℕ) : ℝ) * x ^ 0 / ((0 : ℕ).factorial : ℝ) := by positivity
    exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
      (f := fun k => ((r + 1 - k : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ))
      (fun k _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le k)) (Nat.cast_nonneg _)) h0)
  have hpos_rhs : 0 < (x ^ r / ((r + 1).factorial : ℝ)) *
      ∑ k ∈ Finset.range (r + 1), ((r + 1 - k : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ) :=
    mul_pos (div_pos (pow_pos hx r) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hsum_pos
  have hnum_neg : (if r = 0 then 0 else truncExp (r - 1) x) * truncExp (r + 1) x - truncExp r x ^ 2 < 0 := by
    simp only [Nat.add_sub_cancel] at hid
    nlinarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (truncExp_pos (r + 1) hx.le))

theorem concaveOn_log_truncExp {m : ℕ} (hm : 1 ≤ m) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.log (truncExp m x)) :=
  (strictConcaveOn_log_truncExp hm).concaveOn

/-! ### 3. General-`n` Vandermonde–Hadamard upper bound and unique optimal parameter -/

/-- Superfactorial product `P_n = ∏_{k=0}^{n-1} k!`. -/
def factorialProd (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (k.factorial : ℝ)

lemma factorialProd_pos (n : ℕ) : 0 < factorialProd n :=
  Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos k)

/-- Parametric truncated-exponential upper bound `U_n(α) = P_n * S_{n-1}(α)^n / α^{N_n}`. -/
def truncExpBound (n : ℕ) (α : ℝ) : ℝ :=
  factorialProd n * truncExp (n - 1) α ^ n / α ^ pairCount n

/-- Stationary polynomial `∑_{k=0}^{n-1} (2k - (n - 1)) α^k / k!` characterizing the
    unique optimal parameter `α_n^* > 0` of `truncExpBound n`. -/
def optParamPoly (n : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (2 * (k : ℝ) - ((n : ℝ) - 1)) * α ^ k / (k.factorial : ℝ)

private lemma sum_fin_val_eq_pairCount (n : ℕ) : (∑ k : Fin n, k.val) = pairCount n := by
  have h1 : (∑ k : Fin n, k.val) = ∑ k ∈ Finset.range n, k := Fin.sum_univ_eq_sum_range id n
  have h2 : 2 * (∑ k ∈ Finset.range n, k) = n * (n - 1) := by
    simpa [mul_comm] using Finset.sum_range_id_mul_two n
  have h3 : (pairCount n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := pairCount_formula n
  have hnat : 2 * pairCount n = n * (n - 1) := by
    cases n with
    | zero => simp [pairCount]
    | succ r =>
      have hcast : ((2 * pairCount (r + 1) : ℕ) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, h3]
        push_cast; ring
      exact_mod_cast hcast
  omega

private lemma normSq_det_vandermonde {n : ℕ} (z : Configuration n) :
    Complex.normSq (Matrix.vandermonde z).det = distanceProduct z := by
  rw [Matrix.det_vandermonde, map_prod]
  unfold distanceProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
    ext j; simp [Finset.mem_Ioi]
  rw [hfilt]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [distanceSq, ← Complex.normSq_neg, neg_sub]

/-- **General-`n` Vandermonde–Hadamard Upper Bound** (`general_n_proof.md` §2.2):
    For EVERY `n ≥ 2`, EVERY `α > 0`, and EVERY mass-`n` configuration `z`,
    `Δ_n(z) ≤ P_n * S_{n-1}(α)^n / α^{N_n}`. -/
theorem truncExp_upper_bound {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {z : Configuration n} (hmass : mass z = (n : ℝ)) :
    distanceProduct z ≤ truncExpBound n α := by
  let w : Fin n → ℝ := fun k => Real.sqrt (α ^ k.val / (k.val.factorial : ℝ))
  have hw_sq (k : Fin n) : w k ^ 2 = α ^ k.val / (k.val.factorial : ℝ) :=
    Real.sq_sqrt (div_nonneg (pow_nonneg hα.le _) (Nat.cast_nonneg _))
  let A : Matrix (Fin n) (Fin n) ℂ := fun i k => ((w k : ℝ) : ℂ) * z i ^ k.val
  have hA_mul : A = Matrix.vandermonde z * Matrix.diagonal (fun k => ((w k : ℝ) : ℂ)) := by
    ext i k
    simp [A, Matrix.mul_diagonal, Matrix.vandermonde_apply, mul_comm]
  have hdet_normSq : Complex.normSq A.det = α ^ pairCount n / factorialProd n * distanceProduct z := by
    rw [hA_mul, Matrix.det_mul, Matrix.det_diagonal, Complex.normSq_mul, normSq_det_vandermonde, map_prod]
    have hprod_w : (∏ k : Fin n, Complex.normSq ((w k : ℝ) : ℂ)) = α ^ pairCount n / factorialProd n := by
      have hterm (k : Fin n) : Complex.normSq ((w k : ℝ) : ℂ) = α ^ k.val / (k.val.factorial : ℝ) := by
        rw [Complex.normSq_ofReal, ← sq, hw_sq]
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_val_eq_pairCount]
      congr 1
      unfold factorialProd
      exact Fin.prod_univ_eq_prod_range (fun k => (k.factorial : ℝ)) n
    rw [hprod_w, mul_comm]
  have hrow_sum (i : Fin n) :
      (∑ k : Fin n, Complex.normSq (A i k)) = truncExp (n - 1) (α * Complex.normSq (z i)) := by
    have hterm (k : Fin n) : Complex.normSq (A i k) =
        (α * Complex.normSq (z i)) ^ k.val / (k.val.factorial : ℝ) := by
      simp only [A, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hw_sq, map_pow, mul_pow]
      ring
    simp_rw [hterm]
    unfold truncExp
    rw [show n - 1 + 1 = n by omega]
    exact Fin.sum_univ_eq_sum_range (fun k => (α * Complex.normSq (z i)) ^ k / (k.factorial : ℝ)) n
  have hhad := complex_hadamard_det_sq_le A
  rw [hdet_normSq] at hhad
  simp_rw [hrow_sum] at hhad
  -- Apply Jensen's inequality to the concave function log ∘ S_{n-1}
  have hconc := concaveOn_log_truncExp (m := n - 1) (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjensen : (∑ i : Fin n, (1 / (n : ℝ)) * Real.log (truncExp (n - 1) (α * Complex.normSq (z i)))) ≤
      Real.log (truncExp (n - 1) (∑ i : Fin n, (1 / (n : ℝ)) * (α * Complex.normSq (z i)))) := by
    have h := hconc.le_map_sum (t := Finset.univ) (w := fun _ : Fin n => (1 / (n : ℝ)))
      (p := fun i : Fin n => α * Complex.normSq (z i))
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
      (fun i _ => mul_nonneg hα.le (Complex.normSq_nonneg _))
    simpa [smul_eq_mul] using h
  have hmean_arg : (∑ i : Fin n, (1 / (n : ℝ)) * (α * Complex.normSq (z i))) = α := by
    have h1 (i : Fin n) : (1 / (n : ℝ)) * (α * Complex.normSq (z i)) = (α / (n : ℝ)) * Complex.normSq (z i) := by ring
    simp_rw [h1, ← Finset.mul_sum]
    change α / (n : ℝ) * mass z = α
    rw [hmass]; field_simp [hn_pos.ne']
  rw [hmean_arg, ← Finset.mul_sum] at hjensen
  have hsum_log : (∑ i : Fin n, Real.log (truncExp (n - 1) (α * Complex.normSq (z i)))) ≤
      (n : ℝ) * Real.log (truncExp (n - 1) α) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    exact hmul
  have hprod_le : (∏ i : Fin n, truncExp (n - 1) (α * Complex.normSq (z i))) ≤ truncExp (n - 1) α ^ n := by
    have hpos_lhs : 0 < ∏ i : Fin n, truncExp (n - 1) (α * Complex.normSq (z i)) :=
      Finset.prod_pos fun i _ => truncExp_pos (n - 1) (mul_nonneg hα.le (Complex.normSq_nonneg _))
    have hpos_rhs : 0 < truncExp (n - 1) α ^ n := pow_pos (truncExp_pos (n - 1) hα.le) n
    rw [← Real.log_le_log_iff hpos_lhs hpos_rhs,
      Real.log_prod (fun i _ => (truncExp_pos (n - 1) (mul_nonneg hα.le (Complex.normSq_nonneg _))).ne'),
      Real.log_pow]
    exact hsum_log
  have hcomb : α ^ pairCount n / factorialProd n * distanceProduct z ≤ truncExp (n - 1) α ^ n :=
    le_trans hhad hprod_le
  have hP_pos := factorialProd_pos n
  have hαN_pos : 0 < α ^ pairCount n := pow_pos hα _
  unfold truncExpBound
  rw [le_div_iff₀ hαN_pos]
  have hmul := mul_le_mul_of_nonneg_left hcomb hP_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hP_pos.ne'] at hmul
  linarith

/-- Parametric upper bound on `mordellMax n` for all `n ≥ 2` and `α > 0`. -/
theorem mordellMax_le_truncExpBound {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    mordellMax n ≤ truncExpBound n α := by
  obtain ⟨z, hz⟩ := exists_maximizer_at_mass (by omega : 0 < n) (Nat.cast_nonneg n)
  rw [← mordellMax_eq hz]
  exact truncExp_upper_bound hn hα hz.1

/-- **Closed-Form General-`n` Exponential-Factorial Upper Bound** (`general_n_proof.md` §2.2):
    For EVERY `n ≥ 2`, `M_n ≤ (∏_{k=0}^{n-1} k!) * (2 e / (n - 1))^{N_n}`. -/
theorem mordellMax_factorial_exp_bound {n : ℕ} (hn : 2 ≤ n) :
    mordellMax n ≤ factorialProd n * (2 * Real.exp 1 / ((n : ℝ) - 1)) ^ pairCount n := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let α : ℝ := ((n : ℝ) - 1) / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  have h1 := mordellMax_le_truncExpBound hn hα
  have h2 : truncExp (n - 1) α ^ n ≤ Real.exp α ^ n :=
    pow_le_pow_left₀ (truncExp_pos (n - 1) hα.le).le (truncExp_le_exp (n - 1) hα.le) n
  have hexp_eq : Real.exp α ^ n = (Real.exp 1) ^ pairCount n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, pairCount_formula]
    congr 1; dsimp only [α]; ring
  have hP_pos := factorialProd_pos n
  have hαN_pos : 0 < α ^ pairCount n := pow_pos hα _
  have h3 : truncExpBound n α ≤ factorialProd n * (Real.exp 1) ^ pairCount n / α ^ pairCount n := by
    unfold truncExpBound
    rw [← hexp_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hP_pos.le) hαN_pos.le
  have h4 : factorialProd n * (Real.exp 1) ^ pairCount n / α ^ pairCount n =
      factorialProd n * (2 * Real.exp 1 / ((n : ℝ) - 1)) ^ pairCount n := by
    rw [mul_div_assoc, ← div_pow]
    congr 2; dsimp only [α]
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  linarith [le_trans h1 h3]

/-- First-moment ratio `E_n(α) = (∑_{k=0}^{n-1} k α^k / k!) / S_{n-1}(α)` on `[0, ∞)`. -/
private def truncExpMean (n : ℕ) (α : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, (k : ℝ) * α ^ k / (k.factorial : ℝ)) / truncExp (n - 1) α

private lemma truncExpMean_eq_alpha_ratio {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    truncExpMean n α = α * truncExp (n - 2) α / truncExp (n - 1) α := by
  unfold truncExpMean
  congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  have hsub : r + 1 - 2 + 1 = r := by omega
  unfold truncExp
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hjf]

private lemma optParamPoly_eq_mean_sub {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 0 ≤ α) :
    optParamPoly n α = 2 * truncExp (n - 1) α * (truncExpMean n α - ((n : ℝ) - 1) / 2) := by
  have hSpos := truncExp_pos (n - 1) hα
  unfold optParamPoly truncExpMean
  have hsplit : (∑ k ∈ Finset.range n, (2 * (k : ℝ) - ((n : ℝ) - 1)) * α ^ k / (k.factorial : ℝ)) =
      2 * (∑ k ∈ Finset.range n, (k : ℝ) * α ^ k / (k.factorial : ℝ)) -
        ((n : ℝ) - 1) * truncExp (n - 1) α := by
    unfold truncExp
    rw [show n - 1 + 1 = n by omega, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  field_simp [hSpos.ne']

private lemma strictMonoOn_truncExpMean {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (truncExpMean n) (Set.Ici 0) := by
  have hcont : ContinuousOn (truncExpMean n) (Set.Ici 0) := by
    unfold truncExpMean
    refine ContinuousOn.div ?_ (continuous_truncExp (n - 1)).continuousOn
      (fun x hx => (truncExp_pos (n - 1) hx).ne')
    exact continuousOn_finset_sum _ fun k _ => by fun_prop
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
  intro α hα
  rw [interior_Ici] at hα
  have hα_pos : 0 < α := hα
  have hSpos := truncExp_pos (n - 1) hα_pos.le
  -- Compute derivative directly from numerator M1(α) = ∑ k α^k / k! and denominator S(α) = ∑ α^k / k!
  let M1 : ℝ → ℝ := fun t => ∑ k ∈ Finset.range n, (k : ℝ) * t ^ k / (k.factorial : ℝ)
  let M2 : ℝ → ℝ := fun t => ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * t ^ k / (k.factorial : ℝ)
  have hdM1 : HasDerivAt M1 (M2 α / α) α := by
    have hterm (k : ℕ) :
        HasDerivAt (fun t : ℝ => (k : ℝ) * t ^ k / (k.factorial : ℝ))
          ((k : ℝ) ^ 2 * α ^ k / (k.factorial : ℝ) / α) α := by
      cases k with
      | zero => simpa using hasDerivAt_const α (0 : ℝ)
      | succ j =>
        have h := (((hasDerivAt_id α).pow (j + 1)).const_mul ((j + 1 : ℕ) : ℝ)).div_const ((j + 1).factorial : ℝ)
        convert h using 1
        simp only [id_eq, Nat.add_sub_cancel, mul_one, pow_succ]
        field_simp [hα_pos.ne']
    have hs := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range n) => hterm k
    convert hs using 1
    dsimp only [M2]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [← div_eq_mul_inv]
  have hdS : HasDerivAt (truncExp (n - 1)) (M1 α / α) α := by
    have h1 := hasDerivAt_truncExp (n - 2) α
    rw [show n - 2 + 1 = n - 1 by omega] at h1
    convert h1 using 1
    have h2 := truncExpMean_eq_alpha_ratio hn α
    unfold truncExpMean at h2
    have h3 : M1 α = α * truncExp (n - 2) α := by
      have := congrArg (· * truncExp (n - 1) α) h2
      field_simp [hSpos.ne'] at this
      exact this
    rw [h3]; field_simp [hα_pos.ne']
  have hdQ : HasDerivAt (truncExpMean n)
      ((M2 α * truncExp (n - 1) α - M1 α ^ 2) / (α * truncExp (n - 1) α ^ 2)) α := by
    have h := hdM1.div hdS hSpos.ne'
    convert h using 1
    field_simp [hα_pos.ne', hSpos.ne']
  rw [hdQ.deriv]
  -- Variance identity: M2 * S - M1^2 = S * ∑_k (k - μ)^2 α^k / k! > 0
  let μ := truncExpMean n α
  have hvar : M2 α * truncExp (n - 1) α - M1 α ^ 2 =
      truncExp (n - 1) α * ∑ k ∈ Finset.range n, ((k : ℝ) - μ) ^ 2 * (α ^ k / (k.factorial : ℝ)) := by
    have hexp (k : ℕ) : ((k : ℝ) - μ) ^ 2 * (α ^ k / (k.factorial : ℝ)) =
        (k : ℝ) ^ 2 * α ^ k / (k.factorial : ℝ) -
          2 * μ * ((k : ℝ) * α ^ k / (k.factorial : ℝ)) +
          μ ^ 2 * (α ^ k / (k.factorial : ℝ)) := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hS : (∑ k ∈ Finset.range n, α ^ k / (k.factorial : ℝ)) = truncExp (n - 1) α := by
      unfold truncExp; rw [show n - 1 + 1 = n by omega]
    have hM1 : M1 α = μ * truncExp (n - 1) α := by
      dsimp only [μ, truncExpMean, M1]; field_simp [hSpos.ne']
    rw [hS]
    change M2 α * truncExp (n - 1) α - M1 α ^ 2 =
      truncExp (n - 1) α * (M2 α - 2 * μ * M1 α + μ ^ 2 * truncExp (n - 1) α)
    rw [hM1]; ring
  rw [hvar]
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, ((k : ℝ) - μ) ^ 2 * (α ^ k / (k.factorial : ℝ)) := by
    have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h1 : (1 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hpair : ((0 : ℝ) - μ) ^ 2 * (α ^ 0 / ((0 : ℕ).factorial : ℝ)) +
        ((1 : ℝ) - μ) ^ 2 * (α ^ 1 / ((1 : ℕ).factorial : ℝ)) ≤
        ∑ k ∈ Finset.range n, ((k : ℝ) - μ) ^ 2 * (α ^ k / (k.factorial : ℝ)) := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => ((k : ℝ) - μ) ^ 2 * (α ^ k / (k.factorial : ℝ)))
        hsub (fun k _ _ => mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hα_pos.le k) (Nat.cast_nonneg _)))
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
      simpa using hle
    have hpair_pos : 0 < ((0 : ℝ) - μ) ^ 2 * (α ^ 0 / ((0 : ℕ).factorial : ℝ)) +
        ((1 : ℝ) - μ) ^ 2 * (α ^ 1 / ((1 : ℕ).factorial : ℝ)) := by
      simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
      by_cases hμ0 : μ = 0
      · rw [hμ0]; simp [hα_pos]
      · have hpos0 : 0 < (0 - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hμ0))
        have hnn1 : 0 ≤ (1 - μ) ^ 2 * α := mul_nonneg (sq_nonneg _) hα_pos.le
        linarith
    exact lt_of_lt_of_le hpair_pos hpair
  exact div_pos (mul_pos hSpos hsum_pos) (mul_pos hα_pos (sq_pos_of_pos hSpos))

/-- **Existence and Uniqueness of the Optimal Upper-Bound Parameter** (`general_n_proof.md` §2.3):
    For every `n ≥ 2`, there exists a UNIQUE `α^* > 0` solving
    `∑_{k=0}^{n-1} (2k - (n - 1)) α^k / k! = 0`. -/
theorem existsUnique_optimal_truncExp_param {n : ℕ} (hn : 2 ≤ n) :
    ∃! α : ℝ, 0 < α ∧ optParamPoly n α = 0 := by
  have hmono := strictMonoOn_truncExpMean hn
  have h0 : truncExpMean n 0 = 0 := by
    rw [truncExpMean_eq_alpha_ratio hn 0, zero_mul, zero_div]
  let α_hi : ℝ := (n.factorial : ℝ) + 1
  have hα_hi_pos : 0 < α_hi := by positivity
  have hα_hi_ge1 : 1 ≤ α_hi := by dsimp only [α_hi]; linarith [show (0 : ℝ) ≤ n.factorial by positivity]
  have hpoly_hi : 0 < optParamPoly n α_hi := by
    unfold optParamPoly
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.sum_range_succ]
    have htop : (2 * (r : ℝ) - (((r + 1 : ℕ) : ℝ) - 1)) * α_hi ^ r / (r.factorial : ℝ) =
        (r : ℝ) * α_hi ^ r / (r.factorial : ℝ) := by push_cast; ring
    rw [htop]
    have hrem : (∑ k ∈ Finset.range r, (2 * (k : ℝ) - (((r + 1 : ℕ) : ℝ) - 1)) * α_hi ^ k / (k.factorial : ℝ)) ≥
        -((r : ℝ) ^ 2 * α_hi ^ (r - 1)) := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range r) :
          -((r : ℝ) * α_hi ^ (r - 1)) ≤
            (2 * (k : ℝ) - (((r + 1 : ℕ) : ℝ) - 1)) * α_hi ^ k / (k.factorial : ℝ) := by
        have hkr : k ≤ r - 1 := by have := Finset.mem_range.mp hk; omega
        have hpow : α_hi ^ k ≤ α_hi ^ (r - 1) := pow_le_pow_right₀ hα_hi_ge1 hkr
        have hkf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hdiv : α_hi ^ k / (k.factorial : ℝ) ≤ α_hi ^ (r - 1) := by
          calc α_hi ^ k / (k.factorial : ℝ) ≤ α_hi ^ k / 1 :=
                div_le_div_of_nonneg_left (pow_nonneg hα_hi_pos.le k) zero_lt_one hkf
            _ = α_hi ^ k := div_one _
            _ ≤ α_hi ^ (r - 1) := hpow
        have hcoeff : -(r : ℝ) ≤ 2 * (k : ℝ) - (((r + 1 : ℕ) : ℝ) - 1) := by
          push_cast; linarith [show (0 : ℝ) ≤ k by positivity]
        have h1 : -(r : ℝ) * (α_hi ^ k / (k.factorial : ℝ)) ≤
            (2 * (k : ℝ) - (((r + 1 : ℕ) : ℝ) - 1)) * (α_hi ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (div_nonneg (pow_nonneg hα_hi_pos.le k) (Nat.cast_nonneg _))
        have h2 : -((r : ℝ) * α_hi ^ (r - 1)) ≤ -(r : ℝ) * (α_hi ^ k / (k.factorial : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ r by positivity)
          linarith
        calc -((r : ℝ) * α_hi ^ (r - 1)) ≤ -(r : ℝ) * (α_hi ^ k / (k.factorial : ℝ)) := h2
          _ ≤ (2 * (k : ℝ) - (((r + 1 : ℕ) : ℝ) - 1)) * (α_hi ^ k / (k.factorial : ℝ)) := h1
          _ = (2 * (k : ℝ) - (((r + 1 : ℕ) : ℝ) - 1)) * α_hi ^ k / (k.factorial : ℝ) := by ring
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      linarith
    have hdom : (r : ℝ) ^ 2 * α_hi ^ (r - 1) < (r : ℝ) * α_hi ^ r / (r.factorial : ℝ) := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hpow_split : α_hi ^ r = α_hi * α_hi ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [hpow_split, lt_div_iff₀ hrf_pos]
      have hlt_α : (r : ℝ) * (r.factorial : ℝ) < α_hi := by
        dsimp only [α_hi]
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast; nlinarith
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_α hr_pos) (pow_pos hα_hi_pos (r - 1))
      linarith
    linarith
  have hmean_hi : ((n : ℝ) - 1) / 2 < truncExpMean n α_hi := by
    rw [optParamPoly_eq_mean_sub hn α_hi hα_hi_pos.le] at hpoly_hi
    have hSpos := truncExp_pos (n - 1) hα_hi_pos.le
    nlinarith
  have hcont : ContinuousOn (truncExpMean n) (Set.Icc 0 α_hi) := by
    unfold truncExpMean
    refine ContinuousOn.div ?_ (continuous_truncExp (n - 1)).continuousOn
      (fun x hx => (truncExp_pos (n - 1) hx.1).ne')
    exact continuousOn_finset_sum _ fun k _ => by fun_prop
  have htarget_mem : ((n : ℝ) - 1) / 2 ∈ Set.Icc (truncExpMean n 0) (truncExpMean n α_hi) := by
    rw [h0]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by linarith, hmean_hi.le⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hα_hi_pos.le hcont htarget_mem
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_mem.1 fun hzero => ?_
    rw [← hzero, h0] at hα_eq
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨α, ⟨hα_pos, ?_⟩, ?_⟩
  · rw [optParamPoly_eq_mean_sub hn α hα_pos.le, hα_eq, sub_self, mul_zero]
  · intro β ⟨hβ_pos, hβ_poly⟩
    rw [optParamPoly_eq_mean_sub hn β hβ_pos.le] at hβ_poly
    have hSpos := truncExp_pos (n - 1) hβ_pos.le
    have hβ_eq : truncExpMean n β = ((n : ℝ) - 1) / 2 := by nlinarith
    exact hmono.injOn hβ_pos.le hα_pos.le (hβ_eq.trans hα_eq.symm)

/-- The unique root `α^* > 0` of `optParamPoly n` is the **strict global minimizer**
    of `truncExpBound n` on `(0, ∞)`. -/
theorem optimal_truncExp_param_global_min {n : ℕ} (hn : 2 ≤ n) {αstar : ℝ}
    (hαstar_pos : 0 < αstar) (hroot : optParamPoly n αstar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hne : α ≠ αstar) :
    truncExpBound n αstar < truncExpBound n α := by
  have hSstar := truncExp_pos (n - 1) hαstar_pos.le
  have hmean_star : truncExpMean n αstar = ((n : ℝ) - 1) / 2 := by
    rw [optParamPoly_eq_mean_sub hn αstar hαstar_pos.le] at hroot
    nlinarith
  let φ : ℝ → ℝ := fun t => Real.log (truncExpBound n t)
  have hφ_eq (t : ℝ) (ht : 0 < t) :
      φ t = Real.log (factorialProd n) + (n : ℝ) * Real.log (truncExp (n - 1) t) -
        (pairCount n : ℝ) * Real.log t := by
    dsimp only [φ, truncExpBound]
    have hP := factorialProd_pos n
    have hS := truncExp_pos (n - 1) ht.le
    rw [Real.log_div (mul_pos hP (pow_pos hS n)).ne' (pow_pos ht _).ne',
      Real.log_mul hP.ne' (pow_pos hS n).ne', Real.log_pow, Real.log_pow]
  have hφ_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt φ (((n : ℝ) / t) * (truncExpMean n t - ((n : ℝ) - 1) / 2)) t := by
    have h1 := hasDerivAt_const t (Real.log (factorialProd n))
    have hS := hasDerivAt_truncExp (n - 2) t
    rw [show n - 2 + 1 = n - 1 by omega] at hS
    have h2 := (hS.log (truncExp_pos (n - 1) ht.le).ne').const_mul (n : ℝ)
    have h3 := (Real.hasDerivAt_log ht.ne').const_mul (pairCount n : ℝ)
    have hcomb := (h1.add h2).sub h3
    have heq_nhds : (fun u => Real.log (factorialProd n) + (n : ℝ) * Real.log (truncExp (n - 1) u) -
        (pairCount n : ℝ) * Real.log u) =ᶠ[nhds t] φ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact (hφ_eq u hu).symm
    have hcomb' := hcomb.congr_of_eventuallyEq heq_nhds.symm
    convert hcomb' using 1
    rw [zero_add, truncExpMean_eq_alpha_ratio hn t, pairCount_formula]
    have hSt := truncExp_pos (n - 1) ht.le
    field_simp [ht.ne', hSt.ne']
  have hmono_mean := strictMonoOn_truncExpMean hn
  have hφ_lt : φ αstar < φ α := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn φ (Set.Icc α αstar) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc α αstar)
        · exact fun t ht => (hφ_deriv t (lt_of_lt_of_le hα_pos ht.1)).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have ht_pos : 0 < t := lt_trans hα_pos ht.1
          rw [(hφ_deriv t ht_pos).deriv]
          have hmt : truncExpMean n t < truncExpMean n αstar :=
            hmono_mean ht_pos.le hαstar_pos.le ht.2
          rw [hmean_star] at hmt
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          exact mul_neg_of_pos_of_neg (div_pos hn_pos ht_pos) (by linarith)
      exact hanti (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    · have hmono : StrictMonoOn φ (Set.Icc αstar α) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc αstar α)
        · exact fun t ht => (hφ_deriv t (lt_of_lt_of_le hαstar_pos ht.1)).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have ht_pos : 0 < t := lt_trans hαstar_pos ht.1
          rw [(hφ_deriv t ht_pos).deriv]
          have hmt : truncExpMean n αstar < truncExpMean n t :=
            hmono_mean hαstar_pos.le ht_pos.le ht.1
          rw [hmean_star] at hmt
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          exact mul_pos (div_pos hn_pos ht_pos) (by linarith)
      exact hmono (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
  have hBstar_pos : 0 < truncExpBound n αstar :=
    div_pos (mul_pos (factorialProd_pos n) (pow_pos hSstar n)) (pow_pos hαstar_pos _)
  have hB_pos : 0 < truncExpBound n α :=
    div_pos (mul_pos (factorialProd_pos n) (pow_pos (truncExp_pos (n - 1) hα_pos.le) n)) (pow_pos hα_pos _)
  exact (Real.log_lt_log_iff hBstar_pos hB_pos).mp hφ_lt

/-! ### 4. Global Coulomb–Mordell equivalence and exact finite-`n` bridge bounds -/

/-- 2D logarithmic Coulomb Hamiltonian `H_n(x) = -∑_{i≠j} log |x_i - x_j| + (n/2) ∑_i |x_i|^2`
    `= -log Δ_n(x) + (n/2) Q(x)` (`studies/asymptotics/README.md` §1). -/
def coulombEnergy {n : ℕ} (x : Configuration n) : ℝ :=
  -Real.log (distanceProduct x) + ((n : ℝ) / 2) * mass x

/-- Exact normalization bridge constant `A_n = N_n * (1 - log(1 - 1/n))` (`studies/asymptotics/README.md` §1). -/
def bridgeConst (n : ℕ) : ℝ :=
  (pairCount n : ℝ) * (1 - Real.log (1 - 1 / (n : ℝ)))

/-- **Global Coulomb–Mordell Lower Bound**: for EVERY `n ≥ 2` and EVERY collision-free
    configuration `x` with `mass x > 0`, `H_n(x) ≥ A_n - log M_n`. -/
theorem coulomb_mordell_lower {n : ℕ} (hn : 2 ≤ n) {x : Configuration n}
    (hinj : Function.Injective x) (hmass : 0 < mass x) :
    bridgeConst n - Real.log (mordellMax n) ≤ coulombEnergy x := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let s : ℝ := Real.sqrt (mass x / (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hmass hn_pos)
  have hs_sq : s ^ 2 = mass x / (n : ℝ) := Real.sq_sqrt (div_nonneg hmass.le hn_pos.le)
  let z : Configuration n := scale (((1 / s : ℝ) : ℂ)) x
  have hz_mass : mass z = (n : ℝ) := by
    rw [mass_scale, Complex.normSq_ofReal, ← sq, one_div, inv_pow, hs_sq]
    field_simp [hn_pos.ne', hmass.ne']
  have hx_eq : x = scale ((s : ℝ) : ℂ) z := by
    ext i; simp only [z, scale, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hs_pos.ne',
      Complex.ofReal_one, one_mul]
  have hx_prod : distanceProduct x = (s ^ 2) ^ pairCount n * distanceProduct z := by
    conv_lhs => rw [hx_eq]
    rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq]
  have hz_pos : 0 < distanceProduct z := by
    have hz_inj : Function.Injective z := fun i j h => hinj (by
      have := congrArg (((s : ℝ) : ℂ) * ·) h
      simp only [z, scale, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hs_pos.ne',
        Complex.ofReal_one, one_mul] at this
      exact this)
    exact distanceProduct_pos hz_inj
  have hle_M : distanceProduct z ≤ mordellMax n := distanceProduct_le_mordellMax hz_mass
  have hlog_z : Real.log (distanceProduct z) ≤ Real.log (mordellMax n) :=
    Real.log_le_log hz_pos hle_M
  have hlog_x : Real.log (distanceProduct x) =
      (pairCount n : ℝ) * Real.log (s ^ 2) + Real.log (distanceProduct z) := by
    rw [hx_prod, Real.log_mul (pow_pos (sq_pos_of_pos hs_pos) _).ne' hz_pos.ne', Real.log_pow]
  -- Reduce to N_n * (u - 1 - log u) ≥ 0 for u = mass x / (n - 1) > 0
  let u : ℝ := mass x / ((n : ℝ) - 1)
  have hu_pos : 0 < u := div_pos hmass hn1_pos
  have hlog_u := Real.log_le_sub_one_of_pos hu_pos
  have hlog_u_eq : Real.log u = Real.log (s ^ 2) - Real.log (1 - 1 / (n : ℝ)) := by
    have hquot : u = s ^ 2 / (1 - 1 / (n : ℝ)) := by
      dsimp only [u]; rw [hs_sq]
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [hquot, Real.log_div (sq_pos_of_pos hs_pos).ne' (by
      have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [this]; exact (div_pos hn1_pos hn_pos).ne')]
  have hNn_nn : (0 : ℝ) ≤ (pairCount n : ℝ) := Nat.cast_nonneg _
  have hmass_u : ((n : ℝ) / 2) * mass x = (pairCount n : ℝ) * u := by
    rw [pairCount_formula]; dsimp only [u]
    field_simp [hn1_pos.ne']
  unfold coulombEnergy bridgeConst
  rw [hlog_x, hmass_u]
  have h1 : (pairCount n : ℝ) * (u - 1 - Real.log u) ≥ 0 :=
    mul_nonneg hNn_nn (by linarith)
  rw [hlog_u_eq] at h1
  linarith

/-- Any collision-free configuration achieving the global Coulomb energy minimum
    `A_n - log M_n` MUST have total second moment `mass x = n - 1`. -/
theorem coulomb_minimizer_mass_eq {n : ℕ} (hn : 2 ≤ n) {x : Configuration n}
    (hinj : Function.Injective x) (hmass : 0 < mass x)
    (heq : coulombEnergy x = bridgeConst n - Real.log (mordellMax n)) :
    mass x = (n : ℝ) - 1 := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  by_contra hne
  let s : ℝ := Real.sqrt (mass x / (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hmass hn_pos)
  have hs_sq : s ^ 2 = mass x / (n : ℝ) := Real.sq_sqrt (div_nonneg hmass.le hn_pos.le)
  let z : Configuration n := scale (((1 / s : ℝ) : ℂ)) x
  have hz_mass : mass z = (n : ℝ) := by
    rw [mass_scale, Complex.normSq_ofReal, ← sq, one_div, inv_pow, hs_sq]
    field_simp [hn_pos.ne', hmass.ne']
  have hx_eq : x = scale ((s : ℝ) : ℂ) z := by
    ext i; simp only [z, scale, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hs_pos.ne',
      Complex.ofReal_one, one_mul]
  have hx_prod : distanceProduct x = (s ^ 2) ^ pairCount n * distanceProduct z := by
    conv_lhs => rw [hx_eq]
    rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq]
  have hz_pos : 0 < distanceProduct z := by
    have hz_inj : Function.Injective z := fun i j h => hinj (by
      have := congrArg (((s : ℝ) : ℂ) * ·) h
      simp only [z, scale, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hs_pos.ne',
        Complex.ofReal_one, one_mul] at this
      exact this)
    exact distanceProduct_pos hz_inj
  have hlog_z : Real.log (distanceProduct z) ≤ Real.log (mordellMax n) :=
    Real.log_le_log hz_pos (distanceProduct_le_mordellMax hz_mass)
  have hlog_x : Real.log (distanceProduct x) =
      (pairCount n : ℝ) * Real.log (s ^ 2) + Real.log (distanceProduct z) := by
    rw [hx_prod, Real.log_mul (pow_pos (sq_pos_of_pos hs_pos) _).ne' hz_pos.ne', Real.log_pow]
  let u : ℝ := mass x / ((n : ℝ) - 1)
  have hu_pos : 0 < u := div_pos hmass hn1_pos
  have hu_ne1 : u ≠ 1 := fun h => hne ((div_eq_one_iff_eq hn1_pos.ne').mp h)
  have hlog_u := Real.log_lt_sub_one_of_pos hu_pos hu_ne1
  have hlog_u_eq : Real.log u = Real.log (s ^ 2) - Real.log (1 - 1 / (n : ℝ)) := by
    have hquot : u = s ^ 2 / (1 - 1 / (n : ℝ)) := by
      dsimp only [u]; rw [hs_sq]; field_simp [hn_pos.ne', hn1_pos.ne']
    rw [hquot, Real.log_div (sq_pos_of_pos hs_pos).ne' (by
      have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [this]; exact (div_pos hn1_pos hn_pos).ne')]
  have hNn_pos : (0 : ℝ) < (pairCount n : ℝ) := by rw [pairCount_formula]; nlinarith
  have hmass_u : ((n : ℝ) / 2) * mass x = (pairCount n : ℝ) * u := by
    rw [pairCount_formula]; dsimp only [u]; field_simp [hn1_pos.ne']
  unfold coulombEnergy bridgeConst at heq
  rw [hlog_x, hmass_u] at heq
  have hstrict : 0 < (pairCount n : ℝ) * (u - 1 - Real.log u) := mul_pos hNn_pos (by linarith)
  rw [hlog_u_eq] at hstrict
  linarith

/-- **Attainment of the Global Coulomb–Mordell Minimum**: for EVERY `n ≥ 2`, there exists
    a collision-free configuration `x` with `mass x = n - 1` attaining
    `coulombEnergy x = A_n - log M_n`. -/
theorem coulomb_mordell_attained {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Configuration n, Function.Injective x ∧ mass x = (n : ℝ) - 1 ∧
      coulombEnergy x = bridgeConst n - Real.log (mordellMax n) := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨z, hz⟩ := exists_maximizer_at_mass (by omega : 0 < n) (Nat.cast_nonneg n)
  have hzinj := injective_of_maximizer (by omega : 1 < n) hn_pos hz
  let s : ℝ := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hn1_pos hn_pos)
  have hs_sq : s ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := Real.sq_sqrt (div_nonneg hn1_pos.le hn_pos.le)
  let x : Configuration n := scale ((s : ℝ) : ℂ) z
  have hx_inj : Function.Injective x := fun i j h => hzinj (mul_left_cancel₀ (by exact_mod_cast hs_pos.ne') h)
  have hx_mass : mass x = (n : ℝ) - 1 := by
    rw [mass_scale, Complex.normSq_ofReal, ← sq, hs_sq, hz.1]
    field_simp [hn_pos.ne']
  have hx_prod : distanceProduct x = (s ^ 2) ^ pairCount n * mordellMax n := by
    rw [distanceProduct_scale, Complex.normSq_ofReal, ← sq, mordellMax_eq hz]
  have hMn_pos := mordellMax_pos (by omega : 1 < n)
  refine ⟨x, hx_inj, hx_mass, ?_⟩
  unfold coulombEnergy bridgeConst
  rw [hx_prod, hx_mass, Real.log_mul (pow_pos (sq_pos_of_pos hs_pos) _).ne' hMn_pos.ne', Real.log_pow, hs_sq]
  have hsub : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  rw [hsub, pairCount_formula]
  ring

/-- **Exact Finite-`n` Coulomb–Mordell Bridge Bounds** (`studies/asymptotics/README.md` §1):
    For EVERY `n ≥ 2`,
    `-1/4 - 1/(12(n - 1)) ≤ A_n - n^2 / 2 ≤ -1/4 - 1/(12 n)`. -/
theorem bridgeConst_bounds {n : ℕ} (hn : 2 ≤ n) :
    -(1 / 4 : ℝ) - 1 / (12 * ((n : ℝ) - 1)) ≤ bridgeConst n - (n : ℝ) ^ 2 / 2 ∧
    bridgeConst n - (n : ℝ) ^ 2 / 2 ≤ -(1 / 4 : ℝ) - 1 / (12 * (n : ℝ)) := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let t : ℝ := 1 / (n : ℝ)
  have ht_pos : 0 < t := div_pos zero_lt_one hn_pos
  have ht_le : t ≤ 1 / 2 := by dsimp only [t]; rw [div_le_div_iff₀ hn_pos two_pos]; linarith
  have ht_lt1 : t < 1 := by linarith
  have hAn_eq : bridgeConst n - (n : ℝ) ^ 2 / 2 =
      ((n : ℝ) ^ 2 / 2) * ((1 - t) * (1 - Real.log (1 - t)) - 1) := by
    unfold bridgeConst; rw [pairCount_formula]; dsimp only [t]
    field_simp [hn_pos.ne']
  -- Helper derivative of u(s) = (1 - s)(1 - log(1 - s)) is log(1 - s)
  have hderiv_core (s : ℝ) (hs : s < 1) :
      HasDerivAt (fun x : ℝ => (1 - x) * (1 - Real.log (1 - x))) (Real.log (1 - s)) s := by
    have h1s : 1 - s ≠ 0 := by linarith
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := by
      have h := hsub.log h1s
      simpa [div_eq_mul_inv] using h
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.log (1 - x)) (1 / (1 - s)) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub hlog using 1; ring
    convert hsub.mul h2 using 1
    field_simp [h1s]; ring
  constructor
  · -- Lower bound: 1 - t^2/2 - t^3/(6(1 - t)) ≤ (1 - t)(1 - log(1 - t))
    let h1 : ℝ → ℝ := fun s =>
      Real.log (1 - s) + s + s ^ 2 * (3 - 2 * s) / (6 * (1 - s) ^ 2)
    let h : ℝ → ℝ := fun s =>
      (1 - s) * (1 - Real.log (1 - s)) - (1 - s ^ 2 / 2 - s ^ 3 / (6 * (1 - s)))
    have hd_h1 (s : ℝ) (hs : s < 1) :
        HasDerivAt h1 (s ^ 2 * (3 - 2 * s) / (3 * (1 - s) ^ 3)) s := by
      have h1s : 1 - s ≠ 0 := by linarith
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      have ha := (hsub.log h1s).add (hasDerivAt_id s)
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2 * (3 - 2 * x)) (6 * s - 6 * s ^ 2) s := by
        have hp1 := (hasDerivAt_id s).pow 2
        have hp2 := (hasDerivAt_const s (3 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)
        convert hp1.mul hp2 using 1
        simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
      have hden : HasDerivAt (fun x : ℝ => 6 * (1 - x) ^ 2) (-12 * (1 - s)) s := by
        convert (hsub.pow 2).const_mul 6 using 1; simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
      have hb := hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1s))
      convert ha.add hb using 1
      field_simp [h1s]; ring
    have hh1_nn (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 0 ≤ h1 s := by
      have hmono : MonotoneOn h1 (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun u hu => (hd_h1 u (lt_of_le_of_lt hu.2 ht_lt1)).continuousAt.continuousWithinAt
        · intro u hu; rw [interior_Icc] at hu
          exact (hd_h1 u (lt_trans hu.2 ht_lt1)).differentiableAt.differentiableWithinAt
        · intro u hu; rw [interior_Icc] at hu
          rw [(hd_h1 u (lt_trans hu.2 ht_lt1)).deriv]
          have h1u : 0 < 1 - u := by linarith [hu.2]
          have h3u : 0 ≤ 3 - 2 * u := by linarith [hu.2]
          exact div_nonneg (mul_nonneg (sq_nonneg u) h3u) (mul_nonneg (by norm_num) (pow_nonneg h1u.le 3))
      have h0 : h1 0 = 0 := by simp [h1]
      rw [← h0]
      exact hmono (Set.left_mem_Icc.mpr ht_pos.le) hs hs.1
    have hd_h (s : ℝ) (hs : s < 1) : HasDerivAt h (h1 s) s := by
      have h1s : 1 - s ≠ 0 := by linarith
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      have ha := hderiv_core s hs
      have hb1 := (hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).pow 2).div_const 2)
      have hq := ((hasDerivAt_id s).pow 3).div (hsub.const_mul 6) (mul_ne_zero (by norm_num) h1s)
      have hb := hb1.sub hq
      convert ha.sub hb using 1
      dsimp only [h1]
      simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [h1s]; ring
    have hh_mono : MonotoneOn h (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hd_h u (lt_of_le_of_lt hu.2 ht_lt1)).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hd_h u (lt_trans hu.2 ht_lt1)).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hd_h u (lt_trans hu.2 ht_lt1)).deriv]
        exact hh1_nn u (Set.Ioo_subset_Icc_self hu)
    have hh0 : h 0 = 0 := by simp [h]
    have hht : 0 ≤ h t := by
      rw [← hh0]; exact hh_mono (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le) ht_pos.le
    dsimp only [h] at hht
    rw [hAn_eq]
    have hmul : ((n : ℝ) ^ 2 / 2) * (-t ^ 2 / 2 - t ^ 3 / (6 * (1 - t))) ≤
        ((n : ℝ) ^ 2 / 2) * ((1 - t) * (1 - Real.log (1 - t)) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : ((n : ℝ) ^ 2 / 2) * (-t ^ 2 / 2 - t ^ 3 / (6 * (1 - t))) =
        -(1 / 4 : ℝ) - 1 / (12 * ((n : ℝ) - 1)) := by
      dsimp only [t]
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    linarith
  · -- Upper bound: (1 - t)(1 - log(1 - t)) ≤ 1 - t^2/2 - t^3/6
    let g1 : ℝ → ℝ := fun s => -Real.log (1 - s) - s - s ^ 2 / 2
    let g : ℝ → ℝ := fun s => (1 - s ^ 2 / 2 - s ^ 3 / 6) - (1 - s) * (1 - Real.log (1 - s))
    have hd_g1 (s : ℝ) (hs : s < 1) : HasDerivAt g1 (s ^ 2 / (1 - s)) s := by
      have h1s : 1 - s ≠ 0 := by linarith
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      have ha := (hsub.log h1s).neg
      have hb := ha.sub (hasDerivAt_id s)
      have hc := hb.sub (((hasDerivAt_id s).pow 2).div_const 2)
      convert hc using 1
      simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [h1s]; ring
    have hg1_nn (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 0 ≤ g1 s := by
      have hmono : MonotoneOn g1 (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun u hu => (hd_g1 u (lt_of_le_of_lt hu.2 ht_lt1)).continuousAt.continuousWithinAt
        · intro u hu; rw [interior_Icc] at hu
          exact (hd_g1 u (lt_trans hu.2 ht_lt1)).differentiableAt.differentiableWithinAt
        · intro u hu; rw [interior_Icc] at hu
          rw [(hd_g1 u (lt_trans hu.2 ht_lt1)).deriv]
          exact div_nonneg (sq_nonneg u) (by linarith [hu.2])
      have h0 : g1 0 = 0 := by simp [g1]
      rw [← h0]
      exact hmono (Set.left_mem_Icc.mpr ht_pos.le) hs hs.1
    have hd_g (s : ℝ) (hs : s < 1) : HasDerivAt g (g1 s) s := by
      have ha := ((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).pow 2).div_const 2)).sub
        (((hasDerivAt_id s).pow 3).div_const 6)
      convert ha.sub (hderiv_core s hs) using 1
      dsimp only [g1]
      simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hd_g u (lt_of_le_of_lt hu.2 ht_lt1)).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hd_g u (lt_trans hu.2 ht_lt1)).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hd_g u (lt_trans hu.2 ht_lt1)).deriv]
        exact hg1_nn u (Set.Ioo_subset_Icc_self hu)
    have hg0 : g 0 = 0 := by simp [g]
    have hgt : 0 ≤ g t := by
      rw [← hg0]; exact hg_mono (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le) ht_pos.le
    dsimp only [g] at hgt
    rw [hAn_eq]
    have hmul : ((n : ℝ) ^ 2 / 2) * ((1 - t) * (1 - Real.log (1 - t)) - 1) ≤
        ((n : ℝ) ^ 2 / 2) * (-t ^ 2 / 2 - t ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : ((n : ℝ) ^ 2 / 2) * (-t ^ 2 / 2 - t ^ 3 / 6) =
        -(1 / 4 : ℝ) - 1 / (12 * (n : ℝ)) := by
      dsimp only [t]
      field_simp [hn_pos.ne']; ring
    linarith

end GeneralNBounds
end Mordell
