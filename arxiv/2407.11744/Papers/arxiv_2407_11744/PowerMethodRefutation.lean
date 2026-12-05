module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_11744.BlockEncoding
public import Papers.arxiv_2407_11744.PowerMethod
public import Papers.arxiv_2407_11744.QSP
public import Papers.arxiv_2407_11744.QSVT
public import Papers.arxiv_2407_11744.SparseBlockEncoding

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Section 2 Case-2 Refutations: QSVT Boosting Obstruction & Theorem 1 (`thm: main`)

This module proves, unconditionally under standard Lean axioms, that the QSVT singular-value
boosting step (`main.tex:236-269`) and Theorem 1 (`thm: main`, `main.tex:283-287`) of
arXiv:2407.11744 are **false** under all standing hypotheses of Section 2 (`main.tex:109-114`):

1. **Standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`)**: explicit `n = 4`,
   `s = 1`, `κ = 2`, `k = 2` witness satisfying all standing hypotheses of Section 2.
2. **Non-Hermiticity of `ρ̃_k` (`rhoKTilde_not_isHermitian`)**: explicit `n = 2`, `s = 1`,
   `κ = 2` witness showing `ρ̃_k = ζ_k |x_k⟩⟨x₀|` is non-Hermitian, so `lemma: qsvt` (Hermitian
   Theorem 56) does not apply.
3. **Exact QSVT rank-1 obstruction (`refute_qsvt_rankOne_boosting`,
   `refute_qsvt_arbitrary_parity_boosting`)**: for any rank-1 contraction `M = ζ |u⟩⟨v|` (`‖u‖ = 1`,
   `‖v‖ = 1`, `‖ζ‖ ≤ 1`), exact even-degree QSVT maps `|v⟩` to a multiple of `|v⟩` (returning
   `|x₀⟩`, never `|x_k⟩`), while exact odd-degree QSVT of degree `d` satisfies
   `‖V_odd |v⟩‖ ≤ 2 d ‖ζ‖`. Hence degree `d = O(log(1/ε))` cannot boost exponentially small
   `‖ζ_k‖` to `Ω(1)` (`main.tex:242, 266-268`).
4. **Unconditional query-complexity refutation of Theorem 1 (`refute_thm_main`)**: on the
   1-sparse (`s = 1`), `κ = 2` diagonal Hermitian family `A_x = (1/2) I_n + (1/2) diag(x)`
   (`x : Fin n → Bool`) with uniform `|x₀⟩` and `k = ⌈log₂ n⌉ + 1`, the Rayleigh quotient
   `⟨x_k | A_x | x_k⟩` equals `1/2` for `x = 0^n` and is `≥ 5/6` for every `x = marked z`.
   By the BBBV lower bound (`Cslib.Quantum.sum_sq_norm_run_sub_le`), any `T`-query quantum
   algorithm estimating `⟨x_k | A_x | x_k⟩` within `ε = 1/8` with probability `≥ 2/3` satisfies
   `T ≥ √n / 12`, contradicting Theorem 1's claimed
   `O((s/ε) · k · (log n + log^{2.5}(sk/ε)) · log(1/ε))` complexity for every constant `C > 0`.
-/

public section

namespace Papers.arxiv_2407_11744

open Matrix Finset Cslib.Quantum
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

/-! ### Diagonal Search Family (`s = 1`, `κ = 2`, Hermitian, Spectrum `[1/2, 1]`) -/

/-- `1`-sparse diagonal Hermitian matrix family `A_x = (1/2) I_n + (1/2) diag(x)` for a Boolean
oracle `x : Fin n → Bool`. Every entry lies in `{0, 1/2, 1}` and every eigenvalue lies in
`{1/2, 1} ⊆ [1/2, 1]` (`κ = 2`). -/
noncomputable def diagSearchMatrix {n : ℕ} (x : Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ if x i then (1 : ℂ) else (1 / 2 : ℂ)

theorem diagSearchMatrix_isHermitian {n : ℕ} (x : Fin n → Bool) :
    (diagSearchMatrix x).IsHermitian := by
  ext i j
  simp only [diagSearchMatrix, conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    by_cases hx : x j <;> simp [hx]
  · simp [hij, Ne.symm hij]

/-- Explicit `1`-sparse matrix access (`s = 1`) for `diagSearchMatrix x`. Each row/column index
oracle is the identity and each matrix entry `(i, i)` requires a single query to `x i`. -/
noncomputable def diagSearchSparseAccess {n : ℕ} (x : Fin n → Bool) :
    SparseMatrixAccess n 1 (diagSearchMatrix x) where
  rowIdx := fun i _ ↦ i
  colIdx := fun j _ ↦ j
  rowIdx_inj := fun _ a b _ ↦ Subsingleton.elim a b
  colIdx_inj := fun _ a b _ ↦ Subsingleton.elim a b
  row_support := fun i j hne ↦ by
    refine ⟨0, ?_⟩
    by_contra hij
    exact hne (by simp [diagSearchMatrix, hij])
  col_support := fun i j hne ↦ by
    refine ⟨0, ?_⟩
    by_contra hij
    exact hne (by simp [diagSearchMatrix, Ne.symm hij])
  entry_norm_le_one := fun i j ↦ by
    simp only [diagSearchMatrix, Matrix.diagonal_apply]
    split_ifs <;> norm_num

/-- Every eigenvalue of `diagSearchMatrix x` lies in `[1/2, 1]` (`κ = 2`). -/
theorem diagSearchMatrix_spectrum {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    1 / (2 : ℝ) ≤ (diagSearchMatrix_isHermitian x).eigenvalues i ∧
      (diagSearchMatrix_isHermitian x).eigenvalues i ≤ 1 := by
  set hA := diagSearchMatrix_isHermitian x
  set v : EuclideanSpace ℂ (Fin n) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_sq : ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hv_norm, one_pow]
  have hAv : toEuclideanCLM (𝕜 := ℂ) (diagSearchMatrix x) v = (hA.eigenvalues i : ℂ) • v := by
    ext j
    have h := congrFun (hA.mulVec_eigenvectorBasis i) j
    simpa [v, Matrix.ofLp_toEuclideanCLM, Complex.real_smul] using h
  have hray : inner ℂ v (toEuclideanCLM (𝕜 := ℂ) (diagSearchMatrix x) v) =
      (hA.eigenvalues i : ℂ) := by
    rw [hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hre : hA.eigenvalues i =
      ∑ j : Fin n, (if x j then (1 : ℝ) else 1 / 2) * ‖v.ofLp j‖ ^ 2 := by
    have h1 := congrArg Complex.re hray
    rw [Complex.ofReal_re] at h1
    rw [← h1, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.ofLp_toEuclideanCLM, diagSearchMatrix, mulVec_diagonal, RCLike.inner_apply]
    have hcs : ((starRingEnd ℂ) (v.ofLp j)) * v.ofLp j = ((‖v.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    by_cases hx : x j
    · simp only [hx, ↓reduceIte, one_mul]
      rw [mul_comm, hcs, Complex.ofReal_re]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have heq : (1 / 2 : ℂ) * v.ofLp j * (starRingEnd ℂ) (v.ofLp j) =
          (((1 / 2 : ℝ) * ‖v.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, mul_comm (v.ofLp j), hcs]; push_cast; rfl
      rw [heq, Complex.ofReal_re]
  rw [hre]
  constructor
  · calc (1 / 2 : ℝ) = ∑ j : Fin n, (1 / 2 : ℝ) * ‖v.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum, hv_sq, mul_one]
      _ ≤ ∑ j : Fin n, (if x j then (1 : ℝ) else 1 / 2) * ‖v.ofLp j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          split_ifs <;> norm_num
  · calc ∑ j : Fin n, (if x j then (1 : ℝ) else 1 / 2) * ‖v.ofLp j‖ ^ 2
        ≤ ∑ j : Fin n, (1 : ℝ) * ‖v.ofLp j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          split_ifs <;> norm_num
      _ = 1 := by simp [hv_sq]

/-- Uniform initial quantum state `|x₀⟩ = (1 / √n) ∑_i |i⟩` on `Fin n`. -/
noncomputable def uniformState (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ))

theorem norm_uniformState {n : ℕ} (hn : 0 < n) : ‖uniformState n‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖uniformState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hn_pos)
  nlinarith [norm_nonneg (uniformState n)]

theorem diagSearchMatrix_pow {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    (diagSearchMatrix x) ^ k =
      Matrix.diagonal fun i ↦ if x i then (1 : ℂ) else ((1 / 2 : ℂ) ^ k) := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | succ k ih =>
    rw [pow_succ, ih, diagSearchMatrix, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hx : x i <;> simp [hx, pow_succ]

/-- Exact Rayleigh quotient of `diagSearchMatrix (fun _ ↦ false)` equals `1 / 2`. -/
theorem rayleighQuotient_diagSearch_zero {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (rayleighQuotient (diagSearchMatrix (fun _ ↦ false))
      (powerState (diagSearchMatrix (fun _ ↦ false)) k (uniformState n))).re = 1 / 2 := by
  have hA := diagSearchMatrix_isHermitian (n := n) (fun _ ↦ false)
  have hspec := diagSearchMatrix_spectrum (n := n) (fun _ ↦ false)
  have hpos : 0 < ‖powerVec (diagSearchMatrix (fun _ ↦ false)) k (uniformState n)‖ :=
    norm_powerVec_pos hA (by norm_num : (0 : ℝ) < 2)
      (fun i ↦ by rw [abs_of_pos (by linarith [(hspec i).1])]; exact (hspec i).1)
      (norm_uniformState hn) k
  have hunit : ‖powerState (diagSearchMatrix (fun _ ↦ false)) k (uniformState n)‖ = 1 :=
    norm_powerState_eq_one (norm_pos_iff.mp hpos)
  have hscalar : diagSearchMatrix (n := n) (fun _ ↦ false) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [diagSearchMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  rw [rayleighQuotient_eq_inner]
  set v := powerState (diagSearchMatrix (fun _ ↦ false)) k (uniformState n)
  have hv_act : toEuclideanCLM (𝕜 := ℂ) (diagSearchMatrix (fun _ ↦ false)) v = (1 / 2 : ℂ) • v := by
    ext i
    simp [hscalar]
  rw [hv_act, inner_smul_right, inner_self_eq_norm_sq_to_K, hunit]
  simp

/-- Exact Rayleigh quotient lower bound for `diagSearchMatrix (marked z)`: whenever `2 * n ≤ 4 ^ k`,
the `k`-th power-method estimate satisfies `⟨x_k | A_z | x_k⟩ ≥ 5 / 6`. -/
theorem rayleighQuotient_diagSearch_marked_ge {n : ℕ} (hn : 0 < n) (z : Fin n)
    {k : ℕ} (hk : 2 * n ≤ 4 ^ k) :
    (5 / 6 : ℝ) ≤
      (rayleighQuotient (diagSearchMatrix (marked z))
        (powerState (diagSearchMatrix (marked z)) k (uniformState n))).re := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA := diagSearchMatrix_isHermitian (marked z)
  have hspec := diagSearchMatrix_spectrum (marked z)
  set xk := powerVec (diagSearchMatrix (marked z)) k (uniformState n)
  have hxk_pos : 0 < ‖xk‖ :=
    norm_powerVec_pos hA (by norm_num : (0 : ℝ) < 2)
      (fun i ↦ by rw [abs_of_pos (by linarith [(hspec i).1])]; exact (hspec i).1)
      (norm_uniformState hn) k
  have hxk_entry : ∀ i : Fin n,
      xk.ofLp i = if i = z then ((Real.sqrt (n : ℝ))⁻¹ : ℂ)
        else (((1 / 2 : ℝ) ^ k * (Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) := by
    intro i
    rw [show xk.ofLp i = ((diagSearchMatrix (marked z) ^ k) *ᵥ (uniformState n).ofLp) i from
      powerVec_apply _ _ _ i]
    rw [diagSearchMatrix_pow, mulVec_diagonal]
    simp only [uniformState, marked, decide_eq_true_eq, WithLp.ofLp_toLp]
    by_cases hiz : i = z
    · simp [hiz]
    · simp [hiz]
  set r : ℝ := ((n - 1 : ℕ) : ℝ) / (4 : ℝ) ^ k
  have hnorm_sq : ‖xk‖ ^ 2 = (1 + r) / (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖xk.ofLp i‖ ^ 2 =
        (1 / (n : ℝ)) + ((n - 1 : ℕ) : ℝ) * (1 / ((4 : ℝ) ^ k * (n : ℝ))) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖xk.ofLp i‖ ^ 2)
        (Finset.mem_univ z)
      rw [← hsplit]
      have hz_term : ‖xk.ofLp z‖ ^ 2 = 1 / (n : ℝ) := by
        rw [hxk_entry z]; simp [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
      have hrest : ∑ i ∈ Finset.univ.erase z, ‖xk.ofLp i‖ ^ 2 =
          ((n - 1 : ℕ) : ℝ) * (1 / ((4 : ℝ) ^ k * (n : ℝ))) := by
        have hconst : ∀ i ∈ Finset.univ.erase z,
            ‖xk.ofLp i‖ ^ 2 = 1 / ((4 : ℝ) ^ k * (n : ℝ)) := by
          intro i hi
          have hne : i ≠ z := (Finset.mem_erase.mp hi).1
          rw [hxk_entry i]
          simp only [hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
            inv_pow, Real.sq_sqrt hn_pos.le, one_div]
          rw [← pow_mul, mul_comm k 2, pow_mul]
          norm_num
          ring
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hz_term, hrest]
    rw [hsum]
    simp only [r]
    field_simp [ne_of_gt hn_pos, pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)]
  have hnum_re : (inner ℂ xk (toEuclideanCLM (𝕜 := ℂ) (diagSearchMatrix (marked z)) xk)).re =
      (1 + r / 2) / (n : ℝ) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    have hterm : ∀ i : Fin n,
        (inner ℂ (xk.ofLp i)
          ((toEuclideanCLM (𝕜 := ℂ) (diagSearchMatrix (marked z)) xk).ofLp i)).re =
        (if i = z then (1 : ℝ) else 1 / 2) * ‖xk.ofLp i‖ ^ 2 := by
      intro i
      rw [Matrix.ofLp_toEuclideanCLM]
      simp only [diagSearchMatrix, mulVec_diagonal, marked, decide_eq_true_eq]
      by_cases hiz : i = z
      · simp only [hiz, ↓reduceIte, one_mul, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      · simp only [hiz, ↓reduceIte]
        rw [show (1 / 2 : ℂ) * xk.ofLp i = (1 / 2 : ℂ) • xk.ofLp i from rfl,
          inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
          Complex.ofReal_re]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ (if i = z then (1 : ℝ) else 1 / 2) * ‖xk.ofLp i‖ ^ 2) (Finset.mem_univ z)
    rw [← hsplit]
    have hz_term : (if z = z then (1 : ℝ) else 1 / 2) * ‖xk.ofLp z‖ ^ 2 = 1 / (n : ℝ) := by
      rw [hxk_entry z]; simp [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
    have hrest : ∑ i ∈ Finset.univ.erase z,
        (if i = z then (1 : ℝ) else 1 / 2) * ‖xk.ofLp i‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) * (1 / (2 * (4 : ℝ) ^ k * (n : ℝ))) := by
      have hconst : ∀ i ∈ Finset.univ.erase z,
          (if i = z then (1 : ℝ) else 1 / 2) * ‖xk.ofLp i‖ ^ 2 =
            1 / (2 * (4 : ℝ) ^ k * (n : ℝ)) := by
        intro i hi
        have hne : i ≠ z := (Finset.mem_erase.mp hi).1
        rw [hxk_entry i]
        simp only [hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          inv_pow, Real.sq_sqrt hn_pos.le, one_div]
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
        ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hz_term, hrest]
    simp only [r]
    field_simp [ne_of_gt hn_pos, pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)]
  have hray_re :
      (rayleighQuotient (diagSearchMatrix (marked z))
        (powerState (diagSearchMatrix (marked z)) k (uniformState n))).re =
      (1 + r / 2) / (1 + r) := by
    rw [rayleighQuotient_eq_inner, powerState_eq_smul]
    change (inner ℂ (((‖xk‖⁻¹ : ℝ) : ℂ) • xk)
      (toEuclideanCLM (𝕜 := ℂ) (diagSearchMatrix (marked z)) (((‖xk‖⁻¹ : ℝ) : ℂ) • xk))).re = _
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, hnum_re, ← sq, inv_pow, hnorm_sq]
    have hr0 : 0 ≤ r := by positivity
    field_simp [ne_of_gt hn_pos, show (1 : ℝ) + r ≠ 0 by linarith]
  rw [hray_re]
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    simp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h4k : (2 : ℝ) * (n : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hk
    linarith
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-! ### Standing-Hypothesis Non-Vacuity & Non-Hermiticity of `ρ̃_k` -/

/-- **Standing-hypothesis non-vacuity witness** for Section 2 (`main.tex:109-114`):
`n = 4, s = 1, κ = 2, k = 2` with `A = diag(1, 1/2, 1/2, 1/2)` and uniform `|x₀⟩` satisfies all
standing hypotheses of Section 2 simultaneously. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (n s k : ℕ) (κ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (x₀ : EuclideanSpace ℂ (Fin n)),
      0 < n ∧ 0 < s ∧ 0 < k ∧ 1 < κ ∧
      Nonempty (SparseMatrixAccess n s A) ∧
      (∀ i, 1 / κ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) ∧
      ‖x₀‖ = 1 ∧
      (5 / 6 : ℝ) ≤ (rayleighQuotient A (powerState A k x₀)).re := by
  refine ⟨4, 1, 2, 2, diagSearchMatrix (marked (0 : Fin 4)),
    diagSearchMatrix_isHermitian (marked (0 : Fin 4)), uniformState 4,
    by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨diagSearchSparseAccess (marked (0 : Fin 4))⟩,
    diagSearchMatrix_spectrum (marked (0 : Fin 4)),
    norm_uniformState (by norm_num),
    rayleighQuotient_diagSearch_marked_ge (by norm_num) 0 (by norm_num)⟩

/-- **Non-Hermiticity of `ρ̃_k`** (`main.tex:177, 236-243`):
for the `2 × 2`, `1`-sparse, `κ = 2` Hermitian matrix `A = diag(1, 1/2)` and uniform unit state
`x₀ = (1/√2, 1/√2)` (satisfying all Section 2 standing hypotheses), the rank-1 operator
`ρ̃₁ = ρ₁ |x₀⟩⟨x₀| = ζ₁ |x₁⟩⟨x₀|` is **not Hermitian**, so `lemma: qsvt` (Theorem 56 for
Hermitian matrices) does not apply to `ρ̃_k`. -/
theorem rhoKTilde_not_isHermitian :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (x₀ : EuclideanSpace ℂ (Fin 2)),
      Nonempty (SparseMatrixAccess 2 1 A) ∧
      (∀ i, 1 / (2 : ℝ) ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) ∧
      ‖x₀‖ = 1 ∧
      ¬(rhoKTilde A 1 1 x₀).IsHermitian := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagSearchMatrix (marked (0 : Fin 2))
  let hA := diagSearchMatrix_isHermitian (marked (0 : Fin 2))
  let x₀ := uniformState 2
  refine ⟨A, hA, x₀, ⟨diagSearchSparseAccess (marked (0 : Fin 2))⟩,
    diagSearchMatrix_spectrum (marked (0 : Fin 2)), norm_uniformState (by norm_num), ?_⟩
  intro hherm
  have h01 := congrFun (congrFun hherm.eq 0) 1
  simp only [conjTranspose_apply] at h01
  -- Compute rhoKTilde A 1 1 x₀ = pureState (A x₀) * pureState x₀ directly
  have hrho : rhoK A 1 1 x₀ = pureState (powerVec A 1 x₀) := by
    rw [powerVec_one]
    have h1 := rhoK_eq_pureState_scaled A (s := 1) one_ne_zero 1 x₀
    simpa using h1
  have hx1_0 : (powerVec A 1 x₀).ofLp 0 = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [powerVec_apply, pow_one]
    simp [A, x₀, diagSearchMatrix, uniformState, marked, mulVec_diagonal]
  have hx1_1 : (powerVec A 1 x₀).ofLp 1 = ((1 / 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
    rw [powerVec_apply, pow_one]
    simp [A, x₀, diagSearchMatrix, uniformState, marked, mulVec_diagonal]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have htilde_01 : rhoKTilde A 1 1 x₀ 0 1 = (3 / 8 : ℂ) := by
    rw [rhoKTilde_eq_mul, hrho, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [pureState_apply, hx1_0, hx1_1]
    simp only [x₀, uniformState, WithLp.ofLp_toLp, Nat.cast_ofNat, Complex.star_def, map_mul,
      map_inv₀, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_inv]
    calc ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) +
          ((Real.sqrt 2 : ℂ)⁻¹) * ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))
        = (1 / 2 : ℂ) * (1 / 2 : ℂ) + (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) := by
          linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * hsq2 +
            (1 / 2 : ℂ) * hsq2 +
            (1 / 2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * hsq2 +
            (1 / 2 : ℂ) * (1 / 2 : ℂ) * hsq2
      _ = 3 / 8 := by norm_num
  have htilde_10 : rhoKTilde A 1 1 x₀ 1 0 = (3 / 16 : ℂ) := by
    rw [rhoKTilde_eq_mul, hrho, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [pureState_apply, hx1_0, hx1_1]
    simp only [x₀, uniformState, WithLp.ofLp_toLp, Nat.cast_ofNat, Complex.star_def, map_mul,
      map_inv₀, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_inv]
    calc ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) +
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)) * ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))
        = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) +
          (1 / 4 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) := by
          linear_combination (1 / 2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * hsq2 +
            (1 / 4 : ℂ) * hsq2 +
            (1 / 4 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * hsq2 +
            (1 / 8 : ℂ) * hsq2
      _ = 3 / 16 := by norm_num
  rw [htilde_10, htilde_01] at h01
  norm_num at h01

/-! ### Exact QSVT Rank-1 Boosting Refutation (`main.tex:236-269`) -/

private theorem dotProduct_star_self_eq_one {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have h1 : star v.ofLp ⬝ᵥ v.ofLp = inner ℂ v v := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]; rfl
  rw [h1, inner_self_eq_norm_sq_to_K, hv]; simp

/-- **Exact QSVT Rank-1 Boosting Refutation (`main.tex:236-269`)**:
for any rank-1 contraction `M = ζ |u⟩⟨v|` (`‖u‖ = 1`, `‖v‖ = 1`, `‖ζ‖ ≤ 1`, covering
`ρ̃_k = ζ_k |x_k⟩⟨x₀|`) and any exact unitary block encoding `U` of `M`, every alternating phase
modulation sequence `qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ` obeys:
1. **(Even `d`)**: `topLeftBlock a₀ (qsvtSeq ...) *ᵥ |v⟩ = (qspRSeq d Ψ ‖ζ‖ 0 0) • |v⟩`, so even
   QSVT ALWAYS returns a multiple of the right singular vector `|v⟩ = |x₀⟩`, never `|u⟩ = |x_k⟩`.
2. **(Odd `d`)**: `‖toEuclideanCLM (topLeftBlock a₀ (qsvtSeq ...)) v‖ ≤ 2 * d * ‖ζ‖`, and
   likewise `‖toEuclideanCLM (topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U d Ψ)) v‖ ≤ 2 d ‖ζ‖`.
   Hence any odd-degree QSVT circuit of degree `d = O(log(1/ε))` cannot amplify exponentially small
   `‖ζ_k‖` to `Ω(1)` (`main.tex:242, 266-268`). -/
theorem refute_qsvt_rankOne_boosting {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : IsExactBlockEncoding a₀ (ζ • ketBra u v) U)
    (d : ℕ) (Ψ : Fin (d + 1) → ℝ) :
    (Even d →
      topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ) *ᵥ v.ofLp =
        (qspRSeq d Ψ ‖ζ‖ 0 0) • v.ofLp) ∧
    (Odd d →
      ‖toEuclideanCLM (𝕜 := ℂ)
          (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ)) v‖ ≤
        2 * (d : ℝ) * ‖ζ‖) ∧
    (Odd d →
      ‖toEuclideanCLM (𝕜 := ℂ)
          (topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U d Ψ)) v‖ ≤
        2 * (d : ℝ) * ‖ζ‖) := by
  rw [isExactBlockEncoding_iff] at hU
  obtain ⟨hUunit, hUblock⟩ := hU
  have hPr := ancillaProj_isOrthogonalProjector (ι := ι) a₀
  let emb : (ι → ℂ) → (κ × ι → ℂ) := fun w p ↦ if p.1 = a₀ then w p.2 else 0
  have hPremb : ∀ w : ι → ℂ, ancillaProj a₀ *ᵥ emb w = emb w := fun w ↦ by
    ext ⟨a, i⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, ancillaProj_apply, emb]
    by_cases ha : a = a₀
    · subst a
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
      · simp
    · simp [ha]
  have hPrM : ∀ (M : Matrix (κ × ι) (κ × ι) ℂ) (w : ι → ℂ),
      ancillaProj a₀ *ᵥ (M *ᵥ emb w) = emb (topLeftBlock a₀ M *ᵥ w) := fun M w ↦ by
    ext ⟨a, i⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, ancillaProj_apply, emb,
      topLeftBlock_apply]
    by_cases ha : a = a₀
    · subst a
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp only [true_and, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single a₀]
          · refine Finset.sum_congr rfl fun j _ ↦ by simp
          · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
          · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
      · simp
    · simp [ha]
  have hdot_emb : ∀ w : ι → ℂ, star (emb w) ⬝ᵥ emb w = star w ⬝ᵥ w := fun w ↦ by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, emb]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
    · simp
  -- Core characterization for any phase sequence Φ
  have hcore : ∀ Φ : Fin (d + 1) → ℝ,
      (Even d → topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ) *ᵥ v.ofLp =
        (qspRSeq d Φ ‖ζ‖ 0 0) • v.ofLp) ∧
      (Odd d → ‖toEuclideanCLM (𝕜 := ℂ)
          (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ)) v‖ ≤
        2 * (d : ℝ) * ‖ζ‖) := by
    intro Φ
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hUv0 : ancillaProj a₀ *ᵥ (U *ᵥ emb v.ofLp) = 0 := by
        rw [hPrM, hUblock, zero_smul, zero_mulVec]
        ext ⟨a, i⟩; simp [emb]
      have hz := qsvtSeq_mulVec_zero hUunit (hPremb v.ofLp) hUv0 d Φ
      constructor
      · intro hev
        have h1 := hz.1 hev
        rw [hPrM] at h1
        ext i; simpa [emb] using congrFun h1 (a₀, i)
      · intro hodd
        have h1 := hz.2 hodd
        rw [hPrM] at h1
        have hvec0 : topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ) *ᵥ v.ofLp =
            0 := by
          ext i; simpa [emb] using congrFun h1 (a₀, i)
        have hclm0 : toEuclideanCLM (𝕜 := ℂ)
            (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ)) v = 0 := by
          ext i; simpa [Matrix.ofLp_toEuclideanCLM] using congrFun hvec0 i
        rw [hclm0, norm_zero, norm_zero, mul_zero]
    · set σ : ℝ := ‖ζ‖
      have hσ_pos : 0 < σ := norm_pos_iff.mpr hζ0
      have hσ_mem : σ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hζ⟩
      set phase : ℂ := ζ / (σ : ℂ)
      have hphase_norm : ‖phase‖ = 1 := by
        simp only [phase, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
        exact div_self (ne_of_gt hσ_pos)
      let u' : EuclideanSpace ℂ ι := phase • u
      have hu'_norm : ‖u'‖ = 1 := by simp [u', norm_smul, hphase_norm, hu]
      have hMv : (ζ • ketBra u v) *ᵥ v.ofLp = (σ : ℂ) • u'.ofLp := by
        rw [smul_mulVec, ketBra_mulVec]
        have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
        rw [hvv, one_smul]
        ext i
        simp only [u', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, phase]
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hσ_pos)]
      have hMhu' : (ζ • ketBra u v)ᴴ *ᵥ u'.ofLp = (σ : ℂ) • v.ofLp := by
        have hkh : (ζ • ketBra u v)ᴴ = star ζ • ketBra v u := by
          ext i j
          simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply,
            star_mul', star_star]
          ring
        rw [hkh, smul_mulVec, ketBra_mulVec]
        have huu' : inner ℂ u u' = phase := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
        rw [huu', smul_smul]
        have hsp : star ζ * phase = (σ : ℂ) := by
          simp only [phase, Complex.star_def]
          rw [mul_div_assoc', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow, sq, mul_div_cancel_right₀ _
              (Complex.ofReal_ne_zero.mpr (ne_of_gt hσ_pos))]
        rw [hsp]
      have hUv : ancillaProj a₀ *ᵥ (U *ᵥ emb v.ofLp) = (σ : ℂ) • emb u'.ofLp := by
        rw [hPrM, hUblock, hMv]
        ext ⟨a, i⟩; by_cases ha : a = a₀ <;> simp [emb, ha]
      have hUhu' : ancillaProj a₀ *ᵥ (Uᴴ *ᵥ emb u'.ofLp) = (σ : ℂ) • emb v.ofLp := by
        have htopUh : topLeftBlock a₀ Uᴴ = (ζ • ketBra u v)ᴴ := by
          ext i j; simp [topLeftBlock_apply, conjTranspose_apply, ← hUblock]
        rw [hPrM, htopUh, hMhu']
        ext ⟨a, i⟩; by_cases ha : a = a₀ <;> simp [emb, ha]
      have hdots : star (emb v.ofLp) ⬝ᵥ emb v.ofLp = star (emb u'.ofLp) ⬝ᵥ emb u'.ofLp := by
        rw [hdot_emb, hdot_emb, dotProduct_star_self_eq_one hv,
          dotProduct_star_self_eq_one hu'_norm]
      have htr := qsvtSeq_mulVec_triplet hUunit hPr hPr hσ_mem (hPremb v.ofLp) (hPremb u'.ofLp)
        hdots hUv hUhu' d Φ
      constructor
      · intro hev
        have h1 := htr.1 hev
        rw [hPrM] at h1
        ext i; simpa [emb] using congrFun h1 (a₀, i)
      · intro hodd
        have h1 := htr.2 hodd
        rw [hPrM] at h1
        have hvec : toEuclideanCLM (𝕜 := ℂ)
            (topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Φ)) v =
            (qspRSeq d Φ σ 0 0) • u' := by
          ext i; simpa [emb, Matrix.ofLp_toEuclideanCLM] using congrFun h1 (a₀, i)
        rw [hvec, norm_smul, hu'_norm, mul_one]
        have hbdd := norm_qspRSeq_zero_zero_le_of_odd hodd Φ hσ_mem
        simpa [abs_of_pos hσ_pos] using hbdd
  refine ⟨(hcore Ψ).1, (hcore Ψ).2, fun hodd ↦ ?_⟩
  rw [topLeftBlock_qsvtRealUnitary]
  set Vp := topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d Ψ)
  set Vm := topLeftBlock a₀ (qsvtSeq U (ancillaProj a₀) (ancillaProj a₀) d (-Ψ))
  have hact : toEuclideanCLM (𝕜 := ℂ) ((1 / 2 : ℂ) • (Vp + Vm)) v =
      (1 / 2 : ℂ) • (toEuclideanCLM (𝕜 := ℂ) Vp v + toEuclideanCLM (𝕜 := ℂ) Vm v) := by
    simp [map_smul, map_add]
  rw [hact, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hp := (hcore Ψ).2 hodd
  have hm := (hcore (-Ψ)).2 hodd
  have htri := norm_add_le (toEuclideanCLM (𝕜 := ℂ) Vp v) (toEuclideanCLM (𝕜 := ℂ) Vm v)
  linarith

/-- **Arbitrary-parity QSVT rank-1 obstruction** (`main.tex:236-269`):
even when combining an even-degree QSVT unitary (`de`) and an odd-degree QSVT unitary (`do_`) via
the LCU average `(1/2) (V_even + V_odd)` as in `lemma_qsvt`, the distance of the resulting state
from `span{|v⟩}` (i.e. from `|x₀⟩`) is at most `do_ * ‖ζ‖`. -/
theorem refute_qsvt_arbitrary_parity_boosting {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {a₀ : κ} {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : IsExactBlockEncoding a₀ (ζ • ketBra u v) U)
    {de do_ : ℕ} (hde : Even de) (hdo : Odd do_)
    (Ψe : Fin (de + 1) → ℝ) (Ψo : Fin (do_ + 1) → ℝ) :
    ∃ c_even : ℂ,
      ‖toEuclideanCLM (𝕜 := ℂ)
          ((1 / 2 : ℂ) • (topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U de Ψe) +
            topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U do_ Ψo))) v -
        c_even • v‖ ≤ (do_ : ℝ) * ‖ζ‖ := by
  have he_p := (refute_qsvt_rankOne_boosting hu hv hζ hU de Ψe).1 hde
  have he_m := (refute_qsvt_rankOne_boosting hu hv hζ hU de (-Ψe)).1 hde
  have ho := (refute_qsvt_rankOne_boosting hu hv hζ hU do_ Ψo).2.2 hdo
  set c_even : ℂ := (1 / 4 : ℂ) * (qspRSeq de Ψe ‖ζ‖ 0 0 + qspRSeq de (-Ψe) ‖ζ‖ 0 0)
  refine ⟨c_even, ?_⟩
  have hsub : toEuclideanCLM (𝕜 := ℂ)
      ((1 / 2 : ℂ) • (topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U de Ψe) +
        topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U do_ Ψo))) v - c_even • v =
      (1 / 2 : ℂ) •
        toEuclideanCLM (𝕜 := ℂ) (topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U do_ Ψo)) v := by
    ext i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.ofLp_toEuclideanCLM, smul_mulVec, add_mulVec, Pi.add_apply]
    have he_real :
        (topLeftBlock (false, a₀) (qsvtRealUnitary a₀ U de Ψe) *ᵥ v.ofLp) i =
          ((1 / 2 : ℂ) * (qspRSeq de Ψe ‖ζ‖ 0 0 + qspRSeq de (-Ψe) ‖ζ‖ 0 0)) * v.ofLp i := by
      rw [topLeftBlock_qsvtRealUnitary, smul_mulVec, add_mulVec, he_p, he_m]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [he_real]
    simp only [c_even]; ring
  rw [hsub, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith

/-! ### BBBV Query-Complexity Refutation of Theorem 1 (`thm: main`, `main.tex:283-287`) -/

/-- Projection probability Lipschitz bound on unit vectors:
for any event `S` and unit states `ψ, φ`, `Pr_ψ[S] - Pr_φ[S] ≤ 2 * ‖ψ - φ‖`. -/
private theorem subsetProb_sub_le {α : Type*} [Fintype α]
    (S : Finset α) {ψ φ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (∑ p ∈ S, ‖ψ.ofLp p‖ ^ 2) - (∑ p ∈ S, ‖φ.ofLp p‖ ^ 2) ≤ 2 * ‖ψ - φ‖ := by
  classical
  let ψS : EuclideanSpace ℂ α := WithLp.toLp 2 (fun p ↦ if p ∈ S then ψ.ofLp p else 0)
  let φS : EuclideanSpace ℂ α := WithLp.toLp 2 (fun p ↦ if p ∈ S then φ.ofLp p else 0)
  have hψS_sq : ‖ψS‖ ^ 2 = ∑ p ∈ S, ‖ψ.ofLp p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrew : ∑ p : α, ‖ψS.ofLp p‖ ^ 2 = ∑ p : α, if p ∈ S then ‖ψ.ofLp p‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ S <;> simp [ψS, hp]
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext p; simp) fun p _ ↦ rfl
  have hφS_sq : ‖φS‖ ^ 2 = ∑ p ∈ S, ‖φ.ofLp p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrew : ∑ p : α, ‖φS.ofLp p‖ ^ 2 = ∑ p : α, if p ∈ S then ‖φ.ofLp p‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ S <;> simp [φS, hp]
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext p; simp) fun p _ ↦ rfl
  have hψS_le : ‖ψS‖ ≤ 1 := by
    have hsq : ‖ψS‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [hψS_sq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [hψ, one_pow] at hsq
    nlinarith [norm_nonneg ψS]
  have hφS_le : ‖φS‖ ≤ 1 := by
    have hsq : ‖φS‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      rw [hφS_sq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [hφ, one_pow] at hsq
    nlinarith [norm_nonneg φS]
  have hdiff_le : ‖ψS - φS‖ ≤ ‖ψ - φ‖ := by
    have hsq : ‖ψS - φS‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp : p ∈ S
      · simp [ψS, φS, hp]
      · simp [ψS, φS, hp]
    nlinarith [norm_nonneg (ψS - φS), norm_nonneg (ψ - φ)]
  have htri : ‖ψS‖ - ‖φS‖ ≤ ‖ψS - φS‖ := norm_sub_norm_le ψS φS
  rw [← hψS_sq, ← hφS_sq]
  have hfac : ‖ψS‖ ^ 2 - ‖φS‖ ^ 2 = (‖ψS‖ - ‖φS‖) * (‖ψS‖ + ‖φS‖) := by ring
  rw [hfac]
  calc (‖ψS‖ - ‖φS‖) * (‖ψS‖ + ‖φS‖)
      ≤ ‖ψS - φS‖ * (‖ψS‖ + ‖φS‖) :=
        mul_le_mul_of_nonneg_right htri (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖ψ - φ‖ * 2 :=
        mul_le_mul hdiff_le (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (norm_nonneg _)
    _ = 2 * ‖ψ - φ‖ := mul_comm _ _

/-- **BBBV Query-Complexity Lower Bound for the Quantum Power Method**:
for any `n ≥ 1`, `k` with `2 * n ≤ 4 ^ k`, and any `T`-query quantum algorithm `(U, ψ₀, readout)`
on the Boolean oracle `x : Fin n → Bool` (which determines the `1`-sparse, `κ = 2` diagonal
Hermitian matrix `diagSearchMatrix x` with 1 query per matrix entry) that estimates the `k`-th
power-method Rayleigh quotient `⟨x_k | A_x | x_k⟩` within additive error `1 / 8` with probability
at least `2 / 3` on every `x : Fin n → Bool`, we necessarily have `n ≤ 144 * T^2`
(i.e. `T ≥ √n / 12`). -/
theorem bbbv_powerMethod_query_lower_bound {n k : ℕ} (hn : 0 < n) (hk : 2 * n ≤ 4 ^ k)
    {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    {ψ₀ : Cslib.Quantum.State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (readout : Fin n × Bool × W → ℝ)
    (hcorrect : ∀ x : Fin n → Bool,
      (2 / 3 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p ↦
        |readout p - (rayleighQuotient (diagSearchMatrix x)
          (powerState (diagSearchMatrix x) k (uniformState n))).re| ≤ 1 / 8),
        ‖(Cslib.Quantum.run U ψ₀ x T).ofLp p‖ ^ 2) :
    (n : ℝ) ≤ 144 * (T : ℝ) ^ 2 := by
  classical
  let S : Finset (Fin n × Bool × W) := Finset.univ.filter (fun p ↦ (2 / 3 : ℝ) ≤ readout p)
  set ψ0 := Cslib.Quantum.run U ψ₀ (fun _ ↦ false) T
  have hψ0_norm : ‖ψ0‖ = 1 := by rw [Cslib.Quantum.norm_run, hψ₀]
  -- On x = 0^n, Rayleigh quotient = 1/2, so accepting event S has probability ≤ 1/3
  have hprob0 : ∑ p ∈ S, ‖ψ0.ofLp p‖ ^ 2 ≤ 1 / 3 := by
    let G0 : Finset (Fin n × Bool × W) := Finset.univ.filter (fun p ↦
      |readout p - (rayleighQuotient (diagSearchMatrix (fun _ ↦ false))
        (powerState (diagSearchMatrix (fun _ ↦ false)) k (uniformState n))).re| ≤ 1 / 8)
    have hdisj : Disjoint S G0 := by
      rw [Finset.disjoint_left]
      intro p hpS hpG
      have h1 : (2 / 3 : ℝ) ≤ readout p := (Finset.mem_filter.mp hpS).2
      have h2 : |readout p - 1 / 2| ≤ 1 / 8 := by
        have := (Finset.mem_filter.mp hpG).2
        rwa [rayleighQuotient_diagSearch_zero hn k] at this
      rw [abs_le] at h2
      linarith
    have hsum_le : (∑ p ∈ S, ‖ψ0.ofLp p‖ ^ 2) + (∑ p ∈ G0, ‖ψ0.ofLp p‖ ^ 2) ≤ 1 := by
      rw [← Finset.sum_union hdisj]
      have htot : ∑ p : Fin n × Bool × W, ‖ψ0.ofLp p‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hψ0_norm, one_pow]
      rw [← htot]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hG0 : (2 / 3 : ℝ) ≤ ∑ p ∈ G0, ‖ψ0.ofLp p‖ ^ 2 := hcorrect (fun _ ↦ false)
    linarith
  -- On x = marked z, Rayleigh quotient ≥ 5/6, so accepting event S has probability ≥ 2/3
  have hsep : ∀ z : Fin n,
      (1 / 36 : ℝ) ≤ ‖Cslib.Quantum.run U ψ₀ (marked z) T - ψ0‖ ^ 2 := by
    intro z
    set ψz := Cslib.Quantum.run U ψ₀ (marked z) T
    have hψz_norm : ‖ψz‖ = 1 := by rw [Cslib.Quantum.norm_run, hψ₀]
    let Gz : Finset (Fin n × Bool × W) := Finset.univ.filter (fun p ↦
      |readout p - (rayleighQuotient (diagSearchMatrix (marked z))
        (powerState (diagSearchMatrix (marked z)) k (uniformState n))).re| ≤ 1 / 8)
    have hsub : Gz ⊆ S := by
      intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have hμ := rayleighQuotient_diagSearch_marked_ge hn z hk
      rw [abs_le] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by linarith⟩
    have hprobz : (2 / 3 : ℝ) ≤ ∑ p ∈ S, ‖ψz.ofLp p‖ ^ 2 :=
      (hcorrect (marked z)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
    have hlip := subsetProb_sub_le S hψz_norm hψ0_norm
    have hdist : (1 / 6 : ℝ) ≤ ‖ψz - ψ0‖ := by linarith
    have hsq := pow_le_pow_left₀ (by norm_num) hdist 2
    linarith
  have hbbbv := Cslib.Quantum.sum_sq_norm_run_sub_le U hψ₀ T
  have hlow : (n : ℝ) / 36 ≤
      ∑ z : Fin n, ‖Cslib.Quantum.run U ψ₀ (marked z) T - ψ0‖ ^ 2 := by
    calc (n : ℝ) / 36 = ∑ _z : Fin n, (1 / 36 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]
      _ ≤ ∑ z : Fin n, ‖Cslib.Quantum.run U ψ₀ (marked z) T - ψ0‖ ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ hsep z
  linarith

/-- Theorem 1 (`thm: main`, `main.tex:283-287`) claimed complexity expression:
`(s / ε) · k · (log n + log^{5/2}(s k / ε)) · log(1 / ε)`. -/
noncomputable def thmMainComplexity (n s k : ℕ) (ε : ℝ) : ℝ :=
  ((s : ℝ) / ε) * (k : ℝ) *
    (Real.log (n : ℝ) + (Real.log ((s : ℝ) * (k : ℝ) / ε)) ^ (5 / 2 : ℝ)) *
    Real.log (1 / ε)

/-- Elementary exponential-vs-polynomial domination: `4^r * (10 r + 1)^8 ≤ 4 * 11^8 * 2^(10 r)`
for all `r ≥ 1`. -/
private theorem four_pow_mul_poly_le_two_pow : ∀ r : ℕ, 1 ≤ r →
    (4 : ℝ) ^ r * ((10 * r + 1 : ℕ) : ℝ) ^ 8 ≤ 4 * (11 : ℝ) ^ 8 * (2 : ℝ) ^ (10 * r) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · norm_num
    · have ih' := ih hrpos
      have hstep : ((10 * (r + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((10 * r + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.one_le_cast (α := ℝ).mpr hrpos]
      have hstep8 : ((10 * (r + 1) + 1 : ℕ) : ℝ) ^ 8 ≤ 256 * ((10 * r + 1 : ℕ) : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by positivity) hstep 8
        rw [mul_pow] at h
        linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
      have hpow2 : (2 : ℝ) ^ (10 * (r + 1)) = 1024 * (2 : ℝ) ^ (10 * r) := by
        rw [mul_add, mul_one, pow_add]
        have : (2 : ℝ) ^ 10 = 1024 := by norm_num
        rw [this]; ring
      calc (4 : ℝ) ^ (r + 1) * ((10 * (r + 1) + 1 : ℕ) : ℝ) ^ 8
          = 4 * (4 : ℝ) ^ r * ((10 * (r + 1) + 1 : ℕ) : ℝ) ^ 8 := by rw [pow_succ]; ring
        _ ≤ 4 * (4 : ℝ) ^ r * (256 * ((10 * r + 1 : ℕ) : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_left hstep8 (by positivity)
        _ = 1024 * ((4 : ℝ) ^ r * ((10 * r + 1 : ℕ) : ℝ) ^ 8) := by ring
        _ ≤ 1024 * (4 * (11 : ℝ) ^ 8 * (2 : ℝ) ^ (10 * r)) :=
            mul_le_mul_of_nonneg_left ih' (by norm_num)
        _ = 4 * (11 : ℝ) ^ 8 * (2 : ℝ) ^ (10 * (r + 1)) := by rw [hpow2]; ring

/-- **Case-2 Disproof of Theorem 1 (`thm: main`, `main.tex:283-287`)**:
under all standing hypotheses of Section 2 (`s = 1`, `κ = 2`, Hermitian matrices with spectrum in
`[1/2, 1]`, uniform unit state `|x₀⟩`, `ε = 1/8`, `k = ⌈log₂ n⌉ + 1`), there exists **no**
constant `C > 0` such that every `n ≥ 2` admits a `T`-query quantum algorithm estimating
`⟨x_k | A_x | x_k⟩` within `1/8` with probability `≥ 2/3` in query complexity
`T ≤ C · thmMainComplexity n 1 k (1/8)`. -/
theorem refute_thm_main :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (_hn : 2 ≤ n),
      let k := Nat.clog 2 n + 1
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : ℕ)
        (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
        (ψ₀ : Cslib.Quantum.State n W) (readout : Fin n × Bool × W → ℝ),
        ‖ψ₀‖ = 1 ∧
        (T : ℝ) ≤ C * thmMainComplexity n 1 k (1 / 8) ∧
        (∀ x : Fin n → Bool,
          (2 / 3 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p ↦
            |readout p - (rayleighQuotient (diagSearchMatrix x)
              (powerState (diagSearchMatrix x) k (uniformState n))).re| ≤ 1 / 8),
            ‖(Cslib.Quantum.run U ψ₀ x T).ofLp p‖ ^ 2) := by
  rintro ⟨C, hC⟩
  -- Pick r large enough that 2^(10r) > 144 * (max C 1 * 32832 * (10r + 1)^4)^2
  obtain ⟨C', hC'_eq⟩ : ∃ C' : ℝ, C' = max C 1 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := hC'_eq ▸ le_max_right C 1
  have hCC' : C ≤ C' := hC'_eq ▸ le_max_left C 1
  obtain ⟨K, hK_eq⟩ : ∃ K : ℝ, K = 144 * (C' * 32832) ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = Nat.ceil (4 * (11 : ℝ) ^ 8 * K) + 1 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr_eq]; exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 10 * r := ⟨_, rfl⟩
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ m := ⟨_, rfl⟩
  have hn2 : 2 ≤ n := by
    have : 1 ≤ m := by omega
    rw [hn_eq]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) this
  have hn0 : 0 < n := by omega
  obtain ⟨W, _, _, T, U, ψ₀, readout, hψ₀, hT_bound, hcorrect⟩ := hC n hn2
  -- Evaluate k = Nat.clog 2 (2^m) + 1 = m + 1
  have hclog : Nat.clog 2 n = m := by
    rw [hn_eq]; exact Nat.clog_pow 2 m (by norm_num)
  have hk_eq : Nat.clog 2 n + 1 = m + 1 := by rw [hclog]
  have hk_4pow : 2 * n ≤ 4 ^ (Nat.clog 2 n + 1) := by
    rw [hk_eq]
    have h4 : 4 ^ (m + 1) = 4 * n * n := by
      rw [hn_eq, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, pow_succ]; ring
    rw [h4]
    calc 2 * n ≤ 4 * n * 1 := by omega
      _ ≤ 4 * n * n := Nat.mul_le_mul_left (4 * n) (by omega)
  have hbbbv : (n : ℝ) ≤ 144 * (T : ℝ) ^ 2 :=
    bbbv_powerMethod_query_lower_bound hn0 hk_4pow U hψ₀ T readout hcorrect
  -- Upper bound thmMainComplexity n 1 (m + 1) (1 / 8) ≤ 32832 * (m + 1)^4
  have hbound : thmMainComplexity n 1 (Nat.clog 2 n + 1) (1 / 8) ≤
      32832 * ((m + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hk_eq]
    unfold thmMainComplexity
    have hlog_n : Real.log (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have hn_cast : (n : ℝ) = (2 : ℝ) ^ m := by rw [hn_eq]; push_cast; rfl
      rw [hn_cast, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hm_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      push_cast; linarith
    have harg : (1 : ℝ) * ((m + 1 : ℕ) : ℝ) / (1 / 8 : ℝ) = 8 * ((m + 1 : ℕ) : ℝ) := by ring
    have hlog_arg_pos : 0 ≤ Real.log (8 * ((m + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hlog_arg_le : Real.log (8 * ((m + 1 : ℕ) : ℝ)) ≤ 8 * ((m + 1 : ℕ) : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 * ((m + 1 : ℕ) : ℝ) by positivity)
      linarith
    have hpow52 : (Real.log (8 * ((m + 1 : ℕ) : ℝ))) ^ (5 / 2 : ℝ) ≤
        512 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : (Real.log (8 * ((m + 1 : ℕ) : ℝ))) ^ (5 / 2 : ℝ) ≤
          (8 * ((m + 1 : ℕ) : ℝ)) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow hlog_arg_pos hlog_arg_le (by norm_num)
      have h2 : (8 * ((m + 1 : ℕ) : ℝ)) ^ (5 / 2 : ℝ) ≤ (8 * ((m + 1 : ℕ) : ℝ)) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
      have h3 : (8 * ((m + 1 : ℕ) : ℝ)) ^ (3 : ℝ) = 512 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]; norm_num
      exact h1.trans (h2.trans_eq h3)
    have hlog8 : Real.log (1 / (1 / 8 : ℝ)) ≤ 8 := by
      rw [show (1 : ℝ) / (1 / 8 : ℝ) = 8 by norm_num]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
      linarith
    have hlog8_nn : 0 ≤ Real.log (1 / (1 / 8 : ℝ)) := by
      rw [show (1 : ℝ) / (1 / 8 : ℝ) = 8 by norm_num]
      exact Real.log_nonneg (by norm_num)
    have hmid_nn : 0 ≤ Real.log (n : ℝ) + (Real.log (8 * ((m + 1 : ℕ) : ℝ))) ^ (5 / 2 : ℝ) :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        (Real.rpow_nonneg hlog_arg_pos _)
    have hmid_le : Real.log (n : ℝ) + (Real.log (8 * ((m + 1 : ℕ) : ℝ))) ^ (5 / 2 : ℝ) ≤
        513 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcub : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
        nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
      linarith
    simp only [Nat.cast_one, harg]
    have hdiv8 : (1 : ℝ) / (1 / 8 : ℝ) = 8 := by norm_num
    calc (1 / (1 / 8 : ℝ)) * ((m + 1 : ℕ) : ℝ) *
          (Real.log (n : ℝ) + (Real.log (8 * ((m + 1 : ℕ) : ℝ))) ^ (5 / 2 : ℝ)) *
          Real.log (1 / (1 / 8 : ℝ))
        = 8 * ((m + 1 : ℕ) : ℝ) *
          (Real.log (n : ℝ) + (Real.log (8 * ((m + 1 : ℕ) : ℝ))) ^ (5 / 2 : ℝ)) *
          Real.log (1 / (1 / 8 : ℝ)) := by rw [hdiv8]
      _ ≤ 8 * ((m + 1 : ℕ) : ℝ) * (513 * ((m + 1 : ℕ) : ℝ) ^ 3) * 8 := by
          refine mul_le_mul ?_ hlog8 hlog8_nn (by positivity)
          exact mul_le_mul_of_nonneg_left hmid_le (by positivity)
      _ = 32832 * ((m + 1 : ℕ) : ℝ) ^ 4 := by ring
  have hcomp_nn : 0 ≤ thmMainComplexity n 1 (Nat.clog 2 n + 1) (1 / 8) := by
    unfold thmMainComplexity
    simp only [Nat.cast_one]
    have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2 : 0 ≤ Real.log ((1 : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) / (1 / 8 : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ ((Nat.clog 2 n + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]
      linarith
    have h3 : 0 ≤ Real.log (1 / (1 / 8 : ℝ)) := by
      rw [show (1 : ℝ) / (1 / 8 : ℝ) = 8 by norm_num]; exact Real.log_nonneg (by norm_num)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg h1 (Real.rpow_nonneg h2 _))) h3
  have hT_le : (T : ℝ) ≤ C' * 32832 * ((m + 1 : ℕ) : ℝ) ^ 4 := by
    calc (T : ℝ) ≤ C * thmMainComplexity n 1 (Nat.clog 2 n + 1) (1 / 8) := hT_bound
      _ ≤ C' * thmMainComplexity n 1 (Nat.clog 2 n + 1) (1 / 8) :=
          mul_le_mul_of_nonneg_right hCC' hcomp_nn
      _ ≤ C' * (32832 * ((m + 1 : ℕ) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hbound (by linarith)
      _ = C' * 32832 * ((m + 1 : ℕ) : ℝ) ^ 4 := by ring
  have hn_le_K : (2 : ℝ) ^ (10 * r) ≤ K * ((10 * r + 1 : ℕ) : ℝ) ^ 8 := by
    have hsq : (T : ℝ) ^ 2 ≤ (C' * 32832 * ((m + 1 : ℕ) : ℝ) ^ 4) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2
    have hn_cast : (n : ℝ) = (2 : ℝ) ^ (10 * r) := by rw [hn_eq, hm_eq]; push_cast; rfl
    rw [hn_cast] at hbbbv
    calc (2 : ℝ) ^ (10 * r) ≤ 144 * (T : ℝ) ^ 2 := hbbbv
      _ ≤ 144 * (C' * 32832 * ((m + 1 : ℕ) : ℝ) ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = K * ((10 * r + 1 : ℕ) : ℝ) ^ 8 := by rw [hK_eq, hm_eq]; ring
  have hdom := four_pow_mul_poly_le_two_pow r hr1
  have hr_gt : 4 * (11 : ℝ) ^ 8 * K < (4 : ℝ) ^ r := by
    have hlt_r : 4 * (11 : ℝ) ^ 8 * K < (r : ℝ) := by
      have hceil : 4 * (11 : ℝ) ^ 8 * K ≤ (Nat.ceil (4 * (11 : ℝ) ^ 8 * K) : ℝ) :=
        Nat.le_ceil _
      rw [hr_eq]; push_cast; linarith
    have hr_le_4r : (r : ℝ) ≤ (4 : ℝ) ^ r := by
      have hnat : ∀ t : ℕ, t ≤ 4 ^ t := fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          have : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
          rw [pow_succ]; omega
      exact_mod_cast hnat r
    linarith
  have hpoly_pos : (0 : ℝ) < ((10 * r + 1 : ℕ) : ℝ) ^ 8 := by positivity
  have hstrict : 4 * (11 : ℝ) ^ 8 * K * ((10 * r + 1 : ℕ) : ℝ) ^ 8 <
      (4 : ℝ) ^ r * ((10 * r + 1 : ℕ) : ℝ) ^ 8 :=
    mul_lt_mul_of_pos_right hr_gt hpoly_pos
  have h11_pos : (0 : ℝ) < 4 * (11 : ℝ) ^ 8 := by positivity
  have hcontra : 4 * (11 : ℝ) ^ 8 * (2 : ℝ) ^ (10 * r) ≤
      4 * (11 : ℝ) ^ 8 * (K * ((10 * r + 1 : ℕ) : ℝ) ^ 8) :=
    mul_le_mul_of_nonneg_left hn_le_K h11_pos.le
  linarith

end Papers.arxiv_2407_11744
