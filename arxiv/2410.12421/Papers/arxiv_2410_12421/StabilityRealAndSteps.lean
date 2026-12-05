module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.Defs
public import Papers.arxiv_2410_12421.FrobeniusEstimates

import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.Analysis.Matrix.SubmatrixNorms

/-!
# Sensitivity of Real Eigenvalues (Set 3) and Steps 5–8 Residual Analysis (`§4.4–§4.5`, Appendix C)

Numerical stability analysis for the real-eigenvalue invariant subspace (Set 3) and Steps 5 to 8
of the normal real Schur decomposition algorithm of Mataigne and Gallivan (`arXiv:2410.12421v1`),
proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* Set 3 spectral separation quantities (`set3ImagSep`, `set3RealPartGap`, `set3RealEigSpread`), the
  purely real exact case (`accuracy_real_zero_complex`), the full Frobenius sensitivity bound
  (`accuracy_real`, `thm:accuracy_real` / `app:theorem_proof`), and attainment of the minimum over
  `O(r)` (`exists_isLeast_accuracy_real`, `sInf_accuracy_real_le`).
* Step 5 Rayleigh–Ritz optimality (`step5_proj_optimal_norm`) and cluster residual assembly
  (`step5_cluster_residual_bound`).
* Step 6 quadratic Rayleigh-quotient error identities and bounds for symmetric eigenvectors
  (`rayleigh_quotient_symm_eq`, `rayleigh_quotient_symm_sub_abs_le`) and `2 × 2` normal complex
  conjugate invariant planes (`rayleigh_quotient_normal_pair_eq`,
  `rayleigh_quotient_normal_pair_abs_le`, `step6_rayleigh_of_sqrt_eps`).
* Step 7 skew-part guard (`step7_skew_part_guard`) and real-eigenspace residual assembly
  (`step7_real_eigenspace_residual`).
* Step 8 block-column partition assembly via `Matrix.blockDiagonal'` (`blockColMatrix`,
  `blockColMatrix_transpose_mul_self`, `step8_block_residual_sq`, `step8_combined_residual_le`,
  `step8_combined_residual_sum_le`, `step8_orthogonal_combined_residual_le`).

## Main declarations

* `Papers.arxiv_2410_12421.set3ImagSep`, `Papers.arxiv_2410_12421.set3RealPartGap`,
  `Papers.arxiv_2410_12421.set3RealEigSpread`.
* `Papers.arxiv_2410_12421.accuracy_real_zero_complex`,
  `Papers.arxiv_2410_12421.accuracy_real`,
  `Papers.arxiv_2410_12421.exists_isLeast_accuracy_real`,
  `Papers.arxiv_2410_12421.sInf_accuracy_real_le`.
* `Papers.arxiv_2410_12421.step5_proj_optimal_norm`,
  `Papers.arxiv_2410_12421.step5_cluster_residual_bound`.
* `Papers.arxiv_2410_12421.rayleigh_quotient_symm_eq`,
  `Papers.arxiv_2410_12421.rayleigh_quotient_symm_sub_abs_le`,
  `Papers.arxiv_2410_12421.rayleigh_quotient_normal_pair_eq`,
  `Papers.arxiv_2410_12421.rayleigh_quotient_normal_pair_abs_le`,
  `Papers.arxiv_2410_12421.step6_rayleigh_of_sqrt_eps`.
* `Papers.arxiv_2410_12421.step7_skew_part_guard`,
  `Papers.arxiv_2410_12421.step7_real_eigenspace_residual`.
* `Papers.arxiv_2410_12421.blockColMatrix`,
  `Papers.arxiv_2410_12421.blockColMatrix_transpose_mul_self`,
  `Papers.arxiv_2410_12421.step8_block_residual_sq`,
  `Papers.arxiv_2410_12421.step8_combined_residual_le`,
  `Papers.arxiv_2410_12421.step8_combined_residual_sum_le`,
  `Papers.arxiv_2410_12421.step8_orthogonal_combined_residual_le`.

## Source correspondence

- `ELA9957.tex`, Section 4.4, Section 4.5, and Appendix C:
  - `\label{thm:accuracy_real}`, `\label{app:theorem_proof}`: `set3ImagSep`, `set3RealPartGap`,
    `set3RealEigSpread`, `accuracy_real_zero_complex`, `accuracy_real`,
    `exists_isLeast_accuracy_real`, `sInf_accuracy_real_le`.
  - `\label{subsec:accuracy_cont}` Step 5: `step5_proj_optimal_norm`,
    `step5_cluster_residual_bound`.
  - `\label{subsec:accuracy_cont}` Step 6: `rayleigh_quotient_symm_eq`,
    `rayleigh_quotient_symm_sub_abs_le`, `rayleigh_quotient_normal_pair_eq`,
    `rayleigh_quotient_normal_pair_abs_le`, `step6_rayleigh_of_sqrt_eps`.
  - `\label{subsec:accuracy_cont}` Step 7: `step7_skew_part_guard`,
    `step7_real_eigenspace_residual`.
  - `\label{subsec:accuracy_cont}` Step 8: `blockColMatrix`, `blockColMatrix_transpose_mul_self`,
    `step8_block_residual_sq`, `step8_combined_residual_le`, `step8_combined_residual_sum_le`,
    `step8_orthogonal_combined_residual_le`.

## Formalization Notes

- `ELA9957.tex`, line 1191 prints `Ω * Vhat = Ehat` before bounding `‖E‖_F` (written `E` at
  line 1818).
- `ELA9957.tex`, line 1192 prints `\min_{\breve{R} ∈ O(2m)}` as a typographical error for `O(r)`
  (Appendix C, line 1834 uses `\breve{R} ∈ O(r)`). Because `skewPart (diagonal μ) = 0`, every
  `Rbreve ∈ O(r)` commutes with `skewPart (diagonal μ)`, so the corrected `O(r)` inequality holds
  literally with no commutator term.
- `ELA9957.tex`, line 1837 prints `X R` instead of `X \breve{R}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Sensitivity of Set 3 (Real Eigenvalues, `§4.4` and `Appendix C`) -/

section Set3Sensitivity

/-- Minimum imaginary-part separation `min_{i ∈ I} |b i|` of the complex conjugate eigenvalue pairs
from the real axis (`thm:accuracy_real`). -/
def set3ImagSep {p : ℕ} (hp : 0 < p) (b : Fin p → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i : Fin p ↦ |b i|)

/-- Definitional expansion of `set3ImagSep`. -/
theorem set3ImagSep_def {p : ℕ} (hp : 0 < p) (b : Fin p → ℝ) :
    set3ImagSep hp b = Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i : Fin p ↦ |b i|) := by
  rfl

/-- `set3ImagSep hp b` is bounded above by every `|b i|`. -/
theorem set3ImagSep_le {p : ℕ} (hp : 0 < p) (b : Fin p → ℝ) (i : Fin p) :
    set3ImagSep hp b ≤ |b i| :=
  Finset.inf'_le (fun j : Fin p ↦ |b j|) (Finset.mem_univ i)

/-- `set3ImagSep hp b` is always nonnegative. -/
@[simp]
theorem set3ImagSep_nonneg {p : ℕ} (hp : 0 < p) (b : Fin p → ℝ) :
    0 ≤ set3ImagSep hp b :=
  (Finset.le_inf'_iff _ _).mpr fun i _ ↦ abs_nonneg (b i)

/-- `set3ImagSep hp b` is strictly positive whenever every `|b i|` is strictly positive. -/
theorem set3ImagSep_pos {p : ℕ} (hp : 0 < p) {b : Fin p → ℝ} (hb : ∀ i : Fin p, 0 < |b i|) :
    0 < set3ImagSep hp b :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hb i

/-- Maximum real-part gap `max_{i ∈ I, k ∈ K} |a i - μ k|` between complex-pair real parts and real
eigenvalues (`thm:accuracy_real`). -/
def set3RealPartGap {p r : ℕ} (a : Fin p → ℝ) (μ : Fin r → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin p × Fin r)).sup fun ik ↦ ‖a ik.1 - μ ik.2‖₊ : NNReal)

/-- Definitional expansion of `set3RealPartGap`. -/
theorem set3RealPartGap_def {p r : ℕ} (a : Fin p → ℝ) (μ : Fin r → ℝ) :
    set3RealPartGap a μ =
      ((Finset.univ : Finset (Fin p × Fin r)).sup fun ik ↦ ‖a ik.1 - μ ik.2‖₊ : NNReal) := by
  rfl

/-- `set3RealPartGap a μ` is always nonnegative. -/
@[simp]
theorem set3RealPartGap_nonneg {p r : ℕ} (a : Fin p → ℝ) (μ : Fin r → ℝ) :
    0 ≤ set3RealPartGap a μ :=
  NNReal.coe_nonneg _

/-- Every real-part difference `|a i - μ k|` is bounded by `set3RealPartGap a μ`. -/
theorem le_set3RealPartGap {p r : ℕ} (a : Fin p → ℝ) (μ : Fin r → ℝ) (i : Fin p) (k : Fin r) :
    |a i - μ k| ≤ set3RealPartGap a μ := by
  rw [set3RealPartGap_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun ik : Fin p × Fin r ↦ ‖a ik.1 - μ ik.2‖₊) (Finset.mem_univ (i, k)))

/-- Maximum real-eigenvalue spread `max_{k₁, k₂ ∈ K} |μ k₁ - μ k₂|` (`thm:accuracy_real`). -/
def set3RealEigSpread {r : ℕ} (μ : Fin r → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin r × Fin r)).sup fun ks ↦ ‖μ ks.1 - μ ks.2‖₊ : NNReal)

/-- Definitional expansion of `set3RealEigSpread`. -/
theorem set3RealEigSpread_def {r : ℕ} (μ : Fin r → ℝ) :
    set3RealEigSpread μ =
      ((Finset.univ : Finset (Fin r × Fin r)).sup fun ks ↦ ‖μ ks.1 - μ ks.2‖₊ : NNReal) := by
  rfl

/-- `set3RealEigSpread μ` is always nonnegative. -/
@[simp]
theorem set3RealEigSpread_nonneg {r : ℕ} (μ : Fin r → ℝ) :
    0 ≤ set3RealEigSpread μ :=
  NNReal.coe_nonneg _

/-- Every real-eigenvalue difference `|μ k₁ - μ k₂|` is bounded by `set3RealEigSpread μ`. -/
theorem le_set3RealEigSpread {r : ℕ} (μ : Fin r → ℝ) (k₁ k₂ : Fin r) :
    |μ k₁ - μ k₂| ≤ set3RealEigSpread μ := by
  rw [set3RealEigSpread_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun ks : Fin r × Fin r ↦ ‖μ ks.1 - μ ks.2‖₊) (Finset.mem_univ (k₁, k₂)))

/-- The spread vanishes when all real eigenvalues are equal. -/
theorem set3RealEigSpread_eq_zero_of_const {r : ℕ} {μ : Fin r → ℝ} {c : ℝ}
    (hμ : ∀ k : Fin r, μ k = c) :
    set3RealEigSpread μ = 0 := by
  rw [set3RealEigSpread_def]
  have h0 : ((Finset.univ : Finset (Fin r × Fin r)).sup fun ks ↦ ‖μ ks.1 - μ ks.2‖₊) = 0 :=
    le_antisymm (Finset.sup_le fun ks _ ↦ by simp [hμ]) bot_le
  simp [h0]

private def set3SplitEquiv (p r : ℕ) : (Fin p ⊕ Fin p) ⊕ Fin r ≃ Fin p ⊕ Fin r ⊕ Fin p where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inr i)
    | Sum.inr k => Sum.inr (Sum.inl k)
  invFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inl k) => Sum.inr k
    | Sum.inr (Sum.inr i) => Sum.inl (Sum.inr i)
  left_inv x := by rcases x with (i | i) | k <;> rfl
  right_inv x := by rcases x with i | k | i <;> rfl

private lemma symPart_conj_orth {n : Type*} [Fintype n] (Q S : Matrix n n ℝ) :
    symPart (Q * S * Qᵀ) = Q * symPart S * Qᵀ := by
  have h1 : ∀ M : Matrix n n ℝ, symPart M = (2⁻¹ : ℝ) • (M + Mᵀ) := fun M ↦ by
    ext i j; simp [symPart_apply]
  have hT : (Q * S * Qᵀ)ᵀ = Q * Sᵀ * Qᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h1, h1, hT, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]

private lemma submatrix_transpose_mul_self_equiv {m n k : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : Matrix n k ℝ) :
    (M.submatrix e id)ᵀ * M.submatrix e id = Mᵀ * M := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  exact Fintype.sum_equiv e (fun x ↦ M (e x) c₁ * M (e x) c₂) (fun y ↦ M y c₁ * M y c₂)
    fun _ ↦ rfl

private lemma transpose_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ ∈ orthogonalGroup n ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hQ

private lemma symPart_realNormalSchurBlock_split {p r : ℕ} (a b : Fin p → ℝ) (μ : Fin r → ℝ) :
    (symPart (realNormalSchurBlock a b μ)).submatrix (set3SplitEquiv p r) (set3SplitEquiv p r) =
      fromBlocks (diagonal (Sum.elim a a)) 0 0 (diagonal μ) := by
  rw [realNormalSchurBlock_symPart]
  ext ((i | i) | k) ((j | j) | l) <;> simp [set3SplitEquiv, diagonal_apply]

private lemma skewPart_realNormalSchurBlock_split {p r : ℕ} (a b : Fin p → ℝ) (μ : Fin r → ℝ) :
    (skewPart (realNormalSchurBlock a b μ)).submatrix (set3SplitEquiv p r) (set3SplitEquiv p r) =
      fromBlocks (skewDiagBlock b) 0 0 0 := by
  rw [realNormalSchurBlock_skewPart]
  ext ((i | i) | k) ((j | j) | l) <;>
    simp [set3SplitEquiv, skewDiagBlock_def, diagonal_apply]
  split_ifs <;> simp

private lemma frobenius_norm_diagonal_sylvester_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (d₁ : α → ℝ) (d₂ : β → ℝ) (Y : Matrix α β ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hgap : ∀ i j, |d₁ i - d₂ j| ≤ M) :
    ‖diagonal d₁ * Y - Y * diagonal d₂‖ ≤ M * ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  rw [show d₁ i * Y i j - Y i j * d₂ j = (d₁ i - d₂ j) * Y i j by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (hgap i j)) (sq_nonneg _)

/-- When `A` has no complex-conjugate eigenvalue pairs (`p = 0`), every Stiefel basis
`Vhat : Matrix n (Fin r) ℝ` can be orthogonally aligned to diagonalize `A` with zero residual. -/
theorem accuracy_real_zero_complex {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℕ} (e : Fin 0 ⊕ Fin r ⊕ Fin 0 ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {a b : Fin 0 → ℝ} {μ : Fin r → ℝ}
    (hA : A = Q * (realNormalSchurBlock a b μ).submatrix e.symm e.symm * Qᵀ)
    {Vhat : Matrix n (Fin r) ℝ} (hVhat : Vhatᵀ * Vhat = 1) :
    ∃ Rbreve ∈ orthogonalGroup (Fin r) ℝ,
      A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ = 0 := by
  let e_r : Fin r ≃ n :=
    { toFun := fun k ↦ e (Sum.inr (Sum.inl k))
      invFun := fun x ↦ match e.symm x with
        | Sum.inl i => Fin.elim0 i
        | Sum.inr (Sum.inl k) => k
        | Sum.inr (Sum.inr i) => Fin.elim0 i
      left_inv := fun k ↦ by simp
      right_inv := fun x ↦ by
        rcases h : e.symm x with i | k | i
        · exact Fin.elim0 i
        · simpa [h] using e.apply_symm_apply x
        · exact Fin.elim0 i }
  let W : Matrix (Fin r) (Fin r) ℝ := (Qᵀ * Vhat).submatrix e_r id
  have hQQT : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hWTW : Wᵀ * W = 1 := by
    calc Wᵀ * W = (Qᵀ * Vhat)ᵀ * (Qᵀ * Vhat) := submatrix_transpose_mul_self_equiv e_r (Qᵀ * Vhat)
      _ = Vhatᵀ * (Q * Qᵀ) * Vhat := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hQQT, Matrix.mul_one, hVhat]
  have hW_mem : W ∈ orthogonalGroup (Fin r) ℝ := (mem_orthogonalGroup_iff' _ _).mpr hWTW
  have hWWT : W * Wᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hW_mem
  refine ⟨Wᵀ, transpose_mem_orthogonalGroup hW_mem, ?_⟩
  rw [sub_eq_zero, hA]
  have hQTVW : Qᵀ * (Vhat * Wᵀ) = (1 : Matrix (Fin r) (Fin r) ℝ).submatrix e_r.symm id := by
    ext x j
    have hx : x = e_r (e_r.symm x) := (e_r.apply_symm_apply x).symm
    rw [← Matrix.mul_assoc, hx]
    have hmul : ((Qᵀ * Vhat) * Wᵀ) (e_r (e_r.symm x)) j = (W * Wᵀ) (e_r.symm x) j := by
      simp only [Matrix.mul_apply, W, submatrix_apply, id_eq]
    rw [hmul, hWWT]
    simp [Matrix.one_apply]
  have hS : (realNormalSchurBlock a b μ).submatrix e.symm e.symm *
      (1 : Matrix (Fin r) (Fin r) ℝ).submatrix e_r.symm id =
      (1 : Matrix (Fin r) (Fin r) ℝ).submatrix e_r.symm id * diagonal μ := by
    ext x j
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, diagonal_apply]
    rw [Finset.sum_eq_single (e_r j)]
    · rw [Finset.sum_eq_single (e_r.symm x)]
      · have hsym : e.symm (e_r j) = Sum.inr (Sum.inl j) := by simp [e_r]
        have hx : e.symm x = Sum.inr (Sum.inl (e_r.symm x)) := by
          have := congrArg e.symm (e_r.apply_symm_apply x)
          simpa [e_r] using this.symm
        rw [hx, hsym, realNormalSchurBlock_inr_inl_inr_inl]
        by_cases h : e_r.symm x = j <;> simp [h]
      · intro k _ hk; simp [hk.symm]
      · simp
    · intro y _ hy
      have hne : e_r.symm y ≠ j := fun h ↦ hy (by rw [← h, e_r.apply_symm_apply])
      simp [hne]
    · simp
  calc Q * (realNormalSchurBlock a b μ).submatrix e.symm e.symm * Qᵀ * (Vhat * Wᵀ)
      = Q * ((realNormalSchurBlock a b μ).submatrix e.symm e.symm * (Qᵀ * (Vhat * Wᵀ))) := by
        simp only [Matrix.mul_assoc]
    _ = Q * ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e_r.symm id * diagonal μ) := by
        rw [hQTVW, hS]
    _ = Q * (Qᵀ * (Vhat * Wᵀ)) * diagonal μ := by rw [← hQTVW]; simp only [Matrix.mul_assoc]
    _ = (Q * Qᵀ) * (Vhat * Wᵀ) * diagonal μ := by simp only [Matrix.mul_assoc]
    _ = Vhat * Wᵀ * diagonal μ := by rw [hQQT, Matrix.one_mul]

/-- Sensitivity of the real-eigenvalue invariant subspace (Set 3, `thm:accuracy_real` and
`app:theorem_proof` with the corrected orthogonal group `O(r)`). -/
theorem accuracy_real {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (hp : 0 < p) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    {Vhat : Matrix n (Fin r) ℝ} (hVhat : Vhatᵀ * Vhat = 1)
    {τ ε_m : ℝ} (hres : ‖skewPart A * Vhat‖ ≤ τ * ε_m * ‖A‖) :
    let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
    let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let M_IK : ℝ := set3RealPartGap a μ
    let M_KK : ℝ := set3RealEigSpread μ
    let sep : ℝ := set3ImagSep hp b
    let err : ℝ := τ * ε_m * ‖A‖
    ∃ Rbreve ∈ orthogonalGroup (Fin r) ℝ,
      ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖ ≤
        err * (1 + M_IK / sep + err * M_KK / sep ^ 2) := by
  intro a b M_IK M_KK sep err
  have hb_pos : ∀ j : Fin p, 0 < b j := fun j ↦
    mul_pos (hlam j) (Real.sin_pos_of_pos_of_lt_pi (hθ j).1 (hθ j).2)
  have hsep_pos : 0 < sep := set3ImagSep_pos hp fun j ↦ abs_pos.mpr (hb_pos j).ne'
  have herr_nonneg : 0 ≤ err := (norm_nonneg _).trans hres
  let S₀ : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ := realNormalSchurBlock a b μ
  let S : Matrix n n ℝ := S₀.submatrix e.symm e.symm
  let e' : (Fin p ⊕ Fin p) ⊕ Fin r ≃ n := (set3SplitEquiv p r).trans e
  have hQQT : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  let X : Matrix ((Fin p ⊕ Fin p) ⊕ Fin r) (Fin r) ℝ := (Qᵀ * Vhat).submatrix e' id
  have hXTX : Xᵀ * X = 1 := by
    calc Xᵀ * X = (Qᵀ * Vhat)ᵀ * (Qᵀ * Vhat) := submatrix_transpose_mul_self_equiv e' (Qᵀ * Vhat)
      _ = Vhatᵀ * (Q * Qᵀ) * Vhat := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hQQT, Matrix.mul_one, hVhat]
  let X_IK : Matrix (Fin p ⊕ Fin p) (Fin r) ℝ := X.submatrix Sum.inl id
  let X_KK : Matrix (Fin r) (Fin r) ℝ := X.submatrix Sum.inr id
  have hX_split : X_IKᵀ * X_IK + X_KKᵀ * X_KK = 1 := by
    rw [← transpose_mul_self_split_rows X, hXTX]
  obtain ⟨Rbreve, hR_mem, _, hYR_le⟩ := svd_procrustes_sub_one_le X_IK X_KK hX_split
  have hskew_sub : (skewPart S).submatrix e' e' = fromBlocks (skewDiagBlock b) 0 0 0 := by
    have h1 : skewPart S = (skewPart S₀).submatrix e.symm e.symm := by
      ext x y; simp [S, skewPart_apply]
    rw [h1, submatrix_submatrix]
    have heq : (e.symm ∘ e') = set3SplitEquiv p r := by ext x; simp [e']
    rw [heq]
    exact skewPart_realNormalSchurBlock_split a b μ
  have hE_norm : ‖(skewPart S).submatrix e' e' * X‖ = ‖skewPart A * Vhat‖ := by
    have hmul : (skewPart S).submatrix e' e' * X = (skewPart S * (Qᵀ * Vhat)).submatrix e' id :=
      submatrix_mul_equiv (skewPart S) (Qᵀ * Vhat) e' e' id
    have hsub_n : ‖(skewPart S * (Qᵀ * Vhat)).submatrix e' id‖ = ‖skewPart S * (Qᵀ * Vhat)‖ := by
      simpa using frobenius_norm_submatrix_equiv (skewPart S * (Qᵀ * Vhat)) e' (Equiv.refl (Fin r))
    rw [hmul, hsub_n, ← frobenius_norm_orthogonal_mul hQ (skewPart S * (Qᵀ * Vhat))]
    have hA_skew : skewPart A * Vhat = Q * (skewPart S * (Qᵀ * Vhat)) := by
      rw [hA, skewPart_conj_orth]; simp only [Matrix.mul_assoc]; rfl
    rw [hA_skew]
  have hX_IK_sq : sep ^ 2 * ‖X_IK‖ ^ 2 ≤ ‖skewPart A * Vhat‖ ^ 2 := by
    rw [← hE_norm]
    conv_rhs => rw [frobenius_norm_split_rows]
    have htop_eq : ((skewPart S).submatrix e' e' * X).submatrix Sum.inl id =
        skewDiagBlock b * X_IK := by
      rw [hskew_sub]
      ext x k
      simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_sum_type,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, X_IK]
    have htop_sq : sep ^ 2 * ‖X_IK‖ ^ 2 ≤ ‖skewDiagBlock b * X_IK‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type,
        Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hl : (skewDiagBlock b * X_IK) (Sum.inl i) k = -b i * X_IK (Sum.inr i) k := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, skewDiagBlock_inl_inl,
          skewDiagBlock_inl_inr, zero_mul, Finset.sum_const_zero, zero_add, neg_mul]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji.symm]) (by simp)]
        simp [diagonal_apply_eq]
      have hr : (skewDiagBlock b * X_IK) (Sum.inr i) k = b i * X_IK (Sum.inl i) k := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, skewDiagBlock_inr_inl,
          skewDiagBlock_inr_inr, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji.symm]) (by simp)]
        simp [diagonal_apply_eq]
      rw [hl, hr, ← two_by_one_skew_sylvester_sq]
      have hsep_le : sep ^ 2 ≤ b i ^ 2 := by
        simpa [sq_abs] using (sq_le_sq₀ hsep_pos.le (abs_nonneg _)).mpr (set3ImagSep_le hp b i)
      calc sep ^ 2 * X_IK (Sum.inl i) k ^ 2 + sep ^ 2 * X_IK (Sum.inr i) k ^ 2
          = sep ^ 2 * (X_IK (Sum.inl i) k ^ 2 + X_IK (Sum.inr i) k ^ 2) := by ring
        _ ≤ b i ^ 2 * (X_IK (Sum.inl i) k ^ 2 + X_IK (Sum.inr i) k ^ 2) :=
          mul_le_mul_of_nonneg_right hsep_le (by positivity)
    rw [htop_eq]
    linarith [sq_nonneg ‖((skewPart S).submatrix e' e' * X).submatrix Sum.inr id‖]
  have hX_IK_le : ‖X_IK‖ ≤ err / sep := by
    have hmul : sep * ‖X_IK‖ ≤ ‖skewPart A * Vhat‖ :=
      (sq_le_sq₀ (mul_nonneg hsep_pos.le (norm_nonneg _)) (norm_nonneg _)).mp (by
        rw [mul_pow]; exact hX_IK_sq)
    exact (le_div_iff₀ hsep_pos).mpr (by linarith [hres])
  have hYR_err : ‖X_KK * Rbreve - 1‖ ≤ err ^ 2 / sep ^ 2 := by
    calc ‖X_KK * Rbreve - 1‖ ≤ ‖X_IK‖ ^ 2 := hYR_le
      _ ≤ (err / sep) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (div_nonneg herr_nonneg hsep_pos.le)).mpr
          hX_IK_le
      _ = err ^ 2 / sep ^ 2 := div_pow err sep 2
  have hsym_sub : (symPart S).submatrix e' e' =
      fromBlocks (diagonal (Sum.elim a a)) 0 0 (diagonal μ) := by
    have h1 : symPart S = (symPart S₀).submatrix e.symm e.symm := by
      ext x y; simp [S, symPart_apply]
    rw [h1, submatrix_submatrix]
    have heq : (e.symm ∘ e') = set3SplitEquiv p r := by ext x; simp [e']
    rw [heq]
    exact symPart_realNormalSchurBlock_split a b μ
  let M_sym : Matrix ((Fin p ⊕ Fin p) ⊕ Fin r) (Fin r) ℝ :=
    (symPart S).submatrix e' e' * (X * Rbreve) - (X * Rbreve) * diagonal μ
  have hsym_norm :
      ‖symPart A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖ = ‖M_sym‖ := by
    have h1 : symPart A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ =
        Q * (symPart S * (Qᵀ * Vhat * Rbreve) - (Qᵀ * Vhat * Rbreve) * diagonal μ) := by
      rw [hA, symPart_conj_orth, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQQT, Matrix.one_mul]
    rw [h1, frobenius_norm_orthogonal_mul hQ]
    have hsub_n : ‖(symPart S * (Qᵀ * Vhat * Rbreve) -
        (Qᵀ * Vhat * Rbreve) * diagonal μ).submatrix e' id‖ =
        ‖symPart S * (Qᵀ * Vhat * Rbreve) - (Qᵀ * Vhat * Rbreve) * diagonal μ‖ := by
      simpa using frobenius_norm_submatrix_equiv
        (symPart S * (Qᵀ * Vhat * Rbreve) - (Qᵀ * Vhat * Rbreve) * diagonal μ) e'
        (Equiv.refl (Fin r))
    rw [← hsub_n]
    congr 1
    have hXR : (Qᵀ * Vhat * Rbreve).submatrix e' id = X * Rbreve := by
      ext x k; simp [X, Matrix.mul_apply]
    have hsub1 : (symPart S * (Qᵀ * Vhat * Rbreve)).submatrix e' id =
        (symPart S).submatrix e' e' * (X * Rbreve) := by
      rw [← hXR]
      exact (submatrix_mul_equiv (symPart S) (Qᵀ * Vhat * Rbreve) e' e' id).symm
    have hsub2 : ((Qᵀ * Vhat * Rbreve) * diagonal μ).submatrix e' id =
        (X * Rbreve) * diagonal μ := by
      ext x k; simp [X, Matrix.mul_apply]
    ext x k
    change (symPart S * (Qᵀ * Vhat * Rbreve)).submatrix e' id x k -
        ((Qᵀ * Vhat * Rbreve) * diagonal μ).submatrix e' id x k = M_sym x k
    rw [hsub1, hsub2]; rfl
  have hM1_eq : M_sym.submatrix Sum.inl id =
      diagonal (Sum.elim a a) * (X_IK * Rbreve) - (X_IK * Rbreve) * diagonal μ := by
    ext x k
    simp only [M_sym, submatrix_apply, id_eq, Matrix.sub_apply, hsym_sub, Matrix.mul_apply,
      Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, X_IK]
  have hM2_eq : M_sym.submatrix Sum.inr id =
      diagonal μ * (X_KK * Rbreve - 1) - (X_KK * Rbreve - 1) * diagonal μ := by
    have hcomm : diagonal μ * (X_KK * Rbreve - 1) - (X_KK * Rbreve - 1) * diagonal μ =
        diagonal μ * (X_KK * Rbreve) - (X_KK * Rbreve) * diagonal μ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hcomm]
    ext k₁ k₂
    simp only [M_sym, submatrix_apply, id_eq, Matrix.sub_apply, hsym_sub, Matrix.mul_apply,
      Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, X_KK]
  have hM1_le : ‖M_sym.submatrix Sum.inl id‖ ≤ M_IK * ‖X_IK‖ := by
    rw [hM1_eq, ← frobenius_norm_mul_orthogonal X_IK hR_mem]
    refine frobenius_norm_diagonal_sylvester_le (Sum.elim a a) μ (X_IK * Rbreve)
      (set3RealPartGap_nonneg a μ) fun x k ↦ ?_
    cases x <;> exact le_set3RealPartGap a μ _ k
  have hM2_le : ‖M_sym.submatrix Sum.inr id‖ ≤ M_KK * ‖X_KK * Rbreve - 1‖ := by
    rw [hM2_eq]
    exact frobenius_norm_diagonal_sylvester_le μ μ (X_KK * Rbreve - 1)
      (set3RealEigSpread_nonneg μ) fun k₁ k₂ ↦ le_set3RealEigSpread μ k₁ k₂
  have hM_sym_le : ‖M_sym‖ ≤ ‖M_sym.submatrix Sum.inl id‖ + ‖M_sym.submatrix Sum.inr id‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [frobenius_norm_split_rows M_sym]
    nlinarith [norm_nonneg (M_sym.submatrix Sum.inl id), norm_nonneg (M_sym.submatrix Sum.inr id)]
  have hskew_term : ‖skewPart A * (Vhat * Rbreve)‖ ≤ err := by
    rw [← Matrix.mul_assoc, frobenius_norm_mul_orthogonal _ hR_mem]
    exact hres
  have hsplit_A : A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ =
      (symPart A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ) +
        skewPart A * (Vhat * Rbreve) := by
    have hA' : A = symPart A + skewPart A := (symPart_add_skewPart A).symm
    conv_lhs => rw [hA']
    rw [Matrix.add_mul]; abel
  refine ⟨Rbreve, hR_mem, ?_⟩
  calc ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖
      ≤ ‖symPart A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖ +
          ‖skewPart A * (Vhat * Rbreve)‖ := by rw [hsplit_A]; exact norm_add_le _ _
    _ = ‖M_sym‖ + ‖skewPart A * (Vhat * Rbreve)‖ := by rw [hsym_norm]
    _ ≤ (‖M_sym.submatrix Sum.inl id‖ + ‖M_sym.submatrix Sum.inr id‖) + err := by
        linarith [hM_sym_le, hskew_term]
    _ ≤ M_IK * (err / sep) + M_KK * (err ^ 2 / sep ^ 2) + err := by
        have h1 : M_IK * ‖X_IK‖ ≤ M_IK * (err / sep) :=
          mul_le_mul_of_nonneg_left hX_IK_le (set3RealPartGap_nonneg a μ)
        have h2 : M_KK * ‖X_KK * Rbreve - 1‖ ≤ M_KK * (err ^ 2 / sep ^ 2) :=
          mul_le_mul_of_nonneg_left hYR_err (set3RealEigSpread_nonneg μ)
        linarith [hM1_le, hM2_le]
    _ = err * (1 + M_IK / sep + err * M_KK / sep ^ 2) := by ring

/-- The Set 3 residual functional `Rbreve ↦ ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖`
attains its minimum over the compact orthogonal group `O(r)`. -/
theorem exists_isLeast_accuracy_real {n : Type*} [Fintype n]
    {r : ℕ} (A : Matrix n n ℝ) (Vhat : Matrix n (Fin r) ℝ) (μ : Fin r → ℝ) :
    ∃ Rbreve ∈ orthogonalGroup (Fin r) ℝ,
      IsLeast
        ((fun R : Matrix (Fin r) (Fin r) ℝ ↦ ‖A * (Vhat * R) - (Vhat * R) * diagonal μ‖) ''
          (orthogonalGroup (Fin r) ℝ : Set (Matrix (Fin r) (Fin r) ℝ)))
        ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖ := by
  have hst : (orthogonalGroup (Fin r) ℝ : Set (Matrix (Fin r) (Fin r) ℝ)) =
      stiefelMatrixSet (Fin r) (Fin r) := by
    ext R
    rw [SetLike.mem_coe, mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
      mem_orthogonalGroup_iff']
  have hne : (orthogonalGroup (Fin r) ℝ : Set (Matrix (Fin r) (Fin r) ℝ)).Nonempty :=
    ⟨1, one_mem _⟩
  have hcomp : IsCompact (orthogonalGroup (Fin r) ℝ : Set (Matrix (Fin r) (Fin r) ℝ)) := by
    rw [hst]; exact isCompact_stiefelMatrixSet (Fin r) (Fin r)
  let L : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] Matrix n (Fin r) ℝ :=
    { toFun := fun R ↦ A * (Vhat * R) - (Vhat * R) * diagonal μ
      map_add' := fun R₁ R₂ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c R ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] }
  have hcont : Continuous fun R : Matrix (Fin r) (Fin r) ℝ ↦
      ‖A * (Vhat * R) - (Vhat * R) * diagonal μ‖ :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  obtain ⟨Rbreve, hR_mem, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨Rbreve, hR_mem, ⟨Rbreve, hR_mem, rfl⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact hmin hR

/-- Minimum-form statement of `thm:accuracy_real`: the infimum (attained minimum) over `O(r)`
satisfies the Set 3 sensitivity bound. -/
theorem sInf_accuracy_real_le {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (hp : 0 < p) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    {Vhat : Matrix n (Fin r) ℝ} (hVhat : Vhatᵀ * Vhat = 1)
    {τ ε_m : ℝ} (hres : ‖skewPart A * Vhat‖ ≤ τ * ε_m * ‖A‖) :
    let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
    let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let M_IK : ℝ := set3RealPartGap a μ
    let M_KK : ℝ := set3RealEigSpread μ
    let sep : ℝ := set3ImagSep hp b
    let err : ℝ := τ * ε_m * ‖A‖
    sInf ((fun Rbreve : Matrix (Fin r) (Fin r) ℝ ↦
        ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal μ‖) ''
      (orthogonalGroup (Fin r) ℝ : Set (Matrix (Fin r) (Fin r) ℝ))) ≤
      err * (1 + M_IK / sep + err * M_KK / sep ^ 2) := by
  intro a b M_IK M_KK sep err
  obtain ⟨Rbreve, hR_mem, hle⟩ := accuracy_real hp e hQ hlam hθ hA hVhat hres
  have hbdd : BddBelow ((fun R : Matrix (Fin r) (Fin r) ℝ ↦
      ‖A * (Vhat * R) - (Vhat * R) * diagonal μ‖) ''
      (orthogonalGroup (Fin r) ℝ : Set (Matrix (Fin r) (Fin r) ℝ))) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le hbdd ⟨Rbreve, hR_mem, rfl⟩).trans hle

end Set3Sensitivity

/-! ### 2. Analysis of Steps 5 to 8 (`§4.5`, `subsec:accuracy_cont`) -/

section StepsFiveToEight

/-- Step 5 Rayleigh–Ritz projection optimality (`§4.5`): for any Stiefel matrix `Vhat`
(`Vhatᵀ * Vhat = 1`), the projected matrix `M = Vhatᵀ * A * Vhat` minimizes the Frobenius residual
`‖A * Vhat - Vhat * B‖_F` over all `k × k` matrices `B`. -/
theorem step5_proj_optimal_norm {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) {Vhat : Matrix n k ℝ} (hVhat : Vhatᵀ * Vhat = 1) (B : Matrix k k ℝ) :
    ‖A * Vhat - Vhat * (Vhatᵀ * A * Vhat)‖ ≤ ‖A * Vhat - Vhat * B‖ := by
  let R₀ : Matrix n k ℝ := A * Vhat - Vhat * (Vhatᵀ * A * Vhat)
  let D : Matrix k k ℝ := Vhatᵀ * A * Vhat - B
  have hsum : A * Vhat - Vhat * B = R₀ + Vhat * D := by
    simp only [R₀, D, Matrix.mul_sub]; abel
  have horth : Vhatᵀ * R₀ = 0 := by
    simp only [R₀, Matrix.mul_sub, ← Matrix.mul_assoc Vhatᵀ Vhat, hVhat, Matrix.one_mul,
      ← Matrix.mul_assoc Vhatᵀ A Vhat, sub_self]
  have hcross1 : (Vhat * D)ᵀ * R₀ = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, horth, Matrix.mul_zero]
  have hcross2 : R₀ᵀ * (Vhat * D) = 0 := by
    have hT := congrArg transpose hcross1
    simpa [transpose_mul, transpose_transpose] using hT
  have hcross : ∑ i : n, ∑ j : k, R₀ i j * (Vhat * D) i j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congrFun (congrFun hcross2 j) j
    simpa [Matrix.mul_apply, transpose_apply] using hj
  have hsq : ‖A * Vhat - Vhat * B‖ ^ 2 = ‖R₀‖ ^ 2 + ‖Vhat * D‖ ^ 2 := by
    rw [hsum, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
      frobenius_norm_sq_eq_sum_sq]
    have hexp : ∑ i : n, ∑ j : k, (R₀ i j + (Vhat * D) i j) ^ 2 =
        (∑ i : n, ∑ j : k, R₀ i j ^ 2) + 2 * (∑ i : n, ∑ j : k, R₀ i j * (Vhat * D) i j) +
          ∑ i : n, ∑ j : k, (Vhat * D) i j ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    simpa [Matrix.add_apply, hcross] using hexp
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [sq_nonneg ‖Vhat * D‖]

/-- Step 5 cluster residual assembly (`§4.5`): combining an approximate invariant subspace
`‖A * Vhat - Vhat * (Vhatᵀ * A * Vhat)‖ ≤ δ_V` with a real Schur decomposition
`‖Vhatᵀ * A * Vhat - R * S_tilde * Rᵀ‖ ≤ η` (`R ∈ O(k)`) preserves orthonormality and yields
`‖A * (Vhat * R) - (Vhat * R) * S_tilde‖ ≤ δ_V + η`. -/
theorem step5_cluster_residual_bound {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {Vhat : Matrix n k ℝ} {R S_tilde : Matrix k k ℝ} {δ_V η : ℝ}
    (hVhat : Vhatᵀ * Vhat = 1) (hR : R ∈ orthogonalGroup k ℝ)
    (hV_res : ‖A * Vhat - Vhat * (Vhatᵀ * A * Vhat)‖ ≤ δ_V)
    (hM_res : ‖Vhatᵀ * A * Vhat - R * S_tilde * Rᵀ‖ ≤ η) :
    ‖A * (Vhat * R) - (Vhat * R) * S_tilde‖ ≤ δ_V + η ∧ (Vhat * R)ᵀ * (Vhat * R) = 1 := by
  have hRTR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ _).mp hR
  have horth : (Vhat * R)ᵀ * (Vhat * R) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vhatᵀ Vhat R, hVhat, Matrix.one_mul,
      hRTR]
  have hdecomp : A * (Vhat * R) - (Vhat * R) * S_tilde =
      (A * Vhat - Vhat * (Vhatᵀ * A * Vhat)) * R +
        Vhat * ((Vhatᵀ * A * Vhat - R * S_tilde * Rᵀ) * R) := by
    have hRS : (R * S_tilde * Rᵀ) * R = R * S_tilde := by
      rw [Matrix.mul_assoc (R * S_tilde), hRTR, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, hRS]
    simp only [Matrix.mul_assoc]; abel
  refine ⟨?_, horth⟩
  calc ‖A * (Vhat * R) - (Vhat * R) * S_tilde‖
      ≤ ‖(A * Vhat - Vhat * (Vhatᵀ * A * Vhat)) * R‖ +
          ‖Vhat * ((Vhatᵀ * A * Vhat - R * S_tilde * Rᵀ) * R)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = ‖A * Vhat - Vhat * (Vhatᵀ * A * Vhat)‖ + ‖Vhatᵀ * A * Vhat - R * S_tilde * Rᵀ‖ := by
        rw [frobenius_norm_mul_orthogonal _ hR, frobenius_norm_stiefel_mul hVhat,
          frobenius_norm_mul_orthogonal _ hR]
    _ ≤ δ_V + η := add_le_add hV_res hM_res

/-- Quadratic Rayleigh-quotient error identity for a symmetric matrix `H` (`§4.5`, Step 6). -/
theorem rayleigh_quotient_symm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : Hᵀ = H) {q qhat : n → ℝ} {μ : ℝ}
    (hq : H *ᵥ q = μ • q) (hqhat : qhat ⬝ᵥ qhat = 1) :
    qhat ⬝ᵥ (H *ᵥ qhat) - μ = (qhat - q) ⬝ᵥ ((H - μ • 1) *ᵥ (qhat - q)) := by
  let K : Matrix n n ℝ := H - μ • 1
  have hKq : K *ᵥ q = 0 := by simp [K, sub_mulVec, smul_mulVec, hq]
  have hKT : Kᵀ = K := by simp [K, transpose_sub, transpose_smul, transpose_one, hH]
  have hqK : q ⬝ᵥ (K *ᵥ qhat) = 0 := by
    have h1 : q ⬝ᵥ (K *ᵥ qhat) = (Kᵀ *ᵥ q) ⬝ᵥ qhat := by
      rw [dotProduct_mulVec, mulVec_transpose]
    rw [h1, hKT, hKq, zero_dotProduct]
  have hqhatK : qhat ⬝ᵥ (K *ᵥ qhat) = qhat ⬝ᵥ (H *ᵥ qhat) - μ := by
    simp only [K, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hqhat, mul_one]
  rw [mulVec_sub, hKq, sub_zero, sub_dotProduct, hqK, sub_zero, hqhatK]

/-- Quadratic Rayleigh-quotient absolute error bound for a symmetric matrix `H` (`§4.5`, Step 6). -/
theorem rayleigh_quotient_symm_sub_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : Hᵀ = H) {q qhat : n → ℝ} {μ : ℝ}
    (hq : H *ᵥ q = μ • q) (hqhat : qhat ⬝ᵥ qhat = 1) :
    |qhat ⬝ᵥ (H *ᵥ qhat) - μ| ≤ ‖H - μ • 1‖ * ∑ i : n, (qhat i - q i) ^ 2 := by
  rw [rayleigh_quotient_symm_eq hH hq hqhat]
  have hsum_nn : 0 ≤ ∑ i : n, (qhat i - q i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hsum_nn)).mp ?_
  rw [sq_abs, mul_pow]
  have hcs : ((qhat - q) ⬝ᵥ ((H - μ • 1) *ᵥ (qhat - q))) ^ 2 ≤
      (∑ i : n, (qhat i - q i) ^ 2) * ∑ i : n, ((H - μ • 1) *ᵥ (qhat - q)) i ^ 2 := by
    simpa [dotProduct, Pi.sub_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ qhat i - q i)
        (fun i ↦ ((H - μ • 1) *ᵥ (qhat - q)) i)
  have hmv := euclidean_sq_mulVec_le_frobenius (H - μ • 1) (qhat - q)
  calc ((qhat - q) ⬝ᵥ ((H - μ • 1) *ᵥ (qhat - q))) ^ 2
      ≤ (∑ i : n, (qhat i - q i) ^ 2) * (‖H - μ • 1‖ ^ 2 * ∑ i : n, (qhat i - q i) ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left hmv hsum_nn)
    _ = ‖H - μ • 1‖ ^ 2 * (∑ i : n, (qhat i - q i) ^ 2) ^ 2 := by ring

/-- Matrix quadratic Rayleigh-quotient error identity on a `2 × 2` invariant plane of a symmetric
matrix `H` (`§4.5`, Step 6). -/
theorem rayleigh_quotient_normal_pair_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : Hᵀ = H) {Q₀ Qhat : Matrix n (Fin 2) ℝ} {a : ℝ}
    (hQ₀ : H * Q₀ = a • Q₀) (hQhat : Qhatᵀ * Qhat = 1) :
    Qhatᵀ * H * Qhat - a • 1 = (Qhat - Q₀)ᵀ * (H - a • 1) * (Qhat - Q₀) := by
  let K : Matrix n n ℝ := H - a • 1
  have hKQ₀ : K * Q₀ = 0 := by simp [K, Matrix.sub_mul, Matrix.smul_mul, hQ₀]
  have hKT : Kᵀ = K := by simp [K, transpose_sub, transpose_smul, transpose_one, hH]
  have hQ₀K : Q₀ᵀ * K = 0 := by
    have hT := congrArg transpose hKQ₀
    simpa [transpose_mul, hKT] using hT
  symm
  calc (Qhat - Q₀)ᵀ * K * (Qhat - Q₀)
      = (Qhatᵀ - Q₀ᵀ) * (K * Qhat - K * Q₀) := by
        rw [transpose_sub, Matrix.mul_assoc, Matrix.mul_sub]
    _ = (Qhatᵀ - Q₀ᵀ) * (K * Qhat) := by rw [hKQ₀, sub_zero]
    _ = Qhatᵀ * K * Qhat - (Q₀ᵀ * K) * Qhat := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Qhatᵀ * (H - a • 1) * Qhat := by rw [hQ₀K, Matrix.zero_mul, sub_zero]
    _ = Qhatᵀ * H * Qhat - a • 1 := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hQhat]

private lemma transpose_symPart_eq {n : Type*} (A : Matrix n n ℝ) :
    (symPart A)ᵀ = symPart A := by
  ext i j; simp [symPart_apply, add_comm]

private lemma diag_quad_eq_symPart {n k : Type*} [Fintype n]
    (A : Matrix n n ℝ) (Qhat : Matrix n k ℝ) (j : k) :
    (Qhatᵀ * A * Qhat) j j = (Qhatᵀ * symPart A * Qhat) j j := by
  have hA : A = symPart A + skewPart A := (symPart_add_skewPart A).symm
  have hskewT : (Qhatᵀ * skewPart A * Qhat)ᵀ = -(Qhatᵀ * skewPart A * Qhat) := by
    have hsk : (skewPart A)ᵀ = -skewPart A := by ext r c; simp [skewPart_apply]; ring
    rw [transpose_mul, transpose_mul, transpose_transpose, hsk, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hdiag0 : (Qhatᵀ * skewPart A * Qhat) j j = 0 := by
    have hjj := congrFun (congrFun hskewT j) j
    simp only [transpose_apply, Matrix.neg_apply] at hjj
    linarith
  conv_lhs => rw [hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hdiag0, add_zero]

/-- Per-column and averaged-trace quadratic Rayleigh-quotient error bounds on an approximate
`2 × 2` real Schur invariant plane (`§4.5`, Step 6). -/
theorem rayleigh_quotient_normal_pair_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {Q₀ Qhat : Matrix n (Fin 2) ℝ} {a : ℝ}
    (hQ₀ : symPart A * Q₀ = a • Q₀) (hQhat : Qhatᵀ * Qhat = 1) :
    (∀ j : Fin 2, |(Qhatᵀ * symPart A * Qhat) j j - a| ≤
      ‖symPart A - a • 1‖ * ∑ i : n, (Qhat i j - Q₀ i j) ^ 2) ∧
    |(1 / 2 : ℝ) * (Qhatᵀ * symPart A * Qhat).trace - a| ≤
      (1 / 2 : ℝ) * ‖symPart A - a • 1‖ * ‖Qhat - Q₀‖ ^ 2 := by
  have hcol : ∀ j : Fin 2, |(Qhatᵀ * symPart A * Qhat) j j - a| ≤
      ‖symPart A - a • 1‖ * ∑ i : n, (Qhat i j - Q₀ i j) ^ 2 := fun j ↦ by
    have hqj : symPart A *ᵥ (fun i ↦ Q₀ i j) = a • (fun i ↦ Q₀ i j) := by
      ext i
      have hi := congrFun (congrFun hQ₀ i) j
      simpa [mulVec, dotProduct, Matrix.mul_apply] using hi
    have hqhatj : (fun i ↦ Qhat i j) ⬝ᵥ (fun i ↦ Qhat i j) = 1 := by
      have hj := congrFun (congrFun hQhat j) j
      simpa [dotProduct, Matrix.mul_apply, transpose_apply] using hj
    have hray : (Qhatᵀ * symPart A * Qhat) j j =
        (fun i ↦ Qhat i j) ⬝ᵥ (symPart A *ᵥ (fun i ↦ Qhat i j)) := by
      simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hray]
    exact rayleigh_quotient_symm_sub_abs_le (transpose_symPart_eq A) hqj hqhatj
  refine ⟨hcol, ?_⟩
  have htr : (1 / 2 : ℝ) * (Qhatᵀ * symPart A * Qhat).trace - a =
      (1 / 2 : ℝ) * (((Qhatᵀ * symPart A * Qhat) 0 0 - a) +
        ((Qhatᵀ * symPart A * Qhat) 1 1 - a)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
  have hnorm_sq : ‖Qhat - Q₀‖ ^ 2 =
      (∑ i : n, (Qhat i 0 - Q₀ i 0) ^ 2) + ∑ i : n, (Qhat i 1 - Q₀ i 1) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.sum_univ_two, Matrix.sub_apply]
  rw [htr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |((Qhatᵀ * symPart A * Qhat) 0 0 - a) +
          ((Qhatᵀ * symPart A * Qhat) 1 1 - a)|
      ≤ (1 / 2 : ℝ) * (|(Qhatᵀ * symPart A * Qhat) 0 0 - a| +
          |(Qhatᵀ * symPart A * Qhat) 1 1 - a|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖symPart A - a • 1‖ * ∑ i : n, (Qhat i 0 - Q₀ i 0) ^ 2 +
          ‖symPart A - a • 1‖ * ∑ i : n, (Qhat i 1 - Q₀ i 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcol 0) (hcol 1)) (by norm_num)
    _ = (1 / 2 : ℝ) * ‖symPart A - a • 1‖ * ‖Qhat - Q₀‖ ^ 2 := by rw [hnorm_sq]; ring

/-- Step 6 `O(ε_m)` Rayleigh-quotient corollary (`§4.5`): an `O(√ε_m)` subspace error
`‖Qhat - Q₀‖ ≤ C * √ε_m` yields `O(ε_m)` absolute error on the real-part estimate
`(1 / 2) * tr(Qhatᵀ * A * Qhat)`. -/
theorem step6_rayleigh_of_sqrt_eps {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {Q₀ Qhat : Matrix n (Fin 2) ℝ} {a C ε_m : ℝ}
    (hQ₀ : symPart A * Q₀ = a • Q₀) (hQhat : Qhatᵀ * Qhat = 1)
    (hC : 0 ≤ C) (hε : 0 ≤ ε_m) (hdist : ‖Qhat - Q₀‖ ≤ C * Real.sqrt ε_m) :
    |(1 / 2 : ℝ) * (Qhatᵀ * A * Qhat).trace - a| ≤
      (1 / 2 : ℝ) * C ^ 2 * ε_m * ‖symPart A - a • 1‖ := by
  have htr_eq : (Qhatᵀ * A * Qhat).trace = (Qhatᵀ * symPart A * Qhat).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun j _ ↦ diag_quad_eq_symPart A Qhat j
  have hsq : ‖Qhat - Q₀‖ ^ 2 ≤ C ^ 2 * ε_m := by
    have h1 : ‖Qhat - Q₀‖ ^ 2 ≤ (C * Real.sqrt ε_m) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mpr hdist
    rwa [mul_pow, Real.sq_sqrt hε] at h1
  rw [htr_eq]
  calc |(1 / 2 : ℝ) * (Qhatᵀ * symPart A * Qhat).trace - a|
      ≤ (1 / 2 : ℝ) * ‖symPart A - a • 1‖ * ‖Qhat - Q₀‖ ^ 2 :=
        (rayleigh_quotient_normal_pair_abs_le A hQ₀ hQhat).2
    _ ≤ (1 / 2 : ℝ) * ‖symPart A - a • 1‖ * (C ^ 2 * ε_m) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / 2 : ℝ) * C ^ 2 * ε_m * ‖symPart A - a • 1‖ := by ring

/-- Step 7 skew-part guard (`§4.5`): if `‖skewPart H‖ ≤ ε_m * ‖H‖`, replacing `H` by its symmetric
part `symPart H` in Routine 2 (`syevr`) adds at most `ε_m * ‖H‖` to the eigendecomposition
residual. -/
theorem step7_skew_part_guard {r : Type*} [Fintype r] [DecidableEq r]
    {H Rbreve : Matrix r r ℝ} {Λbreve : r → ℝ} {ε_m δ_H : ℝ}
    (hskew : ‖skewPart H‖ ≤ ε_m * ‖H‖)
    (hsym : ‖symPart H - Rbreve * diagonal Λbreve * Rbreveᵀ‖ ≤ δ_H) :
    ‖H - Rbreve * diagonal Λbreve * Rbreveᵀ‖ ≤ ε_m * ‖H‖ + δ_H := by
  have hsplit : H - Rbreve * diagonal Λbreve * Rbreveᵀ =
      skewPart H + (symPart H - Rbreve * diagonal Λbreve * Rbreveᵀ) := by
    have hH : H = symPart H + skewPart H := (symPart_add_skewPart H).symm
    conv_lhs => rw [hH]
    abel
  calc ‖H - Rbreve * diagonal Λbreve * Rbreveᵀ‖
      ≤ ‖skewPart H‖ + ‖symPart H - Rbreve * diagonal Λbreve * Rbreveᵀ‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ε_m * ‖H‖ + δ_H := add_le_add hskew hsym

/-- Step 7 real-eigenspace residual assembly (`§4.5`): combining the Set 3 invariant subspace
residual `‖A * Vhat - Vhat * H‖ ≤ δ_V` with the skew-part guard and symmetric eigensolver residual
yields `‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal Λbreve‖ ≤ δ_V + ε_m * ‖H‖ + δ_H`. -/
theorem step7_real_eigenspace_residual {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Vhat : Matrix n r ℝ} {H Rbreve : Matrix r r ℝ}
    {Λbreve : r → ℝ} {δ_V ε_m δ_H : ℝ}
    (hVhat : Vhatᵀ * Vhat = 1) (hRbreve : Rbreve ∈ orthogonalGroup r ℝ)
    (hV_res : ‖A * Vhat - Vhat * H‖ ≤ δ_V)
    (hskew : ‖skewPart H‖ ≤ ε_m * ‖H‖)
    (hsym : ‖symPart H - Rbreve * diagonal Λbreve * Rbreveᵀ‖ ≤ δ_H) :
    ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal Λbreve‖ ≤ δ_V + ε_m * ‖H‖ + δ_H ∧
      (Vhat * Rbreve)ᵀ * (Vhat * Rbreve) = 1 := by
  have hRTR : Rbreveᵀ * Rbreve = 1 := (mem_orthogonalGroup_iff' _ _).mp hRbreve
  have horth : (Vhat * Rbreve)ᵀ * (Vhat * Rbreve) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vhatᵀ Vhat Rbreve, hVhat,
      Matrix.one_mul, hRTR]
  have hH_res : ‖H - Rbreve * diagonal Λbreve * Rbreveᵀ‖ ≤ ε_m * ‖H‖ + δ_H :=
    step7_skew_part_guard hskew hsym
  have hdecomp : A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal Λbreve =
      (A * Vhat - Vhat * H) * Rbreve +
        Vhat * ((H - Rbreve * diagonal Λbreve * Rbreveᵀ) * Rbreve) := by
    have hRL : (Rbreve * diagonal Λbreve * Rbreveᵀ) * Rbreve = Rbreve * diagonal Λbreve := by
      rw [Matrix.mul_assoc (Rbreve * diagonal Λbreve), hRTR, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, hRL]
    simp only [Matrix.mul_assoc]; abel
  refine ⟨?_, horth⟩
  calc ‖A * (Vhat * Rbreve) - (Vhat * Rbreve) * diagonal Λbreve‖
      ≤ ‖(A * Vhat - Vhat * H) * Rbreve‖ +
          ‖Vhat * ((H - Rbreve * diagonal Λbreve * Rbreveᵀ) * Rbreve)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = ‖A * Vhat - Vhat * H‖ + ‖H - Rbreve * diagonal Λbreve * Rbreveᵀ‖ := by
        rw [frobenius_norm_mul_orthogonal _ hRbreve, frobenius_norm_stiefel_mul hVhat,
          frobenius_norm_mul_orthogonal _ hRbreve]
    _ ≤ δ_V + (ε_m * ‖H‖ + δ_H) := add_le_add hV_res hH_res
    _ = δ_V + ε_m * ‖H‖ + δ_H := by ring

/-- Horizontal concatenation of a family of column blocks `Q i : Matrix n (α i) ℝ` into a single
matrix `Matrix n ((i : ι) × α i) ℝ` paired with `Matrix.blockDiagonal'` (`§4.5`, Step 8). -/
def blockColMatrix {n ι : Type*} {α : ι → Type*}
    (Q : (i : ι) → Matrix n (α i) ℝ) : Matrix n ((i : ι) × α i) ℝ :=
  Matrix.of fun r p ↦ Q p.1 r p.2

/-- Definitional expansion of `blockColMatrix`. -/
theorem blockColMatrix_def {n ι : Type*} {α : ι → Type*}
    (Q : (i : ι) → Matrix n (α i) ℝ) :
    blockColMatrix Q = Matrix.of fun r p ↦ Q p.1 r p.2 := by rfl

/-- Entrywise evaluation of `blockColMatrix`. -/
@[simp]
theorem blockColMatrix_apply {n ι : Type*} {α : ι → Type*}
    (Q : (i : ι) → Matrix n (α i) ℝ) (r : n) (p : (i : ι) × α i) :
    blockColMatrix Q r p = Q p.1 r p.2 := by rfl

/-- Orthonormality of `blockColMatrix Q` from blockwise orthonormality and mutual orthogonality. -/
theorem blockColMatrix_transpose_mul_self {n ι : Type*} {α : ι → Type*}
    [Fintype n] [DecidableEq ι] [∀ i, DecidableEq (α i)]
    {Q : (i : ι) → Matrix n (α i) ℝ}
    (hdiag : ∀ i : ι, (Q i)ᵀ * Q i = 1)
    (hoff : ∀ i j : ι, i ≠ j → (Q i)ᵀ * Q j = 0) :
    (blockColMatrix Q)ᵀ * blockColMatrix Q = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hentry : ((blockColMatrix Q)ᵀ * blockColMatrix Q) ⟨i, a⟩ ⟨j, b⟩ = ((Q i)ᵀ * Q j) a b := by
    simp [Matrix.mul_apply, transpose_apply]
  rw [hentry]
  by_cases hij : i = j
  · subst hij
    rw [hdiag i]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · rw [hoff i j hij]
    have hne : (⟨i, a⟩ : (k : ι) × α k) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    simp [hne]

private lemma blockColMatrix_residual_apply {n ι : Type*} {α : ι → Type*}
    [Fintype n] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (A : Matrix n n ℝ) (Q : (i : ι) → Matrix n (α i) ℝ) (S : (i : ι) → Matrix (α i) (α i) ℝ)
    (r : n) (i : ι) (j : α i) :
    (A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S) r ⟨i, j⟩ =
      (A * Q i - Q i * S i) r j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, blockColMatrix_apply]
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun l _ ↦ by simp [Matrix.blockDiagonal'_apply]
  · intro k _ hki
    exact Finset.sum_eq_zero fun l _ ↦ by simp [Matrix.blockDiagonal'_apply, hki]
  · simp

/-- Step 8 block-partition squared Frobenius residual identity (`§4.5`): the squared residual of a
partitioned real Schur decomposition equals the sum of the squared block residuals. -/
theorem step8_block_residual_sq {n ι : Type*} {α : ι → Type*}
    [Fintype n] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (A : Matrix n n ℝ) (Q : (i : ι) → Matrix n (α i) ℝ)
    (S : (i : ι) → Matrix (α i) (α i) ℝ) :
    ‖A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S‖ ^ 2 =
      ∑ i : ι, ‖A * Q i - Q i * S i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp_rw [Fintype.sum_sigma, blockColMatrix_residual_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (frobenius_norm_sq_eq_sum_sq _).symm

/-- Step 8 combined residual bound (`§4.5`): if each block satisfies
`‖A * Q i - Q i * S i‖ ≤ c i * (ε_m * t) * ‖A‖` for tolerance `μ = ε_m * t`, then the assembled
decomposition satisfies
`‖A * Q_all - Q_all * S_all‖ ≤ Real.sqrt (∑ i, c i ^ 2) * (ε_m * t) * ‖A‖`. -/
theorem step8_combined_residual_le {n ι : Type*} {α : ι → Type*}
    [Fintype n] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    {A : Matrix n n ℝ} {Q : (i : ι) → Matrix n (α i) ℝ}
    {S : (i : ι) → Matrix (α i) (α i) ℝ} {c : ι → ℝ} {ε_m t : ℝ}
    (hε : 0 ≤ ε_m) (ht : 0 ≤ t)
    (hblock : ∀ i : ι, ‖A * Q i - Q i * S i‖ ≤ c i * (ε_m * t) * ‖A‖) :
    ‖A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S‖ ≤
      Real.sqrt (∑ i : ι, c i ^ 2) * (ε_m * t) * ‖A‖ := by
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i : ι, c i ^ 2) * (ε_m * t) * ‖A‖ := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rw [step8_block_residual_sq]
  have hsum_nn : 0 ≤ ∑ i : ι, c i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ i : ι, ‖A * Q i - Q i * S i‖ ^ 2
      ≤ ∑ i : ι, (c i * (ε_m * t) * ‖A‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
        (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hblock i))).mpr (hblock i)
    _ = (∑ i : ι, c i ^ 2) * ((ε_m * t) * ‖A‖) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (Real.sqrt (∑ i : ι, c i ^ 2) * (ε_m * t) * ‖A‖) ^ 2 := by
        conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt hsum_nn]
        ring

/-- Step 8 linear-sum residual corollary (`§4.5`): for nonnegative block constants `c i`, the
combined residual is bounded by `(∑ i, c i) * (ε_m * t) * ‖A‖`. -/
theorem step8_combined_residual_sum_le {n ι : Type*} {α : ι → Type*}
    [Fintype n] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    {A : Matrix n n ℝ} {Q : (i : ι) → Matrix n (α i) ℝ}
    {S : (i : ι) → Matrix (α i) (α i) ℝ} {c : ι → ℝ} {ε_m t : ℝ}
    (hc : ∀ i : ι, 0 ≤ c i) (hε : 0 ≤ ε_m) (ht : 0 ≤ t)
    (hblock : ∀ i : ι, ‖A * Q i - Q i * S i‖ ≤ c i * (ε_m * t) * ‖A‖) :
    ‖A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S‖ ≤
      (∑ i : ι, c i) * (ε_m * t) * ‖A‖ := by
  have hsq_le : ∑ i : ι, c i ^ 2 ≤ (∑ i : ι, c i) ^ 2 := by
    have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ c i := fun i _ ↦ hc i
    simpa [pow_two] using Finset.sum_sq_le_sq_sum_of_nonneg hnn
  have hsqrt_le : Real.sqrt (∑ i : ι, c i ^ 2) ≤ ∑ i : ι, c i :=
    (Real.sqrt_le_iff).mpr ⟨Finset.sum_nonneg fun i _ ↦ hc i, hsq_le⟩
  calc ‖A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S‖
      ≤ Real.sqrt (∑ i : ι, c i ^ 2) * (ε_m * t) * ‖A‖ :=
        step8_combined_residual_le hε ht hblock
    _ ≤ (∑ i : ι, c i) * (ε_m * t) * ‖A‖ := by
        have hμA : 0 ≤ (ε_m * t) * ‖A‖ := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsqrt_le hμA

/-- Square reindexed Step 8 assembly (`§4.5`): when the block partition reindexes `n` via
`e : ((i : ι) × α i) ≃ n` and the column blocks are mutually orthonormal, the assembled `n × n`
matrix `Qhat` lies in `O(n)` and satisfies the Step 8 tolerance residual bound. -/
theorem step8_orthogonal_combined_residual_le {n ι : Type*} {α : ι → Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (e : ((i : ι) × α i) ≃ n)
    {A : Matrix n n ℝ} {Q : (i : ι) → Matrix n (α i) ℝ}
    {S : (i : ι) → Matrix (α i) (α i) ℝ} {c : ι → ℝ} {ε_m t : ℝ}
    (hdiag : ∀ i : ι, (Q i)ᵀ * Q i = 1)
    (hoff : ∀ i j : ι, i ≠ j → (Q i)ᵀ * Q j = 0)
    (hε : 0 ≤ ε_m) (ht : 0 ≤ t)
    (hblock : ∀ i : ι, ‖A * Q i - Q i * S i‖ ≤ c i * (ε_m * t) * ‖A‖) :
    let Qhat : Matrix n n ℝ := (blockColMatrix Q).submatrix id e.symm
    let Shat : Matrix n n ℝ := (Matrix.blockDiagonal' S).submatrix e.symm e.symm
    Qhat ∈ orthogonalGroup n ℝ ∧
      ‖A * Qhat - Qhat * Shat‖ ≤ Real.sqrt (∑ i : ι, c i ^ 2) * (ε_m * t) * ‖A‖ := by
  intro Qhat Shat
  have hQ_orth : Qhat ∈ orthogonalGroup n ℝ := by
    refine (mem_orthogonalGroup_iff' _ _).mpr ?_
    have h1 := blockColMatrix_transpose_mul_self hdiag hoff
    ext x y
    have hxy := congrFun (congrFun h1 (e.symm x)) (e.symm y)
    simpa [Qhat, Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.one_apply] using hxy
  have hsub : A * Qhat - Qhat * Shat =
      (A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S).submatrix id e.symm := by
    ext x y
    have h1 : (Qhat * Shat) x y =
        (blockColMatrix Q * Matrix.blockDiagonal' S) x (e.symm y) := by
      simp only [Qhat, Shat, Matrix.mul_apply, submatrix_apply, id_eq]
      exact Fintype.sum_equiv e.symm
        (fun z ↦ blockColMatrix Q x (e.symm z) * Matrix.blockDiagonal' S (e.symm z) (e.symm y))
        (fun p ↦ blockColMatrix Q x p * Matrix.blockDiagonal' S p (e.symm y)) fun _ ↦ rfl
    simp only [Matrix.sub_apply, submatrix_apply, id_eq, h1]
    simp [Qhat, Matrix.mul_apply]
  refine ⟨hQ_orth, ?_⟩
  have hnorm : ‖(A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S).submatrix
      id e.symm‖ = ‖A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S‖ := by
    simpa using frobenius_norm_submatrix_equiv
      (A * blockColMatrix Q - blockColMatrix Q * Matrix.blockDiagonal' S) (Equiv.refl n) e.symm
  rw [hsub, hnorm]
  exact step8_combined_residual_le hε ht hblock

end StepsFiveToEight

end Papers.arxiv_2410_12421
