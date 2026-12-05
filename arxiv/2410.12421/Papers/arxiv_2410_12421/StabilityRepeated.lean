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
# Sensitivity of Repeated Nonzero Imaginary Parts (`§4.3`, `thm:accuracy_repeated`)

Formalization of Section `§4.3` (`thm:accuracy_repeated`, `ELA9957.tex:1112–1185`) of Mataigne
and Gallivan (`arXiv:2410.12421v1`), proved under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

* Set 2 spectral separation quantities (`set2RealPartGapIJ`, `set2RealPartSpreadJJ`, `set2ImagSep`).
* Exact `4 × 2` counterexample (`accuracy_repeated_svd_choice_counterexample`) showing that the
  SVD Procrustes choice `R₀ = V_X * U_Xᵀ` at `ELA9957.tex:1179` violates both `ELA9957.tex:1151`
  and the literal `thm:accuracy_repeated` bound when `[skew(S_{2m}), R] ≠ 0`.
* Exact zero-residual `I = ∅` case (`accuracy_repeated_empty_I`) and literal `thm:accuracy_repeated`
  special cases under `Commute R J_{2m}` (`accuracy_repeated_of_commute`) or constant `J`-block
  real parts (`accuracy_repeated_const_realPart`).
* Sharp repaired general SVD Procrustes bound including `[skew(S_J), R]`
  (`accuracy_repeated_svd_repair`) and attainment / `sInf` minimization over `O(2m)`
  (`exists_isLeast_accuracy_repeated`, `sInf_accuracy_repeated_le`).

## Main declarations

* `Papers.arxiv_2410_12421.set2RealPartGapIJ`, `Papers.arxiv_2410_12421.set2RealPartSpreadJJ`,
  `Papers.arxiv_2410_12421.set2ImagSep`.
* `Papers.arxiv_2410_12421.accuracy_repeated_svd_choice_counterexample`,
  `Papers.arxiv_2410_12421.accuracy_repeated_empty_I`,
  `Papers.arxiv_2410_12421.accuracy_repeated_of_commute`,
  `Papers.arxiv_2410_12421.accuracy_repeated_const_realPart`,
  `Papers.arxiv_2410_12421.accuracy_repeated_svd_repair`,
  `Papers.arxiv_2410_12421.exists_isLeast_accuracy_repeated`,
  `Papers.arxiv_2410_12421.sInf_accuracy_repeated_le`.

## Source correspondence

- `ELA9957.tex`, Section `§4.3` (lines 1112–1185):
  - `\label{thm:accuracy_repeated}`, `\label{eq:slave3}`: `set2RealPartGapIJ`,
    `set2RealPartSpreadJJ`, `set2ImagSep`, `accuracy_repeated_svd_choice_counterexample`,
    `accuracy_repeated_empty_I`, `accuracy_repeated_of_commute`,
    `accuracy_repeated_const_realPart`, `accuracy_repeated_svd_repair`,
    `exists_isLeast_accuracy_repeated`, `sInf_accuracy_repeated_le`.

## Formalization Notes

- Theorem `\label{thm:accuracy_repeated}` (`ELA9957.tex`, lines 1151, 1179): line 1151 bounds
  `‖A * Vhat * R - Vhat * R * S_{2m}‖_F` by `‖sym(S) * X * R - X * R * sym(S_{2m})‖_F + ‖E‖_F`,
  omitting the commutator contribution `[skew(S_{2m}), R]` in
  `skew(S) * X * R - X * R * skew(S_{2m}) = Etilde * R + X * (skew(S_{2m}) * R - R * skew(S_{2m}))`.
  For `p = 2, k = 1, m = 1`, `lam = ![10, 1]`, `θ = π/2`, `X_{I,J} = (3/5) • 1`, and
  `X_{J,J} = diag(4/5, -4/5)`, the SVD Procrustes choice `R₀ = V_X U_Xᵀ = diag(1, -1)` satisfies
  `‖X_{J,J} * R₀ - 1‖_F ≤ ‖X_{I,J}‖_F^2`, yet `‖E‖_F = √(1586/25) < √(2178/25) =`
  `‖S * Vhat * R₀ - Vhat * R₀ * S_J‖_F` (`accuracy_repeated_svd_choice_counterexample`). The
  literal inequality holds whenever `[skew(S_{2m}), R] = 0` (`accuracy_repeated_of_commute`) or
  the `J`-block real parts are constant (`accuracy_repeated_const_realPart`); in general, the
  sharp SVD Procrustes repair (`accuracy_repeated_svd_repair`, `sInf_accuracy_repeated_le`) adds
  the higher-order `2 * σ * ‖E‖^2 / sep^2 + ‖E‖^2 / (2 * sep) + 2 * σ * ‖E‖^3 / sep^3` commutator
  terms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Real-Part Gap, Spread, and Imaginary-Part Separation -/

section Set2Quantities

/-- Maximum real-part gap `max_{i ∈ I, j ∈ J} |aI i - aJ j|` in `thm:accuracy_repeated`. -/
def set2RealPartGapIJ {k m : ℕ} (aI : Fin k → ℝ) (aJ : Fin m → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin k × Fin m)).sup fun ij ↦ ‖aI ij.1 - aJ ij.2‖₊ : NNReal) : ℝ)

theorem set2RealPartGapIJ_def {k m : ℕ} (aI : Fin k → ℝ) (aJ : Fin m → ℝ) :
    set2RealPartGapIJ aI aJ = (((Finset.univ : Finset (Fin k × Fin m)).sup
      fun ij ↦ ‖aI ij.1 - aJ ij.2‖₊ : NNReal) : ℝ) := by rfl

@[simp] theorem set2RealPartGapIJ_nonneg {k m : ℕ} (aI : Fin k → ℝ) (aJ : Fin m → ℝ) :
    0 ≤ set2RealPartGapIJ aI aJ := by exact NNReal.coe_nonneg _

theorem le_set2RealPartGapIJ {k m : ℕ} (aI : Fin k → ℝ) (aJ : Fin m → ℝ) (i : Fin k)
    (j : Fin m) : |aI i - aJ j| ≤ set2RealPartGapIJ aI aJ := by
  simpa [set2RealPartGapIJ_def, ← NNReal.coe_le_coe, Real.norm_eq_abs] using
    Finset.le_sup (f := fun ij : Fin k × Fin m ↦ ‖aI ij.1 - aJ ij.2‖₊) (Finset.mem_univ (i, j))

/-- Maximum real-part spread `max_{j₁, j₂ ∈ J} |aJ j₁ - aJ j₂|` in `thm:accuracy_repeated`. -/
def set2RealPartSpreadJJ {m : ℕ} (aJ : Fin m → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin m × Fin m)).sup fun j₁₂ ↦ ‖aJ j₁₂.1 - aJ j₁₂.2‖₊ : NNReal) : ℝ)

theorem set2RealPartSpreadJJ_def {m : ℕ} (aJ : Fin m → ℝ) :
    set2RealPartSpreadJJ aJ = (((Finset.univ : Finset (Fin m × Fin m)).sup
      fun j₁₂ ↦ ‖aJ j₁₂.1 - aJ j₁₂.2‖₊ : NNReal) : ℝ) := by rfl

@[simp] theorem set2RealPartSpreadJJ_nonneg {m : ℕ} (aJ : Fin m → ℝ) :
    0 ≤ set2RealPartSpreadJJ aJ := by exact NNReal.coe_nonneg _

theorem le_set2RealPartSpreadJJ {m : ℕ} (aJ : Fin m → ℝ) (j₁ j₂ : Fin m) :
    |aJ j₁ - aJ j₂| ≤ set2RealPartSpreadJJ aJ := by
  simpa [set2RealPartSpreadJJ_def, ← NNReal.coe_le_coe, Real.norm_eq_abs] using
    Finset.le_sup (f := fun j₁₂ : Fin m × Fin m ↦ ‖aJ j₁₂.1 - aJ j₁₂.2‖₊)
      (Finset.mem_univ (j₁, j₂))

theorem set2RealPartSpreadJJ_eq_zero_of_const {m : ℕ} {aJ : Fin m → ℝ}
    (hconst : ∀ j₁ j₂ : Fin m, aJ j₁ = aJ j₂) : set2RealPartSpreadJJ aJ = 0 := by
  rw [set2RealPartSpreadJJ_def, NNReal.coe_eq_zero]
  exact le_antisymm (Finset.sup_le fun j₁₂ _ ↦ by simp [hconst j₁₂.1 j₁₂.2]) bot_le

/-- Minimum imaginary-part separation `min_{i ∈ I} |bI i - σ|` for nonempty `I` (`0 < k`). -/
def set2ImagSep {k : ℕ} (hk : 0 < k) (bI : Fin k → ℝ) (σ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ |bI i - σ|

theorem set2ImagSep_def {k : ℕ} (hk : 0 < k) (bI : Fin k → ℝ) (σ : ℝ) :
    set2ImagSep hk bI σ = (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      fun i ↦ |bI i - σ| := by rfl

theorem set2ImagSep_le {k : ℕ} (hk : 0 < k) (bI : Fin k → ℝ) (σ : ℝ) (i : Fin k) :
    set2ImagSep hk bI σ ≤ |bI i - σ| := by
  rw [set2ImagSep_def]; exact Finset.inf'_le (fun i ↦ |bI i - σ|) (Finset.mem_univ i)

theorem set2ImagSep_pos {k : ℕ} (hk : 0 < k) {bI : Fin k → ℝ} {σ : ℝ}
    (hne : ∀ i : Fin k, bI i ≠ σ) : 0 < set2ImagSep hk bI σ := by
  rw [set2ImagSep_def]
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hne i))

end Set2Quantities

/-! ### 2. Shared Block-Splitting, Sylvester, and Commutator Helpers -/

section PrivateHelpers

private def pairSplitEquiv {k m p : ℕ} (ep : Fin k ⊕ Fin m ≃ Fin p) :
    (Fin k ⊕ Fin k) ⊕ (Fin m ⊕ Fin m) ≃ Fin p ⊕ Fin 0 ⊕ Fin p where
  toFun := Sum.elim
    (Sum.elim (fun i ↦ Sum.inl (ep (Sum.inl i))) (fun i ↦ Sum.inr (Sum.inr (ep (Sum.inl i)))))
    (Sum.elim (fun j ↦ Sum.inl (ep (Sum.inr j))) (fun j ↦ Sum.inr (Sum.inr (ep (Sum.inr j)))))
  invFun
    | Sum.inl r => Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (ep.symm r)
    | Sum.inr (Sum.inl t) => t.elim0
    | Sum.inr (Sum.inr r) => Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) (ep.symm r)
  left_inv := by rintro ((i | i) | (j | j)) <;> simp
  right_inv := by
    rintro (r | t | r)
    · cases h : ep.symm r <;> simp [h, (ep.symm_apply_eq.mp h).symm]
    · exact t.elim0
    · cases h : ep.symm r <;> simp [h, (ep.symm_apply_eq.mp h).symm]

private lemma submatrix_skewPart {α β : Type*} (M : Matrix β β ℝ) (f : α → β) :
    (skewPart M).submatrix f f = skewPart (M.submatrix f f) := by ext i j; simp [skewPart_apply]

private lemma submatrix_symPart {α β : Type*} (M : Matrix β β ℝ) (f : α → β) :
    (symPart M).submatrix f f = symPart (M.submatrix f f) := by ext i j; simp [symPart_apply]

private lemma fromBlocks_skewPart {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    skewPart (fromBlocks A 0 0 B) = fromBlocks (skewPart A) 0 0 (skewPart B) := by
  ext (i | i) (j | j) <;> simp [skewPart_apply]

private lemma fromBlocks_symPart {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    symPart (fromBlocks A 0 0 B) = fromBlocks (symPart A) 0 0 (symPart B) := by
  ext (i | i) (j | j) <;> simp [symPart_apply]

private lemma set2_SJ_sym {m : ℕ} (aJ : Fin m → ℝ) (σ : ℝ) :
    symPart (fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)) =
      fromBlocks (diagonal aJ) 0 0 (diagonal aJ) := by
  rw [symPart_def, fromBlocks_transpose, diagonal_transpose, transpose_neg, transpose_smul,
    transpose_one]
  ext (j₁ | j₁) (j₂ | j₂) <;> simp <;> ring

private lemma set2_SJ_skew {m : ℕ} (aJ : Fin m → ℝ) (σ : ℝ) :
    skewPart (fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)) =
      σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0 := by
  rw [skewPart_def, fromBlocks_transpose, diagonal_transpose, transpose_neg, transpose_smul,
    transpose_one]
  ext (j₁ | j₁) (j₂ | j₂) <;> simp <;> ring

private lemma set2_S_split {n : Type*} {p m k : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n)
    (ep : Fin k ⊕ Fin m ≃ Fin p) (a b : Fin p → ℝ) {σ : ℝ}
    (hJ : ∀ j : Fin m, b (ep (Sum.inr j)) = σ) :
    ((realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm).submatrix
        ((pairSplitEquiv ep).trans e) ((pairSplitEquiv ep).trans e) =
      fromBlocks (fromBlocks (diagonal (fun i ↦ a (ep (Sum.inl i))))
          (-diagonal (fun i ↦ b (ep (Sum.inl i)))) (diagonal (fun i ↦ b (ep (Sum.inl i))))
          (diagonal (fun i ↦ a (ep (Sum.inl i))))) 0 0
        (fromBlocks (diagonal (fun j ↦ a (ep (Sum.inr j)))) (-(σ • 1)) (σ • 1)
          (diagonal (fun j ↦ a (ep (Sum.inr j))))) := by
  have h1 : ((realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm).submatrix
      ((pairSplitEquiv ep).trans e) ((pairSplitEquiv ep).trans e) =
      (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix
        (pairSplitEquiv ep) (pairSplitEquiv ep) := by ext x y; simp [submatrix_apply]
  rw [h1]
  have h2 : (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix (pairSplitEquiv ep)
      (pairSplitEquiv ep) = fromBlocks (fromBlocks (diagonal (fun i ↦ a (ep (Sum.inl i))))
          (-diagonal (fun i ↦ b (ep (Sum.inl i)))) (diagonal (fun i ↦ b (ep (Sum.inl i))))
          (diagonal (fun i ↦ a (ep (Sum.inl i))))) 0 0
        (fromBlocks (diagonal (fun j ↦ a (ep (Sum.inr j))))
          (-diagonal (fun j ↦ b (ep (Sum.inr j)))) (diagonal (fun j ↦ b (ep (Sum.inr j))))
          (diagonal (fun j ↦ a (ep (Sum.inr j))))) := by
    ext ((i₁ | i₁) | (j₁ | j₁)) ((i₂ | i₂) | (j₂ | j₂)) <;>
      simp [pairSplitEquiv, diagonal_apply] <;> split_ifs <;> simp
  rw [h2]; congr 1; ext (j₁ | j₁) (j₂ | j₂) <;> by_cases h : j₁ = j₂ <;> simp [hJ, h]

private lemma set2_S_skew_split {n : Type*} {p m k : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n)
    (ep : Fin k ⊕ Fin m ≃ Fin p) (a b : Fin p → ℝ) {σ : ℝ}
    (hJ : ∀ j : Fin m, b (ep (Sum.inr j)) = σ) :
    (skewPart ((realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm)).submatrix
        ((pairSplitEquiv ep).trans e) ((pairSplitEquiv ep).trans e) =
      fromBlocks (fromBlocks 0 (-diagonal (fun i ↦ b (ep (Sum.inl i))))
          (diagonal (fun i ↦ b (ep (Sum.inl i)))) 0)
        0 0 (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0) := by
  rw [submatrix_skewPart, set2_S_split e ep a b hJ, fromBlocks_skewPart, set2_SJ_skew]
  congr 1; ext (i₁ | i₁) (i₂ | i₂) <;>
    simp [skewPart_apply, diagonal_apply, eq_comm] <;> split_ifs with h <;> simp_all <;> ring

private lemma set2_S_sym_split {n : Type*} {p m k : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n)
    (ep : Fin k ⊕ Fin m ≃ Fin p) (a b : Fin p → ℝ) {σ : ℝ}
    (hJ : ∀ j : Fin m, b (ep (Sum.inr j)) = σ) :
    (symPart ((realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm)).submatrix
        ((pairSplitEquiv ep).trans e) ((pairSplitEquiv ep).trans e) =
      fromBlocks (fromBlocks (diagonal (fun i ↦ a (ep (Sum.inl i)))) 0 0
          (diagonal (fun i ↦ a (ep (Sum.inl i))))) 0 0
        (fromBlocks (diagonal (fun j ↦ a (ep (Sum.inr j)))) 0 0
          (diagonal (fun j ↦ a (ep (Sum.inr j))))) := by
  rw [submatrix_symPart, set2_S_split e ep a b hJ, fromBlocks_symPart, set2_SJ_sym]
  congr 1; ext (i₁ | i₁) (i₂ | i₂) <;>
    simp [symPart_apply, diagonal_apply, eq_comm] <;> split_ifs with h <;> simp_all <;> ring

private lemma pairSplit_gram_add {α β γ n : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] [Fintype n] [DecidableEq n] (e_split : α ⊕ β ≃ n) {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {Vhat : Matrix n γ ℝ} (hVhat : Vhatᵀ * Vhat = 1) :
    let X_split := (Qᵀ * Vhat).submatrix e_split id
    (X_split.submatrix Sum.inl id)ᵀ * X_split.submatrix Sum.inl id +
      (X_split.submatrix Sum.inr id)ᵀ * X_split.submatrix Sum.inr id = 1 := by
  intro X_split
  have h1 : (Qᵀ * Vhat)ᵀ * (Qᵀ * Vhat) = 1 := by
    calc (Qᵀ * Vhat)ᵀ * (Qᵀ * Vhat) = Vhatᵀ * (Q * Qᵀ) * Vhat := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [(mem_orthogonalGroup_iff _ _).mp hQ, Matrix.mul_one, hVhat]
  have h2 : X_splitᵀ * X_split = 1 := by
    ext c₁ c₂; rw [Matrix.mul_apply]; simp_rw [transpose_apply, X_split, submatrix_apply, id_eq]
    rw [Equiv.sum_comp e_split (fun r ↦ (Qᵀ * Vhat) r c₁ * (Qᵀ * Vhat) r c₂)]
    exact congrFun (congrFun h1 c₁) c₂
  rw [← h2]; exact (transpose_mul_self_split_rows X_split).symm

private lemma submatrix_blockDiag_mul_sub {α β γ n : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype n] (e_split : α ⊕ β ≃ n) {M : Matrix n n ℝ}
    {A₁ : Matrix α α ℝ} {A₂ : Matrix β β ℝ}
    (hM : M.submatrix e_split e_split = fromBlocks A₁ 0 0 A₂)
    (Z : Matrix n γ ℝ) (B : Matrix γ γ ℝ) :
    let Z₁ := (Z.submatrix e_split id).submatrix Sum.inl id
    let Z₂ := (Z.submatrix e_split id).submatrix Sum.inr id
    ((M * Z - Z * B).submatrix e_split id).submatrix Sum.inl id = A₁ * Z₁ - Z₁ * B ∧
    ((M * Z - Z * B).submatrix e_split id).submatrix Sum.inr id = A₂ * Z₂ - Z₂ * B := by
  have hM' : ∀ u v, M (e_split u) (e_split v) = (fromBlocks A₁ 0 0 A₂) u v :=
    fun u v ↦ congrFun (congrFun hM u) v
  refine ⟨?_, ?_⟩ <;> ext x y <;>
    simp only [submatrix_apply, id_eq, Matrix.sub_apply, Matrix.mul_apply] <;>
    rw [← Equiv.sum_comp e_split, Fintype.sum_sum_type] <;> simp [hM']

private lemma submatrix_mul_right_split {α β γ δ n : Type*} [Fintype γ]
    (e_split : α ⊕ β ≃ n) (Z : Matrix n γ ℝ) (R : Matrix γ δ ℝ) :
    ((Z * R).submatrix e_split id).submatrix Sum.inl id =
      (Z.submatrix e_split id).submatrix Sum.inl id * R ∧
    ((Z * R).submatrix e_split id).submatrix Sum.inr id =
      (Z.submatrix e_split id).submatrix Sum.inr id * R := by
  refine ⟨?_, ?_⟩ <;> ext x y <;> simp [Matrix.mul_apply]

private lemma frobenius_norm_le_split_rows {α β γ n : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype n] (e_split : α ⊕ β ≃ n) (W : Matrix n γ ℝ) :
    ‖W‖ ≤ ‖(W.submatrix e_split id).submatrix Sum.inl id‖ +
      ‖(W.submatrix e_split id).submatrix Sum.inr id‖ := by
  have h1 : ‖W‖ ^ 2 = ‖(W.submatrix e_split id).submatrix Sum.inl id‖ ^ 2 +
      ‖(W.submatrix e_split id).submatrix Sum.inr id‖ ^ 2 := by
    rw [← frobenius_norm_submatrix_equiv W e_split (Equiv.refl _)]
    exact frobenius_norm_split_rows (W.submatrix e_split id)
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  nlinarith [norm_nonneg ((W.submatrix e_split id).submatrix Sum.inl id),
    norm_nonneg ((W.submatrix e_split id).submatrix Sum.inr id)]

private lemma set2_sylvester_blocks {n : Type*} [Fintype n] [DecidableEq n] {p m k : ℕ}
    (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (a b : Fin p → ℝ) {σ : ℝ}
    (hJ : ∀ j : Fin m, b (ep (Sum.inr j)) = σ)
    (hA : A = Q * (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ) :
    let e_split := (pairSplitEquiv ep).trans e
    let skewJ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0
    let E := skewPart A * Vhat - Vhat * skewJ
    let X_IJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inl id
    let X_JJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inr id
    fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) (-diagonal (fun i ↦ b (ep (Sum.inl i))))
        (diagonal (fun i ↦ b (ep (Sum.inl i)))) 0 * X_IJ - X_IJ * skewJ =
      ((Qᵀ * E).submatrix e_split id).submatrix Sum.inl id ∧
    skewJ * X_JJ - X_JJ * skewJ = ((Qᵀ * E).submatrix e_split id).submatrix Sum.inr id := by
  intro e_split skewJ E X_IJ X_JJ
  let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
  have hE_eq : Qᵀ * E = skewPart S * (Qᵀ * Vhat) - (Qᵀ * Vhat) * skewJ := by
    have hΩ : skewPart A = Q * skewPart S * Qᵀ := by rw [hA, skewPart_conj_orth]
    calc Qᵀ * E = Qᵀ * (Q * skewPart S * Qᵀ * Vhat) - Qᵀ * Vhat * skewJ := by
          simp only [E, hΩ, Matrix.mul_sub, Matrix.mul_assoc]
      _ = (Qᵀ * Q) * skewPart S * (Qᵀ * Vhat) - Qᵀ * Vhat * skewJ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.one_mul]
  have hsub := submatrix_blockDiag_mul_sub e_split (set2_S_skew_split e ep a b hJ) (Qᵀ * Vhat) skewJ
  dsimp only [S] at hE_eq; rw [← hE_eq] at hsub; exact ⟨hsub.1.symm, hsub.2.symm⟩

private lemma set2_residual_decomp {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {A Q S : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hA : A = Q * S * Qᵀ)
    (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ) (R S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    A * (Vhat * R) - (Vhat * R) * S_J =
      Q * ((symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J) +
        (skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewPart S_J)) := by
  have hQQT : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  calc A * (Vhat * R) - (Vhat * R) * S_J
      = Q * (S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * S_J) := by
        rw [hA, Matrix.mul_sub]; congr 1
        · simp only [Matrix.mul_assoc]
        · conv_lhs => rw [← Matrix.one_mul (Vhat * R), ← hQQT]
          simp only [Matrix.mul_assoc]
    _ = _ := by
        congr 1; conv_lhs => rw [← symPart_add_skewPart S, ← symPart_add_skewPart S_J]
        simp only [Matrix.add_mul, Matrix.mul_add]; abel

private lemma blockDiag_diag_comm_norm_le {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (huv : ∀ i j, |u i - v j| ≤ M)
    (Z : Matrix (Fin p ⊕ Fin p) (Fin q ⊕ Fin q) ℝ) :
    ‖fromBlocks (diagonal u) 0 0 (diagonal u) * Z -
      Z * fromBlocks (diagonal v) 0 0 (diagonal v)‖ ≤ M * ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, diagonal_apply] <;>
    rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm]) (by simp),
      Finset.sum_eq_single j (fun y _ hyj ↦ by simp [hyj]) (by simp)] <;>
    simp only [↓reduceIte] <;>
    (rw [show (u i * Z _ _ - Z _ _ * v j) ^ 2 = (u i - v j) ^ 2 * Z _ _ ^ 2 by ring,
      ← sq_abs (u i - v j)]
     have hbd := pow_le_pow_left₀ (abs_nonneg _) (huv i j) 2; gcongr)

private lemma set2_offblock_sylvester_norm_le {k m : ℕ} {hk : 0 < k}
    {bI : Fin k → ℝ} {σ : ℝ} (hbI : ∀ i : Fin k, 0 ≤ bI i) (hσ : 0 < σ)
    (hne : ∀ i : Fin k, bI i ≠ σ) (X_IJ E_IJ : Matrix (Fin k ⊕ Fin k) (Fin m ⊕ Fin m) ℝ)
    (hEq : fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) (-diagonal bI) (diagonal bI) 0 * X_IJ -
        X_IJ * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0) = E_IJ) :
    set2ImagSep hk bI σ * ‖X_IJ‖ ≤ ‖E_IJ‖ := by
  let sep := set2ImagSep hk bI σ
  let J2m : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := fromBlocks 0 (-1) 1 0
  have hsep_pos : 0 < sep := set2ImagSep_pos hk hne
  refine (sq_le_sq₀ (mul_nonneg hsep_pos.le (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  have hsum : ∀ M : Matrix (Fin k ⊕ Fin k) (Fin m ⊕ Fin m) ℝ, ∑ x, ∑ y, M x y ^ 2 =
      ∑ i : Fin k, ∑ j : Fin m, (M (Sum.inl i) (Sum.inl j) ^ 2 + M (Sum.inl i) (Sum.inr j) ^ 2 +
        M (Sum.inr i) (Sum.inl j) ^ 2 + M (Sum.inr i) (Sum.inr j) ^ 2) := fun M ↦ by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring
  have hL : ∀ (i : Fin k) (y : Fin m ⊕ Fin m),
      (fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) (-diagonal bI) (diagonal bI) 0 * X_IJ)
        (Sum.inl i) y = -bI i * X_IJ (Sum.inr i) y ∧
      (fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) (-diagonal bI) (diagonal bI) 0 * X_IJ)
        (Sum.inr i) y = bI i * X_IJ (Sum.inl i) y := fun i y ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.neg_apply, diagonal_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero] <;>
      rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm]) (by simp)] <;> simp
  have hR : ∀ (x : Fin k ⊕ Fin k) (j : Fin m),
      (X_IJ * (σ • J2m)) x (Sum.inl j) = X_IJ x (Sum.inr j) * σ ∧
      (X_IJ * (σ • J2m)) x (Sum.inr j) = -(X_IJ x (Sum.inl j) * σ) := fun x j ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [J2m, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply,
        smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero] <;>
      rw [Finset.sum_eq_single j (fun y _ hyj ↦ by simp [hyj]) (by simp)] <;> simp
  rw [hsum X_IJ, hsum E_IJ, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hc11 := congrFun (congrFun hEq (Sum.inl i)) (Sum.inl j)
  have hc12 := congrFun (congrFun hEq (Sum.inl i)) (Sum.inr j)
  have hc21 := congrFun (congrFun hEq (Sum.inr i)) (Sum.inl j)
  have hc22 := congrFun (congrFun hEq (Sum.inr i)) (Sum.inr j)
  rw [Matrix.sub_apply, (hL i _).1, (hR _ j).1] at hc11
  rw [Matrix.sub_apply, (hL i _).1, (hR _ j).2, sub_neg_eq_add] at hc12
  rw [Matrix.sub_apply, (hL i _).2, (hR _ j).1] at hc21
  rw [Matrix.sub_apply, (hL i _).2, (hR _ j).2, sub_neg_eq_add] at hc22
  have hsep_sq : sep ^ 2 ≤ (bI i - σ) ^ 2 := by
    rw [← sq_abs (bI i - σ)]; exact pow_le_pow_left₀ hsep_pos.le (set2ImagSep_le hk bI σ i) 2
  rw [← hc11, ← hc12, ← hc21, ← hc22]
  exact le_trans (mul_le_mul_of_nonneg_right hsep_sq (by positivity))
    (two_by_two_skew_sylvester_sq (hbI i) hσ.le)

private lemma set2_X_IJ_bounds {n : Type*} [Fintype n] [DecidableEq n] {p m k : ℕ}
    (hk : 0 < k) (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    {σ : ℝ} (hσ : 0 < σ)
    (hJ : ∀ j : Fin m, lam (ep (Sum.inr j)) * Real.sin (θ (ep (Sum.inr j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inl i)) * Real.sin (θ (ep (Sum.inl i))) ≠ σ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ) :
    let e_split := (pairSplitEquiv ep).trans e
    let bI := fun i ↦ lam (ep (Sum.inl i)) * Real.sin (θ (ep (Sum.inl i)))
    let E : Matrix n (Fin m ⊕ Fin m) ℝ :=
      skewPart A * Vhat - Vhat * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)
    let X_IJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inl id
    let E_IJ := ((Qᵀ * E).submatrix e_split id).submatrix Sum.inl id
    let E_JJ := ((Qᵀ * E).submatrix e_split id).submatrix Sum.inr id
    let sep := set2ImagSep hk bI σ
    ‖E_IJ‖ ^ 2 + ‖E_JJ‖ ^ 2 = ‖E‖ ^ 2 ∧ ‖X_IJ‖ ≤ ‖E_IJ‖ / sep ∧ ‖X_IJ‖ ≤ ‖E‖ / sep := by
  intro e_split bI E X_IJ E_IJ E_JJ sep
  have hQT_mem : Qᵀ ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hQ
  have hE_split_sq : ‖E_IJ‖ ^ 2 + ‖E_JJ‖ ^ 2 = ‖E‖ ^ 2 := by
    rw [← frobenius_norm_split_rows ((Qᵀ * E).submatrix e_split id),
      show (Qᵀ * E).submatrix e_split id = (Qᵀ * E).submatrix e_split (Equiv.refl _) from rfl,
      frobenius_norm_submatrix_equiv _ e_split (Equiv.refl _),
      frobenius_norm_orthogonal_mul hQT_mem E]
  have hEIJ_le : ‖E_IJ‖ ≤ ‖E‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [hE_split_sq, sq_nonneg ‖E_JJ‖])
  have hbI0 : ∀ i : Fin k, 0 ≤ bI i := fun i ↦
    mul_nonneg (hlam _).le (Real.sin_pos_of_pos_of_lt_pi (hθ _).1 (hθ _).2).le
  have hsep_pos : 0 < sep := set2ImagSep_pos hk hI
  have hXIJ_le_EIJ : ‖X_IJ‖ ≤ ‖E_IJ‖ / sep := (le_div_iff₀ hsep_pos).mpr (by
    rw [mul_comm]; exact set2_offblock_sylvester_norm_le hbI0 hσ hI X_IJ E_IJ
      (set2_sylvester_blocks e ep hQ _ _ hJ hA Vhat).1)
  exact ⟨hE_split_sq, hXIJ_le_EIJ,
    hXIJ_le_EIJ.trans (div_le_div_of_nonneg_right hEIJ_le hsep_pos.le)⟩

private lemma set2_symPart_norm_le {n : Type*} [Fintype n] {p m k : ℕ}
    (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    (Q : Matrix n n ℝ) (a b : Fin p → ℝ) {σ : ℝ}
    (hJ : ∀ j : Fin m, b (ep (Sum.inr j)) = σ) (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ)
    {R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hR : R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ) :
    let aI := fun i ↦ a (ep (Sum.inl i)); let aJ := fun j ↦ a (ep (Sum.inr j))
    let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    let S_J := fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)
    let e_split := (pairSplitEquiv ep).trans e
    let X_IJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inl id
    let X_JJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inr id
    ‖symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J‖ ≤
      set2RealPartGapIJ aI aJ * ‖X_IJ‖ + set2RealPartSpreadJJ aJ * ‖X_JJ * R - 1‖ := by
  intro aI aJ S S_J e_split X_IJ X_JJ
  have hSJ_sym := set2_SJ_sym aJ σ
  have hcomm_bot : symPart S_J * (X_JJ * R) - (X_JJ * R) * symPart S_J =
      symPart S_J * (X_JJ * R - 1) - (X_JJ * R - 1) * symPart S_J := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have hR_split := submatrix_mul_right_split e_split (Qᵀ * Vhat) R
  have hblks := submatrix_blockDiag_mul_sub e_split (set2_S_sym_split e ep a b hJ)
    (Qᵀ * Vhat * R) (symPart S_J)
  rw [hR_split.1, hR_split.2] at hblks
  have hsp := frobenius_norm_le_split_rows e_split
    (symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J)
  rw [hblks.1, hblks.2, ← hSJ_sym] at hsp
  calc ‖symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J‖
      ≤ ‖fromBlocks (diagonal aI) 0 0 (diagonal aI) * (X_IJ * R) - (X_IJ * R) * symPart S_J‖ +
        ‖symPart S_J * (X_JJ * R) - (X_JJ * R) * symPart S_J‖ := hsp
    _ ≤ set2RealPartGapIJ aI aJ * ‖X_IJ * R‖ + set2RealPartSpreadJJ aJ * ‖X_JJ * R - 1‖ := by
        rw [hcomm_bot, hSJ_sym]; exact add_le_add (blockDiag_diag_comm_norm_le aI aJ
            (set2RealPartGapIJ_nonneg _ _) (le_set2RealPartGapIJ aI aJ) (X_IJ * R))
          (blockDiag_diag_comm_norm_le aJ aJ (set2RealPartSpreadJJ_nonneg aJ)
            (le_set2RealPartSpreadJJ aJ) (X_JJ * R - 1))
    _ = _ := by rw [frobenius_norm_mul_orthogonal X_IJ hR]

private lemma set2_skewJ_comm_bd {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    let skewJ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := σ • fromBlocks 0 (-1) 1 0
    ‖skewJ * W - W * skewJ‖ ≤ 2 * σ * ‖W‖ := by
  intro skewJ; have hJ2m := symplecticJ_mem_orthogonalGroup m
  calc ‖skewJ * W - W * skewJ‖ ≤ ‖skewJ * W‖ + ‖W * skewJ‖ := norm_sub_le _ _
    _ = |σ| * ‖fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0 * W‖ +
        |σ| * ‖W * fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0‖ := by
        simp only [skewJ, Matrix.smul_mul, Matrix.mul_smul, norm_smul, Real.norm_eq_abs]
    _ = 2 * σ * ‖W‖ := by
        rw [frobenius_norm_orthogonal_mul hJ2m W, frobenius_norm_mul_orthogonal W hJ2m,
          abs_of_pos hσ]; ring

private lemma set2_skewJ_comm_R_le {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {R X_JJ E_JJ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hR : R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ)
    (hSyl_J : (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0) * X_JJ -
      X_JJ * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0) = E_JJ) :
    let skewJ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := σ • fromBlocks 0 (-1) 1 0
    ‖skewJ * R - R * skewJ‖ ≤ ‖E_JJ‖ + 2 * σ * ‖X_JJ * R - 1‖ := by
  intro skewJ; let Y := X_JJ * R - 1
  have hRRT : R * Rᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hR
  have hRT_mem : Rᵀ ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hR
  have hconj : ‖skewJ * R - R * skewJ‖ = ‖skewJ * Rᵀ - Rᵀ * skewJ‖ := by
    have hid : -(skewJ * R - R * skewJ) = R * (skewJ * Rᵀ - Rᵀ * skewJ) * R := by
      calc -(skewJ * R - R * skewJ) = R * skewJ * (Rᵀ * R) - (R * Rᵀ) * skewJ * R := by
            rw [(mem_orthogonalGroup_iff' _ _).mp hR, hRRT, Matrix.mul_one, Matrix.one_mul]; abel
        _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← norm_neg, hid, frobenius_norm_mul_orthogonal _ hR, frobenius_norm_orthogonal_mul hR]
  have hRT_eq : Rᵀ = X_JJ - Y * Rᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hRRT, Matrix.mul_one]; abel
  have hsplit : skewJ * (X_JJ - Y * Rᵀ) - (X_JJ - Y * Rᵀ) * skewJ =
      E_JJ - (skewJ * (Y * Rᵀ) - (Y * Rᵀ) * skewJ) := by
    rw [← hSyl_J]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hconj, hRT_eq, hsplit]
  calc ‖E_JJ - (skewJ * (Y * Rᵀ) - (Y * Rᵀ) * skewJ)‖
      ≤ ‖E_JJ‖ + ‖skewJ * (Y * Rᵀ) - (Y * Rᵀ) * skewJ‖ := norm_sub_le _ _
    _ ≤ ‖E_JJ‖ + 2 * σ * ‖Y * Rᵀ‖ := by gcongr; exact set2_skewJ_comm_bd hσ (Y * Rᵀ)
    _ = ‖E_JJ‖ + 2 * σ * ‖Y‖ := by rw [frobenius_norm_mul_orthogonal Y hRT_mem]

end PrivateHelpers

/-! ### 3. Counterexample to Literal `thm:accuracy_repeated` and Exact Special Cases -/

section CounterexampleAndSpecialCases

/-- **Counterexample to literal `thm:accuracy_repeated` (`ELA9957.tex:1151, 1179`)**:
for `p = 2, k = 1, m = 1`, `lam = ![10, 1]`, `θ = fun _ ↦ π / 2` (`a = 0`, `b = ![10, 1]`),
`X_{I,J} = (3/5) • 1`, and `X_{J,J} = diag(4/5, -4/5)`, the SVD Procrustes matrix
`R₀ = V_X U_Xᵀ = diag(1, -1) ∈ O(2)` satisfies `‖X_{J,J} * R₀ - 1‖ ≤ ‖X_{I,J}‖ ^ 2`, yet both
`‖E‖ < ‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖` and
`‖symPart S * (Qᵀ * Vhat * R₀) - (Qᵀ * Vhat * R₀) * symPart S_J‖ + ‖E‖ <`
`‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖` (`1586/25 < 2178/25`). -/
theorem accuracy_repeated_svd_choice_counterexample :
    let ep : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let e : Fin 2 ⊕ Fin 0 ⊕ Fin 2 ≃ Fin 4 := finThreeBlockEquiv (by rfl : 2 * 2 + 0 = 4)
    let lam : Fin 2 → ℝ := ![10, 1]
    let θ : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    let a : Fin 2 → ℝ := fun j ↦ lam j * Real.cos (θ j)
    let b : Fin 2 → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X_IJ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (3 / 5 : ℝ) • 1
    let X_JJ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      (Matrix.of ![![4 / 5, 0], ![0, -(4 / 5)]]).submatrix finSumFinEquiv finSumFinEquiv
    let R₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      (Matrix.of ![![1, 0], ![0, -1]]).submatrix finSumFinEquiv finSumFinEquiv
    let Vhat : Matrix (Fin 4) (Fin 1 ⊕ Fin 1) ℝ :=
      (Matrix.of ![![3 / 5, 0], ![4 / 5, 0], ![0, 3 / 5], ![0, -(4 / 5)]]).submatrix
        id finSumFinEquiv
    let E : Matrix (Fin 4) (Fin 1 ⊕ Fin 1) ℝ :=
      skewPart S * Vhat - Vhat * ((1 : ℝ) • fromBlocks 0 (-1) 1 0)
    let S_J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks (diagonal (fun j ↦ a (ep (Sum.inr j)))) (-((1 : ℝ) • 1)) ((1 : ℝ) • 1)
        (diagonal (fun j ↦ a (ep (Sum.inr j))))
    (∀ j : Fin 2, 0 < lam j) ∧ (∀ j : Fin 2, θ j ∈ Set.Ioo 0 Real.pi) ∧
      lam (ep (Sum.inr 0)) * Real.sin (θ (ep (Sum.inr 0))) = 1 ∧
      lam (ep (Sum.inl 0)) * Real.sin (θ (ep (Sum.inl 0))) ≠ 1 ∧
      Q ∈ orthogonalGroup (Fin 4) ℝ ∧ Vhatᵀ * Vhat = 1 ∧
      R₀ ∈ orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      X_JJ = 1 * diagonal (fun _ ↦ (4 / 5 : ℝ)) * R₀ᵀ ∧
      R₀ = R₀ * 1ᵀ ∧ ‖X_JJ * R₀ - 1‖ ≤ ‖X_IJ‖ ^ 2 ∧
      set2RealPartGapIJ (fun i ↦ a (ep (Sum.inl i))) (fun j ↦ a (ep (Sum.inr j))) = 0 ∧
      set2RealPartSpreadJJ (fun j ↦ a (ep (Sum.inr j))) = 0 ∧
      ‖E‖ ^ 2 = 1586 / 25 ∧ ‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖ ^ 2 = 2178 / 25 ∧
      ‖E‖ < ‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖ ∧
      ‖symPart S * (Qᵀ * Vhat * R₀) - (Qᵀ * Vhat * R₀) * symPart S_J‖ + ‖E‖ <
        ‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖ := by
  intro ep e lam θ a b S Q X_IJ X_JJ R₀ Vhat E S_J
  have hfin_inl : finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) = 0 := by rfl
  have hfin_inr : finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) = 1 := by rfl
  have ha_zero : a = 0 := funext fun j ↦ by simp [a, θ]
  have hb_eq : b = lam := funext fun j ↦ by simp [b, θ]
  have hVhat : Vhatᵀ * Vhat = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Vhat, Matrix.mul_apply, Fin.sum_univ_four, hfin_inl, hfin_inr] <;> norm_num
  have hR₀ : R₀ ∈ orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [R₀, Matrix.mul_apply, Fintype.sum_sum_type, hfin_inl, hfin_inr]
  have hProcrustes : ‖X_JJ * R₀ - 1‖ ≤ ‖X_IJ‖ ^ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]; dsimp only [X_IJ]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.sub_apply, Matrix.mul_apply]
    norm_num [X_JJ, R₀, hfin_inl, hfin_inr]
  have hgap : set2RealPartGapIJ (fun i ↦ a (ep (Sum.inl i)))
      (fun j ↦ a (ep (Sum.inr j))) = 0 := by
    rw [set2RealPartGapIJ_def, NNReal.coe_eq_zero]
    exact le_antisymm (Finset.sup_le fun _ _ ↦ by simp [ha_zero]) bot_le
  have hS_eq : S = Matrix.of ![![0, 0, -10, 0], ![0, 0, 0, -1],
      ![10, 0, 0, 0], ![0, 1, 0, 0]] := by
    have h0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr (by simp [e])
    have h1 : e.symm 1 = Sum.inl 1 := e.symm_apply_eq.mpr (by simp [e])
    have h2 : e.symm 2 = Sum.inr (Sum.inr 0) := e.symm_apply_eq.mpr (by simp [e])
    have h3 : e.symm 3 = Sum.inr (Sum.inr 1) := e.symm_apply_eq.mpr (by simp [e])
    ext r c; fin_cases r <;> fin_cases c <;> simp [S, h0, h1, h2, h3, ha_zero, hb_eq, lam]
  have hST : Sᵀ = -S := by rw [hS_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp
  have hS_skew : skewPart S = S := by rw [skewPart_eq_self_iff]; exact hST
  have hS_sym : symPart S = 0 := by rw [symPart_eq_zero_iff]; exact hST
  have hSJ_sym : symPart S_J = 0 := by
    rw [show S_J = fromBlocks (diagonal 0) (-((1 : ℝ) • 1)) ((1 : ℝ) • 1) (diagonal 0) from by
      ext (i | i) (j | j) <;> simp [S_J, ha_zero], set2_SJ_sym]; simp
  have hE_sq : ‖E‖ ^ 2 = 1586 / 25 := by
    rw [frobenius_norm_sq_eq_sum_sq]; dsimp only [E]; rw [hS_skew]
    simp only [hS_eq, Vhat, Fin.sum_univ_four, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
      Matrix.one_apply, submatrix_apply, id_eq]; norm_num [hfin_inl, hfin_inr]
  have hRes_sq : ‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖ ^ 2 = 2178 / 25 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hSJ_eq : S_J = (1 : ℝ) • fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (-1) 1 0 := by
      ext (i | i) (j | j) <;> simp [S_J, ha_zero]
    simp only [hSJ_eq, hS_eq, Vhat, R₀, Fin.sum_univ_four, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
      Matrix.one_apply, submatrix_apply, id_eq]; norm_num [hfin_inl, hfin_inr]
  have hlt : ‖E‖ < ‖S * (Vhat * R₀) - (Vhat * R₀) * S_J‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hE_sq, hRes_sq]; norm_num)
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [lam],
    fun _ ↦ ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩,
    by dsimp [ep, lam, θ]; rw [hfin_inr]; simp, by dsimp [ep, lam, θ]; rw [hfin_inl]; simp,
    one_mem _, hVhat, hR₀, ?_, by rw [transpose_one, Matrix.mul_one],
    hProcrustes, hgap, set2RealPartSpreadJJ_eq_zero_of_const fun _ _ ↦ by simp [ha_zero],
    hE_sq, hRes_sq, hlt, by simpa [hS_sym, hSJ_sym] using hlt⟩
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X_JJ, R₀, hfin_inl, hfin_inr]

/-- Trivial empty-`I` (`k = 0`) case of `thm:accuracy_repeated`: when all complex eigenvalues share
imaginary part `σ`, choosing `R = Xᵀ ∈ O(2m)` yields exact zero residual. -/
theorem accuracy_repeated_empty_I {n : Type*} [Fintype n] [DecidableEq n]
    {p m : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin 0 ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {σ : ℝ}
    (hJ : ∀ j : Fin m, lam (ep (Sum.inr j)) * Real.sin (θ (ep (Sum.inr j))) = σ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ) (hVhat : Vhatᵀ * Vhat = 1) :
    let aJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inr j)) * Real.cos (θ (ep (Sum.inr j)))
    let S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)
    ∃ R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ, A * (Vhat * R) - (Vhat * R) * S_J = 0 := by
  intro aJ S_J
  let a := fun j ↦ lam j * Real.cos (θ j); let b := fun j ↦ lam j * Real.sin (θ j)
  let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
  let e_split := (pairSplitEquiv ep).trans e
  let X := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inr id
  have hXTX : Xᵀ * X = 1 := by
    have hgram := pairSplit_gram_add e_split hQ hVhat; dsimp only at hgram
    have htop0 : (((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inl id)ᵀ *
        ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inl id = 0 := by
      ext c₁ c₂
      simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by rcases x with i | i <;> exact i.elim0
    rw [htop0, zero_add] at hgram; exact hgram
  have hX_mem : X ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ := (mem_orthogonalGroup_iff' _ _).mpr hXTX
  have hXT_mem : Xᵀ ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]; exact hXTX
  let W := Qᵀ * Vhat * Xᵀ
  have hW_inr : (W.submatrix e_split id).submatrix Sum.inr id = 1 := by
    simpa [W, X] using (submatrix_mul_right_split e_split (Qᵀ * Vhat) Xᵀ).2.trans
      ((mem_orthogonalGroup_iff _ _).mp hX_mem)
  have hSW : S * W - W * S_J = 0 := by
    have hbot := (submatrix_blockDiag_mul_sub e_split (set2_S_split e ep a b hJ) W S_J).2
    rw [hW_inr, Matrix.mul_one, Matrix.one_mul, sub_self] at hbot
    ext r c; obtain ⟨r', rfl⟩ := e_split.surjective r
    rcases r' with (i | i) | j
    · exact i.elim0
    · exact i.elim0
    · exact congrFun (congrFun hbot j) c
  refine ⟨Xᵀ, hXT_mem, ?_⟩
  calc A * (Vhat * Xᵀ) - (Vhat * Xᵀ) * S_J
      = Q * (S * (Qᵀ * (Vhat * Xᵀ)) - (Qᵀ * (Vhat * Xᵀ)) * S_J) := by
        rw [hA, Matrix.mul_sub]; congr 1
        · dsimp only [S, a, b]; simp only [Matrix.mul_assoc]
        · conv_lhs => rw [← Matrix.one_mul (Vhat * Xᵀ), ← (mem_orthogonalGroup_iff _ _).mp hQ]
          simp only [Matrix.mul_assoc]
    _ = Q * (S * W - W * S_J) := by simp only [W, Matrix.mul_assoc]
    _ = 0 := by rw [hSW, Matrix.mul_zero]

/-- Literal `ELA9957.tex:1151` inequality holds whenever `R ∈ O(2m)` commutes with
`J_{2m} = fromBlocks 0 (-1) 1 0`. -/
theorem accuracy_repeated_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {p m k : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {σ : ℝ}
    (_hJ : ∀ j : Fin m, lam (ep (Sum.inr j)) * Real.sin (θ (ep (Sum.inr j))) = σ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ)
    {R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hR : R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ)
    (hcomm : Commute R (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)) :
    let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
    let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    let S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fromBlocks (diagonal (fun j ↦ a (ep (Sum.inr j)))) (-(σ • 1)) (σ • 1)
        (diagonal (fun j ↦ a (ep (Sum.inr j))))
    let E := skewPart A * Vhat - Vhat * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)
    ‖A * (Vhat * R) - (Vhat * R) * S_J‖ ≤
      ‖symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J‖ + ‖E‖ := by
  intro a b S S_J E
  have hSJ_skew : skewPart S_J = σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0 :=
    set2_SJ_skew _ σ
  have hE_eq : E = Q * (skewPart S * (Qᵀ * Vhat) - (Qᵀ * Vhat) * skewPart S_J) := by
    have hΩ : skewPart A = Q * skewPart S * Qᵀ := by rw [hA, skewPart_conj_orth]
    calc E = skewPart A * Vhat - Vhat * skewPart S_J := by rw [hSJ_skew]
      _ = Q * skewPart S * (Qᵀ * Vhat) - (Q * Qᵀ) * Vhat * skewPart S_J := by
          rw [hΩ, (mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have hskew_id : skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewPart S_J =
      (skewPart S * (Qᵀ * Vhat) - (Qᵀ * Vhat) * skewPart S_J) * R := by
    have hcomm_skew : Commute R (skewPart S_J) := by rw [hSJ_skew]; exact hcomm.smul_right σ
    calc skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewPart S_J
        = skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat) * (R * skewPart S_J) := by
          simp only [Matrix.mul_assoc]
      _ = skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat) * (skewPart S_J * R) := by rw [hcomm_skew.eq]
      _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [set2_residual_decomp hQ hA Vhat R S_J, hskew_id, Matrix.mul_add, ← Matrix.mul_assoc Q _ R,
    ← hE_eq]
  calc ‖Q * (symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J) + E * R‖
      ≤ ‖Q * (symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J)‖ + ‖E * R‖ :=
        norm_add_le _ _
    _ = _ := by rw [frobenius_norm_orthogonal_mul hQ, frobenius_norm_mul_orthogonal E hR]

/-- Unconditional literal `thm:accuracy_repeated` bound when the `J`-block real parts are
constant (in particular whenever `m ≤ 1`), achieved at `R = 1 ∈ O(2m)`. -/
theorem accuracy_repeated_const_realPart {n : Type*} [Fintype n] [DecidableEq n]
    {p m k : ℕ} (hk : 0 < k) (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    {σ : ℝ} (hσ : 0 < σ)
    (hJ : ∀ j : Fin m, lam (ep (Sum.inr j)) * Real.sin (θ (ep (Sum.inr j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inl i)) * Real.sin (θ (ep (Sum.inl i))) ≠ σ)
    (hconst : ∀ j₁ j₂ : Fin m,
      lam (ep (Sum.inr j₁)) * Real.cos (θ (ep (Sum.inr j₁))) =
      lam (ep (Sum.inr j₂)) * Real.cos (θ (ep (Sum.inr j₂))))
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ) {τ ε_m : ℝ}
    (hres : ‖skewPart A * Vhat -
      Vhat * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)‖ ≤ τ * ε_m * ‖A‖) :
    let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
    let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let aI := fun i ↦ a (ep (Sum.inl i)); let aJ := fun j ↦ a (ep (Sum.inr j))
    let bI := fun i ↦ b (ep (Sum.inl i))
    let S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)
    let M_IJ := set2RealPartGapIJ aI aJ; let sep := set2ImagSep hk bI σ
    ‖A * (Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) -
      (Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) * S_J‖ ≤
      τ * ε_m * ‖A‖ * (1 + M_IJ / sep) := by
  intro a b aI aJ bI S_J M_IJ sep
  have hbase := accuracy_repeated_of_commute e ep hQ hJ hA Vhat (one_mem _) (Commute.one_left _)
  dsimp only at hbase
  let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
  let E := skewPart A * Vhat - Vhat * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)
  let X_IJ := ((Qᵀ * Vhat).submatrix ((pairSplitEquiv ep).trans e) id).submatrix Sum.inl id
  have hsep_pos : 0 < sep := set2ImagSep_pos hk hI
  have hXIJ_le : ‖X_IJ‖ ≤ ‖E‖ / sep :=
    (set2_X_IJ_bounds hk e ep hQ hlam hθ hσ hJ hI hA Vhat).2.2
  have hsym_norm : ‖symPart S * (Qᵀ * Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) -
      (Qᵀ * Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) * symPart S_J‖ ≤
      M_IJ * ‖X_IJ‖ := by
    have h0 := set2_symPart_norm_le e ep Q a b hJ Vhat (one_mem _)
    have haJ0 : set2RealPartSpreadJJ aJ = 0 := set2RealPartSpreadJJ_eq_zero_of_const hconst
    dsimp only at h0; rw [haJ0, zero_mul, add_zero] at h0; exact h0
  calc ‖A * (Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) -
        (Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) * S_J‖
      ≤ ‖symPart S * (Qᵀ * Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) -
          (Qᵀ * Vhat * (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) * symPart S_J‖ + ‖E‖ :=
        hbase
    _ ≤ M_IJ * ‖X_IJ‖ + ‖E‖ := add_le_add hsym_norm le_rfl
    _ ≤ M_IJ * (‖E‖ / sep) + ‖E‖ := by gcongr; exact set2RealPartGapIJ_nonneg _ _
    _ = ‖E‖ * (1 + M_IJ / sep) := by ring
    _ ≤ τ * ε_m * ‖A‖ * (1 + M_IJ / sep) := by
        have hM := set2RealPartGapIJ_nonneg aI aJ; have hpos : 0 ≤ 1 + M_IJ / sep := by positivity
        gcongr

end CounterexampleAndSpecialCases

/-! ### 4. Repaired General SVD Procrustes Bound and Minimizer -/

section RepairedGeneralBound

/-- **Sharp repaired `thm:accuracy_repeated` (`§4.3`)**: for `0 < k`, normal `A = Q * S * Qᵀ`,
and `Vhat : Matrix n (Fin m ⊕ Fin m) ℝ` (`Vhatᵀ * Vhat = 1`) with
`‖Ω Vhat - Vhat (σ J_{2m})‖_F ≤ τ ε_m ‖A‖_F`, the SVD Procrustes choice `R₀ = V_X * U_Xᵀ ∈ O(2m)`
satisfies the sharp residual bound including the `[skew(S_J), R₀]` commutator contribution. -/
theorem accuracy_repeated_svd_repair {n : Type*} [Fintype n] [DecidableEq n]
    {p m k : ℕ} (hk : 0 < k) (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    {σ : ℝ} (hσ : 0 < σ)
    (hJ : ∀ j : Fin m, lam (ep (Sum.inr j)) * Real.sin (θ (ep (Sum.inr j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inl i)) * Real.sin (θ (ep (Sum.inl i))) ≠ σ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {Vhat : Matrix n (Fin m ⊕ Fin m) ℝ} (hVhat : Vhatᵀ * Vhat = 1) {τ ε_m : ℝ}
    (hres : ‖skewPart A * Vhat -
      Vhat * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)‖ ≤ τ * ε_m * ‖A‖) :
    let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
    let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let aI : Fin k → ℝ := fun i ↦ a (ep (Sum.inl i))
    let aJ : Fin m → ℝ := fun j ↦ a (ep (Sum.inr j))
    let bI : Fin k → ℝ := fun i ↦ b (ep (Sum.inl i))
    let S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)
    let M_IJ := set2RealPartGapIJ aI aJ; let M_JJ := set2RealPartSpreadJJ aJ
    let sep := set2ImagSep hk bI σ; let err := τ * ε_m * ‖A‖
    ∃ R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ,
      ‖A * (Vhat * R) - (Vhat * R) * S_J‖ ≤
        err * (1 + M_IJ / sep + err * (M_JJ + 2 * σ) / sep ^ 2 +
          err / (2 * sep) + 2 * σ * err ^ 2 / sep ^ 3) := by
  intro a b aI aJ bI S_J M_IJ M_JJ sep err
  let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
  let skewJ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := σ • fromBlocks 0 (-1) 1 0
  let E := skewPart A * Vhat - Vhat * skewJ
  let e_split := (pairSplitEquiv ep).trans e
  let X_IJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inl id
  let X_JJ := ((Qᵀ * Vhat).submatrix e_split id).submatrix Sum.inr id
  let E_IJ := ((Qᵀ * E).submatrix e_split id).submatrix Sum.inl id
  let E_JJ := ((Qᵀ * E).submatrix e_split id).submatrix Sum.inr id
  obtain ⟨R, hR_mem, _, hYR_le⟩ :=
    svd_procrustes_sub_one_le X_IJ X_JJ (pairSplit_gram_add e_split hQ hVhat)
  let Y := X_JJ * R - 1
  obtain ⟨hSyl_I, hSyl_J⟩ := set2_sylvester_blocks e ep hQ a b hJ hA Vhat
  change fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) (-diagonal bI) (diagonal bI) 0 * X_IJ -
    X_IJ * skewJ = E_IJ at hSyl_I
  change skewJ * X_JJ - X_JJ * skewJ = E_JJ at hSyl_J
  obtain ⟨hE_split_sq, hXIJ_le_EIJ, hXIJ_le⟩ :=
    set2_X_IJ_bounds hk e ep hQ hlam hθ hσ hJ hI hA Vhat
  have hsep_pos : 0 < sep := set2ImagSep_pos hk hI
  have hY_le : ‖Y‖ ≤ ‖E‖ ^ 2 / sep ^ 2 := by
    calc ‖Y‖ ≤ ‖X_IJ‖ ^ 2 := hYR_le
      _ ≤ (‖E‖ / sep) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hXIJ_le 2
      _ = ‖E‖ ^ 2 / sep ^ 2 := div_pow _ _ 2
  have hcomm_R := set2_skewJ_comm_R_le hσ hR_mem hSyl_J
  have hsym_tot := set2_symPart_norm_le e ep Q a b hJ Vhat hR_mem
  have hskew_tot : ‖skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewJ‖ ≤
      ‖E‖ + ‖X_IJ‖ * ‖E_JJ‖ + (1 + ‖X_IJ‖) * (2 * σ * ‖Y‖) := by
    have hbot_eq : skewJ * (X_JJ * R) - (X_JJ * R) * skewJ = skewJ * Y - Y * skewJ := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    have htop_eq : fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) (-diagonal bI) (diagonal bI) 0 *
        (X_IJ * R) - (X_IJ * R) * skewJ = E_IJ * R + X_IJ * (skewJ * R - R * skewJ) := by
      rw [← hSyl_I]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hR_split := submatrix_mul_right_split e_split (Qᵀ * Vhat) R
    have hblks := submatrix_blockDiag_mul_sub e_split (set2_S_skew_split e ep a b hJ)
      (Qᵀ * Vhat * R) skewJ
    rw [hR_split.1, hR_split.2] at hblks
    have hsp := frobenius_norm_le_split_rows e_split
      (skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewJ)
    rw [hblks.1, hblks.2, htop_eq, hbot_eq] at hsp
    have hEIJ_le : ‖E_IJ‖ ≤ ‖E‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [hE_split_sq, sq_nonneg ‖E_JJ‖])
    have htop_le : ‖E_IJ * R + X_IJ * (skewJ * R - R * skewJ)‖ ≤
        ‖E‖ + ‖X_IJ‖ * (‖E_JJ‖ + 2 * σ * ‖Y‖) := by
      calc ‖E_IJ * R + X_IJ * (skewJ * R - R * skewJ)‖
          ≤ ‖E_IJ * R‖ + ‖X_IJ * (skewJ * R - R * skewJ)‖ := norm_add_le _ _
        _ ≤ ‖E_IJ‖ + ‖X_IJ‖ * ‖skewJ * R - R * skewJ‖ := by
            rw [frobenius_norm_mul_orthogonal E_IJ hR_mem]
            exact add_le_add le_rfl (frobenius_norm_mul_le _ _)
        _ ≤ ‖E‖ + ‖X_IJ‖ * (‖E_JJ‖ + 2 * σ * ‖Y‖) := by gcongr
    calc ‖skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewJ‖
        ≤ ‖E_IJ * R + X_IJ * (skewJ * R - R * skewJ)‖ + ‖skewJ * Y - Y * skewJ‖ := hsp
      _ ≤ (‖E‖ + ‖X_IJ‖ * (‖E_JJ‖ + 2 * σ * ‖Y‖)) + 2 * σ * ‖Y‖ :=
          add_le_add htop_le (set2_skewJ_comm_bd hσ Y)
      _ = ‖E‖ + ‖X_IJ‖ * ‖E_JJ‖ + (1 + ‖X_IJ‖) * (2 * σ * ‖Y‖) := by ring
  have hXIJ_EJJ : ‖X_IJ‖ * ‖E_JJ‖ ≤ ‖E‖ ^ 2 / (2 * sep) := by
    have hprod : ‖E_IJ‖ * ‖E_JJ‖ ≤ ‖E‖ ^ 2 / 2 := by
      linarith [hE_split_sq, sq_nonneg (‖E_IJ‖ - ‖E_JJ‖)]
    calc ‖X_IJ‖ * ‖E_JJ‖ ≤ (‖E_IJ‖ / sep) * ‖E_JJ‖ := by gcongr
      _ = (‖E_IJ‖ * ‖E_JJ‖) / sep := by ring
      _ ≤ (‖E‖ ^ 2 / 2) / sep := by gcongr
      _ = ‖E‖ ^ 2 / (2 * sep) := by ring
  have herr_nonneg : 0 ≤ err := (norm_nonneg E).trans hres
  have hM_IJ := set2RealPartGapIJ_nonneg aI aJ; have hM_JJ := set2RealPartSpreadJJ_nonneg aJ
  refine ⟨R, hR_mem, ?_⟩
  rw [set2_residual_decomp hQ hA Vhat R S_J, set2_SJ_skew aJ σ, frobenius_norm_orthogonal_mul hQ]
  calc ‖(symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J) +
        (skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewJ)‖
      ≤ ‖symPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * symPart S_J‖ +
        ‖skewPart S * (Qᵀ * Vhat * R) - (Qᵀ * Vhat * R) * skewJ‖ := norm_add_le _ _
    _ ≤ (M_IJ * ‖X_IJ‖ + M_JJ * ‖Y‖) +
        (‖E‖ + ‖X_IJ‖ * ‖E_JJ‖ + (1 + ‖X_IJ‖) * (2 * σ * ‖Y‖)) := add_le_add hsym_tot hskew_tot
    _ ≤ (M_IJ * (‖E‖ / sep) + M_JJ * (‖E‖ ^ 2 / sep ^ 2)) +
        (‖E‖ + ‖E‖ ^ 2 / (2 * sep) + (1 + ‖E‖ / sep) * (2 * σ * (‖E‖ ^ 2 / sep ^ 2))) := by
        gcongr
    _ ≤ (M_IJ * (err / sep) + M_JJ * (err ^ 2 / sep ^ 2)) +
        (err + err ^ 2 / (2 * sep) + (1 + err / sep) * (2 * σ * (err ^ 2 / sep ^ 2))) := by
        gcongr
    _ = err * (1 + M_IJ / sep + err * (M_JJ + 2 * σ) / sep ^ 2 +
          err / (2 * sep) + 2 * σ * err ^ 2 / sep ^ 3) := by field_simp [hsep_pos.ne']; ring

/-- Existence of a minimizer (`IsLeast`) in `O(2m)` for the Set 2 Procrustes residual. -/
theorem exists_isLeast_accuracy_repeated {n : Type*} [Fintype n]
    (m : ℕ) (A : Matrix n n ℝ) (Vhat : Matrix n (Fin m ⊕ Fin m) ℝ)
    (S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    ∃ R_min ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ,
      IsLeast ((fun R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
          ‖A * (Vhat * R) - (Vhat * R) * S_J‖) ''
        (orthogonalGroup (Fin m ⊕ Fin m) ℝ : Set _))
        ‖A * (Vhat * R_min) - (Vhat * R_min) * S_J‖ := by
  let S_orth : Set (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) := orthogonalGroup (Fin m ⊕ Fin m) ℝ
  have hst : S_orth = stiefelMatrixSet (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) := by
    ext Q; rw [SetLike.mem_coe, mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
      mem_orthogonalGroup_iff']
  have hcomp : IsCompact S_orth := by rw [hst]; exact isCompact_stiefelMatrixSet _ _
  have hcont : Continuous (fun R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
      ‖A * (Vhat * R) - (Vhat * R) * S_J‖) := Continuous.norm <| Continuous.sub
    (continuous_const.matrix_mul (continuous_const.matrix_mul continuous_id))
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  obtain ⟨R_min, hR_mem, hR_min⟩ := hcomp.exists_isMinOn ⟨1, one_mem _⟩ hcont.continuousOn
  exact ⟨R_min, hR_mem, ⟨R_min, hR_mem, rfl⟩, by rintro _ ⟨R, hR, rfl⟩; exact hR_min hR⟩

/-- `sInf` (`\min_{R ∈ O(2m)}`) corollary of `accuracy_repeated_svd_repair`
(`thm:accuracy_repeated`). -/
theorem sInf_accuracy_repeated_le {n : Type*} [Fintype n] [DecidableEq n]
    {p m k : ℕ} (hk : 0 < k) (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) (ep : Fin k ⊕ Fin m ≃ Fin p)
    {A Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    {σ : ℝ} (hσ : 0 < σ)
    (hJ : ∀ j : Fin m, lam (ep (Sum.inr j)) * Real.sin (θ (ep (Sum.inr j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inl i)) * Real.sin (θ (ep (Sum.inl i))) ≠ σ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {Vhat : Matrix n (Fin m ⊕ Fin m) ℝ} (hVhat : Vhatᵀ * Vhat = 1) {τ ε_m : ℝ}
    (hres : ‖skewPart A * Vhat -
      Vhat * (σ • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0)‖ ≤ τ * ε_m * ‖A‖) :
    let a := fun j ↦ lam j * Real.cos (θ j); let b := fun j ↦ lam j * Real.sin (θ j)
    let aI := fun i ↦ a (ep (Sum.inl i)); let aJ := fun j ↦ a (ep (Sum.inr j))
    let bI := fun i ↦ b (ep (Sum.inl i))
    let S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fromBlocks (diagonal aJ) (-(σ • 1)) (σ • 1) (diagonal aJ)
    let M_IJ := set2RealPartGapIJ aI aJ; let M_JJ := set2RealPartSpreadJJ aJ
    let sep := set2ImagSep hk bI σ; let err := τ * ε_m * ‖A‖
    sInf ((fun R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
        ‖A * (Vhat * R) - (Vhat * R) * S_J‖) ''
        (orthogonalGroup (Fin m ⊕ Fin m) ℝ : Set _)) ≤
      err * (1 + M_IJ / sep + err * (M_JJ + 2 * σ) / sep ^ 2 +
        err / (2 * sep) + 2 * σ * err ^ 2 / sep ^ 3) := by
  intro a b aI aJ bI S_J M_IJ M_JJ sep err
  obtain ⟨R, hR_mem, hR_bd⟩ :=
    accuracy_repeated_svd_repair hk e ep hQ hlam hθ hσ hJ hI hA hVhat hres
  have h_bdd : BddBelow ((fun R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
      ‖A * (Vhat * R) - (Vhat * R) * S_J‖) ''
      (orthogonalGroup (Fin m ⊕ Fin m) ℝ : Set _)) :=
    ⟨0, by rintro _ ⟨R', _, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le h_bdd ⟨R, hR_mem, rfl⟩).trans hR_bd

end RepairedGeneralBound

end Papers.arxiv_2410_12421
