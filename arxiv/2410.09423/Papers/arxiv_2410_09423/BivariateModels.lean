module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Levin,
"Behaviour Preserving Extensions of Univariate and Bivariate Functions",
arXiv:2410.09423v1, https://arxiv.org/abs/2410.09423 (published in Advances in Quantum
Chemistry, Vol. 68, Academic Press, 2014, pp. 19-42).
Original paper copyright (c) 2014, 2024 David Levin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bivariate Linear Prediction Models and Variational Smoothing (`arXiv:2410.09423`, Section 4)

Formalization of the bivariate constant-coefficient linear prediction framework, model extraction,
infinite-dimensionality and non-exponential richness results, direct-extension non-uniqueness, and
discrete biharmonic variational smoothing algorithm from David Levin,
*Behaviour Preserving Extensions of Univariate and Bivariate Functions* (`arXiv:2410.09423v1`,
`extension8.tex`, Sections 1, 2, and 4).

## Main declarations

- **Square meshes and 2-D constant-coefficient models (Eq. (18))**: `gridPoint2D`,
  `gridDomain2D`, `stencilBox`, `stencilReduced`, `lastStencilIdx`, `IsNormalizedModel2D`,
  `normalizeModel2D`, `predResidual2D`, `predResidual2D_normalized`,
  `predResidual2D_normalized_succ`, `SatisfiesStrideModel2D`, `SatisfiesStrideModel2DOn`,
  `solSpace2D`, `SatisfiesContinuousModel2D`, `continuousSolSpace2D`.
- **Least-squares model extraction (Eq. (19))**: `lsIndexSet2D`, `leastSquaresResidual2D`,
  `leastSquaresObj2D`, `stencil_mem_gridDomain2D_of_mem_lsIndexSet2D`,
  `exists_minimizer_leastSquaresObj2D`.
- **Infinite-dimensionality, non-exponential richness, and direct-extension non-uniqueness**:
  `solSpace2D_eq_bot_of_trivial`, `not_moduleFinite_solSpace2D_of_nontrivial`,
  `not_moduleFinite_solSpace2D_iff`, `continuousSolSpace2D_eq_bot_of_trivial`,
  `not_moduleFinite_continuousSolSpace2D_of_nontrivial`,
  `not_moduleFinite_continuousSolSpace2D_iff`, `diagShiftModel2D`, `diagGaussian2D`,
  `diagGaussianSeq`, `contDiff_diagGaussian2D`, `satisfiesContinuousModel2D_diagGaussian2D`,
  `satisfiesStrideModel2D_diagGaussianSeq`, `exists_linearRecurrence_isSolution_sum_pow`,
  `not_isSolution_neg_sq_exp`, `not_exists_expSum2D_diagGaussian2D`,
  `not_exists_expSumSeq2D_diagGaussianSeq`, `diagKernelSeq`, `directExtension_nonunique`.
- **2-D discrete biharmonic smoothing and constrained variational algorithm
  (Eq. (20), Eq. (21), Eq. (22), Eq. (23))**: `deltaXX`, `deltaYY`,
  `deltaXY`, `quadStencilQ`, `quadStencilBilinear`, `dataError2D`, `smoothness2D`,
  `variationalObj2D`, `smoothness2D_eq_zero_iff_affine`,
  `eqOn_zero_of_smoothness2D_eq_zero_of_dataError2D_eq_zero`, `extendZero`, `restrictGrid`,
  `modelSubspaceOnGrid`, `exists_minimizer_variationalObj2D`, `variationalObj2D_optimality_iff`,
  `existsUnique_minimizer_variationalObj2D`, `existsUnique_minimizer_variationalObj2D_model`,
  `smoothness2D_bilinear_eq_zero_of_step_one`, `variationalObj2D_nonunique_of_N_eq_zero`.

## Source correspondence

`extension8.tex`:
- **Section 1 (lines 114--115) & Section 2 (lines 140--144)**: `diagShiftModel2D`,
  `diagGaussian2D`, `diagGaussianSeq`, `contDiff_diagGaussian2D`,
  `satisfiesContinuousModel2D_diagGaussian2D`, `satisfiesStrideModel2D_diagGaussianSeq`,
  `not_exists_expSum2D_diagGaussian2D`, `not_exists_expSumSeq2D_diagGaussianSeq`.
- **Section 4, Eq. (18) (lines 503--517)**: `gridPoint2D`, `stencilBox`,
  `stencilReduced`, `IsNormalizedModel2D`, `predResidual2D`, `predResidual2D_normalized`,
  `SatisfiesStrideModel2D`, `solSpace2D`, `continuousSolSpace2D`.
- **Section 4, Eq. (19) (lines 519--527)**: `lsIndexSet2D`, `leastSquaresResidual2D`,
  `leastSquaresObj2D`, `exists_minimizer_leastSquaresObj2D`.
- **Section 4, infinite-dimensionality (lines 529--535)**:
  `not_moduleFinite_solSpace2D_of_nontrivial`, `not_moduleFinite_solSpace2D_iff`,
  `not_moduleFinite_continuousSolSpace2D_of_nontrivial`,
  `not_moduleFinite_continuousSolSpace2D_iff`.
- **Section 4, Eq. (20), Eq. (21), Eq. (22), Eq. (23)
  (lines 537--580)**: `dataError2D`, `deltaXX`, `deltaYY`, `deltaXY`, `quadStencilQ`,
  `smoothness2D`, `variationalObj2D`, `smoothness2D_eq_zero_iff_affine`,
  `exists_minimizer_variationalObj2D`, `variationalObj2D_optimality_iff`,
  `existsUnique_minimizer_variationalObj2D`, `existsUnique_minimizer_variationalObj2D_model`.
- **Section 4, impossibility of direct extension (lines 588--591)**:
  `diagKernelSeq`, `directExtension_nonunique`.
-/

public section

namespace Papers.arxiv_2410_09423

open scoped InnerProductSpace

/-! ### 1. Square Meshes, Stencils, and 2-D Constant-Coefficient Linear Models -/

section Models2D

/-- Uniform square-mesh node `(a + i * h, a + j * h)` in `ℝ × ℝ`. -/
@[expose] def gridPoint2D (a h : ℝ) (i j : ℤ) : ℝ × ℝ := (a + (i : ℝ) * h, a + (j : ℝ) * h)
/-- Definitional formula for `gridPoint2D`. -/
theorem gridPoint2D_def (a h : ℝ) (i j : ℤ) :
    gridPoint2D a h i j = (a + (i : ℝ) * h, a + (j : ℝ) * h) := rfl
@[simp, grind =] theorem gridPoint2D_fst (a h : ℝ) (i j : ℤ) :
    (gridPoint2D a h i j).1 = a + (i : ℝ) * h := rfl
@[simp, grind =] theorem gridPoint2D_snd (a h : ℝ) (i j : ℤ) :
    (gridPoint2D a h i j).2 = a + (j : ℝ) * h := rfl

/-- For `h = (b - a) / N` (`a ≤ b`, `0 < N`), nodes `(i, j)` with `0 ≤ i, j ≤ N` lie in
`[a, b]^2`. -/
theorem gridPoint2D_mem_square {a b : ℝ} {N : ℕ} {i j : ℤ} (hab : a ≤ b) (hN : 0 < N)
    (hi0 : 0 ≤ i) (hiN : i ≤ (N : ℤ)) (hj0 : 0 ≤ j) (hjN : j ≤ (N : ℤ)) :
    gridPoint2D a ((b - a) / (N : ℝ)) i j ∈ Set.Icc a b ×ˢ Set.Icc a b := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hNr.le
  have hiR0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have hiRN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
  have hjR0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have hjRN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
  refine ⟨⟨by simpa [gridPoint2D] using mul_nonneg hiR0 hh, ?_⟩,
    ⟨by simpa [gridPoint2D] using mul_nonneg hjR0 hh, ?_⟩⟩
  · calc a + (i : ℝ) * ((b - a) / (N : ℝ)) ≤ a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
      _ = b := by rw [mul_div_cancel₀ _ hNr.ne']; ring
  · calc a + (j : ℝ) * ((b - a) / (N : ℝ)) ≤ a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
      _ = b := by rw [mul_div_cancel₀ _ hNr.ne']; ring

/-- Finite square integer grid `[a, b] × [a, b] ⊆ ℤ × ℤ`. -/
@[expose] def gridDomain2D (a b : ℤ) : Finset (ℤ × ℤ) := Finset.Icc a b ×ˢ Finset.Icc a b
/-- Definitional formula for `gridDomain2D`. -/
theorem gridDomain2D_def (a b : ℤ) : gridDomain2D a b = Finset.Icc a b ×ˢ Finset.Icc a b := rfl
@[simp, grind =] theorem mem_gridDomain2D_iff {a b : ℤ} {ij : ℤ × ℤ} :
    ij ∈ gridDomain2D a b ↔ a ≤ ij.1 ∧ ij.1 ≤ b ∧ a ≤ ij.2 ∧ ij.2 ≤ b := by
  simp [gridDomain2D, Finset.mem_product, Finset.mem_Icc, and_assoc]
/-- Inclusion of square grid domains `gridDomain2D a₁ b₁ ⊆ gridDomain2D a₂ b₂`. -/
theorem gridDomain2D_subset_of_le {a₁ b₁ a₂ b₂ : ℤ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    gridDomain2D a₁ b₁ ⊆ gridDomain2D a₂ b₂ := fun _ hij ↦ by
  rw [mem_gridDomain2D_iff] at hij ⊢; lia
/-- Full `m × m` index stencil `Fin m × Fin m`. -/
@[expose] def stencilBox (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ
/-- Definitional formula for `stencilBox`. -/
theorem stencilBox_def (m : ℕ) : stencilBox m = Finset.univ := rfl
@[simp] theorem mem_stencilBox (m : ℕ) (kl : Fin m × Fin m) : kl ∈ stencilBox m :=
  Finset.mem_univ kl
@[simp, grind =] theorem card_stencilBox (m : ℕ) : (stencilBox m).card = m * m := by
  simp [stencilBox]
/-- Reduced `(m + 1) × (m + 1)` index stencil `K⁻ = K \ {(m, m)}`. -/
@[expose] def stencilReduced (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.erase (Fin.last m, Fin.last m)
/-- Definitional formula for `stencilReduced`. -/
theorem stencilReduced_def (m : ℕ) :
    stencilReduced m = Finset.univ.erase (Fin.last m, Fin.last m) := rfl
@[simp, grind =] theorem mem_stencilReduced_iff (m : ℕ) (kl : Fin (m + 1) × Fin (m + 1)) :
    kl ∈ stencilReduced m ↔ kl ≠ (Fin.last m, Fin.last m) := by simp [stencilReduced]
@[simp, grind =] theorem card_stencilReduced (m : ℕ) :
    (stencilReduced m).card = (m + 1) * (m + 1) - 1 := by simp [stencilReduced]
/-- Leading corner index `(m - 1, m - 1)` of an `m × m` stencil (`0 < m`). -/
@[expose] def lastStencilIdx {m : ℕ} (hm : 0 < m) : Fin m × Fin m :=
  (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
/-- Definitional formula for `lastStencilIdx`. -/
theorem lastStencilIdx_def {m : ℕ} (hm : 0 < m) :
    lastStencilIdx hm = (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :=
  rfl
@[simp, grind =] theorem lastStencilIdx_fst_val {m : ℕ} (hm : 0 < m) :
    (lastStencilIdx hm).1.val = m - 1 := rfl
@[simp, grind =] theorem lastStencilIdx_snd_val {m : ℕ} (hm : 0 < m) :
    (lastStencilIdx hm).2.val = m - 1 := rfl
/-- Normalization predicate `p_{m-1,m-1} = 1` for a 2-D `m × m` linear prediction model. -/
@[expose] def IsNormalizedModel2D {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ) : Prop :=
  p (lastStencilIdx hm) = 1
@[simp, grind =] theorem isNormalizedModel2D_iff {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ) :
    IsNormalizedModel2D hm p ↔ p (lastStencilIdx hm) = 1 := Iff.rfl
/-- Sets the leading corner `(m - 1, m - 1)` of `p` to `1` while keeping all other entries. -/
@[expose] def normalizeModel2D {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ) : Fin m × Fin m → ℝ :=
  fun kl ↦ if kl = lastStencilIdx hm then 1 else p kl
/-- Definitional formula for `normalizeModel2D`. -/
theorem normalizeModel2D_def {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ) :
    normalizeModel2D hm p = fun kl ↦ if kl = lastStencilIdx hm then 1 else p kl := rfl
/-- The normalized model `normalizeModel2D hm p` satisfies `IsNormalizedModel2D hm`. -/
theorem isNormalizedModel2D_normalizeModel2D {m : ℕ} (hm : 0 < m)
    (p : Fin m × Fin m → ℝ) : IsNormalizedModel2D hm (normalizeModel2D hm p) := by
  simp [IsNormalizedModel2D, normalizeModel2D]
/-- Evaluating `normalizeModel2D hm p` away from `lastStencilIdx hm` leaves `p` unchanged. -/
theorem normalizeModel2D_apply_ne {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    {kl : Fin m × Fin m} (hkl : kl ≠ lastStencilIdx hm) : normalizeModel2D hm p kl = p kl := by
  simp [normalizeModel2D, hkl]
/-- 2-D constant-coefficient linear prediction residual at base index `ij` with stride `n`. -/
@[expose] def predResidual2D (m n : ℕ) (p : Fin m × Fin m → ℝ) (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  ∑ kl : Fin m × Fin m,
    p kl * f (ij.1 + (kl.1.val : ℤ) * (n : ℤ), ij.2 + (kl.2.val : ℤ) * (n : ℤ))
/-- Definitional formula for `predResidual2D`. -/
theorem predResidual2D_def (m n : ℕ) (p : Fin m × Fin m → ℝ) (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    predResidual2D m n p f ij = ∑ kl : Fin m × Fin m,
      p kl * f (ij.1 + (kl.1.val : ℤ) * (n : ℤ), ij.2 + (kl.2.val : ℤ) * (n : ℤ)) := rfl
@[simp, grind =] theorem predResidual2D_zero_left (m n : ℕ) (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    predResidual2D m n 0 f ij = 0 := by simp [predResidual2D]
@[simp, grind =] theorem predResidual2D_zero_right (m n : ℕ) (p : Fin m × Fin m → ℝ)
    (ij : ℤ × ℤ) : predResidual2D m n p 0 ij = 0 := by simp [predResidual2D]
@[simp, grind =] theorem predResidual2D_add_right (m n : ℕ) (p : Fin m × Fin m → ℝ)
    (f g : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    predResidual2D m n p (f + g) ij = predResidual2D m n p f ij + predResidual2D m n p g ij := by
  simp [predResidual2D, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem predResidual2D_smul_right (m n : ℕ) (p : Fin m × Fin m → ℝ) (c : ℝ)
    (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    predResidual2D m n p (c • f) ij = c * predResidual2D m n p f ij := by
  simp [predResidual2D, Finset.mul_sum, mul_left_comm]

/-- Normalized splitting of `predResidual2D` into off-corner sum plus `f_{i+(m-1)n, j+(m-1)n}`. -/
theorem predResidual2D_normalized {m n : ℕ} (hm : 0 < m) {p : Fin m × Fin m → ℝ}
    (hp : IsNormalizedModel2D hm p) (f : ℤ × ℤ → ℝ) (i j : ℤ) :
    predResidual2D m n p f (i, j) =
      (∑ kl ∈ (stencilBox m).erase (lastStencilIdx hm),
          p kl * f (i + (kl.1.val : ℤ) * (n : ℤ), j + (kl.2.val : ℤ) * (n : ℤ))) +
        f (i + ((m - 1 : ℕ) : ℤ) * (n : ℤ), j + ((m - 1 : ℕ) : ℤ) * (n : ℤ)) := by
  have hp1 : p (lastStencilIdx hm) = 1 := hp
  rw [predResidual2D, ← stencilBox_def,
    ← Finset.add_sum_erase (stencilBox m) _ (mem_stencilBox m (lastStencilIdx hm))]
  dsimp only; rw [hp1, one_mul, lastStencilIdx_fst_val, lastStencilIdx_snd_val, add_comm]

/-- Normalized splitting of `predResidual2D` for `(m + 1) × (m + 1)` via `stencilReduced m`. -/
theorem predResidual2D_normalized_succ (m n : ℕ) {p : Fin (m + 1) × Fin (m + 1) → ℝ}
    (hp : p (Fin.last m, Fin.last m) = 1) (f : ℤ × ℤ → ℝ) (i j : ℤ) :
    predResidual2D (m + 1) n p f (i, j) =
      (∑ kl ∈ stencilReduced m,
          p kl * f (i + (kl.1.val : ℤ) * (n : ℤ), j + (kl.2.val : ℤ) * (n : ℤ))) +
        f (i + (m : ℤ) * (n : ℤ), j + (m : ℤ) * (n : ℤ)) := by
  have hp' : IsNormalizedModel2D (Nat.succ_pos m) p := by
    simpa [IsNormalizedModel2D, lastStencilIdx, Fin.last] using hp
  simpa [stencilReduced, stencilBox, lastStencilIdx, Fin.last] using
    predResidual2D_normalized (Nat.succ_pos m) hp' f i j

/-- Predicate that `g : ℤ × ℤ → ℝ` satisfies the `m × m` stride-`n` model `p` on `ℤ × ℤ`. -/
@[expose] def SatisfiesStrideModel2D (m n : ℕ) (p : Fin m × Fin m → ℝ) (g : ℤ × ℤ → ℝ) : Prop :=
  ∀ ij : ℤ × ℤ, predResidual2D m n p g ij = 0
@[simp, grind =] theorem satisfiesStrideModel2D_iff (m n : ℕ) (p : Fin m × Fin m → ℝ)
    (g : ℤ × ℤ → ℝ) :
    SatisfiesStrideModel2D m n p g ↔ ∀ ij : ℤ × ℤ, predResidual2D m n p g ij = 0 := Iff.rfl
/-- Predicate that `g : ℤ × ℤ → ℝ` satisfies the `m × m` stride-`n` model `p` on `S`. -/
@[expose] def SatisfiesStrideModel2DOn (m n : ℕ) (p : Fin m × Fin m → ℝ)
    (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) : Prop :=
  ∀ ij ∈ S, predResidual2D m n p g ij = 0
@[simp, grind =] theorem satisfiesStrideModel2DOn_iff (m n : ℕ) (p : Fin m × Fin m → ℝ)
    (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) :
    SatisfiesStrideModel2DOn m n p S g ↔ ∀ ij ∈ S, predResidual2D m n p g ij = 0 := Iff.rfl
/-- Submodule of bi-infinite sequences satisfying the `m × m` stride-`n` model `p`. -/
@[expose] def solSpace2D (m n : ℕ) (p : Fin m × Fin m → ℝ) : Submodule ℝ (ℤ × ℤ → ℝ) where
  carrier := { g | SatisfiesStrideModel2D m n p g }
  zero_mem' ij := predResidual2D_zero_right m n p ij
  add_mem' hg hh ij := by rw [predResidual2D_add_right, hg ij, hh ij, add_zero]
  smul_mem' c g hg ij := by rw [predResidual2D_smul_right, hg ij, mul_zero]
@[simp, grind =] theorem mem_solSpace2D_iff {m n : ℕ} {p : Fin m × Fin m → ℝ} {g : ℤ × ℤ → ℝ} :
    g ∈ solSpace2D m n p ↔ SatisfiesStrideModel2D m n p g := Iff.rfl
/-- Predicate that `g : ℝ × ℝ → ℝ` satisfies the continuous `m × m` model `p` at step `d`. -/
@[expose]
def SatisfiesContinuousModel2D (m : ℕ) (d : ℝ) (p : Fin m × Fin m → ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ,
    (∑ kl : Fin m × Fin m, p kl * g (x + (kl.1.val : ℝ) * d, y + (kl.2.val : ℝ) * d)) = 0
@[simp, grind =] theorem satisfiesContinuousModel2D_iff (m : ℕ) (d : ℝ) (p : Fin m × Fin m → ℝ)
    (g : ℝ × ℝ → ℝ) : SatisfiesContinuousModel2D m d p g ↔ ∀ x y : ℝ,
      (∑ kl : Fin m × Fin m, p kl * g (x + (kl.1.val : ℝ) * d, y + (kl.2.val : ℝ) * d)) = 0 :=
  Iff.rfl
/-- Subspace of functions `ℝ × ℝ → ℝ` satisfying `SatisfiesContinuousModel2D m d p`. -/
@[expose]
def continuousSolSpace2D (m : ℕ) (d : ℝ) (p : Fin m × Fin m → ℝ) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := { g | SatisfiesContinuousModel2D m d p g }
  zero_mem' x y := by simp
  add_mem' hg hh x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hg x y, hh x y, add_zero]
  smul_mem' c g hg x y := by
    have hmul : (∑ kl : Fin m × Fin m,
        p kl * (c • g) (x + (kl.1.val : ℝ) * d, y + (kl.2.val : ℝ) * d)) = c *
        ∑ kl : Fin m × Fin m, p kl * g (x + (kl.1.val : ℝ) * d, y + (kl.2.val : ℝ) * d) := by
      simp [Finset.mul_sum, mul_left_comm]
    rw [hmul, hg x y, mul_zero]
@[simp, grind =] theorem mem_continuousSolSpace2D_iff {m : ℕ} {d : ℝ} {p : Fin m × Fin m → ℝ}
    {g : ℝ × ℝ → ℝ} :
    g ∈ continuousSolSpace2D m d p ↔ SatisfiesContinuousModel2D m d p g := Iff.rfl
end Models2D

/-! ### 2. Least-Squares Model Extraction (Eq. (19)) -/

section LeastSquares2D

/-- Anchor index set `[0, N - (m - 1) * n]^2 ⊆ ℤ × ℤ` for `m × m` stride-`n` model fitting. -/
@[expose] def lsIndexSet2D (m n N : ℕ) : Finset (ℤ × ℤ) :=
  gridDomain2D 0 ((N : ℤ) - ((m - 1 : ℕ) : ℤ) * (n : ℤ))
/-- Definitional formula for `lsIndexSet2D`. -/
theorem lsIndexSet2D_def (m n N : ℕ) :
    lsIndexSet2D m n N = gridDomain2D 0 ((N : ℤ) - ((m - 1 : ℕ) : ℤ) * (n : ℤ)) := rfl
@[simp, grind =] theorem mem_lsIndexSet2D_iff {m n N : ℕ} {ij : ℤ × ℤ} :
    ij ∈ lsIndexSet2D m n N ↔
      0 ≤ ij.1 ∧ ij.1 ≤ (N : ℤ) - ((m - 1 : ℕ) : ℤ) * (n : ℤ) ∧
        0 ≤ ij.2 ∧ ij.2 ≤ (N : ℤ) - ((m - 1 : ℕ) : ℤ) * (n : ℤ) := by simp [lsIndexSet2D]
/-- Every shifted stencil point anchored at `ij ∈ lsIndexSet2D m n N` lies in `[0, N]^2`. -/
theorem stencil_mem_gridDomain2D_of_mem_lsIndexSet2D {m n N : ℕ} (hm : 0 < m)
    {ij : ℤ × ℤ} (hij : ij ∈ lsIndexSet2D m n N) (kl : Fin m × Fin m) :
    (ij.1 + (kl.1.val : ℤ) * (n : ℤ), ij.2 + (kl.2.val : ℤ) * (n : ℤ)) ∈ gridDomain2D 0 N := by
  rw [mem_lsIndexSet2D_iff] at hij; rw [mem_gridDomain2D_iff]
  have hk : (kl.1.val : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by lia
  have hl : (kl.2.val : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by lia
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have h1 := Int.mul_le_mul_of_nonneg_right hk hn0
  have h2 := Int.mul_le_mul_of_nonneg_right hl hn0
  have hkn := Int.mul_nonneg (show (0 : ℤ) ≤ kl.1.val by lia) hn0
  have hln := Int.mul_nonneg (show (0 : ℤ) ≤ kl.2.val by lia) hn0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Prediction residual at `ij` with the leading corner weight fixed to `1`. -/
@[expose] def leastSquaresResidual2D (m n : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  (∑ kl ∈ (stencilBox m).erase (lastStencilIdx hm),
      p kl * f (ij.1 + (kl.1.val : ℤ) * (n : ℤ), ij.2 + (kl.2.val : ℤ) * (n : ℤ))) +
    f (ij.1 + ((m - 1 : ℕ) : ℤ) * (n : ℤ), ij.2 + ((m - 1 : ℕ) : ℤ) * (n : ℤ))
/-- Definitional formula for `leastSquaresResidual2D`. -/
theorem leastSquaresResidual2D_def (m n : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : leastSquaresResidual2D m n hm p f ij =
      (∑ kl ∈ (stencilBox m).erase (lastStencilIdx hm),
          p kl * f (ij.1 + (kl.1.val : ℤ) * (n : ℤ), ij.2 + (kl.2.val : ℤ) * (n : ℤ))) +
        f (ij.1 + ((m - 1 : ℕ) : ℤ) * (n : ℤ), ij.2 + ((m - 1 : ℕ) : ℤ) * (n : ℤ)) := rfl
/-- `leastSquaresResidual2D` is invariant under replacing `p` with `normalizeModel2D hm p`. -/
theorem leastSquaresResidual2D_normalizeModel2D (m n : ℕ) (hm : 0 < m)
    (p : Fin m × Fin m → ℝ) (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    leastSquaresResidual2D m n hm (normalizeModel2D hm p) f ij =
      leastSquaresResidual2D m n hm p f ij := by
  simp only [leastSquaresResidual2D]; congr 1
  exact Finset.sum_congr rfl fun kl hkl ↦ by
    rw [normalizeModel2D_apply_ne hm p (Finset.ne_of_mem_erase hkl)]
/-- For any normalized model `p`, `leastSquaresResidual2D` equals `predResidual2D`. -/
theorem leastSquaresResidual2D_eq_predResidual2D_of_normalized {m n : ℕ} (hm : 0 < m)
    {p : Fin m × Fin m → ℝ} (hp : IsNormalizedModel2D hm p) (f : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    leastSquaresResidual2D m n hm p f ij = predResidual2D m n p f ij := by
  simpa [leastSquaresResidual2D] using (predResidual2D_normalized hm hp f ij.1 ij.2).symm
/-- Least-squares model-extraction objective `I_2(P)` (Eq. (19)). -/
@[expose]
def leastSquaresObj2D (m n N : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ) (f : ℤ × ℤ → ℝ) : ℝ :=
  ∑ ij ∈ lsIndexSet2D m n N, (leastSquaresResidual2D m n hm p f ij) ^ 2
/-- Definitional formula for `leastSquaresObj2D`. -/
theorem leastSquaresObj2D_def (m n N : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (f : ℤ × ℤ → ℝ) : leastSquaresObj2D m n N hm p f =
      ∑ ij ∈ lsIndexSet2D m n N, (leastSquaresResidual2D m n hm p f ij) ^ 2 := rfl
/-- Nonnegativity of `leastSquaresObj2D`. -/
theorem leastSquaresObj2D_nonneg (m n N : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (f : ℤ × ℤ → ℝ) : 0 ≤ leastSquaresObj2D m n N hm p f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `leastSquaresObj2D` depends only on off-corner parameters `(k, ℓ) ≠ (m - 1, m - 1)`. -/
theorem leastSquaresObj2D_normalizeModel2D (m n N : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (f : ℤ × ℤ → ℝ) :
    leastSquaresObj2D m n N hm (normalizeModel2D hm p) f = leastSquaresObj2D m n N hm p f :=
  Finset.sum_congr rfl fun ij _ ↦ by rw [leastSquaresResidual2D_normalizeModel2D]
/-- `leastSquaresObj2D` vanishes iff the normalized model residual vanishes on `lsIndexSet2D`. -/
theorem leastSquaresObj2D_eq_zero_iff (m n N : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (f : ℤ × ℤ → ℝ) : leastSquaresObj2D m n N hm p f = 0 ↔
      SatisfiesStrideModel2DOn m n (normalizeModel2D hm p) (lsIndexSet2D m n N) f := by
  rw [leastSquaresObj2D, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ij hij ↦ ?_, fun h ij hij ↦ ?_⟩
  · rw [← leastSquaresResidual2D_eq_predResidual2D_of_normalized hm
        (isNormalizedModel2D_normalizeModel2D hm p), leastSquaresResidual2D_normalizeModel2D]
    exact sq_eq_zero_iff.mp (h ij hij)
  · have hres := h ij hij
    rw [← leastSquaresResidual2D_eq_predResidual2D_of_normalized hm
        (isNormalizedModel2D_normalizeModel2D hm p),
      leastSquaresResidual2D_normalizeModel2D] at hres
    simp [hres]

/-- **Unconditional existence of a least-squares model minimizer (Eq. (19)).** -/
theorem exists_minimizer_leastSquaresObj2D (m n N : ℕ) (hm : 0 < m) (f : ℤ × ℤ → ℝ) :
    ∃ pStar : Fin m × Fin m → ℝ, IsNormalizedModel2D hm pStar ∧
      ∀ p : Fin m × Fin m → ℝ,
        leastSquaresObj2D m n N hm pStar f ≤ leastSquaresObj2D m n N hm p f := by
  classical
  let Idx := ↥(lsIndexSet2D m n N)
  let designMap : (Fin m × Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Idx :=
    { toFun := fun p ↦ WithLp.toLp 2 fun ij : Idx ↦
        ∑ kl ∈ (stencilBox m).erase (lastStencilIdx hm),
          p kl * f (ij.1.1 + (kl.1.val : ℤ) * (n : ℤ), ij.1.2 + (kl.2.val : ℤ) * (n : ℤ))
      map_add' := fun p q ↦ by ext ij; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        ext ij
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun kl _ ↦ mul_assoc c _ _ }
  let target : EuclideanSpace ℝ Idx := WithLp.toLp 2 fun ij : Idx ↦
    -f (ij.1.1 + ((m - 1 : ℕ) : ℤ) * (n : ℤ), ij.1.2 + ((m - 1 : ℕ) : ℤ) * (n : ℤ))
  have hobj_eq : ∀ p : Fin m × Fin m → ℝ,
      leastSquaresObj2D m n N hm p f = ‖target - designMap p‖ ^ 2 := fun p ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply]
    have hsum : (∑ ij : Idx, (target ij - designMap p ij) ^ 2) =
        ∑ ij : ↥(lsIndexSet2D m n N), (leastSquaresResidual2D m n hm p f ij.1) ^ 2 := by
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      have hterm : target ij - designMap p ij = -leastSquaresResidual2D m n hm p f ij.1 := by
        simp only [target, designMap, leastSquaresResidual2D, LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp]; ring
      rw [hterm, neg_sq]
    rw [hsum, Finset.sum_coe_sort (lsIndexSet2D m n N)
      fun ij ↦ (leastSquaresResidual2D m n hm p f ij) ^ 2, leastSquaresObj2D]
  let U : Submodule ℝ (EuclideanSpace ℝ Idx) := LinearMap.range designMap
  let uStar := U.starProjection target
  have huStar : uStar ∈ U := U.starProjection_apply_mem target
  obtain ⟨p₀, hp₀⟩ := LinearMap.mem_range.mp huStar
  refine ⟨normalizeModel2D hm p₀, isNormalizedModel2D_normalizeModel2D hm p₀, fun p ↦ ?_⟩
  rw [leastSquaresObj2D_normalizeModel2D, hobj_eq p₀, hobj_eq p, hp₀]
  have horth : ⟪target - uStar, uStar - designMap p⟫_ℝ = 0 :=
    U.starProjection_inner_eq_zero target (uStar - designMap p)
      (U.sub_mem huStar (LinearMap.mem_range_self designMap p))
  rw [show target - designMap p = (target - uStar) + (uStar - designMap p) by abel]
  simp_rw [sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth]
  simp_rw [← sq]; exact le_add_of_nonneg_right (sq_nonneg _)

end LeastSquares2D

/-! ### 3. Infinite-Dimensionality, Non-Exponential Richness, and Non-Uniqueness -/

section InfiniteDimensionality

private def lexWeight (m : ℕ) (kl : Fin m × Fin m) : ℕ := kl.1.val + m * kl.2.val
private lemma lexWeight_injective {m : ℕ} : Function.Injective (lexWeight m) := by
  intro a b hab
  have h1 : a.1.val = b.1.val := by
    simpa [lexWeight, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.isLt,
      Nat.mod_eq_of_lt b.1.isLt] using congrArg (· % m) hab
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.1.isLt
  have h2 : a.2.val = b.2.val :=
    Nat.eq_of_mul_eq_mul_left hm0 (by have h := hab; dsimp [lexWeight] at h; omega)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
private lemma lexWeight_le_last {m : ℕ} (hm : 0 < m) (kl : Fin m × Fin m) :
    lexWeight m kl ≤ lexWeight m (lastStencilIdx hm) := by
  have h1 : kl.1.val ≤ m - 1 := Nat.le_sub_one_of_lt kl.1.isLt
  have h2 : kl.2.val ≤ m - 1 := Nat.le_sub_one_of_lt kl.2.isLt
  simp only [lexWeight, lastStencilIdx_fst_val, lastStencilIdx_snd_val]; nlinarith
private lemma lexWeight_lt_last {m : ℕ} (hm : 0 < m) {kl : Fin m × Fin m}
    (hkl : kl ≠ lastStencilIdx hm) : lexWeight m kl < lexWeight m (lastStencilIdx hm) :=
  lt_of_le_of_ne (lexWeight_le_last hm kl) fun heq ↦ hkl (lexWeight_injective heq)

private def hPosRec (m : ℕ) (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (S : Finset (Fin m × Fin m)) (Lmin d : ℕ) (hLmin : ∀ kl ∈ S, Lmin ≤ lexWeight m kl)
    (hd : d = lexWeight m (lastStencilIdx hm) - Lmin)
    (init : Fin d → ℤ → ℝ) (u : ℕ) (v : ℤ) : ℝ :=
  if hu : u < d then init ⟨u, hu⟩ v
  else -(S.erase (lastStencilIdx hm)).attach.sum fun kl ↦
    p kl.1 * hPosRec m hm p S Lmin d hLmin hd init
      (u - (lexWeight m (lastStencilIdx hm) - lexWeight m kl.1))
      (v + (kl.1.2.val : ℤ) - ((m - 1 : ℕ) : ℤ))
termination_by u
decreasing_by
  have hlt := lexWeight_lt_last hm (Finset.ne_of_mem_erase kl.2)
  have hmin := hLmin kl.1 (Finset.mem_of_mem_erase kl.2)
  have : d ≤ u := Nat.le_of_not_lt hu; omega

private lemma hPosRec_lt {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (S : Finset (Fin m × Fin m)) (Lmin d : ℕ) (hLmin : ∀ kl ∈ S, Lmin ≤ lexWeight m kl)
    (hd : d = lexWeight m (lastStencilIdx hm) - Lmin)
    (init : Fin d → ℤ → ℝ) {u : ℕ} (hu : u < d) (v : ℤ) :
    hPosRec m hm p S Lmin d hLmin hd init u v = init ⟨u, hu⟩ v := by
  conv_lhs => rw [hPosRec]; simp only [hu, ↓reduceDIte]

private lemma hPosRec_ge {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m → ℝ)
    (S : Finset (Fin m × Fin m)) (Lmin d : ℕ) (hLmin : ∀ kl ∈ S, Lmin ≤ lexWeight m kl)
    (hd : d = lexWeight m (lastStencilIdx hm) - Lmin)
    (init : Fin d → ℤ → ℝ) {u : ℕ} (hu : d ≤ u) (v : ℤ) :
    hPosRec m hm p S Lmin d hLmin hd init u v =
      -∑ kl ∈ S.erase (lastStencilIdx hm), p kl * hPosRec m hm p S Lmin d hLmin hd init
          (u - (lexWeight m (lastStencilIdx hm) - lexWeight m kl))
          (v + (kl.2.val : ℤ) - ((m - 1 : ℕ) : ℤ)) := by
  conv_lhs => rw [hPosRec]; simp only [Nat.not_lt.mpr hu, ↓reduceDIte]
  congr 1; exact Finset.sum_attach (S.erase (lastStencilIdx hm)) fun kl ↦
    p kl * hPosRec m hm p S Lmin d hLmin hd init
      (u - (lexWeight m (lastStencilIdx hm) - lexWeight m kl))
      (v + (kl.2.val : ℤ) - ((m - 1 : ℕ) : ℤ))

private noncomputable def hNegRec (m : ℕ) (p : Fin m × Fin m → ℝ)
    (S : Finset (Fin m × Fin m)) (klMin : Fin m × Fin m)
    (hklMin : ∀ kl ∈ S, lexWeight m klMin ≤ lexWeight m kl)
    (hPosVal : ℕ → ℤ → ℝ) (t : ℕ) (v : ℤ) : ℝ :=
  -(p klMin)⁻¹ * (S.erase klMin).attach.sum fun kl ↦
    let U' : ℤ := -((t : ℤ) + 1) + ((lexWeight m kl.1 - lexWeight m klMin : ℕ) : ℤ)
    let V' : ℤ := v + (kl.1.2.val : ℤ) - (klMin.2.val : ℤ)
    p kl.1 * if 0 ≤ U' then hPosVal U'.toNat V' else hNegRec m p S klMin hklMin hPosVal
      (-U' - 1).toNat V'
termination_by t
decreasing_by
  have hlt := lt_of_le_of_ne (hklMin kl.1 (Finset.mem_of_mem_erase kl.2))
    fun heq ↦ Finset.ne_of_mem_erase kl.2 (lexWeight_injective heq.symm)
  change (-(-((t : ℤ) + 1) + ((lexWeight m kl.1 - lexWeight m klMin : ℕ) : ℤ)) - 1).toNat < t
  omega

private lemma hNegRec_eq (m : ℕ) (p : Fin m × Fin m → ℝ)
    (S : Finset (Fin m × Fin m)) (klMin : Fin m × Fin m)
    (hklMin : ∀ kl ∈ S, lexWeight m klMin ≤ lexWeight m kl)
    (hPosVal : ℕ → ℤ → ℝ) (t : ℕ) (v : ℤ) :
    hNegRec m p S klMin hklMin hPosVal t v = -(p klMin)⁻¹ * ∑ kl ∈ S.erase klMin,
      let U' : ℤ := -((t : ℤ) + 1) + ((lexWeight m kl - lexWeight m klMin : ℕ) : ℤ)
      let V' : ℤ := v + (kl.2.val : ℤ) - (klMin.2.val : ℤ)
      p kl * if 0 ≤ U' then hPosVal U'.toNat V' else hNegRec m p S klMin hklMin hPosVal
        (-U' - 1).toNat V' := by
  conv_lhs => rw [hNegRec]
  congr 1; exact Finset.sum_attach (S.erase klMin) fun kl ↦
    let U' : ℤ := -((t : ℤ) + 1) + ((lexWeight m kl - lexWeight m klMin : ℕ) : ℤ)
    let V' : ℤ := v + (kl.2.val : ℤ) - (klMin.2.val : ℤ)
    p kl * if 0 ≤ U' then hPosVal U'.toNat V' else hNegRec m p S klMin hklMin hPosVal
      (-U' - 1).toNat V'

private lemma predResidual2D_liftStride_one {m n : ℕ} (hn : 0 < n) (p : Fin m × Fin m → ℝ)
    (g : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    predResidual2D m n p (fun rs ↦ g (rs.1 / (n : ℤ), rs.2 / (n : ℤ))) ij =
      predResidual2D m 1 p g (ij.1 / (n : ℤ), ij.2 / (n : ℤ)) := by
  have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  simp only [Int.add_mul_ediv_right _ _ hnz, mul_one, Int.natCast_one]

/-- When all off-corner coefficients of a normalized `m × m` model vanish, `solSpace2D` is `⊥`. -/
theorem solSpace2D_eq_bot_of_trivial {m : ℕ} (hm : 0 < m) (n : ℕ) {p : Fin m × Fin m → ℝ}
    (hp : IsNormalizedModel2D hm p) (htriv : ∀ kl, kl ≠ lastStencilIdx hm → p kl = 0) :
    solSpace2D m n p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg; ext ⟨r, s⟩
  have hres := hg (r - ((m - 1 : ℕ) : ℤ) * (n : ℤ), s - ((m - 1 : ℕ) : ℤ) * (n : ℤ))
  rw [predResidual2D_normalized hm hp] at hres
  have hsum : (∑ kl ∈ (stencilBox m).erase (lastStencilIdx hm),
      p kl * g (r - ((m - 1 : ℕ) : ℤ) * (n : ℤ) + (kl.1.val : ℤ) * (n : ℤ),
        s - ((m - 1 : ℕ) : ℤ) * (n : ℤ) + (kl.2.val : ℤ) * (n : ℤ))) = 0 :=
    Finset.sum_eq_zero fun kl hkl ↦ by rw [htriv kl (Finset.ne_of_mem_erase hkl), zero_mul]
  rw [hsum, zero_add] at hres; simpa using hres

/-- **Infinite-dimensionality of nontrivial 2-D constant-coefficient models (Section 4,
lines 531--532).** -/
theorem not_moduleFinite_solSpace2D_of_nontrivial {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : Fin m × Fin m → ℝ} (hp : IsNormalizedModel2D hm p)
    (hne : ∃ kl ≠ lastStencilIdx hm, p kl ≠ 0) :
    ¬ Module.Finite ℝ (solSpace2D m n p) := by
  classical
  have hp_last : p (lastStencilIdx hm) = 1 := hp
  let S : Finset (Fin m × Fin m) := Finset.univ.filter (fun kl ↦ p kl ≠ 0)
  have hlast_mem : lastStencilIdx hm ∈ S := by simp [S, hp_last]
  obtain ⟨klMin, hklMin_mem, hklMin_le⟩ :=
    Finset.exists_min_image S (lexWeight m) ⟨lastStencilIdx hm, hlast_mem⟩
  let Lmin := lexWeight m klMin; let Lmax := lexWeight m (lastStencilIdx hm); let d := Lmax - Lmin
  have hd_pos : 0 < d := by
    obtain ⟨kl₀, hkl₀_ne, hkl₀_p⟩ := hne
    have h1 := hklMin_le kl₀ (by simp [S, hkl₀_p]); have h2 := lexWeight_lt_last hm hkl₀_ne
    omega
  have hp_min_ne : p klMin ≠ 0 := (Finset.mem_filter.mp hklMin_mem).2
  let hPosFn (init : Fin d → ℤ → ℝ) := hPosRec m hm p S Lmin d hklMin_le rfl init
  let hNegFn (init : Fin d → ℤ → ℝ) := hNegRec m p S klMin hklMin_le (hPosFn init)
  let hFull (init : Fin d → ℤ → ℝ) (U V : ℤ) :=
    if 0 ≤ U then hPosFn init U.toNat V else hNegFn init (-U - 1).toNat V
  let gStrideOne (init : Fin d → ℤ → ℝ) (ij : ℤ × ℤ) := hFull init (ij.1 + (m : ℤ) * ij.2) ij.2
  have hgStrideOne_sol :
      ∀ init : Fin d → ℤ → ℝ, SatisfiesStrideModel2D m 1 p (gStrideOne init) := by
    intro init ⟨i, j⟩
    let u : ℤ := i + (m : ℤ) * j
    have hsum_S : predResidual2D m 1 p (gStrideOne init) (i, j) =
        ∑ kl ∈ S, p kl * hFull init (u + (lexWeight m kl : ℤ)) (j + (kl.2.val : ℤ)) := by
      rw [predResidual2D, ← Finset.sum_subset
        (Finset.filter_subset (fun kl ↦ p kl ≠ 0) Finset.univ)]
      · refine Finset.sum_congr rfl fun kl _ ↦ ?_
        congr 1; simp only [gStrideOne, u, lexWeight, Nat.cast_one, mul_one]; congr 1
        push_cast; ring
      · intro kl _ hnot; simp [show p kl = 0 by simpa [S] using hnot]
    rw [hsum_S]
    by_cases hcase : (d : ℤ) ≤ u + (Lmax : ℤ)
    · have hnonneg : ∀ kl ∈ S, 0 ≤ u + (lexWeight m kl : ℤ) := fun kl hkl ↦ by
        have h1 := hklMin_le kl hkl; have h2 := hklMin_le _ hlast_mem; omega
      have heq_pos : ∀ kl ∈ S, hFull init (u + (lexWeight m kl : ℤ)) (j + (kl.2.val : ℤ)) =
          hPosFn init (u + (lexWeight m kl : ℤ)).toNat (j + (kl.2.val : ℤ)) :=
        fun kl hkl ↦ by simp [hFull, hnonneg kl hkl]
      rw [← Finset.add_sum_erase S _ hlast_mem, heq_pos _ hlast_mem, hp_last, one_mul]
      have hunfold := hPosRec_ge hm p S Lmin d hklMin_le rfl init
        (show d ≤ (u + (Lmax : ℤ)).toNat by omega) (j + ((m - 1 : ℕ) : ℤ))
      change hPosFn init (u + (Lmax : ℤ)).toNat (j + ((m - 1 : ℕ) : ℤ)) = _ at hunfold
      simp only [lastStencilIdx_snd_val]
      have hmatch : (∑ kl ∈ S.erase (lastStencilIdx hm),
            p kl * hFull init (u + (lexWeight m kl : ℤ)) (j + (kl.2.val : ℤ))) =
          ∑ kl ∈ S.erase (lastStencilIdx hm),
            p kl * hPosFn init ((u + (Lmax : ℤ)).toNat - (Lmax - lexWeight m kl))
              (j + ((m - 1 : ℕ) : ℤ) + (kl.2.val : ℤ) - ((m - 1 : ℕ) : ℤ)) := by
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hmem := Finset.mem_of_mem_erase hkl; rw [heq_pos kl hmem]
        have hle_max := lexWeight_le_last hm kl; have hmin_kl := hklMin_le kl hmem
        rw [show (u + (lexWeight m kl : ℤ)).toNat =
            (u + (Lmax : ℤ)).toNat - (Lmax - lexWeight m kl) by omega,
          show j + (kl.2.val : ℤ) =
            j + ((m - 1 : ℕ) : ℤ) + (kl.2.val : ℤ) - ((m - 1 : ℕ) : ℤ) by ring]
      rw [hmatch, hunfold]; ring
    · have hlt : u + (Lmin : ℤ) < 0 := by have h1 := hklMin_le _ hlast_mem; omega
      let t := (-(u + (Lmin : ℤ)) - 1).toNat
      have hfull_min : hFull init (u + (Lmin : ℤ)) (j + (klMin.2.val : ℤ)) =
          hNegFn init t (j + (klMin.2.val : ℤ)) := by simp [hFull, not_le.mpr hlt, t]
      rw [← Finset.add_sum_erase S _ hklMin_mem, hfull_min]
      have hunfold := hNegRec_eq m p S klMin hklMin_le (hPosFn init) t (j + (klMin.2.val : ℤ))
      change hNegFn init t (j + (klMin.2.val : ℤ)) = _ at hunfold
      have hmatch : (∑ kl ∈ S.erase klMin,
            p kl * hFull init (u + (lexWeight m kl : ℤ)) (j + (kl.2.val : ℤ))) =
          ∑ kl ∈ S.erase klMin,
            let U' := -((t : ℤ) + 1) + ((lexWeight m kl - Lmin : ℕ) : ℤ)
            let V' := j + (klMin.2.val : ℤ) + (kl.2.val : ℤ) - (klMin.2.val : ℤ)
            p kl * if 0 ≤ U' then hPosFn init U'.toNat V' else hNegFn init (-U' - 1).toNat V' := by
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hmin_kl := hklMin_le kl (Finset.mem_of_mem_erase hkl)
        rw [show -((t : ℤ) + 1) + ((lexWeight m kl - Lmin : ℕ) : ℤ) =
            u + (lexWeight m kl : ℤ) by omega,
          show j + (klMin.2.val : ℤ) + (kl.2.val : ℤ) - (klMin.2.val : ℤ) =
            j + (kl.2.val : ℤ) by ring]
      rw [hmatch, hunfold]; field_simp [hp_min_ne]; ring
  let eSeq (v₀ : ℤ) : solSpace2D m n p :=
    ⟨fun rs ↦ gStrideOne (fun z w ↦ if z.val = 0 ∧ w = v₀ then 1 else 0)
        (rs.1 / (n : ℤ), rs.2 / (n : ℤ)),
      fun ij ↦ by rw [predResidual2D_liftStride_one hn]; exact hgStrideOne_sol _ _⟩
  have hlin : LinearIndependent ℝ eSeq := by
    rw [linearIndependent_iff']; intro t c hc v₀ hv₀
    have heval := congrArg
      (fun x : solSpace2D m n p ↦ x.1 (-((m : ℤ) * v₀) * (n : ℤ), v₀ * (n : ℤ))) hc
    have hsum_eval :
        (∑ v ∈ t, c v * (eSeq v).1 (-((m : ℤ) * v₀) * (n : ℤ), v₀ * (n : ℤ))) = 0 := by
      simpa [Finset.sum_apply] using heval
    have hhnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    have hdelta : ∀ v : ℤ,
        (eSeq v).1 (-((m : ℤ) * v₀) * (n : ℤ), v₀ * (n : ℤ)) = if v₀ = v then 1 else 0 := by
      intro v; dsimp only [eSeq, gStrideOne, hFull]
      rw [Int.mul_ediv_cancel _ hhnz, Int.mul_ediv_cancel _ hhnz, neg_add_cancel]
      simp only [le_rfl, ↓reduceIte, Int.toNat_zero]
      dsimp only [hPosFn]; rw [hPosRec_lt hm p S Lmin d hklMin_le rfl _ hd_pos]
      by_cases hv : v₀ = v <;> simp [hv]
    rw [Finset.sum_congr rfl (fun v _ ↦ by rw [hdelta v])] at hsum_eval
    simpa [hv₀] using hsum_eval
  intro hfin; exact @not_finite ℤ inferInstance hlin.finite

/-- **Exact characterization of infinite-dimensionality of `solSpace2D`.** -/
theorem not_moduleFinite_solSpace2D_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : Fin m × Fin m → ℝ} (hp : IsNormalizedModel2D hm p) :
    ¬ Module.Finite ℝ (solSpace2D m n p) ↔ ∃ kl ≠ lastStencilIdx hm, p kl ≠ 0 := by
  refine ⟨fun hinf ↦ ?_, not_moduleFinite_solSpace2D_of_nontrivial hm hn hp⟩
  by_contra htriv; push Not at htriv
  rw [solSpace2D_eq_bot_of_trivial hm n hp htriv] at hinf; exact hinf inferInstance

/-- When all off-corner coefficients of a normalized model vanish, `continuousSolSpace2D` is `⊥`.
-/
theorem continuousSolSpace2D_eq_bot_of_trivial {m : ℕ} (hm : 0 < m) (d : ℝ)
    {p : Fin m × Fin m → ℝ} (hp : IsNormalizedModel2D hm p)
    (htriv : ∀ kl, kl ≠ lastStencilIdx hm → p kl = 0) :
    continuousSolSpace2D m d p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg; ext ⟨x, y⟩
  have hres := hg (x - ((m - 1 : ℕ) : ℝ) * d) (y - ((m - 1 : ℕ) : ℝ) * d)
  have hp1 : p (lastStencilIdx hm) = 1 := hp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastStencilIdx hm))] at hres
  have hsum : (∑ kl ∈ Finset.univ.erase (lastStencilIdx hm),
      p kl * g (x - ((m - 1 : ℕ) : ℝ) * d + (kl.1.val : ℝ) * d,
        y - ((m - 1 : ℕ) : ℝ) * d + (kl.2.val : ℝ) * d)) = 0 :=
    Finset.sum_eq_zero fun kl hkl ↦ by rw [htriv kl (Finset.ne_of_mem_erase hkl), zero_mul]
  rw [hsum, add_zero, hp1, one_mul, lastStencilIdx_fst_val, lastStencilIdx_snd_val] at hres
  simpa using hres

/-- **Infinite-dimensionality of continuous-domain solutions on `ℝ × ℝ` (Section 4,
lines 531--532).** -/
theorem not_moduleFinite_continuousSolSpace2D_of_nontrivial {m : ℕ} (hm : 0 < m) {d : ℝ}
    (hd : d ≠ 0) {p : Fin m × Fin m → ℝ} (hp : IsNormalizedModel2D hm p)
    (hne : ∃ kl ≠ lastStencilIdx hm, p kl ≠ 0) :
    ¬ Module.Finite ℝ (continuousSolSpace2D m d p) := by
  classical
  let evalLin : continuousSolSpace2D m d p →ₗ[ℝ] solSpace2D m 1 p :=
    { toFun := fun g ↦ ⟨fun rs ↦ g.1 ((rs.1 : ℝ) * d, (rs.2 : ℝ) * d), fun ⟨r, s⟩ ↦ by
        simpa [predResidual2D, add_mul] using g.2 ((r : ℝ) * d) ((s : ℝ) * d)⟩
      map_add' := fun g h ↦ by ext rs; simp
      map_smul' := fun c g ↦ by ext rs; simp }
  have hsurj : Function.Surjective evalLin := fun c ↦ by
    refine ⟨⟨fun xy ↦ c.1 (⌊xy.1 / d⌋, ⌊xy.2 / d⌋), fun x y ↦ ?_⟩, ?_⟩
    · have hterm : ∀ kl : Fin m × Fin m,
          p kl * c.1 (⌊(x + (kl.1.val : ℝ) * d) / d⌋, ⌊(y + (kl.2.val : ℝ) * d) / d⌋) =
            p kl * c.1 (⌊x / d⌋ + (kl.1.val : ℤ) * (1 : ℕ),
              ⌊y / d⌋ + (kl.2.val : ℤ) * (1 : ℕ)) := fun kl ↦ by
        rw [show (x + (kl.1.val : ℝ) * d) / d = x / d + ((kl.1.val : ℤ) : ℝ) by
            push_cast; field_simp [hd], Int.floor_add_intCast,
          show (y + (kl.2.val : ℝ) * d) / d = y / d + ((kl.2.val : ℤ) : ℝ) by
            push_cast; field_simp [hd], Int.floor_add_intCast]
        simp
      simpa [predResidual2D, hterm] using c.2 (⌊x / d⌋, ⌊y / d⌋)
    · ext ⟨r, s⟩
      simp [evalLin, mul_div_cancel_right₀ _ hd]
  intro hfin
  exact not_moduleFinite_solSpace2D_of_nontrivial hm zero_lt_one hp hne
    (Module.Finite.of_surjective evalLin hsurj)

/-- **Exact characterization of infinite-dimensionality of `continuousSolSpace2D`.** -/
theorem not_moduleFinite_continuousSolSpace2D_iff {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : d ≠ 0)
    {p : Fin m × Fin m → ℝ} (hp : IsNormalizedModel2D hm p) :
    ¬ Module.Finite ℝ (continuousSolSpace2D m d p) ↔ ∃ kl ≠ lastStencilIdx hm, p kl ≠ 0 := by
  refine ⟨fun hinf ↦ ?_, not_moduleFinite_continuousSolSpace2D_of_nontrivial hm hd hp⟩
  by_contra htriv; push Not at htriv
  rw [continuousSolSpace2D_eq_bot_of_trivial hm d hp htriv] at hinf; exact hinf inferInstance

end InfiniteDimensionality

/-! ### 4. 2-D Models Exceed Exponential Sums & Non-Uniqueness of Direct Extension -/

section NonExponentialAndNonUniqueness

/-- Normalized `2 × 2` constant-coefficient diagonal-transport model `g_{i+1,j+1} - g_{i,j} = 0`. -/
@[expose] def diagShiftModel2D : Fin 2 × Fin 2 → ℝ | (0, 0) => -1 | (1, 1) => 1 | _ => 0
/-- Definitional values of `diagShiftModel2D`. -/
theorem diagShiftModel2D_def : diagShiftModel2D = fun kl : Fin 2 × Fin 2 ↦
    match kl with | (0, 0) => -1 | (1, 1) => 1 | _ => 0 := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
/-- `diagShiftModel2D` is a normalized `2 × 2` model (`p_{1,1} = 1`). -/
theorem isNormalizedModel2D_diagShiftModel2D :
    IsNormalizedModel2D (by decide : 0 < 2) diagShiftModel2D := rfl
@[simp, grind =] theorem predResidual2D_diagShiftModel2D (n : ℕ) (f : ℤ × ℤ → ℝ) (i j : ℤ) :
    predResidual2D 2 n diagShiftModel2D f (i, j) = f (i + (n : ℤ), j + (n : ℤ)) - f (i, j) := by
  simp [predResidual2D, Fintype.sum_prod_type, Fin.sum_univ_two, diagShiftModel2D]; ring

/-- Smooth `C^∞` bivariate Gaussian ridge `g(x, y) = exp (-(x - y)^2)`. -/
@[expose] noncomputable def diagGaussian2D (xy : ℝ × ℝ) : ℝ := Real.exp (-(xy.1 - xy.2) ^ 2)
/-- Definitional formula for `diagGaussian2D`. -/
theorem diagGaussian2D_def (xy : ℝ × ℝ) : diagGaussian2D xy = Real.exp (-(xy.1 - xy.2) ^ 2) := rfl
/-- Grid evaluation sequence `g_{i,j} = exp (-(i - j)^2)` of `diagGaussian2D`. -/
@[expose] noncomputable def diagGaussianSeq (ij : ℤ × ℤ) : ℝ :=
  Real.exp (-((ij.1 : ℝ) - (ij.2 : ℝ)) ^ 2)
/-- Definitional formula for `diagGaussianSeq`. -/
theorem diagGaussianSeq_def (ij : ℤ × ℤ) :
    diagGaussianSeq ij = Real.exp (-((ij.1 : ℝ) - (ij.2 : ℝ)) ^ 2) := rfl
/-- `diagGaussian2D` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_diagGaussian2D : ContDiff ℝ ⊤ diagGaussian2D := by unfold diagGaussian2D; fun_prop

/-- `diagGaussian2D` satisfies the `2 × 2` constant-coefficient model `diagShiftModel2D`. -/
theorem satisfiesContinuousModel2D_diagGaussian2D :
    SatisfiesContinuousModel2D 2 1 diagShiftModel2D diagGaussian2D := by
  intro x y
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, diagShiftModel2D, diagGaussian2D]
  rw [show (x + 1 * 1 - (y + 1 * 1)) ^ 2 = (x - y) ^ 2 by ring,
    show (x + 0 * 1 - (y + 0 * 1)) ^ 2 = (x - y) ^ 2 by ring]
  ring

/-- `diagGaussianSeq` satisfies the `2 × 2` constant-coefficient model `diagShiftModel2D`. -/
theorem satisfiesStrideModel2D_diagGaussianSeq :
    SatisfiesStrideModel2D 2 1 diagShiftModel2D diagGaussianSeq := by
  intro ⟨i, j⟩
  rw [predResidual2D_diagShiftModel2D]
  simp only [diagGaussianSeq]
  push_cast
  rw [show ((i : ℝ) + 1 - ((j : ℝ) + 1)) ^ 2 = ((i : ℝ) - (j : ℝ)) ^ 2 by ring, sub_self]

/-- Every finite sum of complex geometric sequences satisfies a `LinearRecurrence ℂ`. -/
theorem exists_linearRecurrence_isSolution_sum_pow (R : ℕ) (c lam : Fin R → ℂ) :
    ∃ E : LinearRecurrence ℂ, E.IsSolution (fun n : ℕ ↦ ∑ r : Fin R, c r * (lam r) ^ n) := by
  let P : Polynomial ℂ := ∏ r : Fin R, (Polynomial.X - Polynomial.C (lam r))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun r _ ↦ Polynomial.monic_X_sub_C (lam r)
  let d := P.natDegree; let E : LinearRecurrence ℂ := ⟨d, fun k : Fin d ↦ -P.coeff k.val⟩
  have hchar : E.charPoly = P := by
    ext k
    rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.coeff_monomial,
      Polynomial.finsetSum_coeff]
    have hsum : (∑ i : Fin d, (Polynomial.monomial (i : ℕ) (E.coeffs i)).coeff k) =
        if k < d then -P.coeff k else 0 := by
      simp_rw [Polynomial.coeff_monomial]
      split_ifs with hkd
      · rw [Finset.sum_eq_single ⟨k, hkd⟩]
        · simp [E]
        · intro b _ hb; simp [show (b : ℕ) ≠ k from fun h ↦ hb (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · exact Finset.sum_eq_zero fun b _ ↦ by
          simp [show (b : ℕ) ≠ k from Nat.ne_of_lt (lt_of_lt_of_le b.isLt (not_lt.mp hkd))]
    rw [hsum]; simp only [E, d]
    rcases lt_trichotomy k P.natDegree with hlt | rfl | hgt
    · simp [hlt, hlt.ne']
    · simp [hP_monic.coeff_natDegree]
    · simp [hgt.ne, not_lt.mpr hgt.le, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  refine ⟨E, ?_⟩
  have hgeom : ∀ r : Fin R, (fun n : ℕ ↦ (lam r) ^ n) ∈ E.solSpace := fun r ↦
    (E.is_sol_iff_mem_solSpace _).mp <| (E.geom_sol_iff_root_charPoly (lam r)).mpr <| by
      rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hlin : (∑ r : Fin R, c r • fun n : ℕ ↦ (lam r) ^ n) ∈ E.solSpace :=
    Submodule.sum_mem E.solSpace fun r _ ↦ E.solSpace.smul_mem (c r) (hgeom r)
  have heq : (∑ r : Fin R, c r • fun n : ℕ ↦ (lam r) ^ n) =
      fun n : ℕ ↦ ∑ r : Fin R, c r * (lam r) ^ n := by ext n; simp
  rw [← E.is_sol_iff_mem_solSpace, heq] at hlin; exact hlin

/-- The super-exponentially decaying sequence `n ↦ exp (-n^2)` satisfies no constant-coefficient
linear recurrence over `ℂ`. -/
theorem not_isSolution_neg_sq_exp :
    ¬ ∃ E : LinearRecurrence ℂ,
      E.IsSolution (fun n : ℕ ↦ (Real.exp (-((n : ℝ) ^ 2)) : ℂ)) := by
  rintro ⟨E, hsol⟩
  let u : ℕ → ℂ := fun n ↦ (Real.exp (-((n : ℝ) ^ 2)) : ℂ)
  have hu_ne : ∀ m : ℕ, u m ≠ 0 := fun m ↦ Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  by_cases hord : E.order = 0
  · exact hu_ne 0 (by simpa [u, hord] using hsol 0)
  · let A : Finset (Fin E.order) := Finset.univ.filter (fun k ↦ E.coeffs k ≠ 0)
    by_cases hA : A.Nonempty
    · obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image A (fun k : Fin E.order ↦ k.val) hA
      have hk₀_ne : E.coeffs k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
      have hratio : ∀ (j n : ℕ), k₀.val + 1 ≤ j →
          ‖u (n + j) / u (n + k₀.val)‖ ≤ Real.exp (-(2 * (n : ℝ) + 1)) := fun j n hj ↦ by
        have hu_norm : ∀ m : ℕ, ‖u m‖ = Real.exp (-((m : ℝ) ^ 2)) :=
          fun m ↦ by dsimp only [u]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [norm_div, hu_norm, hu_norm, ← Real.exp_sub]; apply Real.exp_le_exp.mpr
        have hk₀n : (0 : ℝ) ≤ (n : ℝ) + (k₀.val : ℝ) := by positivity
        have hj_real : (n : ℝ) + (k₀.val : ℝ) + 1 ≤ (n : ℝ) + (j : ℝ) := by
          exact_mod_cast (show n + k₀.val + 1 ≤ n + j by omega)
        have hsq : ((n : ℝ) + (k₀.val : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + (j : ℝ)) ^ 2 := by nlinarith
        push_cast; linarith
      have hbound : ∀ n : ℕ, ‖E.coeffs k₀‖ ≤
          (1 + ∑ k ∈ A.erase k₀, ‖E.coeffs k‖) * Real.exp (-(2 * (n : ℝ) + 1)) := fun n ↦ by
        have hn := hsol n
        have hsum_A : (∑ k : Fin E.order, E.coeffs k * u (n + k.val)) =
            ∑ k ∈ A, E.coeffs k * u (n + k.val) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ E.coeffs k ≠ 0) Finset.univ)]
          intro k _ hnot; simp [show E.coeffs k = 0 by simpa [A] using hnot]
        rw [hsum_A, ← Finset.add_sum_erase A _ hk₀_mem] at hn
        have hcoeff : E.coeffs k₀ = u (n + E.order) / u (n + k₀.val) -
            ∑ k ∈ A.erase k₀, E.coeffs k * (u (n + k.val) / u (n + k₀.val)) := by
          have huk := hu_ne (n + k₀.val); rw [eq_sub_iff_add_eq]; apply mul_right_cancel₀ huk
          rw [add_mul, div_mul_cancel₀ _ huk, Finset.sum_mul]
          have hsm : (∑ k ∈ A.erase k₀,
              E.coeffs k * (u (n + k.val) / u (n + k₀.val)) * u (n + k₀.val)) =
              ∑ k ∈ A.erase k₀, E.coeffs k * u (n + k.val) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ huk]
          rw [hsm, ← hn]
        calc ‖E.coeffs k₀‖
            ≤ ‖u (n + E.order) / u (n + k₀.val)‖ +
                ‖∑ k ∈ A.erase k₀, E.coeffs k * (u (n + k.val) / u (n + k₀.val))‖ := by
              rw [hcoeff]; exact norm_sub_le _ _
          _ ≤ Real.exp (-(2 * (n : ℝ) + 1)) +
                ∑ k ∈ A.erase k₀, ‖E.coeffs k‖ * Real.exp (-(2 * (n : ℝ) + 1)) := by
              gcongr
              · exact hratio E.order n k₀.isLt
              · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_); rw [norm_mul]
                have hk_min := hk₀_min k (Finset.mem_of_mem_erase hk)
                have hk_ne : k.val ≠ k₀.val := fun heq ↦ (Finset.ne_of_mem_erase hk) (Fin.ext heq)
                exact mul_le_mul_of_nonneg_left (hratio k.val n (by omega)) (norm_nonneg _)
          _ = (1 + ∑ k ∈ A.erase k₀, ‖E.coeffs k‖) * Real.exp (-(2 * (n : ℝ) + 1)) := by
              rw [← Finset.sum_mul, add_mul, one_mul]
      have htend : Filter.Tendsto (fun n : ℕ ↦
          (1 + ∑ k ∈ A.erase k₀, ‖E.coeffs k‖) * Real.exp (-(2 * (n : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun n : ℕ ↦ -(2 * (n : ℝ) + 1)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp <| Filter.tendsto_atTop_add_const_right _ 1
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul _
      exact hk₀_ne <| norm_le_zero_iff.mp <|
        le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hbound)
    · have hzero : E.coeffs = 0 := by
        ext k; by_contra hck; exact hA ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩⟩
      exact hu_ne E.order (by simpa [u, hzero] using hsol 0)

/-- **2-D constant-coefficient models strictly exceed exponential sums (Section 1, lines 114--115;
Section 2, lines 143--144).** -/
theorem not_exists_expSum2D_diagGaussian2D :
    ¬ ∃ (R : ℕ) (c α β : Fin R → ℂ),
      ∀ x y : ℝ, (diagGaussian2D (x, y) : ℂ) = ∑ r, c r * Complex.exp (α r * x + β r * y) := by
  rintro ⟨R, c, α, β, hrep⟩; apply not_isSolution_neg_sq_exp
  obtain ⟨E, hE⟩ := exists_linearRecurrence_isSolution_sum_pow R c (fun r ↦ Complex.exp (α r))
  refine ⟨E, fun n ↦ ?_⟩
  have hfun : ∀ m : ℕ, (Real.exp (-((m : ℝ) ^ 2)) : ℂ) =
      ∑ r : Fin R, c r * (Complex.exp (α r)) ^ m := fun m ↦ by
    have hxy := hrep (m : ℝ) 0
    simp only [diagGaussian2D, sub_zero, Complex.ofReal_zero, mul_zero, add_zero,
      Complex.ofReal_natCast] at hxy
    rw [hxy]; exact Finset.sum_congr rfl fun r _ ↦ by rw [← Complex.exp_nat_mul, mul_comm (m : ℂ)]
  simpa only [hfun] using hE n

/-- **Grid-sequence separation (Section 1, lines 114--115; Section 2, lines 142--144).** -/
theorem not_exists_expSumSeq2D_diagGaussianSeq :
    ¬ ∃ (R : ℕ) (c lam mu : Fin R → ℂ),
      ∀ i j : ℕ, (diagGaussianSeq (i, j) : ℂ) = ∑ r, c r * (lam r) ^ i * (mu r) ^ j := by
  rintro ⟨R, c, lam, mu, hrep⟩; apply not_isSolution_neg_sq_exp
  obtain ⟨E, hE⟩ := exists_linearRecurrence_isSolution_sum_pow R c lam
  refine ⟨E, fun n ↦ ?_⟩
  have hfun : ∀ m : ℕ, (Real.exp (-((m : ℝ) ^ 2)) : ℂ) = ∑ r : Fin R, c r * (lam r) ^ m :=
    fun m ↦ by simpa [diagGaussianSeq] using hrep m 0
  simpa only [hfun] using hE n

/-- Diagonal indicator sequence supported on `i - j = n₀ - n₁` with amplitude `c`. -/
@[expose] def diagKernelSeq (c : ℝ) (n₀ n₁ : ℤ) (ij : ℤ × ℤ) : ℝ :=
  if ij.1 - ij.2 = n₀ - n₁ then c else 0
/-- Definitional formula for `diagKernelSeq`. -/
theorem diagKernelSeq_def (c : ℝ) (n₀ n₁ : ℤ) (ij : ℤ × ℤ) :
    diagKernelSeq c n₀ n₁ ij = if ij.1 - ij.2 = n₀ - n₁ then c else 0 := rfl

/-- **Impossibility of unique direct extension from `D_0` to `D` by the model alone (Section 4,
lines 588--590).** -/
theorem directExtension_nonunique {N m : ℕ} (n : ℕ) (hm : 2 ≤ m)
    {n₀ n₁ : ℤ} (hn₀ : n₀ ≤ 0) (hNn₁ : (N : ℤ) ≤ n₁) (hstrict : n₀ < 0 ∨ (N : ℤ) < n₁) :
    ∃ (p : Fin m × Fin m → ℝ) (g : ℝ → (ℤ × ℤ → ℝ)),
      IsNormalizedModel2D (by omega) p ∧ (∀ c : ℝ, SatisfiesStrideModel2D m n p (g c)) ∧
      (∀ c : ℝ, ∀ ij ∈ gridDomain2D 0 N, g c ij = 0) ∧
      ((n₀, n₁) ∈ gridDomain2D n₀ n₁) ∧ (∀ c : ℝ, g c (n₀, n₁) = c) := by
  classical
  have hmPos : 0 < m := by omega
  let p : Fin m × Fin m → ℝ := fun kl ↦
    if kl = (⟨0, hmPos⟩, ⟨0, hmPos⟩) then -1 else if kl = lastStencilIdx hmPos then 1 else 0
  have hzero_ne_last : (⟨0, hmPos⟩, ⟨0, hmPos⟩) ≠ lastStencilIdx hmPos := fun h ↦ by
    have := congrArg (fun x : Fin m × Fin m ↦ x.1.val) h
    simp only [lastStencilIdx_fst_val] at this; omega
  refine ⟨p, fun c ↦ diagKernelSeq c n₀ n₁, by simp [IsNormalizedModel2D, p, hzero_ne_last.symm],
    ?_, ?_, mem_gridDomain2D_iff.mpr ⟨le_rfl, by lia, by lia, le_rfl⟩,
    fun c ↦ by simp [diagKernelSeq]⟩
  · intro c ⟨i, j⟩; rw [predResidual2D]
    have hp_supp : (∑ kl : Fin m × Fin m, p kl * diagKernelSeq c n₀ n₁
          (i + (kl.1.val : ℤ) * (n : ℤ), j + (kl.2.val : ℤ) * (n : ℤ))) =
        p (⟨0, hmPos⟩, ⟨0, hmPos⟩) * diagKernelSeq c n₀ n₁ (i, j) +
          p (lastStencilIdx hmPos) * diagKernelSeq c n₀ n₁
            (i + ((m - 1 : ℕ) : ℤ) * (n : ℤ), j + ((m - 1 : ℕ) : ℤ) * (n : ℤ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ {(⟨0, hmPos⟩, ⟨0, hmPos⟩), lastStencilIdx hmPos}),
        Finset.sum_pair hzero_ne_last]
      · simp
      · intro kl _ hnot
        have h1 : kl ≠ (⟨0, hmPos⟩, ⟨0, hmPos⟩) := fun h ↦ hnot (by simp [h])
        have h2 : kl ≠ lastStencilIdx hmPos := fun h ↦ hnot (by simp [h])
        simp [p, h1, h2]
    rw [hp_supp, show p (⟨0, hmPos⟩, ⟨0, hmPos⟩) = -1 by simp [p],
      show p (lastStencilIdx hmPos) = 1 by simp [p, hzero_ne_last.symm]]
    simp only [diagKernelSeq,
      show i + ((m - 1 : ℕ) : ℤ) * (n : ℤ) - (j + ((m - 1 : ℕ) : ℤ) * (n : ℤ)) = i - j by ring]
    ring
  · intro c ij hij; rw [mem_gridDomain2D_iff] at hij
    simp [diagKernelSeq, (show n₀ - n₁ < ij.1 - ij.2 by lia).ne']

end NonExponentialAndNonUniqueness

/-! ### 5. 2-D Biharmonic Smoothing Functional & Variational Algorithm
(Eq. (20), Eq. (21), Eq. (22), Eq. (23)) -/

section VariationalSmoothing2D

/-- Centered second difference in the first coordinate: `g_{i-1,j} - 2 g_{i,j} + g_{i+1,j}`. -/
@[expose] def deltaXX (g : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ := g (i - 1, j) - 2 * g (i, j) + g (i + 1, j)
/-- Definitional formula for `deltaXX`. -/
theorem deltaXX_def (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaXX g i j = g (i - 1, j) - 2 * g (i, j) + g (i + 1, j) := rfl
/-- Centered second difference in the second coordinate: `g_{i,j-1} - 2 g_{i,j} + g_{i,j+1}`. -/
@[expose] def deltaYY (g : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ := g (i, j - 1) - 2 * g (i, j) + g (i, j + 1)
/-- Definitional formula for `deltaYY`. -/
theorem deltaYY_def (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaYY g i j = g (i, j - 1) - 2 * g (i, j) + g (i, j + 1) := rfl
/-- Backward mixed second difference: `g_{i,j} - g_{i-1,j} - g_{i,j-1} + g_{i-1,j-1}`. -/
@[expose] def deltaXY (g : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  g (i, j) - g (i - 1, j) - g (i, j - 1) + g (i - 1, j - 1)
/-- Definitional formula for `deltaXY`. -/
theorem deltaXY_def (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaXY g i j = g (i, j) - g (i - 1, j) - g (i, j - 1) + g (i - 1, j - 1) := rfl

@[simp, grind =] theorem deltaXX_zero (i j : ℤ) : deltaXX 0 i j = 0 := by simp [deltaXX]
@[simp, grind =] theorem deltaYY_zero (i j : ℤ) : deltaYY 0 i j = 0 := by simp [deltaYY]
@[simp, grind =] theorem deltaXY_zero (i j : ℤ) : deltaXY 0 i j = 0 := by simp [deltaXY]
@[simp, grind =] theorem deltaXX_add (g h : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaXX (g + h) i j = deltaXX g i j + deltaXX h i j := by simp [deltaXX]; ring
@[simp, grind =] theorem deltaYY_add (g h : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaYY (g + h) i j = deltaYY g i j + deltaYY h i j := by simp [deltaYY]; ring
@[simp, grind =] theorem deltaXY_add (g h : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaXY (g + h) i j = deltaXY g i j + deltaXY h i j := by simp [deltaXY]; ring
@[simp, grind =] theorem deltaXX_smul (c : ℝ) (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaXX (c • g) i j = c * deltaXX g i j := by simp [deltaXX]; ring
@[simp, grind =] theorem deltaYY_smul (c : ℝ) (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaYY (c • g) i j = c * deltaYY g i j := by simp [deltaYY]; ring
@[simp, grind =] theorem deltaXY_smul (c : ℝ) (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    deltaXY (c • g) i j = c * deltaXY g i j := by simp [deltaXY]; ring

/-- Local quadratic discrete-biharmonic smoothing operator `Q g_{i,j}` (Eq. (22)). -/
@[expose] noncomputable def quadStencilQ (g : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  (deltaXX g i j) ^ 2 + (deltaYY g i j) ^ 2 +
    (1 / 4 : ℝ) * ((deltaXY g i j) ^ 2 + (deltaXY g (i + 1) j) ^ 2 +
      (deltaXY g i (j + 1)) ^ 2 + (deltaXY g (i + 1) (j + 1)) ^ 2)
/-- Definitional formula for `quadStencilQ`. -/
theorem quadStencilQ_def (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    quadStencilQ g i j = (deltaXX g i j) ^ 2 + (deltaYY g i j) ^ 2 +
      (1 / 4 : ℝ) * ((deltaXY g i j) ^ 2 + (deltaXY g (i + 1) j) ^ 2 +
        (deltaXY g i (j + 1)) ^ 2 + (deltaXY g (i + 1) (j + 1)) ^ 2) := rfl
@[simp, grind =] theorem quadStencilQ_zero (i j : ℤ) : quadStencilQ 0 i j = 0 := by
  simp [quadStencilQ]
/-- Associated bilinear form for `quadStencilQ` at node `(i, j)`. -/
@[expose] noncomputable def quadStencilBilinear (g h : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  deltaXX g i j * deltaXX h i j + deltaYY g i j * deltaYY h i j +
    (1 / 4 : ℝ) * (deltaXY g i j * deltaXY h i j + deltaXY g (i + 1) j * deltaXY h (i + 1) j +
      deltaXY g i (j + 1) * deltaXY h i (j + 1) +
      deltaXY g (i + 1) (j + 1) * deltaXY h (i + 1) (j + 1))
/-- Definitional formula for `quadStencilBilinear`. -/
theorem quadStencilBilinear_def (g h : ℤ × ℤ → ℝ) (i j : ℤ) :
    quadStencilBilinear g h i j = deltaXX g i j * deltaXX h i j + deltaYY g i j * deltaYY h i j +
      (1 / 4 : ℝ) * (deltaXY g i j * deltaXY h i j + deltaXY g (i + 1) j * deltaXY h (i + 1) j +
        deltaXY g i (j + 1) * deltaXY h i (j + 1) +
        deltaXY g (i + 1) (j + 1) * deltaXY h (i + 1) (j + 1)) := rfl
@[simp, grind =] theorem quadStencilBilinear_self (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    quadStencilBilinear g g i j = quadStencilQ g i j := by
  simp only [quadStencilBilinear, quadStencilQ, sq]
/-- Nonnegativity of `quadStencilQ`. -/
theorem quadStencilQ_nonneg (g : ℤ × ℤ → ℝ) (i j : ℤ) : 0 ≤ quadStencilQ g i j := by
  unfold quadStencilQ; positivity

private lemma sum_sq_six_eq_zero {a b c d e f : ℝ}
    (h : a ^ 2 + b ^ 2 + (1 / 4 : ℝ) * (c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have ha := sq_nonneg a; have hb := sq_nonneg b; have hc := sq_nonneg c
  have hd := sq_nonneg d; have he := sq_nonneg e; have hf := sq_nonneg f
  exact ⟨sq_eq_zero_iff.mp (by nlinarith), sq_eq_zero_iff.mp (by nlinarith),
    sq_eq_zero_iff.mp (by nlinarith), sq_eq_zero_iff.mp (by nlinarith),
    sq_eq_zero_iff.mp (by nlinarith), sq_eq_zero_iff.mp (by nlinarith)⟩

/-- Vanishing of `quadStencilQ g i j` forces all six constituent second differences to vanish. -/
theorem quadStencilQ_eq_zero_iff (g : ℤ × ℤ → ℝ) (i j : ℤ) :
    quadStencilQ g i j = 0 ↔ deltaXX g i j = 0 ∧ deltaYY g i j = 0 ∧ deltaXY g i j = 0 ∧
      deltaXY g (i + 1) j = 0 ∧ deltaXY g i (j + 1) = 0 ∧ deltaXY g (i + 1) (j + 1) = 0 :=
  ⟨fun h ↦ sum_sq_six_eq_zero h, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
    simp [quadStencilQ, h1, h2, h3, h4, h5, h6]⟩

/-- Data-fidelity squared error functional `E(g)` (Eq. (20)). -/
@[expose]
def dataError2D (N : ℕ) (f g : ℤ × ℤ → ℝ) : ℝ := ∑ ij ∈ gridDomain2D 0 N, (f ij - g ij) ^ 2
/-- Definitional formula for `dataError2D`. -/
theorem dataError2D_def (N : ℕ) (f g : ℤ × ℤ → ℝ) :
    dataError2D N f g = ∑ ij ∈ gridDomain2D 0 N, (f ij - g ij) ^ 2 := rfl
/-- Nonnegativity of `dataError2D`. -/
theorem dataError2D_nonneg (N : ℕ) (f g : ℤ × ℤ → ℝ) : 0 ≤ dataError2D N f g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- 2-D discrete biharmonic smoothing functional `S(g)` (Eq. (21)). -/
@[expose] noncomputable def smoothness2D (n₀ n₁ : ℤ) (g : ℤ × ℤ → ℝ) : ℝ :=
  ∑ ij ∈ gridDomain2D (n₀ + 1) (n₁ - 1), quadStencilQ g ij.1 ij.2
/-- Definitional formula for `smoothness2D`. -/
theorem smoothness2D_def (n₀ n₁ : ℤ) (g : ℤ × ℤ → ℝ) :
    smoothness2D n₀ n₁ g = ∑ ij ∈ gridDomain2D (n₀ + 1) (n₁ - 1), quadStencilQ g ij.1 ij.2 := rfl
/-- Nonnegativity of `smoothness2D`. -/
theorem smoothness2D_nonneg (n₀ n₁ : ℤ) (g : ℤ × ℤ → ℝ) : 0 ≤ smoothness2D n₀ n₁ g :=
  Finset.sum_nonneg fun ij _ ↦ quadStencilQ_nonneg g ij.1 ij.2
/-- Smooth approximation variational objective `F(g) = S(g) + μ E(g)` (Eq. (23)). -/
@[expose] noncomputable def variationalObj2D (N : ℕ) (n₀ n₁ : ℤ) (μ : ℝ) (f g : ℤ × ℤ → ℝ) : ℝ :=
  smoothness2D n₀ n₁ g + μ * dataError2D N f g
/-- Definitional formula for `variationalObj2D`. -/
theorem variationalObj2D_def (N : ℕ) (n₀ n₁ : ℤ) (μ : ℝ) (f g : ℤ × ℤ → ℝ) :
    variationalObj2D N n₀ n₁ μ f g = smoothness2D n₀ n₁ g + μ * dataError2D N f g := rfl
/-- Nonnegativity of `variationalObj2D` when `0 ≤ μ`. -/
theorem variationalObj2D_nonneg {N : ℕ} (n₀ n₁ : ℤ) {μ : ℝ} (hμ : 0 ≤ μ)
    (f g : ℤ × ℤ → ℝ) : 0 ≤ variationalObj2D N n₀ n₁ μ f g :=
  add_nonneg (smoothness2D_nonneg n₀ n₁ g) (mul_nonneg hμ (dataError2D_nonneg N f g))
/-- Congruence of `dataError2D` on `gridDomain2D n₀ n₁` when `[0, N]^2 ⊆ [n₀, n₁]^2`. -/
theorem dataError2D_eq_of_eqOn {N : ℕ} {n₀ n₁ : ℤ} (hn₀ : n₀ ≤ 0) (hNn₁ : (N : ℤ) ≤ n₁)
    (f : ℤ × ℤ → ℝ) {g₁ g₂ : ℤ × ℤ → ℝ}
    (heq : ∀ ij ∈ gridDomain2D n₀ n₁, g₁ ij = g₂ ij) : dataError2D N f g₁ = dataError2D N f g₂ :=
  Finset.sum_congr rfl fun ij hij ↦ by rw [heq ij (gridDomain2D_subset_of_le hn₀ hNn₁ hij)]
/-- Congruence of `smoothness2D` on `gridDomain2D n₀ n₁`. -/
theorem smoothness2D_eq_of_eqOn {n₀ n₁ : ℤ} {g₁ g₂ : ℤ × ℤ → ℝ}
    (heq : ∀ ij ∈ gridDomain2D n₀ n₁, g₁ ij = g₂ ij) :
    smoothness2D n₀ n₁ g₁ = smoothness2D n₀ n₁ g₂ := by
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_; rw [mem_gridDomain2D_iff] at hij
  have hpt : ∀ a b : ℤ, n₀ ≤ a → a ≤ n₁ → n₀ ≤ b → b ≤ n₁ → g₁ (a, b) = g₂ (a, b) :=
    fun a b ha0 ha1 hb0 hb1 ↦ heq (a, b) (mem_gridDomain2D_iff.mpr ⟨ha0, ha1, hb0, hb1⟩)
  have hxx : deltaXX g₁ i j = deltaXX g₂ i j := by
    simp only [deltaXX]; rw [hpt (i-1) j (by lia) (by lia) (by lia) (by lia),
      hpt i j (by lia) (by lia) (by lia) (by lia), hpt (i+1) j (by lia) (by lia) (by lia) (by lia)]
  have hyy : deltaYY g₁ i j = deltaYY g₂ i j := by
    simp only [deltaYY]; rw [hpt i (j-1) (by lia) (by lia) (by lia) (by lia),
      hpt i j (by lia) (by lia) (by lia) (by lia), hpt i (j+1) (by lia) (by lia) (by lia) (by lia)]
  have hxy : ∀ r s : ℤ, n₀ + 1 ≤ r → r ≤ n₁ → n₀ + 1 ≤ s → s ≤ n₁ →
      deltaXY g₁ r s = deltaXY g₂ r s := fun r s hr0 hr1 hs0 hs1 ↦ by
    simp only [deltaXY]; rw [hpt r s (by lia) (by lia) (by lia) (by lia),
      hpt (r-1) s (by lia) (by lia) (by lia) (by lia),
      hpt r (s-1) (by lia) (by lia) (by lia) (by lia),
      hpt (r-1) (s-1) (by lia) (by lia) (by lia) (by lia)]
  simp only [quadStencilQ, hxx, hyy, hxy i j (by lia) (by lia) (by lia) (by lia),
    hxy (i+1) j (by lia) (by lia) (by lia) (by lia),
    hxy i (j+1) (by lia) (by lia) (by lia) (by lia),
    hxy (i+1) (j+1) (by lia) (by lia) (by lia) (by lia)]
/-- Congruence of `variationalObj2D` on `gridDomain2D n₀ n₁`. -/
theorem variationalObj2D_eq_of_eqOn {N : ℕ} {n₀ n₁ : ℤ} (hn₀ : n₀ ≤ 0) (hNn₁ : (N : ℤ) ≤ n₁)
    (μ : ℝ) (f : ℤ × ℤ → ℝ) {g₁ g₂ : ℤ × ℤ → ℝ}
    (heq : ∀ ij ∈ gridDomain2D n₀ n₁, g₁ ij = g₂ ij) :
    variationalObj2D N n₀ n₁ μ f g₁ = variationalObj2D N n₀ n₁ μ f g₂ := by
  rw [variationalObj2D, smoothness2D_eq_of_eqOn heq, dataError2D_eq_of_eqOn hn₀ hNn₁ f heq,
    ← variationalObj2D]

private lemma affine_1d_of_second_diff_zero (n₀ n₁ : ℤ) (φ : ℤ → ℝ)
    (hdiff : ∀ i : ℤ, n₀ + 1 ≤ i → i ≤ n₁ - 1 → φ (i - 1) - 2 * φ i + φ (i + 1) = 0) :
    ∀ k : ℕ, (k : ℤ) ≤ n₁ - n₀ →
      φ (n₀ + (k : ℤ)) = φ n₀ + (φ (n₀ + 1) - φ n₀) * (k : ℝ) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k 2 with hk2 | hk2
    · interval_cases k <;> simp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have ihm1 := ih (m + 1) (by omega) (by omega); have ihm0 := ih m (by omega) (by omega)
      have hi := hdiff (n₀ + (m : ℤ) + 1) (by omega) (by omega)
      rw [show n₀ + (m : ℤ) + 1 - 1 = n₀ + (m : ℤ) by ring,
        show n₀ + (m : ℤ) + 1 = n₀ + ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show n₀ + ((m + 1 : ℕ) : ℤ) + 1 = n₀ + ((m + 2 : ℕ) : ℤ) by push_cast; ring] at hi
      rw [ihm1, ihm0] at hi; push_cast at hi ⊢; linarith

/-- **Exact kernel characterization of `smoothness2D` (discrete affine reproduction).** -/
theorem smoothness2D_eq_zero_iff_affine {n₀ n₁ : ℤ} (hspan : n₀ + 2 ≤ n₁) (g : ℤ × ℤ → ℝ) :
    smoothness2D n₀ n₁ g = 0 ↔
      ∃ c₀ cx cy : ℝ, ∀ ij ∈ gridDomain2D n₀ n₁, g ij = c₀ + cx * (ij.1 : ℝ) + cy * (ij.2 : ℝ) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rw [smoothness2D, Finset.sum_eq_zero_iff_of_nonneg (fun ij _ ↦ quadStencilQ_nonneg g ij.1 ij.2)]
      at hS
    have hQ : ∀ i j : ℤ, n₀ + 1 ≤ i → i ≤ n₁ - 1 → n₀ + 1 ≤ j → j ≤ n₁ - 1 →
        deltaXX g i j = 0 ∧ deltaYY g i j = 0 ∧ deltaXY g i j = 0 ∧ deltaXY g (i + 1) j = 0 ∧
        deltaXY g i (j + 1) = 0 ∧ deltaXY g (i + 1) (j + 1) = 0 := fun i j hi0 hi1 hj0 hj1 ↦
      (quadStencilQ_eq_zero_iff g i j).mp
        (hS (i, j) (mem_gridDomain2D_iff.mpr ⟨hi0, hi1, hj0, hj1⟩))
    have hXY : ∀ r s : ℤ, n₀ + 1 ≤ r → r ≤ n₁ → n₀ + 1 ≤ s → s ≤ n₁ → deltaXY g r s = 0 := by
      intro r s hr0 hr1 hs0 hs1
      rcases le_or_gt r (n₁ - 1) with hr | hr <;> rcases le_or_gt s (n₁ - 1) with hs | hs
      · exact (hQ r s hr0 hr hs0 hs).2.2.1
      · rw [show s = (n₁ - 1) + 1 by omega]
        exact (hQ r (n₁ - 1) hr0 hr (by omega) le_rfl).2.2.2.2.1
      · rw [show r = (n₁ - 1) + 1 by omega]
        exact (hQ (n₁ - 1) s (by omega) le_rfl hs0 hs).2.2.2.1
      · rw [show r = (n₁ - 1) + 1 by omega, show s = (n₁ - 1) + 1 by omega]
        exact (hQ (n₁ - 1) (n₁ - 1) (by omega) le_rfl (by omega) le_rfl).2.2.2.2.2
    have hsep_col : ∀ (j : ℤ) (k : ℕ), n₀ + 1 ≤ j → j ≤ n₁ → (k : ℤ) ≤ n₁ - n₀ →
        g (n₀ + (k : ℤ), j) - g (n₀ + (k : ℤ), j - 1) = g (n₀, j) - g (n₀, j - 1) := by
      intro j k hj0 hj1 hk; induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hXY (n₀ + (k : ℤ) + 1) j (by omega) (by omega) hj0 hj1
        rw [deltaXY, show n₀ + (k : ℤ) + 1 - 1 = n₀ + (k : ℤ) by ring] at hstep
        have ih' := ih (by omega)
        rw [show n₀ + ((k + 1 : ℕ) : ℤ) = n₀ + (k : ℤ) + 1 by push_cast; ring]; linarith
    have hsep : ∀ (i j : ℤ), n₀ ≤ i → i ≤ n₁ → n₀ ≤ j → j ≤ n₁ →
        g (i, j) = g (i, n₀) + g (n₀, j) - g (n₀, n₀) := by
      intro i j hi0 hi1 hj0 hj1
      obtain ⟨k, hk⟩ : ∃ k : ℕ, i = n₀ + (k : ℤ) := ⟨(i - n₀).toNat, by omega⟩
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, j = n₀ + (ℓ : ℤ) := ⟨(j - n₀).toNat, by omega⟩
      subst hk hℓ
      have hℓ_le : (ℓ : ℤ) ≤ n₁ - n₀ := by omega
      have hk_le : (k : ℤ) ≤ n₁ - n₀ := by omega
      clear hi0 hj0
      induction ℓ with
      | zero => simp
      | succ ℓ ih =>
        have hcol := hsep_col (n₀ + ((ℓ + 1 : ℕ) : ℤ)) k (by omega) (by omega) hk_le
        rw [show n₀ + ((ℓ + 1 : ℕ) : ℤ) - 1 = n₀ + (ℓ : ℤ) by push_cast; ring] at hcol
        have ih' := ih (by omega) (by omega)
        linarith
    have hxx_row : ∀ i : ℤ, n₀ + 1 ≤ i → i ≤ n₁ - 1 →
        g (i - 1, n₀) - 2 * g (i, n₀) + g (i + 1, n₀) = 0 := fun i hi0 hi1 ↦ by
      have h1 := (hQ i (n₀ + 1) hi0 hi1 le_rfl (by omega)).1
      rw [deltaXX, hsep (i-1) (n₀+1) (by omega) (by omega) (by omega) (by omega),
        hsep i (n₀+1) (by omega) (by omega) (by omega) (by omega),
        hsep (i+1) (n₀+1) (by omega) (by omega) (by omega) (by omega)] at h1; linarith
    have hyy_col : ∀ j : ℤ, n₀ + 1 ≤ j → j ≤ n₁ - 1 →
        g (n₀, j - 1) - 2 * g (n₀, j) + g (n₀, j + 1) = 0 := fun j hj0 hj1 ↦ by
      have h1 := (hQ (n₀ + 1) j le_rfl (by omega) hj0 hj1).2.1
      rw [deltaYY, hsep (n₀+1) (j-1) (by omega) (by omega) (by omega) (by omega),
        hsep (n₀+1) j (by omega) (by omega) (by omega) (by omega),
        hsep (n₀+1) (j+1) (by omega) (by omega) (by omega) (by omega)] at h1; linarith
    let cx := g (n₀ + 1, n₀) - g (n₀, n₀); let cy := g (n₀, n₀ + 1) - g (n₀, n₀)
    refine ⟨g (n₀, n₀) - cx * (n₀ : ℝ) - cy * (n₀ : ℝ), cx, cy, fun ⟨i, j⟩ hij ↦ ?_⟩
    rw [mem_gridDomain2D_iff] at hij
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i = n₀ + (k : ℤ) := ⟨(i - n₀).toNat, by omega⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, j = n₀ + (ℓ : ℤ) := ⟨(j - n₀).toNat, by omega⟩
    have hx_aff := affine_1d_of_second_diff_zero n₀ n₁ (fun r ↦ g (r, n₀)) hxx_row k (by omega)
    have hy_aff := affine_1d_of_second_diff_zero n₀ n₁ (fun s ↦ g (n₀, s)) hyy_col ℓ (by omega)
    have hk_sub : (k : ℝ) = (i : ℝ) - (n₀ : ℝ) := by
      have hiR : (i : ℝ) = (n₀ : ℝ) + (k : ℝ) := by exact_mod_cast hk
      linarith
    have hℓ_sub : (ℓ : ℝ) = (j : ℝ) - (n₀ : ℝ) := by
      have hjR : (j : ℝ) = (n₀ : ℝ) + (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    rw [← hk, hk_sub] at hx_aff; rw [← hℓ, hℓ_sub] at hy_aff
    rw [hsep i j hij.1 hij.2.1 hij.2.2.1 hij.2.2.2, hx_aff, hy_aff]; ring
  · rintro ⟨c₀, cx, cy, haff⟩
    rw [smoothness2D, Finset.sum_eq_zero_iff_of_nonneg (fun ij _ ↦ quadStencilQ_nonneg g ij.1 ij.2)]
    intro ⟨i, j⟩ hij; rw [mem_gridDomain2D_iff] at hij
    have hpt : ∀ a b : ℤ, n₀ ≤ a → a ≤ n₁ → n₀ ≤ b → b ≤ n₁ →
        g (a, b) = c₀ + cx * (a : ℝ) + cy * (b : ℝ) :=
      fun a b ha0 ha1 hb0 hb1 ↦ haff (a, b) (mem_gridDomain2D_iff.mpr ⟨ha0, ha1, hb0, hb1⟩)
    have hxy0 : ∀ r s : ℤ, n₀ + 1 ≤ r → r ≤ n₁ → n₀ + 1 ≤ s → s ≤ n₁ → deltaXY g r s = 0 :=
      fun r s hr0 hr1 hs0 hs1 ↦ by
        simp only [deltaXY]; rw [hpt r s (by lia) (by lia) (by lia) (by lia),
          hpt (r-1) s (by lia) (by lia) (by lia) (by lia),
          hpt r (s-1) (by lia) (by lia) (by lia) (by lia),
          hpt (r-1) (s-1) (by lia) (by lia) (by lia) (by lia)]
        push_cast; ring
    rw [quadStencilQ_eq_zero_iff]
    refine ⟨?_, ?_, hxy0 i j (by lia) (by lia) (by lia) (by lia),
      hxy0 (i+1) j (by lia) (by lia) (by lia) (by lia),
      hxy0 i (j+1) (by lia) (by lia) (by lia) (by lia),
      hxy0 (i+1) (j+1) (by lia) (by lia) (by lia) (by lia)⟩
    · simp only [deltaXX]; rw [hpt (i-1) j (by lia) (by lia) (by lia) (by lia),
        hpt i j (by lia) (by lia) (by lia) (by lia),
        hpt (i+1) j (by lia) (by lia) (by lia) (by lia)]; push_cast; ring
    · simp only [deltaYY]; rw [hpt i (j-1) (by lia) (by lia) (by lia) (by lia),
        hpt i j (by lia) (by lia) (by lia) (by lia),
        hpt i (j+1) (by lia) (by lia) (by lia) (by lia)]; push_cast; ring

/-- **Strict joint positivity of `S(g) + E_0(g)` on `[n₀, n₁]^2`.** -/
theorem eqOn_zero_of_smoothness2D_eq_zero_of_dataError2D_eq_zero {N : ℕ} {n₀ n₁ : ℤ}
    (hN : 1 ≤ N) (hn₀ : n₀ ≤ 0) (hNn₁ : (N : ℤ) ≤ n₁) (hspan : n₀ + 2 ≤ n₁)
    {g : ℤ × ℤ → ℝ} (hS : smoothness2D n₀ n₁ g = 0) (hE : dataError2D N 0 g = 0) :
    ∀ ij ∈ gridDomain2D n₀ n₁, g ij = 0 := by
  obtain ⟨c₀, cx, cy, haff⟩ := (smoothness2D_eq_zero_iff_affine hspan g).mp hS
  rw [dataError2D, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hE
  have hg_data : ∀ i j : ℤ, 0 ≤ i → i ≤ (N : ℤ) → 0 ≤ j → j ≤ (N : ℤ) → g (i, j) = 0 :=
    fun i j hi0 hiN hj0 hjN ↦ by
      simpa using sq_eq_zero_iff.mp (hE (i, j) (mem_gridDomain2D_iff.mpr ⟨hi0, hiN, hj0, hjN⟩))
  have ha00 := haff (0, 0) (mem_gridDomain2D_iff.mpr ⟨hn₀, by lia, hn₀, by lia⟩)
  have ha10 := haff (1, 0) (mem_gridDomain2D_iff.mpr ⟨by lia, by lia, hn₀, by lia⟩)
  have ha01 := haff (0, 1) (mem_gridDomain2D_iff.mpr ⟨hn₀, by lia, by lia, by lia⟩)
  rw [hg_data 0 0 le_rfl (by lia) le_rfl (by lia)] at ha00
  rw [hg_data 1 0 zero_le_one (by lia) le_rfl (by lia)] at ha10
  rw [hg_data 0 1 le_rfl (by lia) zero_le_one (by lia)] at ha01
  push_cast at ha00 ha10 ha01
  have hc₀ : c₀ = 0 := by linarith
  have hcx : cx = 0 := by linarith
  have hcy : cy = 0 := by linarith
  intro ij hij; rw [haff ij hij, hc₀, hcx, hcy]; ring

/-- Linear extension by zero from `gridDomain2D n₀ n₁` to `ℤ × ℤ → ℝ`. -/
@[expose]
noncomputable def extendZero (n₀ n₁ : ℤ) : (gridDomain2D n₀ n₁ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun g ij := if h : ij ∈ gridDomain2D n₀ n₁ then g ⟨ij, h⟩ else 0
  map_add' g h := by
    ext ij; by_cases hij : ij ∈ gridDomain2D n₀ n₁ <;>
      simp only [Pi.add_apply, hij, ↓reduceDIte, add_zero]
  map_smul' c g := by
    ext ij; by_cases hij : ij ∈ gridDomain2D n₀ n₁ <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hij, ↓reduceDIte, mul_zero]
@[simp, grind =] theorem extendZero_apply_mem {n₀ n₁ : ℤ} (g : gridDomain2D n₀ n₁ → ℝ)
    {ij : ℤ × ℤ} (hij : ij ∈ gridDomain2D n₀ n₁) : extendZero n₀ n₁ g ij = g ⟨ij, hij⟩ := by
  simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceDIte]
@[simp, grind =] theorem extendZero_apply_notMem {n₀ n₁ : ℤ} (g : gridDomain2D n₀ n₁ → ℝ)
    {ij : ℤ × ℤ} (hij : ij ∉ gridDomain2D n₀ n₁) : extendZero n₀ n₁ g ij = 0 := by
  simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceDIte]
/-- Linear restriction of `g : ℤ × ℤ → ℝ` to `gridDomain2D n₀ n₁`. -/
@[expose] def restrictGrid (n₀ n₁ : ℤ) : (ℤ × ℤ → ℝ) →ₗ[ℝ] (gridDomain2D n₀ n₁ → ℝ) where
  toFun g ij := g ij.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem restrictGrid_apply {n₀ n₁ : ℤ} (g : ℤ × ℤ → ℝ) (ij : gridDomain2D n₀ n₁) :
    restrictGrid n₀ n₁ g ij = g ij.1 := rfl
@[simp, grind =] theorem restrictGrid_extendZero {n₀ n₁ : ℤ} (g : gridDomain2D n₀ n₁ → ℝ) :
    restrictGrid n₀ n₁ (extendZero n₀ n₁ g) = g := by ext ⟨ij, hij⟩; simp [hij]
/-- Subspace of grid functions on `[n₀, n₁]^2` satisfying the `m × m` stride-`n` model `p`. -/
@[expose] noncomputable def modelSubspaceOnGrid (m n : ℕ) (n₀ n₁ : ℤ) (p : Fin m × Fin m → ℝ) :
    Submodule ℝ (gridDomain2D n₀ n₁ → ℝ) where
  carrier := { g | SatisfiesStrideModel2DOn m n p
    (gridDomain2D n₀ (n₁ - ((m - 1 : ℕ) : ℤ) * (n : ℤ))) (extendZero n₀ n₁ g) }
  zero_mem' ij _ := by simp
  add_mem' hg hh ij hij := by
    rw [map_add, predResidual2D_add_right, hg ij hij, hh ij hij, add_zero]
  smul_mem' c g hg ij hij := by
    rw [map_smul, predResidual2D_smul_right, hg ij hij, mul_zero]
@[simp, grind =] theorem mem_modelSubspaceOnGrid_iff {m n : ℕ} {n₀ n₁ : ℤ}
    {p : Fin m × Fin m → ℝ} {g : gridDomain2D n₀ n₁ → ℝ} :
    g ∈ modelSubspaceOnGrid m n n₀ n₁ p ↔ SatisfiesStrideModel2DOn m n p
      (gridDomain2D n₀ (n₁ - ((m - 1 : ℕ) : ℤ) * (n : ℤ))) (extendZero n₀ n₁ g) := Iff.rfl
private noncomputable def variationalTargetVec (N : ℕ) (n₀ n₁ : ℤ) (μ : ℝ) (f : ℤ × ℤ → ℝ) :
    EuclideanSpace ℝ ((↥(gridDomain2D (n₀ + 1) (n₁ - 1)) × Fin 6) ⊕ ↥(gridDomain2D 0 N)) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl _ => 0 | Sum.inr ij => Real.sqrt μ * f ij.1
private noncomputable def variationalDesignLin (N : ℕ) (n₀ n₁ : ℤ) (μ : ℝ) :
    (gridDomain2D n₀ n₁ → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ ((↥(gridDomain2D (n₀ + 1) (n₁ - 1)) × Fin 6) ⊕ ↥(gridDomain2D 0 N)) where
  toFun g := WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (⟨(i, j), _⟩, (0 : Fin 6)) => deltaXX (extendZero n₀ n₁ g) i j
    | Sum.inl (⟨(i, j), _⟩, (1 : Fin 6)) => deltaYY (extendZero n₀ n₁ g) i j
    | Sum.inl (⟨(i, j), _⟩, (2 : Fin 6)) => (1 / 2 : ℝ) * deltaXY (extendZero n₀ n₁ g) i j
    | Sum.inl (⟨(i, j), _⟩, (3 : Fin 6)) => (1 / 2 : ℝ) * deltaXY (extendZero n₀ n₁ g) (i + 1) j
    | Sum.inl (⟨(i, j), _⟩, (4 : Fin 6)) => (1 / 2 : ℝ) * deltaXY (extendZero n₀ n₁ g) i (j + 1)
    | Sum.inl (⟨(i, j), _⟩, (5 : Fin 6)) =>
        (1 / 2 : ℝ) * deltaXY (extendZero n₀ n₁ g) (i + 1) (j + 1)
    | Sum.inr ij => Real.sqrt μ * extendZero n₀ n₁ g ij.1
  map_add' g h := by
    ext idx; rcases idx with ⟨⟨⟨i, j⟩, _⟩, k⟩ | ij
    · fin_cases k <;> simp [map_add, mul_add]
    · simp [map_add, mul_add]
  map_smul' c g := by
    ext idx; rcases idx with ⟨⟨⟨i, j⟩, _⟩, k⟩ | ij
    · fin_cases k <;> simp [map_smul] <;> ring
    · simp [map_smul]; ring

private lemma norm_sq_variationalDesignLin_sub_target {N : ℕ} {n₀ n₁ : ℤ} {μ : ℝ} (hμ : 0 ≤ μ)
    (f : ℤ × ℤ → ℝ) (g : gridDomain2D n₀ n₁ → ℝ) :
    ‖variationalDesignLin N n₀ n₁ μ g - variationalTargetVec N n₀ n₁ μ f‖ ^ 2 =
      variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [PiLp.sub_apply]
  have hS : (∑ ij : ↥(gridDomain2D (n₀ + 1) (n₁ - 1)), ∑ k : Fin 6,
      (variationalDesignLin N n₀ n₁ μ g (Sum.inl (ij, k)) -
        variationalTargetVec N n₀ n₁ μ f (Sum.inl (ij, k))) ^ 2) =
      smoothness2D n₀ n₁ (extendZero n₀ n₁ g) := by
    have hpt : ∀ ij : ↥(gridDomain2D (n₀ + 1) (n₁ - 1)),
        (∑ k : Fin 6, (variationalDesignLin N n₀ n₁ μ g (Sum.inl (ij, k)) -
            variationalTargetVec N n₀ n₁ μ f (Sum.inl (ij, k))) ^ 2) =
          quadStencilQ (extendZero n₀ n₁ g) ij.1.1 ij.1.2 := fun ⟨⟨i, j⟩, _⟩ ↦ by
      rw [Fin.sum_univ_six]; simp only [variationalDesignLin, variationalTargetVec,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, sub_zero, quadStencilQ]; ring
    simp_rw [hpt]
    exact Finset.sum_coe_sort (gridDomain2D (n₀ + 1) (n₁ - 1))
      fun ij ↦ quadStencilQ (extendZero n₀ n₁ g) ij.1 ij.2
  have hE : (∑ ij : ↥(gridDomain2D 0 N), (variationalDesignLin N n₀ n₁ μ g (Sum.inr ij) -
        variationalTargetVec N n₀ n₁ μ f (Sum.inr ij)) ^ 2) =
      μ * dataError2D N f (extendZero n₀ n₁ g) := by
    have hpt : ∀ ij : ↥(gridDomain2D 0 N), (variationalDesignLin N n₀ n₁ μ g (Sum.inr ij) -
          variationalTargetVec N n₀ n₁ μ f (Sum.inr ij)) ^ 2 =
          μ * (f ij.1 - extendZero n₀ n₁ g ij.1) ^ 2 := fun ij ↦ by
      simp only [variationalDesignLin, variationalTargetVec, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp]
      rw [show (Real.sqrt μ * extendZero n₀ n₁ g ij.1 - Real.sqrt μ * f ij.1) ^ 2 =
        (Real.sqrt μ) ^ 2 * (f ij.1 - extendZero n₀ n₁ g ij.1) ^ 2 by ring, Real.sq_sqrt hμ]
    simp_rw [hpt, ← Finset.mul_sum]; congr 1
    exact Finset.sum_coe_sort (gridDomain2D 0 N) fun ij ↦ (f ij - extendZero n₀ n₁ g ij) ^ 2
  rw [hS, hE, variationalObj2D]

private lemma norm_sub_le_iff_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) {y u : E} (hu : u ∈ U) :
    (∀ w ∈ U, ‖y - u‖ ≤ ‖y - w‖) ↔ ∀ v ∈ U, ⟪y - u, v⟫_ℝ = 0 := by
  let : Nonempty U := ⟨⟨u, hu⟩⟩
  have hiff : (∀ w ∈ U, ‖y - u‖ ≤ ‖y - w‖) ↔ ‖y - u‖ = ⨅ w : U, ‖y - w‖ :=
    ⟨fun h ↦ le_antisymm (le_ciInf fun ⟨w, hw⟩ ↦ h w hw)
        (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨u, hu⟩ : U)),
      fun h w hw ↦ h ▸ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : U)⟩
  exact hiff.trans (U.norm_eq_iInf_iff_inner_eq_zero hu)

/-- **Unconditional existence of a constrained variational minimizer (Eq. (23)).** -/
theorem exists_minimizer_variationalObj2D (N : ℕ) (n₀ n₁ : ℤ) {μ : ℝ} (hμ : 0 ≤ μ)
    (f : ℤ × ℤ → ℝ) (M : Submodule ℝ (gridDomain2D n₀ n₁ → ℝ)) :
    ∃ gStar ∈ M, ∀ g ∈ M,
      variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g) =
        variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) +
          variationalObj2D N n₀ n₁ μ 0 (extendZero n₀ n₁ (g - gStar)) ∧
      variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) ≤
        variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g) := by
  classical
  let L := variationalDesignLin N n₀ n₁ μ; let y := variationalTargetVec N n₀ n₁ μ f
  let U := M.map L; let uStar := U.starProjection y
  have huStar : uStar ∈ U := U.starProjection_apply_mem y
  obtain ⟨gStar, hgStar_mem, hgStar_eq⟩ := Submodule.mem_map.mp huStar
  refine ⟨gStar, hgStar_mem, fun g hg_mem ↦ ?_⟩
  have horth : ⟪y - uStar, uStar - L g⟫_ℝ = 0 :=
    U.starProjection_inner_eq_zero y (uStar - L g)
      (U.sub_mem huStar (Submodule.mem_map_of_mem hg_mem))
  have hpyth : ‖L g - y‖ ^ 2 = ‖L gStar - y‖ ^ 2 + ‖L (g - gStar)‖ ^ 2 := by
    rw [norm_sub_rev (L g) y, norm_sub_rev (L gStar) y,
      show y - L g = (y - uStar) + (uStar - L g) by abel, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth]
    simp_rw [← sq]
    rw [← hgStar_eq, norm_sub_rev (L gStar) (L g), ← map_sub L g gStar]
  have h0 : variationalTargetVec N n₀ n₁ μ 0 = 0 := by
    ext idx; rcases idx with ⟨_, _⟩ | _ <;> simp [variationalTargetVec]
  have h1 := norm_sq_variationalDesignLin_sub_target (N := N) hμ f g
  have h2 := norm_sq_variationalDesignLin_sub_target (N := N) hμ f gStar
  have h3 := norm_sq_variationalDesignLin_sub_target (N := N) hμ 0 (g - gStar)
  rw [h0, sub_zero] at h3
  have hexcess : variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g) =
      variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) +
        variationalObj2D N n₀ n₁ μ 0 (extendZero n₀ n₁ (g - gStar)) := by
    change ‖L g - y‖ ^ 2 = _ at h1; change ‖L gStar - y‖ ^ 2 = _ at h2
    change ‖L (g - gStar)‖ ^ 2 = _ at h3; linarith
  have hnn := variationalObj2D_nonneg (N := N) n₀ n₁ hμ 0 (extendZero n₀ n₁ (g - gStar))
  exact ⟨hexcess, by linarith⟩

/-- **First-order Euler–Lagrange optimality characterization for `variationalObj2D` on `M`.** -/
theorem variationalObj2D_optimality_iff (N : ℕ) (n₀ n₁ : ℤ) {μ : ℝ} (hμ : 0 ≤ μ)
    (f : ℤ × ℤ → ℝ) (M : Submodule ℝ (gridDomain2D n₀ n₁ → ℝ))
    {gStar : gridDomain2D n₀ n₁ → ℝ} (hgStar : gStar ∈ M) :
    (∀ g ∈ M, variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) ≤
        variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g)) ↔
      ∀ h ∈ M,
        (∑ ij ∈ gridDomain2D (n₀ + 1) (n₁ - 1),
          quadStencilBilinear (extendZero n₀ n₁ gStar) (extendZero n₀ n₁ h) ij.1 ij.2) +
        μ * ∑ ij ∈ gridDomain2D 0 N,
          (extendZero n₀ n₁ gStar ij - f ij) * extendZero n₀ n₁ h ij = 0 := by
  classical
  let L := variationalDesignLin N n₀ n₁ μ; let y := variationalTargetVec N n₀ n₁ μ f
  have hinner_eq : ∀ h : gridDomain2D n₀ n₁ → ℝ, ⟪L gStar - y, L h⟫_ℝ =
      (∑ ij ∈ gridDomain2D (n₀ + 1) (n₁ - 1),
        quadStencilBilinear (extendZero n₀ n₁ gStar) (extendZero n₀ n₁ h) ij.1 ij.2) +
      μ * ∑ ij ∈ gridDomain2D 0 N,
        (extendZero n₀ n₁ gStar ij - f ij) * extendZero n₀ n₁ h ij := fun h ↦ by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hS : (∑ ij : ↥(gridDomain2D (n₀ + 1) (n₁ - 1)), ∑ k : Fin 6,
          ⟪(L gStar - y) (Sum.inl (ij, k)), L h (Sum.inl (ij, k))⟫_ℝ) =
        ∑ ij ∈ gridDomain2D (n₀ + 1) (n₁ - 1),
          quadStencilBilinear (extendZero n₀ n₁ gStar) (extendZero n₀ n₁ h) ij.1 ij.2 := by
      have hpt : ∀ ij : ↥(gridDomain2D (n₀ + 1) (n₁ - 1)),
          (∑ k : Fin 6, ⟪(L gStar - y) (Sum.inl (ij, k)), L h (Sum.inl (ij, k))⟫_ℝ) =
            quadStencilBilinear (extendZero n₀ n₁ gStar) (extendZero n₀ n₁ h) ij.1.1 ij.1.2 :=
        fun ⟨⟨i, j⟩, _⟩ ↦ by
          rw [Fin.sum_univ_six]; simp only [L, y, variationalDesignLin, variationalTargetVec,
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.sub_apply, sub_zero,
            RCLike.inner_apply, conj_trivial, quadStencilBilinear]; ring
      simp_rw [hpt]; exact Finset.sum_coe_sort (gridDomain2D (n₀ + 1) (n₁ - 1))
        fun ij ↦ quadStencilBilinear (extendZero n₀ n₁ gStar) (extendZero n₀ n₁ h) ij.1 ij.2
    have hE : (∑ ij : ↥(gridDomain2D 0 N), ⟪(L gStar - y) (Sum.inr ij), L h (Sum.inr ij)⟫_ℝ) =
        μ * ∑ ij ∈ gridDomain2D 0 N,
          (extendZero n₀ n₁ gStar ij - f ij) * extendZero n₀ n₁ h ij := by
      have hpt : ∀ ij : ↥(gridDomain2D 0 N),
          ⟪(L gStar - y) (Sum.inr ij), L h (Sum.inr ij)⟫_ℝ =
            μ * ((extendZero n₀ n₁ gStar ij.1 - f ij.1) * extendZero n₀ n₁ h ij.1) := fun ij ↦ by
        simp only [L, y, variationalDesignLin, variationalTargetVec, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        rw [show (Real.sqrt μ * extendZero n₀ n₁ h ij.1) *
            (Real.sqrt μ * extendZero n₀ n₁ gStar ij.1 - Real.sqrt μ * f ij.1) =
            (Real.sqrt μ) ^ 2 * ((extendZero n₀ n₁ gStar ij.1 - f ij.1) *
              extendZero n₀ n₁ h ij.1) by ring, Real.sq_sqrt hμ]
      simp_rw [hpt, ← Finset.mul_sum]; congr 1
      exact Finset.sum_coe_sort (gridDomain2D 0 N)
        fun ij ↦ (extendZero n₀ n₁ gStar ij - f ij) * extendZero n₀ n₁ h ij
    rw [hS, hE]
  simp_rw [← hinner_eq]
  have hmin_iff : (∀ g ∈ M, variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) ≤
      variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g)) ↔
      ∀ w ∈ M.map L, ‖y - L gStar‖ ≤ ‖y - w‖ := by
    refine ⟨fun h w hw ↦ ?_, fun h g hg ↦ ?_⟩
    · obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hw
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sub_rev y (L gStar), norm_sub_rev y (L g),
        norm_sq_variationalDesignLin_sub_target hμ f gStar,
        norm_sq_variationalDesignLin_sub_target hμ f g]; exact h g hg
    · have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (h (L g) (Submodule.mem_map_of_mem hg))
      rw [norm_sub_rev y (L gStar), norm_sub_rev y (L g),
        norm_sq_variationalDesignLin_sub_target hμ f gStar,
        norm_sq_variationalDesignLin_sub_target hμ f g] at hle; exact hle
  rw [hmin_iff, norm_sub_le_iff_inner_eq_zero (M.map L) (Submodule.mem_map_of_mem hgStar)]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have := h (L v) (Submodule.mem_map_of_mem hv); rwa [← neg_eq_zero, ← inner_neg_left, neg_sub]
  · obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    have := h v hv; rwa [← neg_eq_zero, ← inner_neg_left, neg_sub]

/-- **Unconditional existence and uniqueness of the variational minimizer (Eq. (23)).** -/
theorem existsUnique_minimizer_variationalObj2D {N : ℕ} {n₀ n₁ : ℤ} {μ : ℝ}
    (hμ : 0 < μ) (hN : 1 ≤ N) (hn₀ : n₀ ≤ 0) (hNn₁ : (N : ℤ) ≤ n₁) (hspan : n₀ + 2 ≤ n₁)
    (f : ℤ × ℤ → ℝ) (M : Submodule ℝ (gridDomain2D n₀ n₁ → ℝ)) :
    ∃! gStar : gridDomain2D n₀ n₁ → ℝ, gStar ∈ M ∧
      ∀ g ∈ M, variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) ≤
        variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g) := by
  obtain ⟨gStar, hgStar_mem, hgStar_min⟩ := exists_minimizer_variationalObj2D N n₀ n₁ hμ.le f M
  refine ⟨gStar, ⟨hgStar_mem, fun g hg ↦ (hgStar_min g hg).2⟩, ?_⟩
  rintro g ⟨hg_mem, hg_min⟩
  have hex := (hgStar_min g hg_mem).1; have hle := hg_min gStar hgStar_mem
  have hzero : variationalObj2D N n₀ n₁ μ 0 (extendZero n₀ n₁ (g - gStar)) = 0 :=
    le_antisymm (by linarith) (variationalObj2D_nonneg n₀ n₁ hμ.le 0 _)
  rw [variationalObj2D] at hzero
  have hE_nonneg := mul_nonneg hμ.le (dataError2D_nonneg N 0 (extendZero n₀ n₁ (g - gStar)))
  have hS0 : smoothness2D n₀ n₁ (extendZero n₀ n₁ (g - gStar)) = 0 :=
    le_antisymm (by linarith) (smoothness2D_nonneg n₀ n₁ _)
  have hmul : μ * dataError2D N 0 (extendZero n₀ n₁ (g - gStar)) = 0 := by linarith
  have hE0 : dataError2D N 0 (extendZero n₀ n₁ (g - gStar)) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hμ.ne'
  have heq0 := eqOn_zero_of_smoothness2D_eq_zero_of_dataError2D_eq_zero hN hn₀ hNn₁ hspan hS0 hE0
  ext ⟨ij, hij⟩
  have hpt := heq0 ij hij; rwa [extendZero_apply_mem _ hij, Pi.sub_apply, sub_eq_zero] at hpt

/-- **Algorithm specialization (Eq. (23) on a constant-coefficient 2-D linear model).** -/
theorem existsUnique_minimizer_variationalObj2D_model (m n : ℕ) {N : ℕ} {n₀ n₁ : ℤ} {μ : ℝ}
    (hμ : 0 < μ) (hN : 1 ≤ N) (hn₀ : n₀ ≤ 0) (hNn₁ : (N : ℤ) ≤ n₁) (hspan : n₀ + 2 ≤ n₁)
    (p : Fin m × Fin m → ℝ) (f : ℤ × ℤ → ℝ) :
    ∃! gStar : gridDomain2D n₀ n₁ → ℝ, gStar ∈ modelSubspaceOnGrid m n n₀ n₁ p ∧
      ∀ g ∈ modelSubspaceOnGrid m n n₀ n₁ p,
        variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ gStar) ≤
          variationalObj2D N n₀ n₁ μ f (extendZero n₀ n₁ g) :=
  existsUnique_minimizer_variationalObj2D hμ hN hn₀ hNn₁ hspan f (modelSubspaceOnGrid m n n₀ n₁ p)

/-- **Sharpness witness for `n₀ + 2 ≤ n₁`:** when `n₁ = n₀ + 1`, `(i - n₀)(j - n₀)` has zero
smoothness energy yet is non-affine. -/
theorem smoothness2D_bilinear_eq_zero_of_step_one (n₀ : ℤ) :
    smoothness2D n₀ (n₀ + 1) (fun ij ↦ ((ij.1 - n₀ : ℤ) : ℝ) * ((ij.2 - n₀ : ℤ) : ℝ)) = 0 ∧
      ¬ ∃ c₀ cx cy : ℝ, ∀ ij ∈ gridDomain2D n₀ (n₀ + 1),
        ((ij.1 - n₀ : ℤ) : ℝ) * ((ij.2 - n₀ : ℤ) : ℝ) = c₀ + cx * (ij.1 : ℝ) + cy * (ij.2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hempty : gridDomain2D (n₀ + 1) (n₀ + 1 - 1) = ∅ := by
      ext ⟨i, j⟩; simp only [mem_gridDomain2D_iff, Finset.notMem_empty, iff_false]; lia
    simp only [smoothness2D, hempty, Finset.sum_empty]
  · rintro ⟨c₀, cx, cy, haff⟩
    have h00 := haff (n₀, n₀) (mem_gridDomain2D_iff.mpr ⟨le_rfl, by lia, le_rfl, by lia⟩)
    have h10 := haff (n₀ + 1, n₀) (mem_gridDomain2D_iff.mpr ⟨by lia, le_rfl, le_rfl, by lia⟩)
    have h01 := haff (n₀, n₀ + 1) (mem_gridDomain2D_iff.mpr ⟨le_rfl, by lia, by lia, le_rfl⟩)
    have h11 := haff (n₀ + 1, n₀ + 1) (mem_gridDomain2D_iff.mpr ⟨by lia, le_rfl, by lia, le_rfl⟩)
    push_cast at h00 h10 h01 h11; linarith

/-- **Sharpness witness for `1 ≤ N`:** when `N = 0`, `variationalObj2D` admits distinct
minimizers on `gridDomain2D 0 2` even with `μ = 1` and `M = ⊤`. -/
theorem variationalObj2D_nonunique_of_N_eq_zero :
    ∃ g₁ g₂ : gridDomain2D 0 2 → ℝ, g₁ ≠ g₂ ∧
      variationalObj2D 0 0 2 1 0 (extendZero 0 2 g₁) = 0 ∧
      variationalObj2D 0 0 2 1 0 (extendZero 0 2 g₂) = 0 := by
  let g₁ : gridDomain2D 0 2 → ℝ := 0
  let g₂ : gridDomain2D 0 2 → ℝ := restrictGrid 0 2 (fun ij ↦ (ij.1 : ℝ))
  refine ⟨g₁, g₂, fun heq ↦ ?_, ?_, ?_⟩
  · have h10 := congrFun heq ⟨(1, 0), mem_gridDomain2D_iff.mpr (by decide)⟩; simp [g₁, g₂] at h10
  · simp [variationalObj2D, smoothness2D, dataError2D, g₁]
  · have hS : smoothness2D 0 2 (extendZero 0 2 g₂) = 0 := by
      rw [smoothness2D_eq_zero_iff_affine (by decide)]
      refine ⟨0, 1, 0, fun ij hij ↦ ?_⟩; simp [g₂, hij]
    have hE : dataError2D 0 0 (extendZero 0 2 g₂) = 0 := by
      have h00 : (0, 0) ∈ gridDomain2D 0 2 := mem_gridDomain2D_iff.mpr (by decide)
      have hdom : gridDomain2D 0 (0 : ℕ) = {(0, 0)} := by
        ext ⟨i, j⟩; simp only [mem_gridDomain2D_iff, Finset.mem_singleton, Prod.ext_iff]; omega
      simp only [dataError2D, hdom, Finset.sum_singleton, Pi.zero_apply, zero_sub, neg_sq]
      rw [extendZero_apply_mem _ h00]; simp [g₂]
    simp only [variationalObj2D, hS, hE, mul_zero, add_zero]

end VariationalSmoothing2D

end Papers.arxiv_2410_09423
