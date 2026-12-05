module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Finite-Subset Matrix Norms, Schur Complements, and Rouché Perturbation Lemmas

Finite-matrix and complex-analytic toolkit for the multiscale analysis of quasi-periodic
operators with long-range hopping: finite-subset `0`-Sobolev matrix norms, Hadamard-type
determinant and adjugate estimates, Schur complement identities and norm bounds, determinant
evenness on origin-symmetric subsets, a determinant perturbation bound via Jacobi's formula,
and Rouché / maximum-modulus zero-perturbation lemmas for linear and symmetric quadratic
analytic perturbations.

## Main declarations

- `diffFinset`, `rectMatDiagSup`, `rectMatZeroNorm`,
  `matZeroNorm`: finite-subset `0`-Sobolev matrix norm and its algebraic, submatrix,
  direct-sum, and block-decomposition bounds.
- `norm_det_le_prod_row_l1`, `norm_det_le_matZeroNorm_pow`,
  `norm_adjugate_entry_le`, `matZeroNorm_adjugate_le`: Hadamard-type
  determinant and adjugate bounds.
- `unionEquivSum`, `block11`, `block12`, `block21`,
  `block22`, `unionFromBlocks`, `schurComplement`,
  `det_block_eq_mul_det_schur`, `isUnit_det_block_iff_schur`,
  `matZeroNorm_schur_inv_le_and_block_inv_lt`: Schur complement identities and bounds.
- `blockOpMat`, `det_blockOpMat_even`: evenness of the finite-volume
  determinant on symmetric index sets.
- `hasDerivAt_det_add_smul`, `norm_det_add_sub_det_le`: Jacobi's formula
  along a real affine segment and the determinant perturbation bound.
- `rouche_linear_perturbation`, `rouche_quadratic_even_perturbation`:
  Rouché zero-counting and maximum-modulus comparison lemmas for linear and symmetric quadratic
  analytic perturbations.

## Source correspondence

Formalizes Section 3.4 (Lemma `\label{chi}`), Appendix Lemmas `\label{chi}`, and `\label{det1}`,
and the Rouché / maximum-modulus zero-perturbation arguments
in Sections 4.2 and 4.3 of Yunfeng Shi and Li Wen, *Green's function estimates for
quasi-periodic operators on `ℤ^d` with power-law long-range hopping* (`arXiv:2408.01913v1`).
-/

public section

namespace Papers.arxiv_2408_01913

/-! ### Finite-subset `0`-Sobolev norm on matrices -/

section MatrixZeroNorm

private lemma sum_comp_le_sum {α β : Type*} {s : Finset α} {t : Finset β} {g : α → β} {f : β → ℝ}
    (hmaps : ∀ a ∈ s, g a ∈ t) (hinj : Set.InjOn g s) (hf : ∀ b ∈ t, 0 ≤ f b) :
    ∑ a ∈ s, f (g a) ≤ ∑ b ∈ t, f b := by
  classical
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    (fun b hb _ ↦ hf b hb)

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι]

/-- The finite set of all lattice differences `x - y` for `x ∈ Λ₁` and `y ∈ Λ₂`. -/
def diffFinset (Λ₁ Λ₂ : Finset ι) : Finset ι :=
  (Λ₁ ×ˢ Λ₂).image fun p ↦ p.1 - p.2

theorem diffFinset_def (Λ₁ Λ₂ : Finset ι) :
    diffFinset Λ₁ Λ₂ = (Λ₁ ×ˢ Λ₂).image fun p ↦ p.1 - p.2 := by rfl

@[simp, grind =] theorem mem_diffFinset {Λ₁ Λ₂ : Finset ι} {k : ι} :
    k ∈ diffFinset Λ₁ Λ₂ ↔ ∃ x ∈ Λ₁, ∃ y ∈ Λ₂, x - y = k := by
  simp only [diffFinset_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩⟩

theorem sub_mem_diffFinset {Λ₁ Λ₂ : Finset ι} (i : Λ₁) (j : Λ₂) :
    i.1 - j.1 ∈ diffFinset Λ₁ Λ₂ := mem_diffFinset.mpr ⟨i.1, i.2, j.1, j.2, rfl⟩

/-- The `k`-th diagonal supremum `sup_{i ∈ Λ₁, j ∈ Λ₂, i - j = k} ‖A i j‖₊` of a finite
rectangular matrix `A : Matrix Λ₁ Λ₂ ℂ`. -/
noncomputable def rectMatDiagSup {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) (k : ι) : NNReal :=
  (Λ₁.attach ×ˢ Λ₂.attach).sup fun p ↦ if p.1.1 - p.2.1 = k then ‖A p.1 p.2‖₊ else 0

theorem rectMatDiagSup_def {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) (k : ι) :
    rectMatDiagSup A k = (Λ₁.attach ×ˢ Λ₂.attach).sup
      fun p ↦ if p.1.1 - p.2.1 = k then ‖A p.1 p.2‖₊ else 0 := by rfl

theorem rectMatDiagSup_eq_zero_of_not_mem {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) {k : ι}
    (hk : k ∉ diffFinset Λ₁ Λ₂) : rectMatDiagSup A k = 0 := by
  rw [rectMatDiagSup_def, show (0 : NNReal) = ⊥ from rfl, Finset.sup_eq_bot_iff]
  intro p _; simp [show p.1.1 - p.2.1 ≠ k from fun h ↦ hk (h ▸ sub_mem_diffFinset p.1 p.2)]

theorem nnnorm_entry_le_rectMatDiagSup {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ)
    (i : Λ₁) (j : Λ₂) : ‖A i j‖₊ ≤ rectMatDiagSup A (i.1 - j.1) := by
  rw [rectMatDiagSup_def]
  have hmem : (i, j) ∈ Λ₁.attach ×ˢ Λ₂.attach :=
    Finset.mem_product.mpr ⟨Finset.mem_attach Λ₁ i, Finset.mem_attach Λ₂ j⟩
  simpa only [ite_true] using Finset.le_sup
    (f := fun p : Λ₁ × Λ₂ ↦ if p.1.1 - p.2.1 = i.1 - j.1 then ‖A p.1 p.2‖₊ else 0) hmem

theorem norm_entry_le_rectMatDiagSup {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ)
    (i : Λ₁) (j : Λ₂) : ‖A i j‖ ≤ (rectMatDiagSup A (i.1 - j.1) : ℝ) :=
  nnnorm_entry_le_rectMatDiagSup A i j

/-- The `0`-Sobolev norm `∑_{k ∈ Λ₁ - Λ₂} sup_{i - j = k} ‖A i j‖` of a finite rectangular
matrix `A : Matrix Λ₁ Λ₂ ℂ`. -/
noncomputable def rectMatZeroNorm {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) : ℝ :=
  ∑ k ∈ diffFinset Λ₁ Λ₂, (rectMatDiagSup A k : ℝ)

theorem rectMatZeroNorm_def {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) :
    rectMatZeroNorm A = ∑ k ∈ diffFinset Λ₁ Λ₂, (rectMatDiagSup A k : ℝ) := by rfl

/-- The `0`-Sobolev norm of a square complex matrix indexed by a finite subset `Λ`. -/
noncomputable abbrev matZeroNorm {Λ : Finset ι} (A : Matrix Λ Λ ℂ) : ℝ := rectMatZeroNorm A

theorem rectMatZeroNorm_eq_sum_of_subset {Λ₁ Λ₂ S : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ)
    (hS : diffFinset Λ₁ Λ₂ ⊆ S) : rectMatZeroNorm A = ∑ k ∈ S, (rectMatDiagSup A k : ℝ) :=
  Finset.sum_subset hS fun _ _ hk ↦ by simp [rectMatDiagSup_eq_zero_of_not_mem A hk]

theorem rectMatZeroNorm_nonneg {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) : 0 ≤ rectMatZeroNorm A :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

@[simp] theorem rectMatDiagSup_zero {Λ₁ Λ₂ : Finset ι} (k : ι) :
    rectMatDiagSup (0 : Matrix Λ₁ Λ₂ ℂ) k = 0 := by
  rw [rectMatDiagSup_def, show (0 : NNReal) = ⊥ from rfl, Finset.sup_eq_bot_iff]; intro _ _; simp
@[simp] theorem rectMatZeroNorm_zero {Λ₁ Λ₂ : Finset ι} :
    rectMatZeroNorm (0 : Matrix Λ₁ Λ₂ ℂ) = 0 := by simp [rectMatZeroNorm_def]

theorem matZeroNorm_one {Λ : Finset ι} :
    matZeroNorm (1 : Matrix Λ Λ ℂ) = if Λ.Nonempty then 1 else 0 := by
  by_cases hΛ : Λ.Nonempty
  · simp only [hΛ, ↓reduceIte, matZeroNorm, rectMatZeroNorm_def]
    obtain ⟨x₀, hx₀⟩ := hΛ
    have h0mem : (0 : ι) ∈ diffFinset Λ Λ := mem_diffFinset.mpr ⟨x₀, hx₀, x₀, hx₀, sub_self x₀⟩
    have hother : ∀ k ∈ diffFinset Λ Λ, k ≠ 0 → (rectMatDiagSup (1 : Matrix Λ Λ ℂ) k : ℝ) = 0 := by
      intro k _ hk
      suffices rectMatDiagSup (1 : Matrix Λ Λ ℂ) k = 0 by simp [this]
      rw [rectMatDiagSup_def, show (0 : NNReal) = ⊥ from rfl, Finset.sup_eq_bot_iff]
      intro p _; split_ifs with hp
      · simp [Matrix.one_apply_ne (fun h : p.1 = p.2 ↦ hk (by simpa [h] using hp.symm))]
      · rfl
    rw [Finset.sum_eq_single 0 hother (fun h ↦ absurd h0mem h)]
    suffices rectMatDiagSup (1 : Matrix Λ Λ ℂ) 0 = 1 by simp [this]
    refine le_antisymm ?_
      (by simpa using nnnorm_entry_le_rectMatDiagSup (1 : Matrix Λ Λ ℂ) ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩)
    rw [rectMatDiagSup_def]; refine Finset.sup_le fun ⟨i, j⟩ _ ↦ ?_
    split_ifs with hp
    · obtain rfl : i = j := Subtype.ext (sub_eq_zero.mp hp); simp
    · exact zero_le_one
  · simp only [hΛ, ↓reduceIte]
    obtain rfl : Λ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΛ
    simp [matZeroNorm, rectMatZeroNorm_def, diffFinset_def]

theorem matZeroNorm_one_of_nonempty {Λ : Finset ι} (hΛ : Λ.Nonempty) :
    matZeroNorm (1 : Matrix Λ Λ ℂ) = 1 := by simp [matZeroNorm_one, hΛ]
theorem matZeroNorm_one_empty :
    matZeroNorm (1 : Matrix (∅ : Finset ι) (∅ : Finset ι) ℂ) = 0 := by simp [matZeroNorm_one]

theorem rectMatDiagSup_add_le {Λ₁ Λ₂ : Finset ι} (A B : Matrix Λ₁ Λ₂ ℂ) (k : ι) :
    rectMatDiagSup (A + B) k ≤ rectMatDiagSup A k + rectMatDiagSup B k := by
  rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
  split_ifs with hp
  · rw [← hp]; exact (nnNorm_add_le _ _).trans (add_le_add
      (nnnorm_entry_le_rectMatDiagSup A p.1 p.2) (nnnorm_entry_le_rectMatDiagSup B p.1 p.2))
  · exact bot_le
theorem rectMatZeroNorm_add_le {Λ₁ Λ₂ : Finset ι} (A B : Matrix Λ₁ Λ₂ ℂ) :
    rectMatZeroNorm (A + B) ≤ rectMatZeroNorm A + rectMatZeroNorm B := by
  simp only [rectMatZeroNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by exact_mod_cast rectMatDiagSup_add_le A B k

theorem rectMatDiagSup_smul {Λ₁ Λ₂ : Finset ι} (c : ℂ) (A : Matrix Λ₁ Λ₂ ℂ) (k : ι) :
    rectMatDiagSup (c • A) k = ‖c‖₊ * rectMatDiagSup A k := by
  refine le_antisymm ?_ ?_
  · rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
    split_ifs with hp
    · rw [Matrix.smul_apply, smul_eq_mul, nnNorm_mul, ← hp]
      exact mul_le_mul_of_nonneg_left (nnnorm_entry_le_rectMatDiagSup A p.1 p.2) bot_le
    · exact bot_le
  · by_cases hc : c = 0
    · simp [hc]
    · rw [← le_div_iff₀' (nnNorm_pos.mpr hc), rectMatDiagSup_def]
      refine Finset.sup_le fun p _ ↦ ?_
      rw [le_div_iff₀' (nnNorm_pos.mpr hc)]; split_ifs with hp
      · simpa [hp, nnNorm_mul] using nnnorm_entry_le_rectMatDiagSup (c • A) p.1 p.2
      · simp
theorem rectMatZeroNorm_smul {Λ₁ Λ₂ : Finset ι} (c : ℂ) (A : Matrix Λ₁ Λ₂ ℂ) :
    rectMatZeroNorm (c • A) = ‖c‖ * rectMatZeroNorm A := by
  simp only [rectMatZeroNorm_def, rectMatDiagSup_smul, NNReal.coe_mul, coe_nnNorm, ← Finset.mul_sum]

@[simp] theorem rectMatDiagSup_neg {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) (k : ι) :
    rectMatDiagSup (-A) k = rectMatDiagSup A k := by
  simp only [rectMatDiagSup_def, Matrix.neg_apply, nnNorm_neg]
@[simp] theorem rectMatZeroNorm_neg {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) :
    rectMatZeroNorm (-A) = rectMatZeroNorm A := by simp [rectMatZeroNorm_def]
theorem rectMatZeroNorm_sub_le {Λ₁ Λ₂ : Finset ι} (A B : Matrix Λ₁ Λ₂ ℂ) :
    rectMatZeroNorm (A - B) ≤ rectMatZeroNorm A + rectMatZeroNorm B := by
  rw [sub_eq_add_neg]; simpa using rectMatZeroNorm_add_le A (-B)

theorem rectMatZeroNorm_mul_le {Λ₁ Λ₂ Λ₃ : Finset ι}
    (A : Matrix Λ₁ Λ₂ ℂ) (B : Matrix Λ₂ Λ₃ ℂ) :
    rectMatZeroNorm (A * B) ≤ rectMatZeroNorm A * rectMatZeroNorm B := by
  have hdiag (k : ι) : (rectMatDiagSup (A * B) k : ℝ) ≤
      ∑ k₁ ∈ diffFinset Λ₁ Λ₂, (rectMatDiagSup A k₁ : ℝ) * (rectMatDiagSup B (k - k₁) : ℝ) := by
    suffices rectMatDiagSup (A * B) k ≤
        ∑ k₁ ∈ diffFinset Λ₁ Λ₂, rectMatDiagSup A k₁ * rectMatDiagSup B (k - k₁) by
      exact_mod_cast this
    rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
    split_ifs with hp
    · suffices ‖(A * B) p.1 p.2‖ ≤ ∑ k₁ ∈ diffFinset Λ₁ Λ₂,
          (rectMatDiagSup A k₁ : ℝ) * (rectMatDiagSup B (k - k₁) : ℝ) by exact_mod_cast this
      calc ‖(A * B) p.1 p.2‖
          ≤ ∑ m : Λ₂, ‖A p.1 m‖ * ‖B m p.2‖ := by
            simpa [Matrix.mul_apply, norm_mul] using
              norm_sum_le Finset.univ (fun m : Λ₂ ↦ A p.1 m * B m p.2)
        _ ≤ ∑ m : Λ₂, (rectMatDiagSup A (p.1.1 - m.1) : ℝ) *
              (rectMatDiagSup B (k - (p.1.1 - m.1)) : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            rw [show k - (p.1.1 - m.1) = m.1 - p.2.1 by rw [← hp]; abel]
            exact mul_le_mul (norm_entry_le_rectMatDiagSup A p.1 m)
              (norm_entry_le_rectMatDiagSup B m p.2) (norm_nonneg _) (NNReal.coe_nonneg _)
        _ ≤ ∑ k₁ ∈ diffFinset Λ₁ Λ₂,
              (rectMatDiagSup A k₁ : ℝ) * (rectMatDiagSup B (k - k₁) : ℝ) :=
            sum_comp_le_sum (g := fun m : Λ₂ ↦ p.1.1 - m.1)
              (f := fun k₁ ↦ (rectMatDiagSup A k₁ : ℝ) * (rectMatDiagSup B (k - k₁) : ℝ))
              (fun m _ ↦ sub_mem_diffFinset p.1 m)
              (fun _ _ _ _ h ↦ Subtype.ext (sub_right_injective h))
              (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
    · exact bot_le
  calc rectMatZeroNorm (A * B)
      ≤ ∑ k ∈ diffFinset Λ₁ Λ₃, ∑ k₁ ∈ diffFinset Λ₁ Λ₂,
          (rectMatDiagSup A k₁ : ℝ) * (rectMatDiagSup B (k - k₁) : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hdiag k
    _ = ∑ k₁ ∈ diffFinset Λ₁ Λ₂, (rectMatDiagSup A k₁ : ℝ) *
          ∑ k ∈ diffFinset Λ₁ Λ₃, (rectMatDiagSup B (k - k₁) : ℝ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k₁ ∈ diffFinset Λ₁ Λ₂, (rectMatDiagSup A k₁ : ℝ) * rectMatZeroNorm B := by
        refine Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        rw [rectMatZeroNorm_def, (Finset.sum_subset
          (Finset.filter_subset (fun k ↦ k - k₁ ∈ diffFinset Λ₂ Λ₃) (diffFinset Λ₁ Λ₃))
          fun k hk hnot ↦ by
            have hnm : k - k₁ ∉ diffFinset Λ₂ Λ₃ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            simp [rectMatDiagSup_eq_zero_of_not_mem B hnm]).symm]
        exact sum_comp_le_sum (g := fun k ↦ k - k₁) (f := fun k₂ ↦ (rectMatDiagSup B k₂ : ℝ))
          (fun k hk ↦ (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ sub_left_injective h)
          (fun _ _ ↦ NNReal.coe_nonneg _)
    _ = rectMatZeroNorm A * rectMatZeroNorm B := by rw [← Finset.sum_mul, ← rectMatZeroNorm_def]

theorem norm_entry_le_rectMatZeroNorm {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ)
    (i : Λ₁) (j : Λ₂) : ‖A i j‖ ≤ rectMatZeroNorm A :=
  (norm_entry_le_rectMatDiagSup A i j).trans
    (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (sub_mem_diffFinset i j))

theorem sum_row_norm_le_rectMatZeroNorm {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) (i : Λ₁) :
    ∑ j : Λ₂, ‖A i j‖ ≤ rectMatZeroNorm A :=
  (Finset.sum_le_sum fun j _ ↦ norm_entry_le_rectMatDiagSup A i j).trans <|
    sum_comp_le_sum (g := fun j : Λ₂ ↦ i.1 - j.1) (f := fun k ↦ (rectMatDiagSup A k : ℝ))
      (fun j _ ↦ sub_mem_diffFinset i j) (fun _ _ _ _ h ↦ Subtype.ext (sub_right_injective h))
      (fun _ _ ↦ NNReal.coe_nonneg _)

theorem sum_col_norm_le_rectMatZeroNorm {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) (j : Λ₂) :
    ∑ i : Λ₁, ‖A i j‖ ≤ rectMatZeroNorm A :=
  (Finset.sum_le_sum fun i _ ↦ norm_entry_le_rectMatDiagSup A i j).trans <|
    sum_comp_le_sum (g := fun i : Λ₁ ↦ i.1 - j.1) (f := fun k ↦ (rectMatDiagSup A k : ℝ))
      (fun i _ ↦ sub_mem_diffFinset i j) (fun _ _ _ _ h ↦ Subtype.ext (sub_left_injective h))
      (fun _ _ ↦ NNReal.coe_nonneg _)

theorem rectMatZeroNorm_le_sum_norm {Λ₁ Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ) :
    rectMatZeroNorm A ≤ ∑ i : Λ₁, ∑ j : Λ₂, ‖A i j‖ := by
  rw [rectMatZeroNorm_def]
  calc ∑ k ∈ diffFinset Λ₁ Λ₂, (rectMatDiagSup A k : ℝ)
      ≤ ∑ k ∈ diffFinset Λ₁ Λ₂, ∑ p ∈ Λ₁.attach ×ˢ Λ₂.attach,
          if p.1.1 - p.2.1 = k then ‖A p.1 p.2‖ else 0 := Finset.sum_le_sum fun k _ ↦ by
        have hnn : rectMatDiagSup A k ≤ ∑ p ∈ Λ₁.attach ×ˢ Λ₂.attach,
            if p.1.1 - p.2.1 = k then ‖A p.1 p.2‖₊ else 0 := by
          rw [rectMatDiagSup_def]
          exact Finset.sup_le fun p hp ↦ Finset.single_le_sum
            (f := fun q : Λ₁ × Λ₂ ↦ if q.1.1 - q.2.1 = k then ‖A q.1 q.2‖₊ else 0)
            (fun _ _ ↦ bot_le) hp
        refine (show (rectMatDiagSup A k : ℝ) ≤ ((∑ p ∈ Λ₁.attach ×ˢ Λ₂.attach,
            if p.1.1 - p.2.1 = k then ‖A p.1 p.2‖₊ else 0 : NNReal) : ℝ) by
            exact_mod_cast hnn).trans_eq ?_
        push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    _ = ∑ p ∈ Λ₁.attach ×ˢ Λ₂.attach, ∑ k ∈ diffFinset Λ₁ Λ₂,
          if p.1.1 - p.2.1 = k then ‖A p.1 p.2‖ else 0 := Finset.sum_comm
    _ = ∑ p ∈ Λ₁.attach ×ˢ Λ₂.attach, ‖A p.1 p.2‖ :=
        Finset.sum_congr rfl fun p _ ↦ by simp [Finset.sum_ite_eq, sub_mem_diffFinset p.1 p.2]
    _ = ∑ i : Λ₁, ∑ j : Λ₂, ‖A i j‖ := by rw [Finset.sum_product]; rfl

theorem rectMatZeroNorm_submatrix_le {Λ₁' Λ₁ Λ₂' Λ₂ : Finset ι} (A : Matrix Λ₁ Λ₂ ℂ)
    (f₁ : ↥Λ₁' → ↥Λ₁) (f₂ : ↥Λ₂' → ↥Λ₂)
    (hf₁ : ∀ x, (f₁ x).1 = x.1) (hf₂ : ∀ y, (f₂ y).1 = y.1) :
    rectMatZeroNorm (A.submatrix f₁ f₂) ≤ rectMatZeroNorm A := by
  have hsub : diffFinset Λ₁' Λ₂' ⊆ diffFinset Λ₁ Λ₂ := fun k hk ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_diffFinset.mp hk
    exact mem_diffFinset.mpr ⟨(f₁ ⟨x, hx⟩).1, (f₁ ⟨x, hx⟩).2,
      (f₂ ⟨y, hy⟩).1, (f₂ ⟨y, hy⟩).2, by rw [hf₁, hf₂]⟩
  rw [rectMatZeroNorm_eq_sum_of_subset (A.submatrix f₁ f₂) hsub, rectMatZeroNorm_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  suffices rectMatDiagSup (A.submatrix f₁ f₂) k ≤ rectMatDiagSup A k by exact_mod_cast this
  rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
  split_ifs with hp
  · rw [Matrix.submatrix_apply, ← show (f₁ p.1).1 - (f₂ p.2).1 = k by rw [hf₁, hf₂, hp]]
    exact nnnorm_entry_le_rectMatDiagSup A (f₁ p.1) (f₂ p.2)
  · exact bot_le

end MatrixZeroNorm

/-! ### Block decomposition on disjoint finite subsets -/

section BlockDecomp

variable {ι : Type*} [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}

/-- Equivalence between `↥(Λ₁ ∪ Λ₂)` and `↥Λ₁ ⊕ ↥Λ₂` for disjoint finite subsets `Λ₁` and `Λ₂`. -/
def unionEquivSum (hdisj : Disjoint Λ₁ Λ₂) : ↥(Λ₁ ∪ Λ₂) ≃ ↥Λ₁ ⊕ ↥Λ₂ where
  toFun x := if hx : x.1 ∈ Λ₁ then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  invFun
    | Sum.inl x => ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩
    | Sum.inr y => ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩
  left_inv x := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl x => by simp [x.2]
    | Sum.inr y => by simp [Finset.disjoint_right.mp hdisj y.2]

@[simp] theorem unionEquivSum_symm_inl (hdisj : Disjoint Λ₁ Λ₂) (x : Λ₁) :
    (unionEquivSum hdisj).symm (Sum.inl x) = ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩ := by rfl
@[simp] theorem unionEquivSum_symm_inr (hdisj : Disjoint Λ₁ Λ₂) (y : Λ₂) :
    (unionEquivSum hdisj).symm (Sum.inr y) = ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩ := by rfl
@[simp] theorem unionEquivSum_inl (hdisj : Disjoint Λ₁ Λ₂) (x : Λ₁) :
    unionEquivSum hdisj ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩ = Sum.inl x := by
  simpa using (unionEquivSum hdisj).apply_symm_apply (Sum.inl x)
@[simp] theorem unionEquivSum_inr (hdisj : Disjoint Λ₁ Λ₂) (y : Λ₂) :
    unionEquivSum hdisj ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩ = Sum.inr y := by
  simpa using (unionEquivSum hdisj).apply_symm_apply (Sum.inr y)

/-- Top-left `(Λ₁, Λ₁)` block of a matrix indexed by `Λ₁ ∪ Λ₂`. -/
def block11 (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : Matrix Λ₁ Λ₁ ℂ :=
  M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_left Λ₂ y.2⟩)
/-- Top-right `(Λ₁, Λ₂)` block of a matrix indexed by `Λ₁ ∪ Λ₂`. -/
def block12 (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : Matrix Λ₁ Λ₂ ℂ :=
  M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩)
/-- Bottom-left `(Λ₂, Λ₁)` block of a matrix indexed by `Λ₁ ∪ Λ₂`. -/
def block21 (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : Matrix Λ₂ Λ₁ ℂ :=
  M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_right Λ₁ x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_left Λ₂ y.2⟩)
/-- Bottom-right `(Λ₂, Λ₂)` block of a matrix indexed by `Λ₁ ∪ Λ₂`. -/
def block22 (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : Matrix Λ₂ Λ₂ ℂ :=
  M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_right Λ₁ x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩)

theorem block11_def (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : block11 M =
    M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩)
      (fun y ↦ ⟨y.1, Finset.mem_union_left Λ₂ y.2⟩) := by rfl
theorem block12_def (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : block12 M =
    M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_left Λ₂ x.2⟩)
      (fun y ↦ ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩) := by rfl
theorem block21_def (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : block21 M =
    M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_right Λ₁ x.2⟩)
      (fun y ↦ ⟨y.1, Finset.mem_union_left Λ₂ y.2⟩) := by rfl
theorem block22_def (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : block22 M =
    M.submatrix (fun x ↦ ⟨x.1, Finset.mem_union_right Λ₁ x.2⟩)
      (fun y ↦ ⟨y.1, Finset.mem_union_right Λ₁ y.2⟩) := by rfl

@[simp, grind =] theorem block11_apply (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (i j : Λ₁) :
    block11 M i j =
      M ⟨i.1, Finset.mem_union_left Λ₂ i.2⟩ ⟨j.1, Finset.mem_union_left Λ₂ j.2⟩ := by rfl
@[simp, grind =] theorem block12_apply (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (i : Λ₁) (j : Λ₂) :
    block12 M i j =
      M ⟨i.1, Finset.mem_union_left Λ₂ i.2⟩ ⟨j.1, Finset.mem_union_right Λ₁ j.2⟩ := by rfl
@[simp, grind =] theorem block21_apply (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (i : Λ₂) (j : Λ₁) :
    block21 M i j =
      M ⟨i.1, Finset.mem_union_right Λ₁ i.2⟩ ⟨j.1, Finset.mem_union_left Λ₂ j.2⟩ := by rfl
@[simp, grind =] theorem block22_apply (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (i j : Λ₂) :
    block22 M i j =
      M ⟨i.1, Finset.mem_union_right Λ₁ i.2⟩ ⟨j.1, Finset.mem_union_right Λ₁ j.2⟩ := by rfl

/-- Assemble four blocks `A, B, C, D` into a matrix on `Λ₁ ∪ Λ₂` for disjoint `Λ₁` and `Λ₂`. -/
def unionFromBlocks (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ) (B : Matrix Λ₁ Λ₂ ℂ)
    (C : Matrix Λ₂ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ :=
  (Matrix.fromBlocks A B C D).submatrix (unionEquivSum hdisj) (unionEquivSum hdisj)

theorem unionFromBlocks_def (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ) (B : Matrix Λ₁ Λ₂ ℂ)
    (C : Matrix Λ₂ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) : unionFromBlocks hdisj A B C D =
      (Matrix.fromBlocks A B C D).submatrix (unionEquivSum hdisj) (unionEquivSum hdisj) := by rfl

@[simp] theorem block11_unionFromBlocks (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ)
    (B : Matrix Λ₁ Λ₂ ℂ) (C : Matrix Λ₂ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) :
    block11 (unionFromBlocks hdisj A B C D) = A := by ext i j; simp [unionFromBlocks_def]
@[simp] theorem block12_unionFromBlocks (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ)
    (B : Matrix Λ₁ Λ₂ ℂ) (C : Matrix Λ₂ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) :
    block12 (unionFromBlocks hdisj A B C D) = B := by ext i j; simp [unionFromBlocks_def]
@[simp] theorem block21_unionFromBlocks (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ)
    (B : Matrix Λ₁ Λ₂ ℂ) (C : Matrix Λ₂ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) :
    block21 (unionFromBlocks hdisj A B C D) = C := by ext i j; simp [unionFromBlocks_def]
@[simp] theorem block22_unionFromBlocks (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ)
    (B : Matrix Λ₁ Λ₂ ℂ) (C : Matrix Λ₂ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) :
    block22 (unionFromBlocks hdisj A B C D) = D := by ext i j; simp [unionFromBlocks_def]

theorem unionFromBlocks_blocks (hdisj : Disjoint Λ₁ Λ₂)
    (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) :
    unionFromBlocks hdisj (block11 M) (block12 M) (block21 M) (block22 M) = M := by
  ext i j; rw [unionFromBlocks_def, Matrix.submatrix_apply]
  rcases h1 : unionEquivSum hdisj i with x | x <;> rcases h2 : unionEquivSum hdisj j with y | y
  all_goals
    have hi : i = (unionEquivSum hdisj).symm _ := (Equiv.eq_symm_apply _).mpr h1
    have hj : j = (unionEquivSum hdisj).symm _ := (Equiv.eq_symm_apply _).mpr h2
    subst hi; subst hj; simp

end BlockDecomp

section BlockZeroNorm

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}

/-- The `0`-Sobolev norm of a matrix on `Λ₁ ∪ Λ₂` is at most the sum of the `0`-Sobolev norms of
its four submatrix blocks. -/
theorem matZeroNorm_block_le (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) :
    matZeroNorm M ≤
      rectMatZeroNorm (block11 M) + rectMatZeroNorm (block12 M) +
        rectMatZeroNorm (block21 M) + rectMatZeroNorm (block22 M) := by
  have hsub {A₁ A₂ : Finset ι} (h1 : A₁ ⊆ Λ₁ ∪ Λ₂) (h2 : A₂ ⊆ Λ₁ ∪ Λ₂) :
      diffFinset A₁ A₂ ⊆ diffFinset (Λ₁ ∪ Λ₂) (Λ₁ ∪ Λ₂) := fun k hk ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_diffFinset.mp hk
    exact mem_diffFinset.mpr ⟨x, h1 hx, y, h2 hy, rfl⟩
  let hL : Λ₁ ⊆ Λ₁ ∪ Λ₂ := Finset.subset_union_left
  let hR : Λ₂ ⊆ Λ₁ ∪ Λ₂ := Finset.subset_union_right
  rw [matZeroNorm, rectMatZeroNorm_def,
    rectMatZeroNorm_eq_sum_of_subset (block11 M) (hsub hL hL),
    rectMatZeroNorm_eq_sum_of_subset (block12 M) (hsub hL hR),
    rectMatZeroNorm_eq_sum_of_subset (block21 M) (hsub hR hL),
    rectMatZeroNorm_eq_sum_of_subset (block22 M) (hsub hR hR),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  suffices rectMatDiagSup M k ≤ rectMatDiagSup (block11 M) k + rectMatDiagSup (block12 M) k +
      rectMatDiagSup (block21 M) k + rectMatDiagSup (block22 M) k by exact_mod_cast this
  rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
  split_ifs with hp
  · rcases Finset.mem_union.mp p.1.2 with hi | hi <;> rcases Finset.mem_union.mp p.2.2 with hj | hj
    · have h := nnnorm_entry_le_rectMatDiagSup (block11 M) ⟨p.1.1, hi⟩ ⟨p.2.1, hj⟩
      rw [block11_apply, hp] at h; exact h.trans (le_self_add.trans (le_self_add.trans le_self_add))
    · have h := nnnorm_entry_le_rectMatDiagSup (block12 M) ⟨p.1.1, hi⟩ ⟨p.2.1, hj⟩
      rw [block12_apply, hp] at h
      exact h.trans ((le_add_of_nonneg_left bot_le).trans (le_self_add.trans le_self_add))
    · have h := nnnorm_entry_le_rectMatDiagSup (block21 M) ⟨p.1.1, hi⟩ ⟨p.2.1, hj⟩
      rw [block21_apply, hp] at h; exact h.trans ((le_add_of_nonneg_left bot_le).trans le_self_add)
    · have h := nnnorm_entry_le_rectMatDiagSup (block22 M) ⟨p.1.1, hi⟩ ⟨p.2.1, hj⟩
      rw [block22_apply, hp] at h; exact h.trans (le_add_of_nonneg_left bot_le)
  · exact bot_le

/-- The `0`-Sobolev norm of a block-diagonal matrix `A ⊕ D` on disjoint finite subsets `Λ₁` and
`Λ₂` is at most `matZeroNorm A + matZeroNorm D`. -/
theorem matZeroNorm_directSum_le (hdisj : Disjoint Λ₁ Λ₂)
    (A : Matrix Λ₁ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ) :
    matZeroNorm (unionFromBlocks hdisj A 0 0 D) ≤ matZeroNorm A + matZeroNorm D := by
  simpa only [block11_unionFromBlocks, block12_unionFromBlocks, block21_unionFromBlocks,
    block22_unionFromBlocks, rectMatZeroNorm_zero, add_zero] using
    matZeroNorm_block_le (unionFromBlocks hdisj A 0 0 D)

end BlockZeroNorm

/-! ### Hadamard's estimate (Lemma `\label{chi}`) -/

section HadamardEstimate

/-- Elementary Leibniz-formula determinant bound: `‖det A‖ ≤ ∏ i, ∑ j, ‖A i j‖`. -/
theorem norm_det_le_prod_row_l1 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A.det‖ ≤ ∏ i : n, ∑ j : n, ‖A i j‖ := by
  classical
  calc ‖A.det‖
      = ‖A.transpose.det‖ := by rw [Matrix.det_transpose]
    _ = ‖∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i : n, A i (σ i)‖ := by simp [Matrix.det_apply]
    _ ≤ ∑ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i : n, A i (σ i)‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i : n, ‖A i (σ i)‖ := Finset.sum_congr rfl fun σ _ ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ = ∑ f ∈ Finset.univ.image (fun σ : Equiv.Perm n ↦ (σ : n → n)), ∏ i : n, ‖A i (f i)‖ :=
        (Finset.sum_image (f := fun f : n → n ↦ ∏ i : n, ‖A i (f i)‖)
          (g := fun σ : Equiv.Perm n ↦ (σ : n → n))
          fun _ _ _ _ h ↦ DFunLike.coe_injective h).symm
    _ ≤ ∑ f : n → n, ∏ i : n, ‖A i (f i)‖ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    _ = ∏ i : n, ∑ j : n, ‖A i j‖ := (Fintype.prod_sum fun i j ↦ ‖A i j‖).symm

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {Λ : Finset ι}

/-- Hadamard-type determinant bound in the `0`-Sobolev norm:
`‖det A‖ ≤ (matZeroNorm A) ^ Λ.card`. -/
theorem norm_det_le_matZeroNorm_pow (A : Matrix Λ Λ ℂ) :
    ‖A.det‖ ≤ (matZeroNorm A) ^ Λ.card := by
  calc ‖A.det‖
      ≤ ∏ i : Λ, ∑ j : Λ, ‖A i j‖ := norm_det_le_prod_row_l1 A
    _ ≤ ∏ _i : Λ, matZeroNorm A :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (fun i _ ↦ sum_row_norm_le_rectMatZeroNorm A i)
    _ = (matZeroNorm A) ^ Λ.card := by simp

/-- Entrywise Hadamard estimate for the adjugate matrix (Lemma `\label{chi}`):
for every `i j : Λ`, `‖A.adjugate i j‖ ≤ (matZeroNorm A) ^ (Λ.card - 1)`. -/
theorem norm_adjugate_entry_le (A : Matrix Λ Λ ℂ) (i j : Λ) :
    ‖A.adjugate i j‖ ≤ (matZeroNorm A) ^ (Λ.card - 1) := by
  rw [Matrix.adjugate_apply]
  calc ‖(A.updateRow j (Pi.single i 1)).det‖
      ≤ ∏ l : Λ, ∑ k : Λ, ‖A.updateRow j (Pi.single i 1) l k‖ := norm_det_le_prod_row_l1 _
    _ = (∑ k : Λ, ‖A.updateRow j (Pi.single i 1) j k‖) *
          ∏ l ∈ Finset.univ.erase j, ∑ k : Λ, ‖A.updateRow j (Pi.single i 1) l k‖ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    _ = 1 * ∏ l ∈ Finset.univ.erase j, ∑ k : Λ, ‖A l k‖ := by
        congr 1
        · simp [Matrix.updateRow_self, Pi.single_apply, apply_ite norm]
        · exact Finset.prod_congr rfl fun l hl ↦ by
            simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hl)]
    _ ≤ ∏ _l ∈ Finset.univ.erase j, matZeroNorm A := by
        rw [one_mul]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (fun l _ ↦ sum_row_norm_le_rectMatZeroNorm A l)
    _ = (matZeroNorm A) ^ (Λ.card - 1) := by simp

/-- `0`-Sobolev norm Hadamard estimate for the adjugate matrix (Lemma `\label{chi}`):
`matZeroNorm A.adjugate ≤ (Λ.card : ℝ) ^ 2 * (matZeroNorm A) ^ (Λ.card - 1)`. -/
theorem matZeroNorm_adjugate_le (A : Matrix Λ Λ ℂ) :
    matZeroNorm A.adjugate ≤ (Λ.card : ℝ) ^ 2 * (matZeroNorm A) ^ (Λ.card - 1) := by
  calc matZeroNorm A.adjugate
      ≤ ∑ i : Λ, ∑ j : Λ, ‖A.adjugate i j‖ := rectMatZeroNorm_le_sum_norm A.adjugate
    _ ≤ ∑ _i : Λ, ∑ _j : Λ, (matZeroNorm A) ^ (Λ.card - 1) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_adjugate_entry_le A i j
    _ = (Λ.card : ℝ) ^ 2 * (matZeroNorm A) ^ (Λ.card - 1) := by simp [sq, mul_assoc]

end HadamardEstimate

/-! ### Schur complement lemma (Lemma `\label{scl}`) -/

section SchurComplementAlg

variable {ι : Type*} [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}

/-- The Schur complement `D - C * A⁻¹ * B` of the `(Λ₁, Λ₁)` block of a matrix `M` on `Λ₁ ∪ Λ₂`. -/
noncomputable def schurComplement (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) : Matrix Λ₂ Λ₂ ℂ :=
  block22 M - block21 M * (block11 M)⁻¹ * block12 M

theorem schurComplement_def (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) :
    schurComplement M = block22 M - block21 M * (block11 M)⁻¹ * block12 M := by rfl

/-- Schur complement determinant formula (Lemma `\label{scl}`(1)): for disjoint `Λ₁, Λ₂` and
invertible `(Λ₁, Λ₁)` block `A`, `det M = det A * det (schurComplement M)`. -/
theorem det_block_eq_mul_det_schur (hdisj : Disjoint Λ₁ Λ₂)
    (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (hA : IsUnit (block11 M).det) :
    M.det = (block11 M).det * (schurComplement M).det := by
  let _ : Invertible (block11 M) := Matrix.invertibleOfIsUnitDet (block11 M) hA
  conv_lhs => rw [(unionFromBlocks_blocks hdisj M).symm]
  rw [unionFromBlocks_def, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁,
    schurComplement_def, Matrix.invOf_eq_nonsing_inv]

/-- Schur complement invertibility equivalence (Lemma `\label{scl}`(2)): when the `(Λ₁, Λ₁)` block
is invertible, `M` is invertible if and only if its Schur complement is invertible. -/
theorem isUnit_det_block_iff_schur (hdisj : Disjoint Λ₁ Λ₂)
    (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (hA : IsUnit (block11 M).det) :
    IsUnit M.det ↔ IsUnit (schurComplement M).det := by
  rw [det_block_eq_mul_det_schur hdisj M hA, IsUnit.mul_iff, and_iff_right hA]

end SchurComplementAlg

section SchurComplementNorm

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}

/-- Schur complement `0`-Sobolev norm estimates (Lemma `\label{scl}`(2)): when `A = block11 M`
and `S = schurComplement M` are invertible and `rectMatZeroNorm B ≤ 1`,
`rectMatZeroNorm C ≤ 1`, we have
`matZeroNorm S⁻¹ ≤ matZeroNorm M⁻¹ < 4 * (1 + matZeroNorm A⁻¹) ^ 2 * (1 + matZeroNorm S⁻¹)`. -/
theorem matZeroNorm_schur_inv_le_and_block_inv_lt (hdisj : Disjoint Λ₁ Λ₂)
    (M : Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ) (hA : IsUnit (block11 M).det)
    (hS : IsUnit (schurComplement M).det)
    (hB : rectMatZeroNorm (block12 M) ≤ 1) (hC : rectMatZeroNorm (block21 M) ≤ 1) :
    matZeroNorm (schurComplement M)⁻¹ ≤ matZeroNorm M⁻¹ ∧
      matZeroNorm M⁻¹ <
        4 * (1 + matZeroNorm (block11 M)⁻¹) ^ 2 * (1 + matZeroNorm (schurComplement M)⁻¹) := by
  set A := block11 M; set B := block12 M; set C := block21 M; set D := block22 M
  set S := schurComplement M
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hS_eq : D - C * ⅟A * B = S := by rw [Matrix.invOf_eq_nonsing_inv]; rfl
  let _ : Invertible (D - C * ⅟A * B) := hS_eq ▸ Matrix.invertibleOfIsUnitDet S hS
  let _ : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₁₁Invertible A B C D
  have hSinv : ⅟(D - C * ⅟A * B) = S⁻¹ := by rw [Matrix.invOf_eq_nonsing_inv, hS_eq]
  have hMinv : M⁻¹ = unionFromBlocks hdisj
      (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹)) (-(S⁻¹ * C * A⁻¹)) S⁻¹ := by
    conv_lhs => rw [(unionFromBlocks_blocks hdisj M).symm]
    rw [unionFromBlocks_def, Matrix.inv_submatrix_equiv, ← Matrix.invOf_eq_nonsing_inv,
      Matrix.invOf_fromBlocks₁₁_eq, hSinv, Matrix.invOf_eq_nonsing_inv, unionFromBlocks_def]
  constructor
  · rw [← show block22 M⁻¹ = S⁻¹ by rw [hMinv, block22_unionFromBlocks]]
    exact rectMatZeroNorm_submatrix_le M⁻¹ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · set a := matZeroNorm A⁻¹; set s := matZeroNorm S⁻¹
    have ha : 0 ≤ a := rectMatZeroNorm_nonneg _; have hs : 0 ≤ s := rectMatZeroNorm_nonneg _
    have hAB : rectMatZeroNorm (A⁻¹ * B) ≤ a := (rectMatZeroNorm_mul_le _ _).trans (by nlinarith)
    have hABS : rectMatZeroNorm (A⁻¹ * B * S⁻¹) ≤ a * s :=
      (rectMatZeroNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hAB hs)
    have hSC : rectMatZeroNorm (S⁻¹ * C) ≤ s := (rectMatZeroNorm_mul_le _ _).trans (by nlinarith)
    have hSCA : rectMatZeroNorm (S⁻¹ * C * A⁻¹) ≤ s * a :=
      (rectMatZeroNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hSC ha)
    have hABSC : rectMatZeroNorm (A⁻¹ * B * S⁻¹ * C) ≤ a * s :=
      (rectMatZeroNorm_mul_le _ _).trans (by nlinarith [rectMatZeroNorm_nonneg (A⁻¹ * B * S⁻¹)])
    have h1 : rectMatZeroNorm (block11 M⁻¹) ≤ a + a * s * a := by
      rw [hMinv, block11_unionFromBlocks]
      exact (rectMatZeroNorm_add_le _ _).trans <|
        add_le_add le_rfl ((rectMatZeroNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hABSC ha))
    have h2 : rectMatZeroNorm (block12 M⁻¹) ≤ a * s := by
      rw [hMinv, block12_unionFromBlocks, rectMatZeroNorm_neg]; exact hABS
    have h3 : rectMatZeroNorm (block21 M⁻¹) ≤ s * a := by
      rw [hMinv, block21_unionFromBlocks, rectMatZeroNorm_neg]; exact hSCA
    have h4 : rectMatZeroNorm (block22 M⁻¹) = s := by rw [hMinv, block22_unionFromBlocks]
    have htot := matZeroNorm_block_le M⁻¹
    nlinarith [sq_nonneg a, sq_nonneg (1 + a)]

end SchurComplementNorm

/-! ### Evenness of finite-volume determinant on symmetric sets (Lemma `\label{ef}`) -/

section EvenDeterminant

section BlockOpDefs

variable {d : ℕ} (Λ : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
  (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) (z : ℂ)

/-- Finite-volume operator matrix on `Λ ⊂ ℝ^d` with diagonal potential
`v(z + m · ω) - E` and long-range hopping `ε * φ(m - n)`. -/
noncomputable def blockOpMat : Matrix Λ Λ ℂ :=
  let _ : DecidableEq (Fin d → ℝ) := Classical.decEq _
  Matrix.of fun m n ↦
    (if m = n then v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E else 0) + ε * φ (m.1 - n.1)

theorem blockOpMat_def : blockOpMat Λ v ω E ε φ z =
    let _ : DecidableEq (Fin d → ℝ) := Classical.decEq _
    Matrix.of fun m n ↦
      (if m = n then v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E else 0) + ε * φ (m.1 - n.1) := by
  rfl

@[simp, grind =] theorem blockOpMat_apply_self (m : Λ) : blockOpMat Λ v ω E ε φ z m m =
    v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E + ε * φ 0 := by simp [blockOpMat_def]

theorem blockOpMat_apply_ne {m n : Λ} (h : m ≠ n) :
    blockOpMat Λ v ω E ε φ z m n = ε * φ (m.1 - n.1) := by simp [blockOpMat_def, h]

theorem blockOpMat_apply [DecidableEq (Fin d → ℝ)] (m n : Λ) : blockOpMat Λ v ω E ε φ z m n =
    (if m = n then v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E else 0) + ε * φ (m.1 - n.1) := by
  by_cases h : m = n
  · subst h; simp
  · simp [blockOpMat_apply_ne _ _ _ _ _ _ _ h, h]

end BlockOpDefs

/-- Evenness of the finite-volume determinant on an origin-symmetric set (Lemma `\label{ef}`):
if `Λ` is symmetric about `0` and `v` is even, then `det (blockOpMat Λ v ω E ε φ (-z))` equals
`det (blockOpMat Λ v ω E ε φ z)` without any symmetry assumption on `φ`. -/
theorem det_blockOpMat_even {d : ℕ} [DecidableEq (Fin d → ℝ)] {Λ : Finset (Fin d → ℝ)}
    (hΛ : ∀ n, n ∈ Λ ↔ -n ∈ Λ) {v : ℂ → ℂ} (hv : ∀ z, v (-z) = v z)
    (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) (z : ℂ) :
    (blockOpMat Λ v ω E ε φ (-z)).det = (blockOpMat Λ v ω E ε φ z).det := by
  let σ : ↥Λ ≃ ↥Λ :=
    { toFun := fun m ↦ ⟨-m.1, (hΛ m.1).mp m.2⟩, invFun := fun m ↦ ⟨-m.1, (hΛ m.1).mp m.2⟩
      left_inv := fun m ↦ Subtype.ext (neg_neg m.1)
      right_inv := fun m ↦ Subtype.ext (neg_neg m.1) }
  have hmat : (blockOpMat Λ v ω E ε φ (-z)).transpose.submatrix σ σ =
      blockOpMat Λ v ω E ε φ z := by
    ext m n
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, blockOpMat_apply, blockOpMat_apply,
      show (σ n).1 - (σ m).1 = m.1 - n.1 by change -n.1 - -m.1 = m.1 - n.1; abel]
    by_cases hmn : m = n
    · subst hmn
      have hsum : (∑ i, (σ m).1 i * ω i : ℝ) = -(∑ i, m.1 i * ω i : ℝ) := by
        change ∑ i, (-m.1 i) * ω i = -(∑ i, m.1 i * ω i); simp [neg_mul, Finset.sum_neg_distrib]
      have harg : -z + ((∑ i, (σ m).1 i * ω i : ℝ) : ℂ) =
          -(z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) := by rw [hsum, Complex.ofReal_neg]; ring
      simp only [↓reduceIte, harg, hv]
    · simp [hmn, show σ n ≠ σ m from fun h ↦ hmn (σ.injective h).symm]
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self σ, hmat]

end EvenDeterminant

/-! ### Determinant perturbation bound (Lemma `\label{det1}`) -/

section DetPerturbation

/-- Jacobi's formula along a real affine line in matrix space:
`t ↦ det (A + t • B)` has derivative `trace (B * (A + t • B).adjugate)` at every `t : ℝ`. -/
theorem hasDerivAt_det_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (A + (s : ℂ) • B).det)
      (Matrix.trace (B * (A + (t : ℂ) • B).adjugate)) t := by
  let _ : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix n n ℂ) := Matrix.normedSpace
  let _ : NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)
  have hlin : HasDerivAt (fun s : ℝ ↦ A + (s : ℂ) • B) B t := by
    rw [show (fun s : ℝ ↦ A + (s : ℂ) • B) = fun s : ℝ ↦ A + s • B from by
      funext s; ext i j; simp [Complex.real_smul]]
    have h1 := ((hasDerivAt_id t).smul_const B).const_add A; rwa [one_smul] at h1
  have hcomp : HasDerivAt (fun s : ℝ ↦ (A + (s : ℂ) • B).det)
      (((fderiv ℂ (Matrix.det : Matrix n n ℂ → ℂ) (A + (t : ℂ) • B)).restrictScalars ℝ) B) t :=
    ((Matrix.differentiable_det (A + (t : ℂ) • B)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t hlin
  have hval : ((fderiv ℂ (Matrix.det : Matrix n n ℂ → ℂ) (A + (t : ℂ) • B)).restrictScalars ℝ) B =
      Matrix.trace (B * (A + (t : ℂ) • B).adjugate) := by
    change fderiv ℂ Matrix.det (A + (t : ℂ) • B) B = _
    rw [Matrix.fderiv_det_apply_adjugate, Matrix.trace_mul_comm]
  rwa [hval] at hcomp

/-- Determinant perturbation bound (Lemma `\label{det1}`): if `matZeroNorm A ≤ M` and
`matZeroNorm B ≤ ε`, then
`‖(A + B).det - A.det‖ ≤ ε * (Λ.card : ℝ) ^ 2 * (M + ε) ^ (Λ.card - 1)`. -/
theorem norm_det_add_sub_det_le {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {Λ : Finset ι} (A B : Matrix Λ Λ ℂ) {M ε : ℝ}
    (hA : matZeroNorm A ≤ M) (hB : matZeroNorm B ≤ ε) :
    ‖(A + B).det - A.det‖ ≤ ε * (Λ.card : ℝ) ^ 2 * (M + ε) ^ (Λ.card - 1) := by
  let f : ℝ → ℂ := fun s ↦ (A + (s : ℂ) • B).det
  let f' : ℝ → ℂ := fun s ↦ Matrix.trace (B * (A + (s : ℂ) • B).adjugate)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t :=
    fun t _ ↦ (hasDerivAt_det_add_smul A B t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖f' t‖ ≤ ε * (Λ.card : ℝ) ^ 2 * (M + ε) ^ (Λ.card - 1) := fun t ht ↦ by
    have hB0 : 0 ≤ matZeroNorm B := rectMatZeroNorm_nonneg B
    have hε0 : 0 ≤ ε := hB0.trans hB
    have hnorm_t : matZeroNorm (A + (t : ℂ) • B) ≤ M + ε := by
      calc matZeroNorm (A + (t : ℂ) • B)
          ≤ matZeroNorm A + matZeroNorm ((t : ℂ) • B) := rectMatZeroNorm_add_le _ _
        _ = matZeroNorm A + t * matZeroNorm B := by
            simp only [matZeroNorm, rectMatZeroNorm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht.1]
        _ ≤ M + ε := by nlinarith [ht.1, ht.2]
    have hadj (j i : Λ) : ‖(A + (t : ℂ) • B).adjugate j i‖ ≤ (M + ε) ^ (Λ.card - 1) :=
      (norm_adjugate_entry_le _ j i).trans
        (pow_le_pow_left₀ (rectMatZeroNorm_nonneg _) hnorm_t _)
    calc ‖f' t‖
        = ‖∑ i : Λ, ∑ j : Λ, B i j * (A + (t : ℂ) • B).adjugate j i‖ := by
          simp [f', Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ ≤ ∑ i : Λ, ∑ j : Λ, ‖B i j‖ * ‖(A + (t : ℂ) • B).adjugate j i‖ :=
          (norm_sum_le _ _).trans <|
            Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ _i : Λ, ∑ _j : Λ, ε * (M + ε) ^ (Λ.card - 1) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul ((norm_entry_le_rectMatZeroNorm B i j).trans hB) (hadj j i)
              (norm_nonneg _) hε0
      _ = ε * (Λ.card : ℝ) ^ 2 * (M + ε) ^ (Λ.card - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  simpa [f] using norm_image_sub_le_of_norm_deriv_le_segment_01' hf hbound

end DetPerturbation

/-! ### Complex-analytic Rouché and maximum-modulus perturbation lemmas -/

section RouchePerturbation

private lemma norm_sub_one_le_of_mul_eq_sub {P g r₁ r₂ : ℂ} {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η)
    (hP : d ≤ ‖P‖) (hmul : P * (g - 1) = r₁ - r₂) (hr₁ : ‖r₁‖ ≤ η) (hr₂ : ‖r₂‖ ≤ η) :
    ‖g - 1‖ ≤ 2 * η / d := by
  have hnum : ‖P‖ * ‖g - 1‖ ≤ 2 * η := by
    rw [← norm_mul, hmul]; exact (norm_sub_le r₁ r₂).trans (by linarith)
  exact ((le_div_iff₀' (lt_of_lt_of_le hd hP)).mpr hnum).trans
    (div_le_div_of_nonneg_left (by linarith) hd hP)

private lemma norm_mul_bounds_of_sphere_sub_one_le {c : ℂ} {ρ δ : ℝ} (hρ : 0 < ρ)
    {f P g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.closedBall c ρ))
    (hfg : ∀ z, f z = P z * g z) (hsphere : ∀ z ∈ Metric.sphere c ρ, ‖g z - 1‖ ≤ δ) :
    ∀ z ∈ Metric.closedBall c ρ, (1 - δ) * ‖P z‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ (1 + δ) * ‖P z‖ := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ g z - 1) (Metric.closedBall c ρ) := hg.sub analyticOnNhd_const
  have hdiff : DiffContOnCl ℂ (fun z ↦ g z - 1) (Metric.ball c ρ) :=
    ⟨(ha.mono Metric.ball_subset_closedBall).differentiableOn,
      by rw [closure_ball c hρ.ne']; exact ha.continuousOn⟩
  intro z hz
  have hgz : ‖g z - 1‖ ≤ δ := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hdiff (fun w hw ↦ hsphere w (by rwa [frontier_ball c hρ.ne'] at hw))
    (by rwa [closure_ball c hρ.ne'])
  have hlo : 1 - δ ≤ ‖g z‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖1 - g z‖ ≤ ‖g z‖ := by simpa using norm_sub_norm_le (1 : ℂ) (1 - g z)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hhi : ‖g z‖ ≤ 1 + δ := by
    have htri : ‖g z‖ ≤ ‖(1 : ℂ)‖ + ‖g z - 1‖ := by simpa using norm_add_le (1 : ℂ) (g z - 1)
    rw [norm_one] at htri; linarith
  rw [hfg z, norm_mul]
  exact ⟨by nlinarith [norm_nonneg (P z)], by nlinarith [norm_nonneg (P z)]⟩

private lemma finsum_analyticOrderNatAt_ball_eq_single {c : ℂ} {ρ : ℝ} {p : ℂ → ℂ} (hρ : 0 < ρ)
    (honly : ∀ z, p z = 0 → z = c) :
    (∑ᶠ z ∈ Metric.ball c ρ, analyticOrderNatAt p z) = analyticOrderNatAt p c := by
  have hsupp : ∀ z ∈ Metric.ball c ρ ∩ Function.support (analyticOrderNatAt p),
      z ∈ ({c} : Finset ℂ) := fun z hz ↦ by
    simp [honly z (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz.2))]
  rw [finsum_mem_eq_sum_of_subset _ hsupp (by simp [Metric.mem_ball_self hρ]), Finset.sum_singleton]

private lemma exists_zeroFinset_of_rouche {c : ℂ} {ρ : ℝ} {k : ℕ} {p r : ℂ → ℂ}
    (hρ : 0 < ρ) (hk : 0 < k) (hp : AnalyticOnNhd ℂ p (Metric.closedBall c ρ))
    (hr : AnalyticOnNhd ℂ r (Metric.closedBall c ρ))
    (hs : ∀ z ∈ Metric.sphere c ρ, ‖r z‖ < ‖p z‖)
    (hp_count : (∑ᶠ z ∈ Metric.ball c ρ, analyticOrderNatAt p z) = k) :
    ∃ S : Finset ℂ, 0 < S.card ∧ S.card ≤ k ∧
      (∀ z, z ∈ S ↔ z ∈ Metric.ball c ρ ∧ p z + r z = 0) ∧
      (∑ z ∈ S, analyticOrderNatAt (fun w ↦ p w + r w) z) = k ∧
      (∀ z ∈ S, analyticOrderAt (fun w ↦ p w + r w) z ≠ ⊤ ∧
        1 ≤ analyticOrderNatAt (fun w ↦ p w + r w) z) := by
  let f : ℂ → ℂ := fun w ↦ p w + r w
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall c ρ) := hp.add hr
  have hf_count : (∑ᶠ z ∈ Metric.ball c ρ, analyticOrderNatAt f z) = k :=
    (TauCeti.rouche_add hp hr hs).symm.trans hp_count
  have hf_sphere : ∀ z ∈ Metric.sphere c ρ, f z ≠ 0 := fun z hz h0 ↦ by
    have hlt := hs z hz; rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at hlt; exact lt_irrefl _ hlt
  obtain ⟨a, ha, hfa⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hρ.le hf_sphere
  obtain ⟨S, hS_mem, hS_sum⟩ := hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha hfa
  have hS_sum' : (∑ z ∈ S, analyticOrderNatAt f z) = k := hS_sum.symm.trans hf_count
  have hS_ord : ∀ z ∈ S, analyticOrderAt f z ≠ ⊤ ∧ 1 ≤ analyticOrderNatAt f z := fun z hz ↦ by
    obtain ⟨hzb, hfz⟩ := (hS_mem z).mp hz
    have htop : analyticOrderAt f z ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c ρ).isPreconnected ha
        (Metric.ball_subset_closedBall hzb) (by simp [(hf a ha).analyticOrderAt_eq_zero.mpr hfa])
    have hne : analyticOrderNatAt f z ≠ 0 := by
      rw [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
      exact ⟨(hf z (Metric.ball_subset_closedBall hzb)).analyticOrderAt_ne_zero.mpr hfz, htop⟩
    exact ⟨htop, Nat.one_le_iff_ne_zero.mpr hne⟩
  have hcard_le : S.card ≤ k :=
    calc S.card = ∑ _z ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, analyticOrderNatAt f z := Finset.sum_le_sum fun z hz ↦ (hS_ord z hz).2
      _ = k := hS_sum'
  have hcard_pos : 0 < S.card := by
    by_contra h0
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0), Finset.sum_empty] at hS_sum'; omega
  exact ⟨S, hcard_pos, hcard_le, hS_mem, hS_sum', hS_ord⟩

private lemma finsum_analyticOrderNatAt_quadratic_ball {c z₁ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hz₁ : ‖z₁‖ ≤ ρ / 2) :
    (∑ᶠ z ∈ Metric.ball c ρ, analyticOrderNatAt (fun w ↦ (w - c - z₁) * (w - c + z₁)) z) = 2 := by
  classical
  let p : ℂ → ℂ := fun w ↦ (w - c - z₁) * (w - c + z₁)
  change (∑ᶠ z ∈ Metric.ball c ρ, analyticOrderNatAt p z) = 2
  by_cases hz₁0 : z₁ = 0
  · rw [show p = fun w ↦ (w - c) ^ 2 by funext w; simp [p, hz₁0, sq],
      finsum_analyticOrderNatAt_ball_eq_single hρ (fun z h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp h))]
    have hord : analyticOrderAt (fun w : ℂ ↦ (w - c) ^ 2) c = 2 := analyticOrderAt_centeredMonomial
    simp [analyticOrderNatAt, hord]
  · have hne : c + z₁ ≠ c - z₁ := fun h ↦
      hz₁0 ((mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z₁ = 0)).resolve_left two_ne_zero)
    have hsub : (({c + z₁, c - z₁} : Finset ℂ) : Set ℂ) ⊆ Metric.ball c ρ := fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    have hsupp : ∀ z ∈ Metric.ball c ρ ∩ Function.support (analyticOrderNatAt p),
        z ∈ ({c + z₁, c - z₁} : Finset ℂ) := fun z hz ↦ by
      have h0 : p z = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz.2)
      simp only [p, mul_eq_zero] at h0; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h0 with h1 | h2
      · left; linear_combination h1
      · right; linear_combination h2
    rw [finsum_mem_eq_sum_of_subset _ hsupp hsub, Finset.sum_pair hne]
    have hp_fac : p = (fun z ↦ z - (c + z₁)) * (fun z ↦ z - (c - z₁)) := by
      funext z; simp only [p, Pi.mul_apply]; ring
    have ha (a w : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
    have hord1 : analyticOrderAt p (c + z₁) = 1 := by
      rw [hp_fac, analyticOrderAt_mul (ha _ _) (ha _ _), analyticOrderAt_id_sub_const_self,
        analyticOrderAt_id_sub_const_of_ne hne, add_zero]
    have hord2 : analyticOrderAt p (c - z₁) = 1 := by
      rw [hp_fac, analyticOrderAt_mul (ha _ _) (ha _ _),
        analyticOrderAt_id_sub_const_of_ne hne.symm, analyticOrderAt_id_sub_const_self, zero_add]
    simp [analyticOrderNatAt, hord1, hord2]

/-- Factor a function analytic on `closedBall c ρ` whose zero set in `ball c ρ` is symmetric about
`c` and has total multiplicity `2`. -/
private lemma exists_symm_roots_factor_of_sum_eq_two {c : ℂ} {ρ : ℝ} {f : ℂ → ℂ} {S : Finset ℂ}
    (hρ : 0 < ρ) (hpos : 0 < S.card) (hle : S.card ≤ 2)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c ρ))
    (hS_mem : ∀ z, z ∈ S ↔ z ∈ Metric.ball c ρ ∧ f z = 0)
    (hS_sum : (∑ z ∈ S, analyticOrderNatAt f z) = 2)
    (hS_ord : ∀ z ∈ S, analyticOrderAt f z ≠ ⊤ ∧ 1 ≤ analyticOrderNatAt f z)
    (hS_symm : ∀ z, z ∈ S ↔ 2 * c - z ∈ S) :
    ∃ θ₁ : ℂ, ‖θ₁‖ < ρ ∧ f (c + θ₁) = 0 ∧ f (c - θ₁) = 0 ∧
      (∀ z ∈ Metric.ball c ρ, f z = 0 ↔ z = c + θ₁ ∨ z = c - θ₁) ∧
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.closedBall c ρ) ∧
        ∀ z, f z = (z - c - θ₁) * (z - c + θ₁) * g z := by
  classical
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hcard1 | hcard2
  · obtain ⟨w, hS_eq⟩ := Finset.card_eq_one.mp hcard1
    have hwS : w ∈ S := hS_eq ▸ Finset.mem_singleton_self w
    have hw_symm : 2 * c - w = w := by simpa [hS_eq] using (hS_symm w).mp hwS
    have hwc : w = c :=
      mul_left_cancel₀ two_ne_zero (by linear_combination -hw_symm : (2 : ℂ) * w = 2 * c)
    subst w
    have hc_mem := (hS_mem c).mp hwS
    have hord2 : (2 : ℕ∞) ≤ analyticOrderAt f c := by
      have hnat : analyticOrderNatAt f c = 2 := by simpa [hS_eq] using hS_sum
      rw [← Nat.cast_analyticOrderNatAt (hS_ord c hwS).1, hnat]; exact le_rfl
    obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {c} (fun _ ↦ 2) (by simpa using hord2)
    refine ⟨0, by simpa using hρ, by simpa using hc_mem.2, by simpa using hc_mem.2, ?_,
      g, hg, fun z ↦ ?_⟩
    · intro z hz
      have := hS_mem z; rw [hS_eq, Finset.mem_singleton] at this
      simpa using ⟨fun h0 ↦ this.mpr ⟨hz, h0⟩, fun heq ↦ (this.mp heq).2⟩
    · have h := hfg z; simp only [Finset.prod_singleton, smul_eq_mul] at h; rw [h]; ring
  · obtain ⟨w, hwS⟩ := Finset.card_pos.mp hpos
    have hwc : w ≠ c := by
      intro hwc; subst w
      have h1 : (S.erase c).card = 1 := by rw [Finset.card_erase_of_mem hwS, hcard2]
      obtain ⟨w', hw'eq⟩ := Finset.card_eq_one.mp h1
      have hw'e : w' ∈ S.erase c := hw'eq ▸ Finset.mem_singleton_self w'
      have hw'ne : w' ≠ c := Finset.ne_of_mem_erase hw'e
      have hw''e : 2 * c - w' ∈ S.erase c := Finset.mem_erase.mpr
        ⟨fun h ↦ hw'ne (by linear_combination -h), (hS_symm w').mp (Finset.mem_of_mem_erase hw'e)⟩
      rw [hw'eq, Finset.mem_singleton] at hw''e
      exact hw'ne (mul_left_cancel₀ two_ne_zero
        (by linear_combination -hw''e : (2 : ℂ) * w' = 2 * c))
    let θ₁ := w - c
    have hcw1 : c + θ₁ = w := by simp [θ₁]
    have hcw2 : c - θ₁ = 2 * c - w := by simp [θ₁]; ring
    have hne12 : c + θ₁ ≠ c - θ₁ := fun h ↦ by
      rw [hcw1, hcw2] at h
      exact hwc (mul_left_cancel₀ two_ne_zero (by linear_combination h : (2 : ℂ) * w = 2 * c))
    have hm1 : c + θ₁ ∈ S := hcw1.symm ▸ hwS
    have hm2 : c - θ₁ ∈ S := hcw2.symm ▸ (hS_symm w).mp hwS
    have hS_eq : S = {c + θ₁, c - θ₁} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hne12, hcard2])).symm
    have hm1' := (hS_mem (c + θ₁)).mp hm1; have hm2' := (hS_mem (c - θ₁)).mp hm2
    have hord : ∀ x ∈ ({c + θ₁, c - θ₁} : Finset ℂ), (1 : ℕ∞) ≤ analyticOrderAt f x := fun x hx ↦ by
      have ⟨htop, h1⟩ := hS_ord x (hS_eq ▸ hx)
      rw [← Nat.cast_analyticOrderNatAt htop]; exact_mod_cast h1
    obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {c + θ₁, c - θ₁} (fun _ ↦ 1) hord
    refine ⟨θ₁, by simpa [Metric.mem_ball, dist_eq_norm, θ₁] using hm1'.1,
      hm1'.2, hm2'.2, ?_, g, hg, fun z ↦ ?_⟩
    · intro z hz
      have := hS_mem z; rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact ⟨fun h0 ↦ this.mpr ⟨hz, h0⟩, fun hor ↦ (this.mp hor).2⟩
    · have h := hfg z; rw [Finset.prod_pair hne12, pow_one, pow_one, smul_eq_mul] at h; rw [h]; ring

/-- Rouché and maximum-modulus perturbation lemma for a linear factor `(z - c) + r z`:
when `‖r z‖ ≤ η` on `closedBall c ρ` with `4 * η < ρ`, there is a unique zero `θ₁ ∈ ball c ρ`,
it satisfies `‖θ₁ - c‖ ≤ η`, and `‖(z - c) + r z‖` is comparable to `‖z - θ₁‖` across
`closedBall c ρ` with error constant `2 * η / (ρ - η)`. -/
theorem rouche_linear_perturbation {c : ℂ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 4 * η < ρ)
    {r : ℂ → ℂ} (hr : AnalyticOnNhd ℂ r (Metric.closedBall c ρ))
    (hr_bound : ∀ z ∈ Metric.closedBall c ρ, ‖r z‖ ≤ η) :
    ∃ θ₁ ∈ Metric.ball c ρ,
      ((θ₁ - c) + r θ₁ = 0) ∧
      (∀ z ∈ Metric.ball c ρ, (z - c) + r z = 0 ↔ z = θ₁) ∧
      ‖θ₁ - c‖ ≤ η ∧
      ∀ z ∈ Metric.closedBall c ρ,
        (1 - 2 * η / (ρ - η)) * ‖z - θ₁‖ ≤ ‖(z - c) + r z‖ ∧
        ‖(z - c) + r z‖ ≤ (1 + 2 * η / (ρ - η)) * ‖z - θ₁‖ := by
  classical
  have hη0 : 0 ≤ η := (norm_nonneg (r c)).trans (hr_bound c (Metric.mem_closedBall_self hρ.le))
  let p : ℂ → ℂ := fun z ↦ z - c; let f : ℂ → ℂ := fun z ↦ (z - c) + r z
  have hp : AnalyticOnNhd ℂ p (Metric.closedBall c ρ) :=
    fun _ _ ↦ analyticAt_id.sub analyticAt_const
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall c ρ) := hp.add hr
  have hs : ∀ z ∈ Metric.sphere c ρ, ‖r z‖ < ‖p z‖ := fun z hz ↦ by
    rw [show ‖p z‖ = ρ by simpa [p, Metric.mem_sphere, dist_eq_norm] using hz]
    exact (hr_bound z (Metric.sphere_subset_closedBall hz)).trans_lt (by linarith)
  have hp_count : (∑ᶠ z ∈ Metric.ball c ρ, analyticOrderNatAt p z) = 1 := by
    rw [finsum_analyticOrderNatAt_ball_eq_single hρ (fun z h ↦ sub_eq_zero.mp h)]
    simp [analyticOrderNatAt]
  obtain ⟨S, hcard_pos, hcard_le, hS_mem, _, hS_ord⟩ :=
    exists_zeroFinset_of_rouche hρ Nat.zero_lt_one hp hr hs hp_count
  obtain ⟨θ₁, hS_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le hcard_pos)
  have hθ₁S : θ₁ ∈ S := hS_eq ▸ Finset.mem_singleton_self θ₁
  have hθ₁_mem : θ₁ ∈ Metric.ball c ρ ∧ f θ₁ = 0 := (hS_mem θ₁).mp hθ₁S
  have huniq : ∀ z ∈ Metric.ball c ρ, f z = 0 ↔ z = θ₁ := fun z hz ↦ by
    have := hS_mem z; rw [hS_eq, Finset.mem_singleton] at this
    exact ⟨fun h0 ↦ this.mpr ⟨hz, h0⟩, fun heq ↦ (this.mp heq).2⟩
  have hθ₁_close : ‖θ₁ - c‖ ≤ η := by
    rw [eq_neg_of_add_eq_zero_left hθ₁_mem.2, norm_neg]
    exact hr_bound θ₁ (Metric.ball_subset_closedBall hθ₁_mem.1)
  have hord1 : (1 : ℕ∞) ≤ analyticOrderAt f θ₁ := by
    rw [← Nat.cast_analyticOrderNatAt (hS_ord θ₁ hθ₁S).1]; exact_mod_cast (hS_ord θ₁ hθ₁S).2
  obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {θ₁} (fun _ ↦ 1) (by simpa using hord1)
  have hfg' : ∀ z, f z = (z - θ₁) * g z := fun z ↦ by
    simpa [Finset.prod_singleton, pow_one, smul_eq_mul] using hfg z
  have hg_sphere : ∀ z ∈ Metric.sphere c ρ, ‖g z - 1‖ ≤ 2 * η / (ρ - η) := fun z hz ↦ by
    have hzc : ‖z - c‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzθ : ρ - η ≤ ‖z - θ₁‖ := by
      have htri : ‖z - c‖ - ‖θ₁ - c‖ ≤ ‖(z - c) - (θ₁ - c)‖ := norm_sub_norm_le _ _
      rw [show (z - c) - (θ₁ - c) = z - θ₁ by ring, hzc] at htri; linarith
    have hmul : (z - θ₁) * (g z - 1) = r z - r θ₁ := by
      have h0 : θ₁ - c + r θ₁ = 0 := hθ₁_mem.2
      have hfgz := hfg' z; have hfdef : f z = (z - c) + r z := rfl
      linear_combination -hfgz + hfdef + h0
    exact norm_sub_one_le_of_mul_eq_sub (by linarith) hη0 hzθ hmul
      (hr_bound z (Metric.sphere_subset_closedBall hz))
      (hr_bound θ₁ (Metric.ball_subset_closedBall hθ₁_mem.1))
  exact ⟨θ₁, hθ₁_mem.1, hθ₁_mem.2, huniq, hθ₁_close,
    norm_mul_bounds_of_sphere_sub_one_le hρ hg hfg' hg_sphere⟩

/-- Rouché and maximum-modulus perturbation lemma for a symmetric quadratic factor
`(z - c - z₁) * (z - c + z₁) + r z`: when `‖z₁‖ ≤ ρ / 2`, `16 * η < ρ ^ 2`, `‖r z‖ ≤ η` on
`closedBall c ρ`, and the zero set in `ball c ρ` is symmetric about `c`, there exists `θ₁` with
`‖θ₁‖ < ρ` such that the zeros in `ball c ρ` are precisely `c ± θ₁`,
`min ‖θ₁ - z₁‖ ‖θ₁ + z₁‖ ≤ Real.sqrt η`, and the perturbed function is comparable to
`(z - c - θ₁) * (z - c + θ₁)` across `closedBall c ρ` with error constant `4 * η / ρ ^ 2`. -/
theorem rouche_quadratic_even_perturbation {c z₁ : ℂ} {ρ η : ℝ} (hρ : 0 < ρ)
    (hz₁ : ‖z₁‖ ≤ ρ / 2) (hη : 16 * η < ρ ^ 2)
    {r : ℂ → ℂ} (hr : AnalyticOnNhd ℂ r (Metric.closedBall c ρ))
    (hr_bound : ∀ z ∈ Metric.closedBall c ρ, ‖r z‖ ≤ η)
    (heven : ∀ z ∈ Metric.ball c ρ,
      ((2 * c - z - c - z₁) * (2 * c - z - c + z₁) + r (2 * c - z) = 0 ↔
        (z - c - z₁) * (z - c + z₁) + r z = 0)) :
    ∃ θ₁ : ℂ, ‖θ₁‖ < ρ ∧
      ((c + θ₁ - c - z₁) * (c + θ₁ - c + z₁) + r (c + θ₁) = 0) ∧
      ((c - θ₁ - c - z₁) * (c - θ₁ - c + z₁) + r (c - θ₁) = 0) ∧
      (∀ z ∈ Metric.ball c ρ,
        (z - c - z₁) * (z - c + z₁) + r z = 0 ↔ z = c + θ₁ ∨ z = c - θ₁) ∧
      min ‖θ₁ - z₁‖ ‖θ₁ + z₁‖ ≤ Real.sqrt η ∧
      ∀ z ∈ Metric.closedBall c ρ,
        (1 - 4 * η / ρ ^ 2) * ‖(z - c - θ₁) * (z - c + θ₁)‖ ≤
          ‖(z - c - z₁) * (z - c + z₁) + r z‖ ∧
        ‖(z - c - z₁) * (z - c + z₁) + r z‖ ≤
          (1 + 4 * η / ρ ^ 2) * ‖(z - c - θ₁) * (z - c + θ₁)‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg (r c)).trans (hr_bound c (Metric.mem_closedBall_self hρ.le))
  let p : ℂ → ℂ := fun z ↦ (z - c - z₁) * (z - c + z₁)
  let f : ℂ → ℂ := fun z ↦ (z - c - z₁) * (z - c + z₁) + r z
  have hp : AnalyticOnNhd ℂ p (Metric.closedBall c ρ) :=
    fun _ _ ↦ ((analyticAt_id.sub analyticAt_const).sub analyticAt_const).mul
      ((analyticAt_id.sub analyticAt_const).add analyticAt_const)
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall c ρ) := hp.add hr
  have hs : ∀ z ∈ Metric.sphere c ρ, ‖r z‖ < ‖p z‖ := fun z hz ↦ by
    have hzc : ‖z - c‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hp_ge : 3 / 4 * ρ ^ 2 ≤ ‖p z‖ := by
      rw [show p z = (z - c) ^ 2 - z₁ ^ 2 by simp only [p]; ring]
      have htri : ‖(z - c) ^ 2‖ - ‖z₁ ^ 2‖ ≤ ‖(z - c) ^ 2 - z₁ ^ 2‖ := norm_sub_norm_le _ _
      rw [norm_pow, norm_pow, hzc] at htri
      have hz₁sq : ‖z₁‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz₁ 2
      nlinarith
    have hrz : ‖r z‖ ≤ η := hr_bound z (Metric.sphere_subset_closedBall hz)
    nlinarith [sq_pos_of_pos hρ]
  obtain ⟨S, hpos, hle, hS_mem, hS_sum, hS_ord⟩ := exists_zeroFinset_of_rouche hρ (by norm_num)
    hp hr hs (finsum_analyticOrderNatAt_quadratic_ball hρ hz₁)
  have hS_symm : ∀ z, z ∈ S ↔ 2 * c - z ∈ S := fun z ↦ by
    rw [hS_mem, hS_mem]
    have hball : 2 * c - z ∈ Metric.ball c ρ ↔ z ∈ Metric.ball c ρ := by
      simp only [Metric.mem_ball, dist_eq_norm]
      rw [show 2 * c - z - c = -(z - c) by ring, norm_neg]
    exact ⟨fun ⟨hb, h0⟩ ↦ ⟨hball.mpr hb, (heven z hb).mpr h0⟩,
      fun ⟨hb, h0⟩ ↦ ⟨hball.mp hb, (heven z (hball.mp hb)).mp h0⟩⟩
  obtain ⟨θ₁, hθ₁_norm, hf_plus, hf_minus, huniq, g, hg, hfg⟩ :=
    exists_symm_roots_factor_of_sum_eq_two hρ hpos hle hf hS_mem hS_sum hS_ord hS_symm
  have hmem_plus : c + θ₁ ∈ Metric.closedBall c ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hθ₁_norm.le
  have hmin : min ‖θ₁ - z₁‖ ‖θ₁ + z₁‖ ≤ Real.sqrt η := by
    have hprod : (θ₁ - z₁) * (θ₁ + z₁) = -r (c + θ₁) := by
      have h0 : (c + θ₁ - c - z₁) * (c + θ₁ - c + z₁) + r (c + θ₁) = 0 := hf_plus
      linear_combination h0
    have hnorm : ‖θ₁ - z₁‖ * ‖θ₁ + z₁‖ ≤ η := by
      rw [← norm_mul, hprod, norm_neg]; exact hr_bound (c + θ₁) hmem_plus
    refine Real.le_sqrt_of_sq_le ?_; rw [sq]
    exact (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans hnorm
  have hg_sphere : ∀ z ∈ Metric.sphere c ρ, ‖g z - 1‖ ≤ 4 * η / ρ ^ 2 := fun z hz ↦ by
    have hzc : ‖z - c‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have h0 : θ₁ ^ 2 - z₁ ^ 2 + r (c + θ₁) = 0 := by
      have h : (c + θ₁ - c - z₁) * (c + θ₁ - c + z₁) + r (c + θ₁) = 0 := hf_plus
      linear_combination h
    have hq_ge : ρ ^ 2 / 2 ≤ ‖(z - c - θ₁) * (z - c + θ₁)‖ := by
      rw [show (z - c - θ₁) * (z - c + θ₁) = (z - c) ^ 2 - (z₁ ^ 2 - r (c + θ₁)) by
        linear_combination -h0]
      have htri1 : ‖(z - c) ^ 2‖ - ‖z₁ ^ 2 - r (c + θ₁)‖ ≤
          ‖(z - c) ^ 2 - (z₁ ^ 2 - r (c + θ₁))‖ := norm_sub_norm_le _ _
      have htri2 : ‖z₁ ^ 2 - r (c + θ₁)‖ ≤ ‖z₁ ^ 2‖ + ‖r (c + θ₁)‖ := norm_sub_le _ _
      rw [norm_pow, hzc] at htri1; rw [norm_pow] at htri2
      have hz₁sq : ‖z₁‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz₁ 2
      have hrθ : ‖r (c + θ₁)‖ ≤ η := hr_bound (c + θ₁) hmem_plus
      nlinarith
    have hmul : (z - c - θ₁) * (z - c + θ₁) * (g z - 1) = r z - r (c + θ₁) := by
      have hfgz := hfg z; have hfdef : f z = (z - c - z₁) * (z - c + z₁) + r z := rfl
      linear_combination -hfgz + hfdef + h0
    have hle := norm_sub_one_le_of_mul_eq_sub (by positivity : 0 < ρ ^ 2 / 2) hη0 hq_ge hmul
      (hr_bound z (Metric.sphere_subset_closedBall hz)) (hr_bound (c + θ₁) hmem_plus)
    exact hle.trans_eq (by ring)
  exact ⟨θ₁, hθ₁_norm, hf_plus, hf_minus, huniq, hmin,
    norm_mul_bounds_of_sphere_sub_one_le hρ hg hfg hg_sphere⟩

end RouchePerturbation

end Papers.arxiv_2408_01913
