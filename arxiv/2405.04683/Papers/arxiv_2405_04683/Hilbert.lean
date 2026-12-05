module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Multicomplex Ideals, Modules and Hilbert Spaces", arXiv:2405.04683v2,
   https://arxiv.org/abs/2405.04683v2, DOI: https://doi.org/10.1007/s00006-025-01373-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04683.Modules
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Multicomplex Hilbert Spaces and Spectral Decomposition (`arXiv:2405.04683` §5.1–§5.2)

Formalization of Section 5 (`\S 5.1`–`\S 5.2`) of Derek Courchesne and Sébastien Tremblay,
*Multicomplex Ideals, Modules and Hilbert Spaces* (`main.tex`,
`arXiv:2405.04683`), over the real multicomplex algebra `Multicomplex ℝ (n + 1)`:

- **§5.1 Scalar product**: `Papers.arxiv_2405_04683.MplexInner`,
  `Papers.arxiv_2405_04683.IsMplexInnerProductSpace`, instances on
  `Fin m → Multicomplex ℝ (n + 1)` and `Multicomplex ℝ (n + 1)`, projected complex inner products
  (`Papers.arxiv_2405_04683.projInner`) and fiber Hilbert spaces
  (`Papers.arxiv_2405_04683.ProjFiber`), null-cone zero-divisor criterion
  (`Papers.arxiv_2405_04683.inNullCone_iff_mplexInner_self_isZeroDivisor`), idempotent
  decomposition (`Papers.arxiv_2405_04683.mplexInner_eq_sum_projInner`), Hilbert space equivalence
  (`Papers.arxiv_2405_04683.ComplexHilbertOfMplex`, `Papers.arxiv_2405_04683.inducedMplexInner`,
  `Papers.arxiv_2405_04683.isMplexInnerProductSpace_inducedMplexInner`), Riesz representation
  (`Papers.arxiv_2405_04683.mplex_riesz_representation`), and normalization outside the null cone
  (`Papers.arxiv_2405_04683.exists_normalized_of_not_inNullCone`).
- **§5.2 Spectral decomposition theorem**: multicomplex adjoint
  (`Papers.arxiv_2405_04683.projOpVFiber`, `Papers.arxiv_2405_04683.mplexAdjoint`), outer products
  and resolution of the identity (`Papers.arxiv_2405_04683.outerProd`,
  `Papers.arxiv_2405_04683.IsMplexOrthonormalBasis`,
  `Papers.arxiv_2405_04683.isMplexOrthonormalBasis_toBasis`,
  `Papers.arxiv_2405_04683.sum_outerProd_eq_id`), self-adjointness
  (`Papers.arxiv_2405_04683.IsMplexSelfAdjoint`), multiperplex eigenvalues and eigenket
  orthogonality (`Papers.arxiv_2405_04683.eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint`,
  `Papers.arxiv_2405_04683.mplexInner_eq_zero_of_isMplexSelfAdjoint_eigenpair`), spectral
  decomposition (`Papers.arxiv_2405_04683.spectral_decomposition`), and bicomplex witness
  (`Papers.arxiv_2405_04683.bicomplex_hilbert_witness`).

## Main declarations

- `Papers.arxiv_2405_04683.MplexInner`, `Papers.arxiv_2405_04683.mplexInner`,
  `Papers.arxiv_2405_04683.IsMplexInnerProductSpace`,
  `Papers.arxiv_2405_04683.instMplexInnerPiFin`,
  `Papers.arxiv_2405_04683.mplexInner_piFin_apply`,
  `Papers.arxiv_2405_04683.instIsMplexInnerProductSpacePiFin`,
  `Papers.arxiv_2405_04683.instMplexInnerSelf`,
  `Papers.arxiv_2405_04683.mplexInner_self_apply`,
  `Papers.arxiv_2405_04683.instIsMplexInnerProductSpaceSelf`.
- `Papers.arxiv_2405_04683.projInner`, `Papers.arxiv_2405_04683.ProjFiber`,
  `Papers.arxiv_2405_04683.projFiberEquiv`,
  `Papers.arxiv_2405_04683.inNullCone_iff_mplexInner_self_isZeroDivisor`,
  `Papers.arxiv_2405_04683.mplexInner_eq_sum_projInner`.
- `Papers.arxiv_2405_04683.ComplexHilbertOfMplex`,
  `Papers.arxiv_2405_04683.complexHilbertOfMplexEquiv`,
  `Papers.arxiv_2405_04683.inducedMplexInner`,
  `Papers.arxiv_2405_04683.isMplexInnerProductSpace_inducedMplexInner`,
  `Papers.arxiv_2405_04683.mplex_riesz_representation`,
  `Papers.arxiv_2405_04683.exists_normalized_of_not_inNullCone`.
- `Papers.arxiv_2405_04683.projOpVFiber`, `Papers.arxiv_2405_04683.mplexAdjoint`,
  `Papers.arxiv_2405_04683.mplexInner_adjoint_right`,
  `Papers.arxiv_2405_04683.mplexAdjoint_unique`, `Papers.arxiv_2405_04683.mplexAdjoint_adjoint`,
  `Papers.arxiv_2405_04683.projOpVFiber_mplexAdjoint`,
  `Papers.arxiv_2405_04683.mplexAdjoint_add`, `Papers.arxiv_2405_04683.mplexAdjoint_comp`.
- `Papers.arxiv_2405_04683.outerProd`, `Papers.arxiv_2405_04683.IsMplexOrthonormalBasis`,
  `Papers.arxiv_2405_04683.isMplexOrthonormalBasis_toBasis`,
  `Papers.arxiv_2405_04683.sum_outerProd_eq_id`.
- `Papers.arxiv_2405_04683.IsMplexSelfAdjoint`,
  `Papers.arxiv_2405_04683.isMplexSelfAdjoint_iff_inner`,
  `Papers.arxiv_2405_04683.isMplexSelfAdjoint_iff_forall_projOpVFiber`,
  `Papers.arxiv_2405_04683.eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint`,
  `Papers.arxiv_2405_04683.mplexInner_eq_zero_of_isMplexSelfAdjoint_eigenpair`,
  `Papers.arxiv_2405_04683.spectral_decomposition`,
  `Papers.arxiv_2405_04683.bicomplex_hilbert_witness`.

## Source correspondence

`main.tex` (Section 5, lines 820–972):

- `\label{def : hilbertSpaces : defScalarProduct}` (824–833):
  `Papers.arxiv_2405_04683.MplexInner`, `Papers.arxiv_2405_04683.IsMplexInnerProductSpace`,
  `Papers.arxiv_2405_04683.instIsMplexInnerProductSpacePiFin`,
  `Papers.arxiv_2405_04683.instIsMplexInnerProductSpaceSelf`.
- `\label{scprodV}` (834–846), 847–852: `Papers.arxiv_2405_04683.projInner`,
  `Papers.arxiv_2405_04683.ProjFiber`,
  `Papers.arxiv_2405_04683.inNullCone_iff_mplexInner_self_isZeroDivisor`.
- `\label{thm : hilbertSpaces : decompositionOfScalarProd}` (853–864):
  `Papers.arxiv_2405_04683.mplexInner_eq_sum_projInner`.
- `\label{eq : scalProd : scalProdComplexValued}` (866–879):
  `Papers.arxiv_2405_04683.ComplexHilbertOfMplex`,
  `Papers.arxiv_2405_04683.inducedMplexInner`,
  `Papers.arxiv_2405_04683.isMplexInnerProductSpace_inducedMplexInner`.
- `\label{thm : scalarProd : Riesz}` (880–887), 889–898:
  `Papers.arxiv_2405_04683.mplex_riesz_representation`,
  `Papers.arxiv_2405_04683.exists_normalized_of_not_inNullCone`.
- Lines 902–927: `Papers.arxiv_2405_04683.projOpVFiber`, `Papers.arxiv_2405_04683.mplexAdjoint`,
  `Papers.arxiv_2405_04683.mplexInner_adjoint_right`,
  `Papers.arxiv_2405_04683.mplexAdjoint_unique`, `Papers.arxiv_2405_04683.mplexAdjoint_adjoint`,
  `Papers.arxiv_2405_04683.projOpVFiber_mplexAdjoint`,
  `Papers.arxiv_2405_04683.mplexAdjoint_add`, `Papers.arxiv_2405_04683.mplexAdjoint_comp`,
  `Papers.arxiv_2405_04683.outerProd`, `Papers.arxiv_2405_04683.IsMplexOrthonormalBasis`,
  `Papers.arxiv_2405_04683.isMplexOrthonormalBasis_toBasis`,
  `Papers.arxiv_2405_04683.sum_outerProd_eq_id`.
- Lines 928–971: `Papers.arxiv_2405_04683.IsMplexSelfAdjoint`,
  `Papers.arxiv_2405_04683.isMplexSelfAdjoint_iff_inner`,
  `Papers.arxiv_2405_04683.isMplexSelfAdjoint_iff_forall_projOpVFiber`,
  `Papers.arxiv_2405_04683.eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint`,
  `Papers.arxiv_2405_04683.mplexInner_eq_zero_of_isMplexSelfAdjoint_eigenpair`,
  `Papers.arxiv_2405_04683.spectral_decomposition`.
-/

@[expose] public section

namespace Papers.arxiv_2405_04683

open Multicomplex

open scoped InnerProductSpace

section ScalarProductClass

/-- Data class providing a multicomplex-valued scalar product on a type `W`. -/
class MplexInner (n : outParam ℕ) (W : Type*) where
  /-- Multicomplex scalar product `W → W → Multicomplex ℝ (n + 1)`. -/
  mplexInner : W → W → Multicomplex ℝ (n + 1)

export MplexInner (mplexInner)

/-- Prop mixin characterizing a multicomplex scalar product space over `Multicomplex ℝ (n + 1)`. -/
class IsMplexInnerProductSpace (n : ℕ) (W : Type*) [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W] [MplexInner n W] : Prop where
  /-- Additivity in the second argument. -/
  inner_add_right : ∀ x y z : W, mplexInner x (y + z) = mplexInner x y + mplexInner x z
  /-- `Multicomplex ℝ (n + 1)`-linearity in the second argument. -/
  inner_smul_right : ∀ (x y : W) (α : Multicomplex ℝ (n + 1)),
    mplexInner x (α • y) = α * mplexInner x y
  /-- Total-conjugate symmetry `(x, y) = (y, x)^Λ`. -/
  inner_conj_symm : ∀ x y : W, mplexInner x y = totalConj ℝ (n + 1) (mplexInner y x)
  /-- Nonnegativity of `(x, x)` in the multiperplex positive cone `D_n^+`. -/
  inner_self_nonneg : ∀ x : W,
    (⟨mplexInner x x, (mem_multiperplex_iff _ _).mpr (inner_conj_symm x x).symm⟩ :
      multiperplex ℝ (n + 1)) ∈ multiperplexNonneg n
  /-- Positivity definiteness `(x, x) = 0 ↔ x = 0`. -/
  inner_self_eq_zero_iff : ∀ x : W, mplexInner x x = 0 ↔ x = 0

end ScalarProductClass

section ScalarProductAPI

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- Additivity of `mplexInner` in the second argument. -/
theorem mplexInner_add_right (x y z : W) :
    mplexInner x (y + z) = mplexInner x y + mplexInner x z :=
  IsMplexInnerProductSpace.inner_add_right x y z

/-- `Multicomplex ℝ (n + 1)`-linearity of `mplexInner` in the second argument. -/
theorem mplexInner_smul_right (x y : W) (α : Multicomplex ℝ (n + 1)) :
    mplexInner x (α • y) = α * mplexInner x y :=
  IsMplexInnerProductSpace.inner_smul_right x y α

/-- Total-conjugate symmetry of `mplexInner`. -/
theorem mplexInner_conj_symm (x y : W) :
    mplexInner x y = totalConj ℝ (n + 1) (mplexInner y x) :=
  IsMplexInnerProductSpace.inner_conj_symm x y

/-- Self-pairing `(x, x)` lies in `multiperplex ℝ (n + 1)`. -/
theorem mplexInner_self_mem_multiperplex (x : W) :
    mplexInner x x ∈ multiperplex ℝ (n + 1) :=
  (mem_multiperplex_iff _ _).mpr (mplexInner_conj_symm x x).symm

/-- Nonnegativity of `(x, x)` in `multiperplexNonneg n`. -/
theorem mplexInner_self_nonneg (x : W) :
    (⟨mplexInner x x, mplexInner_self_mem_multiperplex x⟩ : multiperplex ℝ (n + 1)) ∈
      multiperplexNonneg n :=
  IsMplexInnerProductSpace.inner_self_nonneg x

/-- Positive definiteness `mplexInner x x = 0 ↔ x = 0`. -/
@[simp]
theorem mplexInner_self_eq_zero_iff (x : W) : mplexInner x x = 0 ↔ x = 0 :=
  IsMplexInnerProductSpace.inner_self_eq_zero_iff x

/-- Additivity of `mplexInner` in the first argument. -/
theorem mplexInner_add_left (x y z : W) :
    mplexInner (x + y) z = mplexInner x z + mplexInner y z := by
  rw [mplexInner_conj_symm, mplexInner_add_right, map_add,
    ← mplexInner_conj_symm, ← mplexInner_conj_symm]

/-- `totalConj`-linearity of `mplexInner` in the first argument. -/
theorem mplexInner_smul_left (α : Multicomplex ℝ (n + 1)) (x y : W) :
    mplexInner (α • x) y = totalConj ℝ (n + 1) α * mplexInner x y := by
  rw [mplexInner_conj_symm, mplexInner_smul_right, map_mul, ← mplexInner_conj_symm]

/-- Left vanishing of `mplexInner` at `0`. -/
@[simp] theorem mplexInner_zero_left (y : W) : mplexInner (0 : W) y = 0 := by
  rw [← zero_smul (Multicomplex ℝ (n + 1)) (0 : W), mplexInner_smul_left, map_zero, zero_mul]

/-- Right vanishing of `mplexInner` at `0`. -/
@[simp] theorem mplexInner_zero_right (x : W) : mplexInner x (0 : W) = 0 := by
  rw [mplexInner_conj_symm, mplexInner_zero_left, map_zero]

/-- Negation in the first argument of `mplexInner`. -/
@[simp] theorem mplexInner_neg_left (x y : W) : mplexInner (-x) y = -mplexInner x y := by
  rw [← neg_one_smul (Multicomplex ℝ (n + 1)) x, mplexInner_smul_left, map_neg, map_one,
    neg_one_mul]

/-- Negation in the second argument of `mplexInner`. -/
@[simp] theorem mplexInner_neg_right (x y : W) : mplexInner x (-y) = -mplexInner x y := by
  rw [← neg_one_smul (Multicomplex ℝ (n + 1)) y, mplexInner_smul_right, neg_one_mul]

/-- Linearity of `mplexInner` with respect to subtraction in the first argument. -/
theorem mplexInner_sub_left (x y z : W) :
    mplexInner (x - y) z = mplexInner x z - mplexInner y z := by
  simp only [sub_eq_add_neg, mplexInner_add_left, mplexInner_neg_left]

/-- Linearity of `mplexInner` with respect to subtraction in the second argument. -/
theorem mplexInner_sub_right (x y z : W) :
    mplexInner x (y - z) = mplexInner x y - mplexInner x z := by
  simp only [sub_eq_add_neg, mplexInner_add_right, mplexInner_neg_right]

private lemma mplexInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → W) (y : W) :
    mplexInner (∑ i ∈ s, f i) y = ∑ i ∈ s, mplexInner (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mplexInner_add_left, ih]

private lemma mplexInner_sum_right {ι : Type*} (s : Finset ι) (x : W) (f : ι → W) :
    mplexInner x (∑ i ∈ s, f i) = ∑ i ∈ s, mplexInner x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mplexInner_add_right, ih]

end ScalarProductAPI

section ConcreteInstances

private lemma projℂ_totalConj_mul_self (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projℂ n k (totalConj ℝ (n + 1) η * η) = ((‖projℂ n k η‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, projℂ_totalConj, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj',
    ← Complex.ofReal_pow]

/-- Standard multicomplex inner product on `Fin m → Multicomplex ℝ (n + 1)`. -/
noncomputable instance instMplexInnerPiFin (n m : ℕ) :
    MplexInner n (Fin m → Multicomplex ℝ (n + 1)) where
  mplexInner ψ φ := ∑ l : Fin m, totalConj ℝ (n + 1) (ψ l) * φ l

/-- Explicit formula for `mplexInner` on `Fin m → Multicomplex ℝ (n + 1)`. -/
theorem mplexInner_piFin_apply {n m : ℕ} (ψ φ : Fin m → Multicomplex ℝ (n + 1)) :
    mplexInner ψ φ = ∑ l : Fin m, totalConj ℝ (n + 1) (ψ l) * φ l := rfl

/-- `Fin m → Multicomplex ℝ (n + 1)` forms a multicomplex scalar product space. -/
noncomputable instance instIsMplexInnerProductSpacePiFin (n m : ℕ) :
    IsMplexInnerProductSpace n (Fin m → Multicomplex ℝ (n + 1)) where
  inner_add_right x y z := by
    simp only [mplexInner_piFin_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  inner_smul_right x y α := by
    simp only [mplexInner_piFin_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  inner_conj_symm x y := by
    simp only [mplexInner_piFin_apply, map_sum, map_mul, totalConj_involutive]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  inner_self_nonneg x := by
    have hmem : mplexInner x x ∈ multiperplex ℝ (n + 1) := by
      rw [mem_multiperplex_real_iff]; intro k
      simp only [mplexInner_piFin_apply, map_sum, projℂ_totalConj_mul_self,
        ← Complex.ofReal_sum, Complex.ofReal_im]
    rw [mem_multiperplexNonneg_iff, nonneg_iff_forall_projPerplex_nonneg]; intro k
    have hcoe : ((projPerplex ℝ n k ⟨mplexInner x x, hmem⟩ : ℝ) : ℂ) =
        ((∑ l : Fin m, ‖projℂ n k (x l)‖ ^ 2 : ℝ) : ℂ) := by
      rw [projPerplex_real_coe]
      simp only [mplexInner_piFin_apply, map_sum, projℂ_totalConj_mul_self, Complex.ofReal_sum]
    rw [Complex.ofReal_injective hcoe]; exact Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  inner_self_eq_zero_iff x := by
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ by simp [mplexInner_piFin_apply]⟩
    funext l; apply (canonComplexEquiv n).injective; funext k
    simp only [← projℂ_apply, Pi.zero_apply, map_zero]
    have hk := congrArg (projℂ n k) hx
    simp only [mplexInner_piFin_apply, map_sum, projℂ_totalConj_mul_self, map_zero,
      ← Complex.ofReal_sum] at hk
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
      (Complex.ofReal_injective hk) l (Finset.mem_univ l)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)

/-- Standard multicomplex inner product on `Multicomplex ℝ (n + 1)` itself. -/
noncomputable instance instMplexInnerSelf (n : ℕ) :
    MplexInner n (Multicomplex ℝ (n + 1)) where
  mplexInner η ζ := totalConj ℝ (n + 1) η * ζ

/-- Explicit formula for `mplexInner` on `Multicomplex ℝ (n + 1)`. -/
theorem mplexInner_self_apply {n : ℕ} (η ζ : Multicomplex ℝ (n + 1)) :
    mplexInner η ζ = totalConj ℝ (n + 1) η * ζ := rfl

/-- `Multicomplex ℝ (n + 1)` forms a multicomplex scalar product space over itself. -/
noncomputable instance instIsMplexInnerProductSpaceSelf (n : ℕ) :
    IsMplexInnerProductSpace n (Multicomplex ℝ (n + 1)) where
  inner_add_right x y z := mul_add _ _ _
  inner_smul_right x y α := by rw [mplexInner_self_apply, mplexInner_self_apply, smul_eq_mul]; ring
  inner_conj_symm x y := by
    rw [mplexInner_self_apply, mplexInner_self_apply, map_mul, totalConj_involutive, mul_comm]
  inner_self_nonneg x := by
    have hmem : mplexInner x x ∈ multiperplex ℝ (n + 1) := by
      rw [mem_multiperplex_real_iff]; intro k
      rw [mplexInner_self_apply, projℂ_totalConj_mul_self, Complex.ofReal_im]
    rw [mem_multiperplexNonneg_iff, nonneg_iff_forall_projPerplex_nonneg]; intro k
    have hcoe : ((projPerplex ℝ n k ⟨mplexInner x x, hmem⟩ : ℝ) : ℂ) =
        ((‖projℂ n k x‖ ^ 2 : ℝ) : ℂ) := by
      rw [projPerplex_real_coe]; change projℂ n k (mplexInner x x) = _
      rw [mplexInner_self_apply, projℂ_totalConj_mul_self]
    rw [Complex.ofReal_injective hcoe]; exact sq_nonneg _
  inner_self_eq_zero_iff x := by
    refine ⟨fun hx ↦ ?_, fun h ↦ by rw [h, mplexInner_self_apply, map_zero, zero_mul]⟩
    apply (canonComplexEquiv n).injective; funext k
    simp only [← projℂ_apply, map_zero]
    have hk := congrArg (projℂ n k) hx
    rw [mplexInner_self_apply, projℂ_totalConj_mul_self, map_zero] at hk
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_injective hk))

end ConcreteInstances

section ProjectedScalarProduct

section Basic

variable {n : ℕ} {W : Type*}

/-- The `k`-th complex projection `(ψ, φ)_{\hat{k}} := P_k(ψ, φ)` of the multicomplex scalar
product. -/
noncomputable def projInner (n : ℕ) [MplexInner n W] (k : Fin (2 ^ n)) (ψ φ : W) : ℂ :=
  projℂ n k (mplexInner ψ φ)

/-- Definitional formula for `projInner`. -/
theorem projInner_def (n : ℕ) [MplexInner n W] (k : Fin (2 ^ n)) (ψ φ : W) :
    projInner n k ψ φ = projℂ n k (mplexInner ψ φ) :=
  rfl

/-- Canonical idempotent decomposition of `mplexInner ψ φ` in terms of `projInner`. -/
theorem mplexInner_eq_sum_canonIdem [MplexInner n W] (ψ φ : W) :
    mplexInner ψ φ = ∑ k : Fin (2 ^ n), projInner n k ψ φ • canonIdem ℝ n k := by
  simpa only [projInner_def] using canonIdem_repr n (mplexInner ψ φ)

end Basic

section AlgebraProps

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- Additivity of `projInner` in the second argument. -/
theorem projInner_add_right (k : Fin (2 ^ n)) (ψ φ χ : W) :
    projInner n k ψ (φ + χ) = projInner n k ψ φ + projInner n k ψ χ := by
  simp only [projInner_def, mplexInner_add_right, map_add]

/-- Additivity of `projInner` in the first argument. -/
theorem projInner_add_left (k : Fin (2 ^ n)) (ψ φ χ : W) :
    projInner n k (ψ + φ) χ = projInner n k ψ χ + projInner n k φ χ := by
  simp only [projInner_def, mplexInner_add_left, map_add]

/-- `Multicomplex ℝ (n + 1)`-homogeneity of `projInner` in the second argument via `projℂ`. -/
theorem projInner_smul_right (k : Fin (2 ^ n)) (α : Multicomplex ℝ (n + 1)) (ψ φ : W) :
    projInner n k ψ (α • φ) = projℂ n k α * projInner n k ψ φ := by
  simp only [projInner_def, mplexInner_smul_right, map_mul]

/-- `Multicomplex ℝ (n + 1)`-conjugate homogeneity of `projInner` in the first argument. -/
theorem projInner_smul_left (k : Fin (2 ^ n)) (α : Multicomplex ℝ (n + 1)) (ψ φ : W) :
    projInner n k (α • ψ) φ = star (projℂ n k α) * projInner n k ψ φ := by
  simp only [projInner_def, mplexInner_smul_left, map_mul, projℂ_totalConj]

/-- Conjugate symmetry of `projInner`. -/
theorem projInner_conj_symm (k : Fin (2 ^ n)) (ψ φ : W) :
    projInner n k ψ φ = star (projInner n k φ ψ) := by
  rw [projInner_def, projInner_def, mplexInner_conj_symm, projℂ_totalConj]

/-- Imaginary part of `projInner n k ψ ψ` vanishes. -/
@[simp] theorem projInner_self_im (k : Fin (2 ^ n)) (ψ : W) : (projInner n k ψ ψ).im = 0 :=
  (mem_multiperplex_real_iff n (mplexInner ψ ψ)).mp (mplexInner_self_mem_multiperplex ψ) k

/-- Real part of `projInner n k ψ ψ` is nonnegative. -/
theorem projInner_self_nonneg (k : Fin (2 ^ n)) (ψ : W) : 0 ≤ (projInner n k ψ ψ).re := by
  have hcoe : ((projPerplex ℝ n k ⟨mplexInner ψ ψ, mplexInner_self_mem_multiperplex ψ⟩ : ℝ) : ℂ) =
      projInner n k ψ ψ := projPerplex_real_coe n k _
  have hre := congrArg Complex.re hcoe
  simp only [Complex.ofReal_re] at hre
  rw [← hre]
  exact nonneg_iff_forall_projPerplex_nonneg.mp (mplexInner_self_nonneg ψ) k

/-- `projInner n k` vanishes at `0` on the left. -/
@[simp] theorem projInner_zero_left (k : Fin (2 ^ n)) (φ : W) : projInner n k (0 : W) φ = 0 := by
  simp [projInner_def]

/-- `projInner n k` vanishes at `0` on the right. -/
@[simp] theorem projInner_zero_right (k : Fin (2 ^ n)) (ψ : W) : projInner n k ψ (0 : W) = 0 := by
  simp [projInner_def]

end AlgebraProps

private lemma complex_smul_eq_complexToMulticomplex {n : ℕ} {W : Type*} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W] [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
    (z : ℂ) (x : W) : z • x = complexToMulticomplex n z • x :=
  (algebraMap_smul (Multicomplex ℝ (n + 1)) z x).symm

section ComplexTowerProps

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- `ℂ`-linearity of `projInner` in the second argument. -/
theorem projInner_complex_smul_right (k : Fin (2 ^ n)) (z : ℂ) (ψ φ : W) :
    projInner n k ψ (z • φ) = z * projInner n k ψ φ := by
  rw [complex_smul_eq_complexToMulticomplex (n := n), projInner_smul_right,
    projℂ_complexToMulticomplex]

/-- `ℂ`-conjugate-linearity of `projInner` in the first argument. -/
theorem projInner_complex_smul_left (k : Fin (2 ^ n)) (z : ℂ) (ψ φ : W) :
    projInner n k (z • ψ) φ = star z * projInner n k ψ φ := by
  rw [complex_smul_eq_complexToMulticomplex (n := n), projInner_smul_left,
    projℂ_complexToMulticomplex]

/-- Replacing `ψ` with its `k`-th projected ket leaves `projInner n k` unchanged. -/
@[simp]
theorem projInner_projKet_left (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (ψ φ : W) :
    projInner n k (projKet w k ψ : W) φ = projInner n k ψ φ := by
  have heq := congrArg (fun x ↦ projInner n k x φ) (canonIdem_smul_eq_canonIdem_smul_projKet w k ψ)
  simp only [projInner_smul_left, projℂ_canonIdem, ↓reduceIte, star_one, one_mul] at heq
  exact heq.symm

/-- Replacing `φ` with its `k`-th projected ket leaves `projInner n k` unchanged. -/
@[simp]
theorem projInner_projKet_right (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (ψ φ : W) :
    projInner n k ψ (projKet w k φ : W) = projInner n k ψ φ := by
  have heq := congrArg (fun x ↦ projInner n k ψ x) (canonIdem_smul_eq_canonIdem_smul_projKet w k φ)
  simp only [projInner_smul_right, projℂ_canonIdem, ↓reduceIte, one_mul] at heq
  exact heq.symm

/-- Definiteness of `projInner n k` on `W`: `projInner n k ψ ψ = 0 ↔ projKet w k ψ = 0`. -/
theorem projInner_self_eq_zero_iff (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (ψ : W) :
    projInner n k ψ ψ = 0 ↔ projKet w k ψ = 0 := by
  rw [projKet_eq_zero_iff_canonIdem_smul_eq_zero]
  constructor
  · intro h
    rw [← mplexInner_self_eq_zero_iff]
    apply (canonComplexEquiv n).injective
    funext j
    rw [← projℂ_apply, map_zero, Pi.zero_apply]
    change projInner n j (canonIdem ℝ n k • ψ) (canonIdem ℝ n k • ψ) = 0
    rw [projInner_smul_left, projInner_smul_right, projℂ_canonIdem]
    by_cases hjk : j = k
    · subst hjk
      simp [h]
    · simp [hjk]
  · intro h
    have h0 : projInner n k (canonIdem ℝ n k • ψ) (canonIdem ℝ n k • ψ) = 0 := by
      rw [h, projInner_zero_left]
    simpa [projInner_smul_left, projInner_smul_right] using h0

/-- A ket `ψ : W` lies in the null cone iff `mplexInner ψ ψ` is a zero divisor (or `0`). -/
theorem inNullCone_iff_mplexInner_self_isZeroDivisor
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (ψ : W) :
    InNullCone w ψ ↔ ∃ ζ : Multicomplex ℝ (n + 1), ζ ≠ 0 ∧ mplexInner ψ ψ * ζ = 0 := by
  rw [inNullCone_iff_exists_canonIdem_smul_eq_zero, isZeroDivisor_iff_exists_projℂ_eq_zero]
  refine exists_congr fun k ↦ ?_
  rw [← projKet_eq_zero_iff_canonIdem_smul_eq_zero, ← projInner_def,
    projInner_self_eq_zero_iff w k ψ]

/-- Decomposition of the multicomplex scalar product into projected complex scalar products
`\label{thm : hilbertSpaces : decompositionOfScalarProd}`. -/
theorem mplexInner_eq_sum_projInner (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (ψ φ : W) :
    mplexInner ψ φ =
      ∑ k : Fin (2 ^ n),
        projInner n k (projKet w k ψ : W) (projKet w k φ : W) • canonIdem ℝ n k := by
  rw [mplexInner_eq_sum_canonIdem]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [projInner_projKet_left, projInner_projKet_right]

end ComplexTowerProps

end ProjectedScalarProduct

section FiberHilbertSpace

/-- Wrapper viewing the complex subspace `complexSubspace w` with the `k`-th projected complex
inner product `(·, ·)_{\hat{k}}`. -/
@[ext, nolint unusedArguments]
structure ProjFiber {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
    [Module ℂ W] (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) where
  /-- Underlying vector in `complexSubspace w`. -/
  val : complexSubspace w

section FiberAlgebra

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W} {k : Fin (2 ^ n)}

/-- Additive commutative group structure on `ProjFiber w k`. -/
noncomputable instance instAddCommGroupProjFiber : AddCommGroup (ProjFiber w k) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul c x := ⟨c • x.val⟩
  zsmul c x := ⟨c • x.val⟩
  add_assoc x y z := by apply ProjFiber.ext; exact add_assoc x.val y.val z.val
  zero_add x := by apply ProjFiber.ext; exact zero_add x.val
  add_zero x := by apply ProjFiber.ext; exact add_zero x.val
  sub_eq_add_neg x y := by apply ProjFiber.ext; exact sub_eq_add_neg x.val y.val
  nsmul_zero x := by apply ProjFiber.ext; exact zero_smul ℕ x.val
  nsmul_succ c x := by apply ProjFiber.ext; exact succ_nsmul x.val c
  zsmul_zero' x := by apply ProjFiber.ext; exact zero_smul ℤ x.val
  zsmul_succ' c x := by apply ProjFiber.ext; exact SubNegMonoid.zsmul_succ' c x.val
  zsmul_neg' c x := by apply ProjFiber.ext; exact SubNegMonoid.zsmul_neg' c x.val
  neg_add_cancel x := by apply ProjFiber.ext; exact neg_add_cancel x.val
  add_comm x y := by apply ProjFiber.ext; exact add_comm x.val y.val

/-- `ℂ`-module structure on `ProjFiber w k`. -/
noncomputable instance instModuleComplexProjFiber : Module ℂ (ProjFiber w k) where
  smul z x := ⟨z • x.val⟩
  one_smul x := by apply ProjFiber.ext; exact one_smul ℂ x.val
  mul_smul a b x := by apply ProjFiber.ext; exact mul_smul a b x.val
  smul_zero a := by apply ProjFiber.ext; exact smul_zero a
  smul_add a x y := by apply ProjFiber.ext; exact smul_add a x.val y.val
  add_smul a b x := by apply ProjFiber.ext; exact add_smul a b x.val
  zero_smul x := by apply ProjFiber.ext; exact zero_smul ℂ x.val

@[simp] private lemma projFiber_val_add (x y : ProjFiber w k) :
    (x + y).val = x.val + y.val := rfl
@[simp] private lemma projFiber_val_smul (z : ℂ) (x : ProjFiber w k) :
    (z • x).val = z • x.val := rfl

/-- Canonical `ℂ`-linear equivalence identifying `ProjFiber w k` with `complexSubspace w`. -/
noncomputable def projFiberEquiv (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) : ProjFiber w k ≃ₗ[ℂ] complexSubspace w where
  toFun := ProjFiber.val
  invFun := ProjFiber.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `projFiberEquiv w k`. -/
@[simp]
theorem projFiberEquiv_apply (x : ProjFiber w k) : projFiberEquiv w k x = x.val := rfl

/-- Inverse evaluation of `projFiberEquiv w k`. -/
@[simp]
theorem projFiberEquiv_symm_apply (v : complexSubspace w) :
    (projFiberEquiv w k).symm v = ⟨v⟩ := rfl

end FiberAlgebra

section FiberInner

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- `InnerProductSpace.Core ℂ` structure on `ProjFiber w k` induced by `projInner n k`. -/
noncomputable instance instInnerProductSpaceCoreProjFiber
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n)) :
    InnerProductSpace.Core ℂ (ProjFiber w k) where
  inner x y := projInner n k (x.val : W) (y.val : W)
  conj_inner_symm x y := by rw [← Complex.star_def, ← projInner_conj_symm]
  re_inner_nonneg x := projInner_self_nonneg k (x.val : W)
  add_left x y z := by rw [projFiber_val_add, Submodule.coe_add, projInner_add_left]
  smul_left x y z := by
    rw [projFiber_val_smul, SetLike.val_smul, projInner_complex_smul_left, starRingEnd_apply]
  definite x hx := by
    have h0 : projKet w k (x.val : W) = 0 := (projInner_self_eq_zero_iff w k (x.val : W)).mp hx
    rw [projKet_of_mem_complexSubspace] at h0
    exact ProjFiber.ext h0

/-- Normed additive commutative group structure on `ProjFiber w k`. -/
noncomputable instance instNormedAddCommGroupProjFiber
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n)) :
    NormedAddCommGroup (ProjFiber w k) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Complex inner product space structure on `ProjFiber w k`. -/
noncomputable instance instInnerProductSpaceProjFiber
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n)) :
    InnerProductSpace ℂ (ProjFiber w k) := InnerProductSpace.ofCore _

/-- Finite-dimensionality of `ProjFiber w k` over `ℂ`. -/
instance instFiniteDimensionalProjFiber
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n)) :
    FiniteDimensional ℂ (ProjFiber w k) :=
  Module.Finite.of_basis ((complexSubspaceBasis w).map (projFiberEquiv w k).symm)

/-- Completeness of `ProjFiber w k` as a finite-dimensional complex inner product space. -/
noncomputable instance instCompleteSpaceProjFiber
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n)) :
    CompleteSpace (ProjFiber w k) := FiniteDimensional.completeSpace ℂ _

/-- Explicit evaluation of the `ℂ`-inner product on `ProjFiber w k`. -/
@[simp] theorem projFiber_inner_apply {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}
    {k : Fin (2 ^ n)} (x y : ProjFiber w k) :
    ⟪x, y⟫_ℂ = projInner n k (x.val : W) (y.val : W) := rfl

end FiberInner

end FiberHilbertSpace

section ComplexHilbertEquivalence

/-- Wrapper equipping a multicomplex scalar product space `W` (with reference basis `w`) with the
induced complex Hilbert space inner product `\label{eq : scalProd : scalProdComplexValued}`. -/
@[ext, nolint unusedArguments]
structure ComplexHilbertOfMplex {n m : ℕ} {W : Type*} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W]
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) where
  /-- Underlying ket in `W`. -/
  val : W

section ComplexHilbertAlgebra

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}

/-- Additive commutative group structure on `ComplexHilbertOfMplex w`. -/
instance instAddCommGroupComplexHilbertOfMplex : AddCommGroup (ComplexHilbertOfMplex w) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul c x := ⟨c • x.val⟩
  zsmul c x := ⟨c • x.val⟩
  add_assoc x y z := by apply ComplexHilbertOfMplex.ext; exact add_assoc x.val y.val z.val
  zero_add x := by apply ComplexHilbertOfMplex.ext; exact zero_add x.val
  add_zero x := by apply ComplexHilbertOfMplex.ext; exact add_zero x.val
  sub_eq_add_neg x y := by apply ComplexHilbertOfMplex.ext; exact sub_eq_add_neg x.val y.val
  nsmul_zero x := by apply ComplexHilbertOfMplex.ext; exact zero_smul ℕ x.val
  nsmul_succ c x := by apply ComplexHilbertOfMplex.ext; exact succ_nsmul x.val c
  zsmul_zero' x := by apply ComplexHilbertOfMplex.ext; exact zero_smul ℤ x.val
  zsmul_succ' c x := by apply ComplexHilbertOfMplex.ext; exact SubNegMonoid.zsmul_succ' c x.val
  zsmul_neg' c x := by apply ComplexHilbertOfMplex.ext; exact SubNegMonoid.zsmul_neg' c x.val
  neg_add_cancel x := by apply ComplexHilbertOfMplex.ext; exact neg_add_cancel x.val
  add_comm x y := by apply ComplexHilbertOfMplex.ext; exact add_comm x.val y.val

@[simp] private lemma complexHilbertOfMplex_val_zero : (0 : ComplexHilbertOfMplex w).val = 0 := rfl
@[simp] private lemma complexHilbertOfMplex_val_add (x y : ComplexHilbertOfMplex w) :
    (x + y).val = x.val + y.val := rfl

variable [Module ℂ W]

/-- `ℂ`-module structure on `ComplexHilbertOfMplex w`. -/
instance instModuleComplexHilbertOfMplex : Module ℂ (ComplexHilbertOfMplex w) where
  smul z x := ⟨z • x.val⟩
  one_smul x := by apply ComplexHilbertOfMplex.ext; exact one_smul ℂ x.val
  mul_smul a b x := by apply ComplexHilbertOfMplex.ext; exact mul_smul a b x.val
  smul_zero a := by apply ComplexHilbertOfMplex.ext; exact smul_zero a
  smul_add a x y := by apply ComplexHilbertOfMplex.ext; exact smul_add a x.val y.val
  add_smul a b x := by apply ComplexHilbertOfMplex.ext; exact add_smul a b x.val
  zero_smul x := by apply ComplexHilbertOfMplex.ext; exact zero_smul ℂ x.val

@[simp] private lemma complexHilbertOfMplex_val_smul (z : ℂ) (x : ComplexHilbertOfMplex w) :
    (z • x).val = z • x.val := rfl

/-- Canonical `ℂ`-linear equivalence identifying `ComplexHilbertOfMplex w` with `W`. -/
def complexHilbertOfMplexEquiv (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    ComplexHilbertOfMplex w ≃ₗ[ℂ] W where
  toFun := ComplexHilbertOfMplex.val
  invFun := ComplexHilbertOfMplex.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `complexHilbertOfMplexEquiv w`. -/
@[simp]
theorem complexHilbertOfMplexEquiv_apply (x : ComplexHilbertOfMplex w) :
    complexHilbertOfMplexEquiv w x = x.val := rfl

/-- Inverse evaluation of `complexHilbertOfMplexEquiv w`. -/
@[simp]
theorem complexHilbertOfMplexEquiv_symm_apply (ψ : W) :
    (complexHilbertOfMplexEquiv w).symm ψ = ⟨ψ⟩ := rfl

end ComplexHilbertAlgebra

section ComplexHilbertInner

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

private lemma projInner_canonIdem_projKet_eq (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (ψ φ : W) :
    projInner n k (canonIdem ℝ n k • (projKet w k ψ : W))
        (canonIdem ℝ n k • (projKet w k φ : W)) =
      projInner n k ψ φ := by
  simp only [projInner_smul_left, projInner_smul_right, projℂ_canonIdem, ↓reduceIte, star_one,
    one_mul, projInner_projKet_left, projInner_projKet_right]

/-- `InnerProductSpace.Core ℂ` structure on `ComplexHilbertOfMplex w` induced by
`∑ k, (canonIdem ℝ n k • (projKet w k ψ : W), canonIdem ℝ n k • (projKet w k φ : W))_{\hat{k}}`.
-/
noncomputable instance instInnerProductSpaceCoreComplexHilbertOfMplex
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    InnerProductSpace.Core ℂ (ComplexHilbertOfMplex w) where
  inner ψ φ := ∑ k : Fin (2 ^ n),
    projInner n k (canonIdem ℝ n k • (projKet w k ψ.val : W))
      (canonIdem ℝ n k • (projKet w k φ.val : W))
  conj_inner_symm ψ φ := by
    simp_rw [projInner_canonIdem_projKet_eq, map_sum, ← Complex.star_def, ← projInner_conj_symm]
  re_inner_nonneg ψ := by
    simp_rw [projInner_canonIdem_projKet_eq, map_sum]
    exact Finset.sum_nonneg fun k _ ↦ projInner_self_nonneg k ψ.val
  add_left ψ φ χ := by
    simp only [projInner_canonIdem_projKet_eq, complexHilbertOfMplex_val_add, projInner_add_left,
      Finset.sum_add_distrib]
  smul_left ψ φ z := by
    simp only [projInner_canonIdem_projKet_eq, complexHilbertOfMplex_val_smul,
      projInner_complex_smul_left, starRingEnd_apply, ← Finset.mul_sum]
  definite ψ hψ := by
    simp_rw [projInner_canonIdem_projKet_eq] at hψ
    have hre : ∑ k : Fin (2 ^ n), (projInner n k ψ.val ψ.val).re = 0 := by
      simpa using congrArg Complex.re hψ
    have h0 : ∀ k : Fin (2 ^ n), projKet w k ψ.val = 0 := fun k ↦ by
      have hk_re : (projInner n k ψ.val ψ.val).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ projInner_self_nonneg j ψ.val).mp hre k
          (Finset.mem_univ k)
      exact (projInner_self_eq_zero_iff w k ψ.val).mp
        (Complex.ext hk_re (projInner_self_im k ψ.val))
    apply ComplexHilbertOfMplex.ext
    rw [complexHilbertOfMplex_val_zero, ← sum_canonIdem_smul_projKet w ψ.val]
    simp [h0]

/-- Normed additive commutative group structure on `ComplexHilbertOfMplex w`. -/
noncomputable instance instNormedAddCommGroupComplexHilbertOfMplex
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    NormedAddCommGroup (ComplexHilbertOfMplex w) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Complex inner product space structure on `ComplexHilbertOfMplex w`. -/
noncomputable instance instInnerProductSpaceComplexHilbertOfMplex
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    InnerProductSpace ℂ (ComplexHilbertOfMplex w) :=
  InnerProductSpace.ofCore _

/-- Finite-dimensionality of `ComplexHilbertOfMplex w` over `ℂ`. -/
instance instFiniteDimensionalComplexHilbertOfMplex
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    FiniteDimensional ℂ (ComplexHilbertOfMplex w) :=
  let b := (directSum_idemComplexSubspace w).collectedBasis
    fun k ↦ (complexSubspaceBasis w).map (idemComplexSubspaceEquiv w k)
  Module.Finite.of_basis (b.map (complexHilbertOfMplexEquiv w).symm)

/-- Completeness of `ComplexHilbertOfMplex w` as a finite-dimensional complex inner product space.
-/
noncomputable instance instCompleteSpaceComplexHilbertOfMplex
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    CompleteSpace (ComplexHilbertOfMplex w) := FiniteDimensional.completeSpace ℂ _

/-- Definitional formula for the `ℂ`-inner product on `ComplexHilbertOfMplex w`. -/
theorem complexHilbertOfMplex_inner_def {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}
    (ψ φ : ComplexHilbertOfMplex w) :
    ⟪ψ, φ⟫_ℂ = ∑ k : Fin (2 ^ n),
      projInner n k (canonIdem ℝ n k • (projKet w k ψ.val : W))
        (canonIdem ℝ n k • (projKet w k φ.val : W)) := rfl

/-- Simplified sum formula for the `ℂ`-inner product on `ComplexHilbertOfMplex w`. -/
@[simp] theorem complexHilbertOfMplex_inner_eq_sum
    {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W} (ψ φ : ComplexHilbertOfMplex w) :
    ⟪ψ, φ⟫_ℂ = ∑ k : Fin (2 ^ n), projInner n k ψ.val φ.val := by
  rw [complexHilbertOfMplex_inner_def]; simp_rw [projInner_canonIdem_projKet_eq]

end ComplexHilbertInner

section ConverseHilbertToMplex

variable {n m : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [Module (Multicomplex ℝ (n + 1)) W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]

/-- Multicomplex scalar product on `W` induced from a complex Hilbert space inner product via
`∑ k, ⟪projKet w k ψ, projKet w k φ⟫_ℂ • canonIdem ℝ n k`. -/
noncomputable def inducedMplexInner (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (ψ φ : W) : Multicomplex ℝ (n + 1) :=
  ∑ k : Fin (2 ^ n), ⟪(projKet w k ψ : W), (projKet w k φ : W)⟫_ℂ • canonIdem ℝ n k

/-- Explicit formula for `inducedMplexInner`. -/
theorem inducedMplexInner_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (ψ φ : W) :
    inducedMplexInner w ψ φ =
      ∑ k : Fin (2 ^ n), ⟪(projKet w k ψ : W), (projKet w k φ : W)⟫_ℂ • canonIdem ℝ n k := rfl

private lemma projℂ_inducedMplexInner (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (ψ φ : W) :
    projℂ n j (inducedMplexInner w ψ φ) = ⟪(projKet w j ψ : W), (projKet w j φ : W)⟫_ℂ := by
  classical
  rw [inducedMplexInner_apply, map_sum]
  simp only [map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Converse Hilbert space equivalence: any complex inner product on a free finite-rank
`Multicomplex ℝ (n + 1)`-module induces a multicomplex scalar product via `inducedMplexInner`. -/
theorem isMplexInnerProductSpace_inducedMplexInner
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    let _inst : MplexInner n W := ⟨inducedMplexInner w⟩
    IsMplexInnerProductSpace n W := by
  intro _inst
  refine
    { inner_add_right := fun x y z ↦ ?_, inner_smul_right := fun x y α ↦ ?_,
      inner_conj_symm := fun x y ↦ ?_, inner_self_nonneg := fun x ↦ ?_,
      inner_self_eq_zero_iff := fun x ↦ ?_ }
  · apply (canonComplexEquiv n).injective; funext j
    rw [← projℂ_apply, ← projℂ_apply, map_add]
    change projℂ n j (inducedMplexInner w x (y + z)) =
      projℂ n j (inducedMplexInner w x y) + projℂ n j (inducedMplexInner w x z)
    rw [projℂ_inducedMplexInner, projℂ_inducedMplexInner, projℂ_inducedMplexInner, map_add,
      Submodule.coe_add, inner_add_right]
  · apply (canonComplexEquiv n).injective; funext j
    rw [← projℂ_apply, ← projℂ_apply, map_mul]
    change projℂ n j (inducedMplexInner w x (α • y)) =
      projℂ n j α * projℂ n j (inducedMplexInner w x y)
    rw [projℂ_inducedMplexInner, projℂ_inducedMplexInner, projKet_smul, SetLike.val_smul,
      inner_smul_right]
  · apply (canonComplexEquiv n).injective; funext j
    rw [← projℂ_apply, ← projℂ_apply, projℂ_totalConj]
    change projℂ n j (inducedMplexInner w x y) = star (projℂ n j (inducedMplexInner w y x))
    rw [projℂ_inducedMplexInner, projℂ_inducedMplexInner, Complex.star_def, inner_conj_symm]
  · have hmem : mplexInner x x ∈ multiperplex ℝ (n + 1) := by
      rw [mem_multiperplex_real_iff]; intro k
      change (projℂ n k (inducedMplexInner w x x)).im = 0
      rw [projℂ_inducedMplexInner, ← Complex.conj_eq_iff_im, inner_conj_symm]
    rw [mem_multiperplexNonneg_iff, nonneg_iff_forall_projPerplex_nonneg]; intro k
    have hcoe : ((projPerplex ℝ n k ⟨mplexInner x x, hmem⟩ : ℝ) : ℂ) =
        ((‖(projKet w k x : W)‖ ^ 2 : ℝ) : ℂ) := by
      rw [projPerplex_real_coe]; change projℂ n k (inducedMplexInner w x x) = _
      rw [projℂ_inducedMplexInner, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Complex.ofReal_injective hcoe]; exact sq_nonneg _
  · constructor
    · intro hx; rw [← sum_canonIdem_smul_projKet w x]
      have h0 : ∀ k : Fin (2 ^ n), (projKet w k x : W) = 0 := fun k ↦ by
        have hk := congrArg (projℂ n k) hx
        change projℂ n k (inducedMplexInner w x x) = projℂ n k 0 at hk
        rw [projℂ_inducedMplexInner, map_zero, inner_self_eq_zero] at hk; exact hk
      simp [h0]
    · rintro rfl; change inducedMplexInner w 0 0 = 0; simp [inducedMplexInner_apply]

end ConverseHilbertToMplex

end ComplexHilbertEquivalence

section RieszAndNormalization

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- Multicomplex Riesz representation theorem `\label{thm : scalarProd : Riesz}`: every
`Multicomplex ℝ (n + 1)`-linear functional on `W` is uniquely represented by pairing with a ket
`ψ : W`. -/
theorem mplex_riesz_representation (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (f : W →ₗ[Multicomplex ℝ (n + 1)] Multicomplex ℝ (n + 1)) :
    ∃! ψ : W, ∀ φ : W, f φ = mplexInner ψ φ := by
  let fk (k : Fin (2 ^ n)) : ProjFiber w k →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ projℂ n k (f (x.val : W))
      map_add' := fun x y ↦ by simp only [projFiber_val_add, Submodule.coe_add, map_add]
      map_smul' := fun z x ↦ by
        rw [projFiber_val_smul, SetLike.val_smul, complex_smul_eq_complexToMulticomplex (n := n),
          f.map_smul, smul_eq_mul, map_mul, projℂ_complexToMulticomplex, RingHom.id_apply,
          smul_eq_mul] }
  let ψk (k : Fin (2 ^ n)) : ProjFiber w k :=
    (InnerProductSpace.toDual ℂ (ProjFiber w k)).symm (fk k).toContinuousLinearMap
  let ψ : W := ∑ k : Fin (2 ^ n), canonIdem ℝ n k • ((ψk k).val : W)
  have hproj_ψ : ∀ k : Fin (2 ^ n), projKet w k ψ = (ψk k).val := fun k ↦ by
    classical
    simp only [ψ, map_sum, projKet_canonIdem_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrepr : ∀ φ : W, f φ = mplexInner ψ φ := by
    intro φ
    have hfk : ∀ k : Fin (2 ^ n),
        projInner n k (projKet w k ψ : W) (projKet w k φ : W) = projℂ n k (f φ) := fun k ↦ by
      rw [hproj_ψ k]
      change ⟪ψk k, (projFiberEquiv w k).symm (projKet w k φ)⟫_ℂ = projℂ n k (f φ)
      rw [InnerProductSpace.toDual_symm_apply]
      change projℂ n k (f (projKet w k φ : W)) = projℂ n k (f φ)
      have hp := congrArg (projℂ n k) (show canonIdem ℝ n k • f (projKet w k φ : W) =
          canonIdem ℝ n k • f φ by
        rw [← f.map_smul, ← f.map_smul, ← canonIdem_smul_eq_canonIdem_smul_projKet w k φ])
      simpa only [smul_eq_mul, map_mul, projℂ_canonIdem, ↓reduceIte, one_mul] using hp
    rw [mplexInner_eq_sum_projInner w ψ φ]; simp_rw [hfk]; exact canonIdem_repr n (f φ)
  refine ⟨ψ, hrepr, fun ψ' hψ' ↦ sub_eq_zero.mp ((mplexInner_self_eq_zero_iff (ψ' - ψ)).mp ?_)⟩
  rw [mplexInner_sub_left, ← hψ' (ψ' - ψ), hrepr (ψ' - ψ), sub_self]

/-- Normalization of kets outside the null cone: if `¬ InNullCone w ψ`, there exists a unit
`α : Multicomplex ℝ (n + 1)` such that `mplexInner (α • ψ) (α • ψ) = 1`. -/
theorem exists_normalized_of_not_inNullCone
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) {ψ : W} (hψ : ¬ InNullCone w ψ) :
    ∃ α : Multicomplex ℝ (n + 1), IsUnit α ∧ mplexInner (α • ψ) (α • ψ) = 1 := by
  have hproj_ne : ∀ k : Fin (2 ^ n), projInner n k ψ ψ ≠ 0 :=
    fun k hk ↦ hψ ⟨k, (projInner_self_eq_zero_iff w k ψ).mp hk⟩
  let a : Fin (2 ^ n) → ℝ := fun k ↦ (projInner n k ψ ψ).re
  have ha_pos : ∀ k : Fin (2 ^ n), 0 < a k := fun k ↦
    lt_of_le_of_ne (projInner_self_nonneg k ψ)
      (Ne.symm fun h0 ↦ hproj_ne k (Complex.ext h0 (projInner_self_im k ψ)))
  let α : Multicomplex ℝ (n + 1) := ∑ k : Fin (2 ^ n), (Real.sqrt (a k))⁻¹ • canonIdem ℝ n k
  have hproj_α : ∀ k : Fin (2 ^ n), projℂ n k α = ((Real.sqrt (a k))⁻¹ : ℝ) := fun k ↦ by
    classical
    simp only [α, ← coe_smul, map_sum, map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine ⟨α, (isUnit_iff_forall_projℂ_ne_zero n α).mpr fun k ↦ ?_, ?_⟩
  · rw [hproj_α k]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (ha_pos k)))
  · apply (canonComplexEquiv n).injective; funext k
    rw [← projℂ_apply, ← projℂ_apply, map_one]
    change projInner n k (α • ψ) (α • ψ) = 1
    rw [projInner_smul_left, projInner_smul_right, hproj_α k]
    have hself : projInner n k ψ ψ = (a k : ℂ) := Complex.ext rfl (projInner_self_im k ψ)
    rw [hself, Complex.star_def, Complex.conj_ofReal]
    have hne : Real.sqrt (a k) ≠ 0 := Real.sqrt_ne_zero'.mpr (ha_pos k)
    norm_cast; field_simp [hne]; rw [Real.sq_sqrt (le_of_lt (ha_pos k))]

end RieszAndNormalization

section ProjOpVFiberDef

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]

/-- Transfer of the `k`-th projected operator `projOpV w k A` to the fiber Hilbert space
`ProjFiber w k`. -/
noncomputable def projOpVFiber (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    ProjFiber w k →ₗ[ℂ] ProjFiber w k :=
  ((projFiberEquiv w k).symm.toLinearMap.comp (projOpV w k A)).comp (projFiberEquiv w k).toLinearMap

/-- Evaluation of `projOpVFiber w k A` on `x : ProjFiber w k`. -/
@[simp] theorem projOpVFiber_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (x : ProjFiber w k) :
    (projOpVFiber w k A x).val = projOpV w k A x.val := rfl

end ProjOpVFiberDef

section AdjointAndOuterProd

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- Adjoint `A^*` of a `Multicomplex ℝ (n + 1)`-linear operator `A : W →ₗ[M_n] W`, constructed
componentwise from the Hilbert-space adjoints of `projOpVFiber w k A`. -/
noncomputable def mplexAdjoint (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) : W →ₗ[Multicomplex ℝ (n + 1)] W :=
  (projOpVAlgEquiv w).symm fun k ↦
    ((projFiberEquiv w k).toLinearMap.comp (LinearMap.adjoint (projOpVFiber w k A))).comp
      (projFiberEquiv w k).symm.toLinearMap

/-- Compatibility of `projOpVFiber` with `mplexAdjoint`: `[P_k(A)]^* = P_k(A^*)`. -/
@[simp] theorem projOpVFiber_mplexAdjoint (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projOpVFiber w k (mplexAdjoint w A) = LinearMap.adjoint (projOpVFiber w k A) := by
  ext x
  have hF : projOpVAlgEquiv w (mplexAdjoint w A) = fun j ↦
      ((projFiberEquiv w j).toLinearMap.comp (LinearMap.adjoint (projOpVFiber w j A))).comp
        (projFiberEquiv w j).symm.toLinearMap := (projOpVAlgEquiv w).apply_symm_apply _
  have hV := congrArg (fun F ↦ F k x.val) hF
  rw [projOpVAlgEquiv_apply] at hV
  simpa [projOpVFiber_apply] using hV

/-- Fundamental adjoint identity `(ψ, A φ) = (A^* ψ, φ)`. -/
theorem mplexInner_adjoint_right (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (ψ φ : W) :
    mplexInner ψ (A φ) = mplexInner (mplexAdjoint w A ψ) φ := by
  apply (canonComplexEquiv n).injective; funext k
  rw [← projℂ_apply, ← projℂ_apply]
  change projInner n k ψ (A φ) = projInner n k (mplexAdjoint w A ψ) φ
  conv_lhs => rw [← projInner_projKet_left w k ψ (A φ), ← projInner_projKet_right w k _ (A φ)]
  conv_rhs =>
    rw [← projInner_projKet_left w k (mplexAdjoint w A ψ) φ, ← projInner_projKet_right w k _ φ]
  have h1 : projKet w k (A φ) =
      (projOpVFiber w k A ((projFiberEquiv w k).symm (projKet w k φ))).val := by
    rw [projOpVFiber_apply, projFiberEquiv_symm_apply, ← projOp_apply_eq_projOpV_projKet,
      projOp_apply]
  have h2 : projKet w k (mplexAdjoint w A ψ) =
      (projOpVFiber w k (mplexAdjoint w A) ((projFiberEquiv w k).symm (projKet w k ψ))).val := by
    rw [projOpVFiber_apply, projFiberEquiv_symm_apply, ← projOp_apply_eq_projOpV_projKet,
      projOp_apply]
  rw [h1, h2, projOpVFiber_mplexAdjoint]
  exact (LinearMap.adjoint_inner_left (projOpVFiber w k A)
    ((projFiberEquiv w k).symm (projKet w k φ)) ((projFiberEquiv w k).symm (projKet w k ψ))).symm

/-- Uniqueness of the multicomplex adjoint operator. -/
theorem mplexAdjoint_unique (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    {A B : W →ₗ[Multicomplex ℝ (n + 1)] W}
    (h : ∀ ψ φ : W, mplexInner ψ (A φ) = mplexInner (B ψ) φ) : B = mplexAdjoint w A := by
  ext ψ
  have hdiff : mplexInner (B ψ - mplexAdjoint w A ψ) (B ψ - mplexAdjoint w A ψ) = 0 := by
    rw [mplexInner_sub_left, ← h ψ _, mplexInner_adjoint_right, sub_self]
  exact sub_eq_zero.mp ((mplexInner_self_eq_zero_iff _).mp hdiff)

/-- Applying `mplexAdjoint w` twice returns the original operator. -/
@[simp] theorem mplexAdjoint_adjoint (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) : mplexAdjoint w (mplexAdjoint w A) = A := by
  symm; refine mplexAdjoint_unique w fun ψ φ ↦ ?_
  rw [mplexInner_conj_symm, ← mplexInner_adjoint_right, ← mplexInner_conj_symm]

/-- `mplexAdjoint w` preserves addition of operators. -/
@[simp] theorem mplexAdjoint_add (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    mplexAdjoint w (A + B) = mplexAdjoint w A + mplexAdjoint w B := by
  symm; refine mplexAdjoint_unique w fun ψ φ ↦ ?_
  simp only [LinearMap.add_apply, mplexInner_add_right, mplexInner_add_left,
    mplexInner_adjoint_right w]

/-- `mplexAdjoint w` reverses operator composition. -/
@[simp] theorem mplexAdjoint_comp (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    mplexAdjoint w (A.comp B) = (mplexAdjoint w B).comp (mplexAdjoint w A) := by
  symm; refine mplexAdjoint_unique w fun ψ φ ↦ ?_
  simp only [LinearMap.comp_apply, mplexInner_adjoint_right w]

/-- `mplexAdjoint w` fixes the identity operator. -/
@[simp] theorem mplexAdjoint_id (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    mplexAdjoint w LinearMap.id = LinearMap.id := by
  symm; exact mplexAdjoint_unique w fun _ _ ↦ rfl

end AdjointAndOuterProd

section OuterProdAndONB

/-- Outer product operator `|φ⟩⟨ψ|` sending `χ ↦ mplexInner ψ χ • φ`. -/
noncomputable def outerProd (n : ℕ) {W : Type*} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W] [MplexInner n W] [IsMplexInnerProductSpace n W]
    (φ ψ : W) : W →ₗ[Multicomplex ℝ (n + 1)] W where
  toFun χ := mplexInner ψ χ • φ
  map_add' χ₁ χ₂ := by rw [mplexInner_add_right, add_smul]
  map_smul' α χ := by rw [mplexInner_smul_right, RingHom.id_apply, smul_smul]

/-- Evaluation of `outerProd n φ ψ`. -/
@[simp] theorem outerProd_apply (n : ℕ) {W : Type*} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W] [MplexInner n W] [IsMplexInnerProductSpace n W]
    (φ ψ χ : W) : outerProd n φ ψ χ = mplexInner ψ χ • φ := rfl

/-- An indexed family `u : Fin m → W` is a multicomplex orthonormal basis if it is orthonormal
with respect to `mplexInner` and spans `W` over `Multicomplex ℝ (n + 1)`. -/
def IsMplexOrthonormalBasis (n : ℕ) (W : Type*) {m : ℕ} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W] [MplexInner n W] (u : Fin m → W) : Prop :=
  (∀ l p : Fin m, mplexInner (u l) (u p) = if l = p then 1 else 0) ∧
    Submodule.span (Multicomplex ℝ (n + 1)) (Set.range u) = ⊤

section ONBAPI

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- Bundle a multicomplex orthonormal basis `u : Fin m → W` as a `Module.Basis`. -/
@[nolint defsWithUnderscore]
noncomputable def isMplexOrthonormalBasis_toBasis {u : Fin m → W}
    (hu : IsMplexOrthonormalBasis n W u) : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W :=
  Module.Basis.mk (v := u)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc p
      have h0 := congrArg (mplexInner (u p)) hc
      rw [mplexInner_zero_right, mplexInner_sum_right] at h0
      have hsum : ∑ l : Fin m, mplexInner (u p) (c l • u l) = c p := by
        classical
        have hterm : ∀ l : Fin m, mplexInner (u p) (c l • u l) = if p = l then c p else 0 := by
          intro l; rw [mplexInner_smul_right, hu.1 p l]
          split_ifs with hpl
          · subst hpl; exact mul_one _
          · exact mul_zero _
        simp_rw [hterm]; simp
      rw [hsum] at h0; exact h0)
    (le_of_eq hu.2.symm)

/-- Evaluation of `isMplexOrthonormalBasis_toBasis hu`. -/
@[simp] theorem isMplexOrthonormalBasis_toBasis_apply {u : Fin m → W}
    (hu : IsMplexOrthonormalBasis n W u) (l : Fin m) :
    isMplexOrthonormalBasis_toBasis hu l = u l := by
  rw [isMplexOrthonormalBasis_toBasis, Module.Basis.mk_apply]

/-- Resolution of the identity `∑ l, |u_l⟩⟨u_l| = id` for any multicomplex orthonormal basis. -/
theorem sum_outerProd_eq_id {u : Fin m → W} (hu : IsMplexOrthonormalBasis n W u) :
    ∑ l : Fin m, outerProd n (u l) (u l) = LinearMap.id := by
  apply (isMplexOrthonormalBasis_toBasis hu).ext; intro p; classical
  simp only [isMplexOrthonormalBasis_toBasis_apply, LinearMap.sum_apply, outerProd_apply,
    LinearMap.id_apply, hu.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

end ONBAPI

end OuterProdAndONB

section SelfAdjointAndSpectral

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]
  [MplexInner n W] [IsMplexInnerProductSpace n W]

/-- A multicomplex linear operator `A` is self-adjoint (with respect to `w`) if
`mplexAdjoint w A = A`. -/
def IsMplexSelfAdjoint (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) : Prop :=
  mplexAdjoint w A = A

/-- Self-adjointness is equivalent to `(ψ, A φ) = (A ψ, φ)` for all `ψ φ : W`. -/
theorem isMplexSelfAdjoint_iff_inner (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    IsMplexSelfAdjoint w A ↔ ∀ ψ φ : W, mplexInner ψ (A φ) = mplexInner (A ψ) φ :=
  ⟨fun hA ψ φ ↦ by rw [mplexInner_adjoint_right w A ψ φ, hA],
    fun h ↦ (mplexAdjoint_unique w h).symm⟩

/-- Self-adjointness holds iff every fiber projection `projOpVFiber w k A` is symmetric on
`ProjFiber w k`. -/
theorem isMplexSelfAdjoint_iff_forall_projOpVFiber
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    IsMplexSelfAdjoint w A ↔ ∀ k : Fin (2 ^ n), (projOpVFiber w k A).IsSymmetric := by
  rw [IsMplexSelfAdjoint]
  refine ⟨fun hA k ↦ ?_, fun hsym ↦ ?_⟩
  · rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
      ← projOpVFiber_mplexAdjoint, hA]
  · apply (projOpVAlgEquiv w).injective; funext k
    have hfib : projOpVFiber w k (mplexAdjoint w A) = projOpVFiber w k A := by
      rw [projOpVFiber_mplexAdjoint, (hsym k).adjoint_eq]
    ext1 v
    have hv := congrArg ProjFiber.val (DFunLike.congr_fun hfib ((projFiberEquiv w k).symm v))
    rw [projOpVFiber_apply, projOpVFiber_apply, projFiberEquiv_symm_apply] at hv; exact hv

/-- Every eigenvalue of a self-adjoint operator associated with an eigenket outside the null cone
lies in the multiperplex subalgebra `multiperplex ℝ (n + 1)`. -/
theorem eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint
    {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}
    {A : W →ₗ[Multicomplex ℝ (n + 1)] W} {μ : Multicomplex ℝ (n + 1)} {ψ : W}
    (hA : IsMplexSelfAdjoint w A) (heig : IsMulticomplexEigenpair w A μ ψ) :
    μ ∈ multiperplex ℝ (n + 1) := by
  rw [mem_multiperplex_real_iff]; intro k
  have hsym := (isMplexSelfAdjoint_iff_forall_projOpVFiber w A).mp hA k
  have hveig : Module.End.HasEigenvector (projOpVFiber w k A) (projℂ n k μ)
      ((projFiberEquiv w k).symm (projKet w k ψ)) := by
    refine ⟨?_, fun h0 ↦
      projKet_ne_zero_of_isMulticomplexEigenpair heig k (congrArg ProjFiber.val h0)⟩
    rw [Module.End.mem_eigenspace_iff]
    exact ProjFiber.ext (by rw [projOpVFiber_apply, projFiberEquiv_symm_apply, projFiber_val_smul,
      projOpV_apply_of_isMulticomplexEigenpair heig k])
  exact Complex.conj_eq_iff_im.mp (hsym.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector hveig))

/-- Two eigenkets of a multicomplex self-adjoint operator are orthogonal whenever the difference
of their eigenvalues is a unit (not in the null cone). -/
theorem mplexInner_eq_zero_of_isMplexSelfAdjoint_eigenpair
    {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}
    {A : W →ₗ[Multicomplex ℝ (n + 1)] W} {μ₁ μ₂ : Multicomplex ℝ (n + 1)} {ψ₁ ψ₂ : W}
    (hA : IsMplexSelfAdjoint w A) (heig₁ : IsMulticomplexEigenpair w A μ₁ ψ₁)
    (heig₂ : IsMulticomplexEigenpair w A μ₂ ψ₂) (hunit : IsUnit (μ₂ - μ₁)) :
    mplexInner ψ₁ ψ₂ = 0 := by
  have hμ₁ : μ₁ ∈ multiperplex ℝ (n + 1) :=
    eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint hA heig₁
  have hcomm : (μ₂ - μ₁) * mplexInner ψ₁ ψ₂ = 0 := by
    calc (μ₂ - μ₁) * mplexInner ψ₁ ψ₂
        = μ₂ * mplexInner ψ₁ ψ₂ - totalConj ℝ (n + 1) μ₁ * mplexInner ψ₁ ψ₂ := by
          rw [totalConj_of_mem_multiperplex hμ₁, sub_mul]
      _ = mplexInner ψ₁ (μ₂ • ψ₂) - mplexInner (μ₁ • ψ₁) ψ₂ := by
          rw [mplexInner_smul_right, mplexInner_smul_left]
      _ = mplexInner ψ₁ (A ψ₂) - mplexInner (A ψ₁) ψ₂ := by rw [heig₁.2, heig₂.2]
      _ = 0 := by rw [(isMplexSelfAdjoint_iff_inner w A).mp hA ψ₁ ψ₂, sub_self]
  exact hunit.mul_right_eq_zero.mp hcomm

/-- Multicomplex spectral decomposition theorem: every multicomplex self-adjoint operator `A` on
a finite-rank free multicomplex Hilbert space admits a multicomplex orthonormal eigenbasis `{u_l}`
with multiperplex eigenvalues `μ_l ∈ multiperplex ℝ (n + 1)` such that
`A = ∑ l, μ_l • |u_l⟩⟨u_l|`. -/
theorem spectral_decomposition (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    {A : W →ₗ[Multicomplex ℝ (n + 1)] W} (hA : IsMplexSelfAdjoint w A) :
    ∃ (u : Fin m → W) (μ : Fin m → Multicomplex ℝ (n + 1)),
      IsMplexOrthonormalBasis n W u ∧
        (∀ l : Fin m, IsMulticomplexEigenpair w A (μ l) (u l)) ∧
        (∀ l : Fin m, μ l ∈ multiperplex ℝ (n + 1)) ∧
        A = ∑ l : Fin m, μ l • outerProd n (u l) (u l) := by
  have hsym := (isMplexSelfAdjoint_iff_forall_projOpVFiber w A).mp hA
  have hdim : ∀ k : Fin (2 ^ n), Module.finrank ℂ (ProjFiber w k) = m := fun k ↦ by
    rw [(projFiberEquiv w k).finrank_eq, finrank_complexSubspace w]
  let bk (k : Fin (2 ^ n)) := (hsym k).eigenvectorBasis (hdim k)
  let lamk (k : Fin (2 ^ n)) := (hsym k).eigenvalues (hdim k)
  let u (l : Fin m) : W := ∑ k : Fin (2 ^ n), canonIdem ℝ n k • ((bk k l).val : W)
  let μ (l : Fin m) : Multicomplex ℝ (n + 1) := ∑ k : Fin (2 ^ n), (lamk k l : ℝ) • canonIdem ℝ n k
  have hproj_u : ∀ (k : Fin (2 ^ n)) (l : Fin m), projKet w k (u l) = (bk k l).val := fun k l ↦ by
    classical
    simp only [u, map_sum, projKet_canonIdem_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hproj_μ : ∀ (k : Fin (2 ^ n)) (l : Fin m), projℂ n k (μ l) = (lamk k l : ℂ) := fun k l ↦ by
    classical
    simp only [μ, ← coe_smul, map_sum, map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have honb : IsMplexOrthonormalBasis n W u := by
    refine ⟨fun l p ↦ ?_, ?_⟩
    · rw [mplexInner_eq_sum_projInner w (u l) (u p)]
      have hterm : ∀ k : Fin (2 ^ n),
          projInner n k (projKet w k (u l) : W) (projKet w k (u p) : W) =
            if l = p then 1 else 0 := fun k ↦ by
        rw [hproj_u k l, hproj_u k p]
        exact orthonormal_iff_ite.mp (bk k).orthonormal l p
      simp_rw [hterm]; by_cases hlp : l = p <;> simp [hlp]
    · rw [Submodule.eq_top_iff']; intro ψ
      have hrec : ∑ l : Fin m, mplexInner (u l) ψ • u l = ψ := by
        conv_rhs => rw [← sum_canonIdem_smul_projKet w ψ]
        have hstep : ∀ l : Fin m, mplexInner (u l) ψ • u l =
            ∑ k : Fin (2 ^ n), canonIdem ℝ n k • (projInner n k (u l) ψ • ((bk k l).val : W)) := by
          intro l
          have hmul (k : Fin (2 ^ n)) :
              mplexInner (u l) ψ • (canonIdem ℝ n k • ((bk k l).val : W)) =
                canonIdem ℝ n k • (projInner n k (u l) ψ • ((bk k l).val : W)) := by
            rw [smul_smul, mul_canonIdem_eq_projℂ_smul, ← projInner_def, smul_assoc,
              complex_smul_eq_complexToMulticomplex (n := n),
              complex_smul_eq_complexToMulticomplex (n := n), smul_smul, smul_smul, mul_comm]
          change mplexInner (u l) ψ •
              (∑ k : Fin (2 ^ n), canonIdem ℝ n k • ((bk k l).val : W)) = _
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hmul k
        simp_rw [hstep]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.smul_sum]; congr 1
        have hfiber : (projFiberEquiv w k).symm (projKet w k ψ) =
            ∑ l : Fin m, projInner n k (u l) ψ • bk k l := by
          conv_lhs => rw [← (bk k).sum_repr' ((projFiberEquiv w k).symm (projKet w k ψ))]
          refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
          change projInner n k ((bk k l).val : W) (projKet w k ψ : W) = projInner n k (u l) ψ
          rw [← hproj_u k l, projInner_projKet_left, projInner_projKet_right]
        have hval := congrArg
          (fun x : ProjFiber w k ↦ ((projFiberEquiv w k x : complexSubspace w) : W)) hfiber
        simpa only [LinearEquiv.apply_symm_apply, map_sum, map_smul, Submodule.coe_sum,
          SetLike.val_smul, projFiberEquiv_apply] using hval.symm
      rw [← hrec]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have heig : ∀ l : Fin m, IsMulticomplexEigenpair w A (μ l) (u l) := fun l ↦ by
    rw [isMulticomplexEigenpair_iff]; intro k
    refine ⟨fun h0 ↦ (bk k).toBasis.ne_zero l (ProjFiber.ext (hproj_u k l ▸ h0)), ?_⟩
    rw [hproj_u k l, hproj_μ k l]
    have hval := congrArg ProjFiber.val ((hsym k).apply_eigenvectorBasis (hdim k) l)
    rw [projOpVFiber_apply, projFiber_val_smul] at hval; exact hval
  refine ⟨u, μ, honb, heig,
    fun l ↦ eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint hA (heig l), ?_⟩
  apply (isMplexOrthonormalBasis_toBasis honb).ext; intro p; classical
  simp only [isMplexOrthonormalBasis_toBasis_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    outerProd_apply, honb.1, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (heig p).2]

end SelfAdjointAndSpectral

section Witness

/-- Concrete non-degenerate bicomplex rank-2 witness on `W = (Fin 2 → Multicomplex ℝ 2)`,
exercising `instIsMplexInnerProductSpacePiFin`, `inNullCone_iff_mplexInner_self_isZeroDivisor`,
Riesz representation, normalization outside the null cone, a non-diagonal self-adjoint operator
with off-diagonal entry `unit ℝ 2 0`, eigenpair orthogonality, and `spectral_decomposition`. -/
theorem bicomplex_hilbert_witness :
    let W := Fin 2 → Multicomplex ℝ 2
    let w₀ : Module.Basis (Fin 2) (Multicomplex ℝ 2) W := Pi.basisFun (Multicomplex ℝ 2) (Fin 2)
    let u₀ : Multicomplex ℝ 2 := unit ℝ 2 0
    let u₁ : Multicomplex ℝ 2 := unit ℝ 2 1
    let ψ₀ : W := fun i ↦ if i = 0 then 1 + u₀ else u₁
    let ψ_nc : W := fun i ↦ if i = 0 then canonIdem ℝ 1 0 else 0
    let f : W →ₗ[Multicomplex ℝ 2] Multicomplex ℝ 2 :=
      { toFun := fun φ ↦ (1 + u₀) * φ 0 + u₁ * φ 1
        map_add' := fun φ₁ φ₂ ↦ by dsimp only [W]; simp only [Pi.add_apply]; ring
        map_smul' := fun α φ ↦ by
          dsimp only [W]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let M_herm : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2) :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then u₀ else if i = 1 ∧ j = 0 then -u₀ else 0
    let A : W →ₗ[Multicomplex ℝ 2] W := (op_toMatrix_equiv w₀).symm M_herm
    let v₁ : W := fun i ↦ if i = 0 then 1 else -u₀
    let v₂ : W := fun i ↦ if i = 0 then 1 else u₀
    mplexInner ψ₀ ψ₀ = 3 ∧ ¬ InNullCone w₀ ψ₀ ∧
      (ψ_nc ≠ 0 ∧ InNullCone w₀ ψ_nc ∧
        ∃ ζ : Multicomplex ℝ 2, ζ ≠ 0 ∧ mplexInner ψ_nc ψ_nc * ζ = 0) ∧
      (∃ α : Multicomplex ℝ 2, IsUnit α ∧ mplexInner (α • ψ₀) (α • ψ₀) = 1) ∧
      (∃! χ : W, ∀ φ : W, f φ = mplexInner χ φ) ∧
      (IsMplexSelfAdjoint w₀ A ∧ A (w₀ 0) 1 ≠ 0) ∧
      (IsMulticomplexEigenpair w₀ A 1 v₁ ∧ IsMulticomplexEigenpair w₀ A (-1) v₂ ∧
        mplexInner v₁ v₂ = 0) ∧
      (∃ (u : Fin 2 → W) (μ : Fin 2 → Multicomplex ℝ 2),
        IsMplexOrthonormalBasis 1 W u ∧
          (∀ l : Fin 2, IsMulticomplexEigenpair w₀ A (μ l) (u l)) ∧
          (∀ l : Fin 2, μ l ∈ multiperplex ℝ 2) ∧
          A = ∑ l : Fin 2, μ l • outerProd 1 (u l) (u l)) := by
  intro W w₀ u₀ u₁ ψ₀ ψ_nc f M_herm A v₁ v₂
  have hu0_sq : u₀ * u₀ = -1 := unit_mul_unit 2 0
  have hu1_sq : u₁ * u₁ = -1 := unit_mul_unit 2 1
  have hconj0 : totalConj ℝ 2 u₀ = -u₀ := totalConj_unit 2 0
  have hconj1 : totalConj ℝ 2 u₁ = -u₁ := totalConj_unit 2 1
  have hnnc_of_unit : ∀ ψ : W, IsUnit (mplexInner ψ ψ) → ¬ InNullCone w₀ ψ := by
    intro ψ hunit hnc
    rcases (inNullCone_iff_mplexInner_self_isZeroDivisor w₀ ψ).mp hnc with ⟨ζ, hζ0, hmul⟩
    exact hζ0 (hunit.mul_right_eq_zero.mp hmul)
  have hψ₀_inner : mplexInner ψ₀ ψ₀ = 3 := by
    rw [mplexInner_piFin_apply, Fin.sum_univ_two]
    simp only [ψ₀, ↓reduceIte, Fin.isValue, one_ne_zero, map_add, map_one, hconj0, hconj1]
    calc (1 + -u₀) * (1 + u₀) + -u₁ * u₁ = 1 - u₀ * u₀ - u₁ * u₁ := by ring
      _ = 3 := by rw [hu0_sq, hu1_sq]; norm_num
  have hunit_of_nat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : Multicomplex ℝ 2) := fun k hk ↦ by
    simpa only [map_natCast] using
      (Ne.isUnit (Nat.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)).map (algebraMap ℝ (Multicomplex ℝ 2))
  have hψ₀_nnc : ¬ InNullCone w₀ ψ₀ := by
    refine hnnc_of_unit ψ₀ ?_
    rw [hψ₀_inner]; exact hunit_of_nat 3 (by norm_num)
  have hψ_nc_ne : ψ_nc ≠ 0 := by
    intro h0
    have h00 : ψ_nc 0 = 0 := congrFun h0 0
    exact canonIdem_ne_zero (R := ℝ) 1 0 (by simpa [ψ_nc] using h00)
  have hψ_nc_zd : ∃ ζ : Multicomplex ℝ 2, ζ ≠ 0 ∧ mplexInner ψ_nc ψ_nc * ζ = 0 := by
    refine ⟨canonIdem ℝ 1 1, canonIdem_ne_zero (R := ℝ) 1 1, ?_⟩
    rw [mplexInner_piFin_apply, Fin.sum_univ_two]
    simp only [ψ_nc, ↓reduceIte, Fin.isValue, one_ne_zero, totalConj_canonIdem, map_zero,
      zero_mul, add_zero, canonIdem_mul_self]
    exact canonIdem_mul_of_ne 1 (by decide : (0 : Fin 2) ≠ 1)
  have hψ_nc_in : InNullCone w₀ ψ_nc :=
    (inNullCone_iff_mplexInner_self_isZeroDivisor w₀ ψ_nc).mpr hψ_nc_zd
  have hA_apply : ∀ (φ : W) (i : Fin 2), A φ i = if i = 0 then u₀ * φ 1 else -u₀ * φ 0 := by
    intro φ i
    have hmat : LinearMap.toMatrix w₀ w₀ A = M_herm :=
      AlgEquiv.apply_symm_apply (op_toMatrix_equiv w₀) M_herm
    have hsum : A φ = ∑ j : Fin 2, φ j • A (w₀ j) := by
      have hrep := congrArg A (w₀.sum_repr φ)
      dsimp only [w₀, W] at hrep; simp only [map_sum, map_smul, Pi.basisFun_repr] at hrep
      exact hrep.symm
    have hcol : ∀ j k : Fin 2, A (w₀ j) k = M_herm k j := fun j k ↦ by
      have hk := LinearMap.toMatrix_apply (v₁ := w₀) (v₂ := w₀) A k j
      dsimp only [w₀, W] at hk; rw [hmat, Pi.basisFun_repr] at hk; exact hk.symm
    rw [hsum, Finset.sum_apply, Fin.sum_univ_two]; dsimp only [W]
    simp only [Pi.smul_apply, smul_eq_mul, hcol]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [M_herm, Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, and_self,
        and_false, false_and]; ring
    · simp only [M_herm, Matrix.of_apply, Fin.isValue, one_ne_zero, false_and, ↓reduceIte,
        and_true, and_self, and_false]; ring
  have hA_sa : IsMplexSelfAdjoint w₀ A := by
    rw [isMplexSelfAdjoint_iff_inner]
    intro φ χ; dsimp only [W] at φ χ
    rw [mplexInner_piFin_apply, mplexInner_piFin_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hA_apply, Fin.isValue, ↓reduceIte, one_ne_zero, map_mul, hconj0, map_neg]; ring
  have hA_ndiag : A (w₀ 0) 1 ≠ 0 := by
    rw [hA_apply]
    have hw00 : w₀ 0 0 = 1 := by dsimp only [w₀, W]; simp
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hw00, mul_one, neg_ne_zero]
    intro h0; have hu : IsUnit u₀ := isUnit_unit (R := ℝ) 2 0; rw [h0] at hu
    exact not_isUnit_zero hu
  have h2_unit : IsUnit (2 : Multicomplex ℝ 2) := hunit_of_nat 2 (by norm_num)
  have h11 : (1 : Multicomplex ℝ 2) + 1 = 2 := by ring
  have heig₁ : IsMulticomplexEigenpair w₀ A 1 v₁ := by
    refine ⟨hnnc_of_unit v₁ ?_, ?_⟩
    · rw [mplexInner_piFin_apply, Fin.sum_univ_two]
      simp only [v₁, ↓reduceIte, Fin.isValue, one_ne_zero, map_one, map_neg, hconj0, one_mul,
        neg_neg, mul_neg, hu0_sq]
      rw [h11]; exact h2_unit
    · funext i; rw [hA_apply]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [v₁, hu0_sq]
  have heig₂ : IsMulticomplexEigenpair w₀ A (-1) v₂ := by
    refine ⟨hnnc_of_unit v₂ ?_, ?_⟩
    · rw [mplexInner_piFin_apply, Fin.sum_univ_two]
      simp only [v₂, ↓reduceIte, Fin.isValue, one_ne_zero, map_one, hconj0, one_mul, neg_mul,
        hu0_sq, neg_neg]
      rw [h11]; exact h2_unit
    · funext i; rw [hA_apply, Pi.smul_apply, smul_eq_mul]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [v₂, hu0_sq]
  have horth : mplexInner v₁ v₂ = 0 :=
    mplexInner_eq_zero_of_isMplexSelfAdjoint_eigenpair hA_sa heig₁ heig₂ (by
      rw [show (-1 : Multicomplex ℝ 2) - 1 = -(2 : Multicomplex ℝ 2) by ring]
      exact h2_unit.neg)
  exact ⟨hψ₀_inner, hψ₀_nnc, ⟨hψ_nc_ne, hψ_nc_in, hψ_nc_zd⟩,
    exists_normalized_of_not_inNullCone w₀ hψ₀_nnc, mplex_riesz_representation w₀ f,
    ⟨hA_sa, hA_ndiag⟩, ⟨heig₁, heig₂, horth⟩, spectral_decomposition w₀ hA_sa⟩

end Witness

end Papers.arxiv_2405_04683

