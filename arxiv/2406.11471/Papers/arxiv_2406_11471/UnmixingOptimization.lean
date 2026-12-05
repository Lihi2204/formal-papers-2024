module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471 (v1), https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2406_11471.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Non-Negative Einstein Tensor Unmixing Optimization and Quality Metrics

This module formalizes the hyperspectral unmixing optimization model, split subproblem updates,
variational optimality properties, abundance sum-to-one augmentation, and spectral/spatial recovery
metrics under standard Lean axioms for `arXiv:2406.11471v1`.

## Main declarations

- `HyperspectralTensor`, `EndmemberTensor`, `AbundanceTensor`, `IsAbundanceNonneg`,
  `IsAbundanceSumToOne`: hyperspectral, endmember, and abundance tensors and constraints.
- `tensorL0`, `tensorL1`, `unmixingLoss`, `l0UnmixingObjective`, `l1UnmixingObjective`,
  `splitUnmixingObjective`, `subproblemF`, `subproblemG`, `subproblemP`: sparsity functionals and
  regularized unmixing objectives.
- `gradSubproblemF`, `gradSubproblemG`, `stepSizeX`, `stepSizeY`, `multUpdateX`, `multUpdateY`:
  exact gradients, directional derivatives, global minimizers, rescaled gradient descent, and
  strictly positive fixed-point optimality.
- `realSign`, `softThresholdTensor`, `lowRankUpdateQ`, `entfStep`, `entfIter`, `IsStoppingMet`,
  `augmentHyperspectral`, `augmentEndmember`, `bandSparsityParam`, `tensorMSE`, `abundanceMSE`,
  `endmemberSAM`, `meanSAM`: proximal, truncated-SVD, ENTF, ASC, and recovery quality operators.

## Source correspondence

- Section 4 (lines 503–554): `HyperspectralTensor`, `EndmemberTensor`, `AbundanceTensor`,
  `IsAbundanceNonneg`, `IsAbundanceSumToOne`, `tensorL0`, `tensorL1`, `unmixingLoss`,
  `l0UnmixingObjective`, `l1UnmixingObjective`, `splitUnmixingObjective`, `subproblemF`,
  `subproblemG`, `subproblemP`.
- Section 4, Theorem 4.1 (lines 559–601): `hadamardMul`, `hadamardDiv`, `gradSubproblemF`,
  `gradSubproblemG`, `subproblemF_add`, `subproblemG_add`, `hasDerivAt_subproblemF`,
  `hasDerivAt_subproblemG`, `isMinOn_subproblemF_univ_iff`, `existsUnique_isMinOn_subproblemF_univ`,
  `isMinOn_subproblemG_univ_iff`, `existsUnique_isMinOn_subproblemG_univ`, `stepSizeX`, `stepSizeY`,
  `multUpdateX`, `multUpdateY`, `sub_stepSizeX_mul_gradSubproblemF`,
  `sub_stepSizeY_mul_gradSubproblemG`, `multUpdateX_eq_self_iff_isMinOn`,
  `multUpdateY_eq_self_iff_isMinOn`.
- Section 4, Equations (4.7)–(4.8), Algorithm 2, and ASC augmentation (lines 603–671): `realSign`,
  `softThresholdTensor`, `lowRankUpdateQ`, `EntfQuad`, `entfStep`, `entfIter`, `IsStoppingMet`,
  `augmentHyperspectral`, `augmentEndmember`, `frobNorm_augmentHyperspectral_sub_sq`,
  `augmentHyperspectral_eq_einsteinProd_iff`.
- Section 6 (lines 798–823): `bandSlice`, `bandSparsityParam`, `tensorMSE`, `abundanceMSE`,
  `endmemberSAM`, `meanSAM`.
-/

@[expose] public section
open scoped Matrix

namespace Papers.arxiv_2406_11471

/-! ### 1. Hyperspectral Tensor Carriers, Constraints, and Regularized Objectives -/

/-- Third-order hyperspectral image tensor in `ℝ^{I₀ × J₀ × K₀}`. -/
abbrev HyperspectralTensor (I₀ J₀ K₀ : ℕ) : Type := Tensor (Fin.append ![I₀] ![J₀, K₀])
/-- Endmember matrix tensor in `ℝ^{I₀ × r}`, with `I₀` spectral bands and `r` endmembers. -/
abbrev EndmemberTensor (I₀ r : ℕ) : Type := Tensor (Fin.append ![I₀] ![r])
/-- Third-order abundance tensor in `ℝ^{r × J₀ × K₀}`, with `r` endmembers across `J₀ × K₀`. -/
abbrev AbundanceTensor (r J₀ K₀ : ℕ) : Type := Tensor (Fin.append ![r] ![J₀, K₀])

section ConstraintsAndSparsity
variable {d I₀ J₀ K₀ r : ℕ} {D : Fin d → ℕ}
/-- Entrywise abundance nonnegativity constraint `0 ≤ Y` on `AbundanceTensor r J₀ K₀`. -/
def IsAbundanceNonneg (Y : AbundanceTensor r J₀ K₀) : Prop := 0 ≤ Y
theorem isAbundanceNonneg_def (Y : AbundanceTensor r J₀ K₀) : IsAbundanceNonneg Y = (0 ≤ Y) := rfl
@[simp, grind =] theorem isAbundanceNonneg_iff {Y : AbundanceTensor r J₀ K₀} :
    IsAbundanceNonneg Y ↔ 0 ≤ Y := Iff.rfl
theorem isAbundanceNonneg_iff_forall {Y : AbundanceTensor r J₀ K₀} :
    IsAbundanceNonneg Y ↔ ∀ idx, 0 ≤ Y idx := tensor_nonneg_iff
/-- Abundance sum-to-one constraint `Y \bar{×}_1 1_r = 1` across endmembers at each pixel. -/
def IsAbundanceSumToOne (Y : AbundanceTensor r J₀ K₀) : Prop := firstModeVecProd Y 1 = 1
theorem isAbundanceSumToOne_def (Y : AbundanceTensor r J₀ K₀) :
    IsAbundanceSumToOne Y = (firstModeVecProd Y 1 = 1) := rfl
@[simp, grind =] theorem isAbundanceSumToOne_iff {Y : AbundanceTensor r J₀ K₀} :
    IsAbundanceSumToOne Y ↔ firstModeVecProd Y 1 = 1 := Iff.rfl
/-- Coordinatewise characterization of `IsAbundanceSumToOne` at each spatial multi-index `jk`. -/
theorem isAbundanceSumToOne_iff_sum_eq_one {Y : AbundanceTensor r J₀ K₀} :
    IsAbundanceSumToOne Y ↔
      ∀ jk : MultiIdx ![J₀, K₀], ∑ l : Fin r, Y (joinIdx ((singleIdxEquiv r).symm l) jk) = 1 := by
  simp [isAbundanceSumToOne_iff, funext_iff, firstModeVecProd_apply]
/-- Joint satisfiability of `IsAbundanceNonneg` and `IsAbundanceSumToOne` whenever `0 < r`. -/
theorem exists_abundance_nonneg_and_sumToOne (hr : 0 < r) :
    ∃ Y : AbundanceTensor r J₀ K₀, IsAbundanceNonneg Y ∧ IsAbundanceSumToOne Y := by
  refine ⟨fun _ ↦ (1 : ℝ) / r, isAbundanceNonneg_iff_forall.mpr fun _ ↦ by positivity, ?_⟩
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  exact isAbundanceSumToOne_iff_sum_eq_one.mpr fun _ ↦ by simp [div_eq_mul_inv, hr0]
/-- Entrywise `ℓ₀` support cardinality counting nonzero entries of `Z : Tensor D`. -/
noncomputable def tensorL0 (Z : Tensor D) : ℕ := by
  classical exact (Finset.univ.filter fun idx ↦ Z idx ≠ 0).card
theorem tensorL0_def (Z : Tensor D) [DecidablePred fun idx ↦ Z idx ≠ 0] :
    tensorL0 Z = (Finset.univ.filter fun idx ↦ Z idx ≠ 0).card := by
  unfold tensorL0; congr 1; ext idx; simp
@[simp, grind =] theorem tensorL0_zero : tensorL0 (0 : Tensor D) = 0 := by
  classical rw [tensorL0_def]; simp
@[simp, grind =] theorem tensorL0_eq_zero_iff {Z : Tensor D} : tensorL0 Z = 0 ↔ Z = 0 := by
  classical rw [tensorL0_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun idx ↦ not_not.mp (h (Finset.mem_univ idx)), fun h _ _ ↦ by simp [h]⟩
/-- Entrywise `ℓ₁` norm `∑ idx, |Z idx|` of a real tensor `Z : Tensor D`. -/
def tensorL1 (Z : Tensor D) : ℝ := ∑ idx : MultiIdx D, |Z idx|
theorem tensorL1_def (Z : Tensor D) : tensorL1 Z = ∑ idx : MultiIdx D, |Z idx| := rfl
@[simp, grind =] theorem tensorL1_zero : tensorL1 (0 : Tensor D) = 0 := by simp [tensorL1_def]
theorem tensorL1_nonneg (Z : Tensor D) : 0 ≤ tensorL1 Z := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] theorem tensorL1_eq_zero_iff {Z : Tensor D} : tensorL1 Z = 0 ↔ Z = 0 := by
  rw [tensorL1_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun idx ↦ abs_eq_zero.mp (h idx (Finset.mem_univ idx)),
    fun h _ _ ↦ by simp [h]⟩
@[simp] theorem tensorL1_neg (Z : Tensor D) : tensorL1 (-Z) = tensorL1 Z := by simp [tensorL1_def]
theorem tensorL1_smul (c : ℝ) (Z : Tensor D) : tensorL1 (c • Z) = |c| * tensorL1 Z := by
  simp [tensorL1_def, abs_mul, Finset.mul_sum]
theorem tensorL1_add_le (Z₁ Z₂ : Tensor D) : tensorL1 (Z₁ + Z₂) ≤ tensorL1 Z₁ + tensorL1 Z₂ := by
  rw [tensorL1_def, tensorL1_def, tensorL1_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun idx _ ↦ abs_add_le (Z₁ idx) (Z₂ idx)
theorem tensorL1_eq_sum_of_nonneg {Z : Tensor D} (hZ : 0 ≤ Z) :
    tensorL1 Z = ∑ idx : MultiIdx D, Z idx :=
  Finset.sum_congr rfl fun idx _ ↦ abs_of_nonneg (hZ idx)
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih hfs, hf a (Finset.mem_insert_self a s), Finset.sum_nonneg hfs]
/-- The Frobenius norm is bounded above by the entrywise `ℓ₁` norm: `‖Z‖_F ≤ ‖Z‖₁`. -/
theorem frobNorm_le_tensorL1 (Z : Tensor D) : frobNorm Z ≤ tensorL1 Z := by
  refine (sq_le_sq₀ (frobNorm_nonneg Z) (tensorL1_nonneg Z)).mp ?_
  rw [frobNorm_sq, tensorL1_def]
  simpa only [sq_abs] using sum_sq_le_sq_sum Finset.univ (fun idx ↦ |Z idx|) fun _ _ ↦ abs_nonneg _
/-- Cauchy–Schwarz bound between the entrywise `ℓ₁` norm and Frobenius norm on `Tensor D`. -/
theorem tensorL1_le_sqrt_prod_mul_frobNorm (Z : Tensor D) :
    tensorL1 Z ≤ Real.sqrt (∏ k : Fin d, (D k : ℝ)) * frobNorm Z := by
  let U : Tensor D := fun idx ↦ |Z idx|
  have hU_inner : tensorL1 Z = tensorInner U 1 := by simp [tensorL1_def, tensorInner_def, U]
  have hU_norm : frobNorm U = frobNorm Z :=
    (sq_eq_sq₀ (frobNorm_nonneg U) (frobNorm_nonneg Z)).mp (by simp [frobNorm_sq, U])
  have h1_norm : frobNorm (1 : Tensor D) = Real.sqrt (∏ k : Fin d, (D k : ℝ)) := by
    rw [frobNorm_def, tensorInner_def]; congr 1
    have hc : (∑ idx : MultiIdx D, (1 : Tensor D) idx * (1 : Tensor D) idx) =
        (Fintype.card (MultiIdx D) : ℝ) := by simp
    rw [hc, card_multiIdx, Nat.cast_prod]
  exact hU_inner.le.trans ((le_abs_self _).trans
    ((abs_tensorInner_le_mul_frobNorm U 1).trans_eq (by rw [hU_norm, h1_norm, mul_comm])))
/-- Unregularized Einstein unmixing data-fidelity loss `(1 / 2) ‖A - X *_1 Y‖_F^2`. -/
noncomputable def unmixingLoss (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (Y : AbundanceTensor r J₀ K₀) : ℝ := (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2
theorem unmixingLoss_def (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (Y : AbundanceTensor r J₀ K₀) :
    unmixingLoss A X Y = (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 := rfl
theorem unmixingLoss_nonneg (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (Y : AbundanceTensor r J₀ K₀) : 0 ≤ unmixingLoss A X Y := by rw [unmixingLoss_def]; positivity
/-- `ℓ₀`-penalized unmixing objective `(1 / 2) ‖A - X *_1 Y‖_F^2 + λ_s ‖Y‖₀`. -/
noncomputable def l0UnmixingObjective (A : HyperspectralTensor I₀ J₀ K₀) (lamS : ℝ)
    (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) : ℝ :=
  unmixingLoss A X Y + lamS * (tensorL0 Y : ℝ)
theorem l0UnmixingObjective_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS : ℝ)
    (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) :
    l0UnmixingObjective A lamS X Y = unmixingLoss A X Y + lamS * (tensorL0 Y : ℝ) := rfl
/-- `ℓ₁`-relaxed unmixing objective `(1 / 2) ‖A - X *_1 Y‖_F^2 + λ_s ‖Y‖₁`. -/
noncomputable def l1UnmixingObjective (A : HyperspectralTensor I₀ J₀ K₀) (lamS : ℝ)
    (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) : ℝ :=
  unmixingLoss A X Y + lamS * tensorL1 Y
theorem l1UnmixingObjective_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS : ℝ)
    (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) :
    l1UnmixingObjective A lamS X Y = unmixingLoss A X Y + lamS * tensorL1 Y := rfl
/-- Four-block quadratic-penalty split unmixing objective over `(X, Y, P, Q)`. -/
noncomputable def splitUnmixingObjective (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ)
    (X : EndmemberTensor I₀ r) (Y P : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) : ℝ :=
  (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 + lamS * tensorL1 P +
    (lamY / 2) * frobNorm (Y - P) ^ 2 + (lamX / 2) * frobNorm (X - Q) ^ 2
theorem splitUnmixingObjective_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ)
    (X : EndmemberTensor I₀ r) (Y P : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) :
    splitUnmixingObjective A lamS lamX lamY X Y P Q =
      (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 + lamS * tensorL1 P +
        (lamY / 2) * frobNorm (Y - P) ^ 2 + (lamX / 2) * frobNorm (X - Q) ^ 2 := rfl
@[simp] theorem splitUnmixingObjective_self (A : HyperspectralTensor I₀ J₀ K₀)
    (lamS lamX lamY : ℝ) (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) :
    splitUnmixingObjective A lamS lamX lamY X Y Y X = l1UnmixingObjective A lamS X Y := by
  simp [splitUnmixingObjective_def, l1UnmixingObjective_def, unmixingLoss_def]
/-- Quadratic `X`-subproblem objective `F(X) = (1/2) ‖A - X *_1 Y‖_F^2 + (λ_X/2) ‖X - Q‖_F^2`. -/
noncomputable def subproblemF (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r) : ℝ :=
  (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 + (lamX / 2) * frobNorm (X - Q) ^ 2
theorem subproblemF_def (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r) :
    subproblemF A Y Q lamX X =
      (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 + (lamX / 2) * frobNorm (X - Q) ^ 2 := rfl
/-- Quadratic `Y`-subproblem objective `G(Y) = (1/2) ‖A - X *_1 Y‖_F^2 + (λ_Y/2) ‖Y - P‖_F^2`. -/
noncomputable def subproblemG (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y : AbundanceTensor r J₀ K₀) : ℝ :=
  (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 + (lamY / 2) * frobNorm (Y - P) ^ 2
theorem subproblemG_def (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y : AbundanceTensor r J₀ K₀) :
    subproblemG A X P lamY Y =
      (1 / 2) * frobNorm (A - einsteinProd X Y) ^ 2 + (lamY / 2) * frobNorm (Y - P) ^ 2 := rfl
/-- Proximal `P`-subproblem objective `(λ_Y / 2) ‖Y - P‖_F^2 + λ_s ‖P‖₁`. -/
noncomputable def subproblemP (Y : AbundanceTensor r J₀ K₀) (lamY lamS : ℝ)
    (P : AbundanceTensor r J₀ K₀) : ℝ := (lamY / 2) * frobNorm (Y - P) ^ 2 + lamS * tensorL1 P
theorem subproblemP_def (Y : AbundanceTensor r J₀ K₀) (lamY lamS : ℝ)
    (P : AbundanceTensor r J₀ K₀) :
    subproblemP Y lamY lamS P = (lamY / 2) * frobNorm (Y - P) ^ 2 + lamS * tensorL1 P := rfl
end ConstraintsAndSparsity

/-! ### 2. Exact Gradients, Rescaled Gradient Descent, and Fixed-Point Optimality -/

section GradientsAndUpdates
variable {d I₀ J₀ K₀ r : ℕ} {D : Fin d → ℕ}

/-- Elementwise Hadamard product `A .* B` of two tensors of identical shape. -/
def hadamardMul (A B : Tensor D) : Tensor D := A * B
theorem hadamardMul_def (A B : Tensor D) : hadamardMul A B = A * B := rfl
@[simp, grind =] theorem hadamardMul_apply (A B : Tensor D) (idx : MultiIdx D) :
    hadamardMul A B idx = A idx * B idx := rfl
/-- Elementwise Hadamard quotient `A ./ B` of two tensors of identical shape. -/
noncomputable def hadamardDiv (A B : Tensor D) : Tensor D := A / B
theorem hadamardDiv_def (A B : Tensor D) : hadamardDiv A B = A / B := rfl
@[simp, grind =] theorem hadamardDiv_apply (A B : Tensor D) (idx : MultiIdx D) :
    hadamardDiv A B idx = A idx / B idx := rfl

/-- Exact Euclidean gradient tensor `-(A - X *_1 Y) *_2 Y^T + λ_X (X - Q)` of `subproblemF`. -/
def gradSubproblemF (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r) : EndmemberTensor I₀ r :=
  -(einsteinProd (A - einsteinProd X Y) (einsteinTranspose Y)) + lamX • (X - Q)
theorem gradSubproblemF_def (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r) :
    gradSubproblemF A Y Q lamX X =
      -(einsteinProd (A - einsteinProd X Y) (einsteinTranspose Y)) + lamX • (X - Q) := rfl
/-- Exact Euclidean gradient tensor `-X^T *_1 (A - X *_1 Y) + λ_Y (Y - P)` of `subproblemG`. -/
def gradSubproblemG (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y : AbundanceTensor r J₀ K₀) :
    AbundanceTensor r J₀ K₀ :=
  -(einsteinProd (einsteinTranspose X) (A - einsteinProd X Y)) + lamY • (Y - P)
theorem gradSubproblemG_def (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y : AbundanceTensor r J₀ K₀) :
    gradSubproblemG A X P lamY Y =
      -(einsteinProd (einsteinTranspose X) (A - einsteinProd X Y)) + lamY • (Y - P) := rfl

private lemma frobNorm_add_sq (U V : Tensor D) :
    frobNorm (U + V) ^ 2 = frobNorm U ^ 2 + 2 * tensorInner U V + frobNorm V ^ 2 := by
  rw [frobNorm_sq_eq_tensorInner, frobNorm_sq_eq_tensorInner, frobNorm_sq_eq_tensorInner,
    tensorInner_add_left, tensorInner_add_right, tensorInner_add_right, tensorInner_comm V U]; ring
private lemma frobNorm_sub_sq (U V : Tensor D) :
    frobNorm (U - V) ^ 2 = frobNorm U ^ 2 - 2 * tensorInner U V + frobNorm V ^ 2 := by
  rw [frobNorm_sq_eq_tensorInner, frobNorm_sq_eq_tensorInner, frobNorm_sq_eq_tensorInner,
    tensorInner_sub_left, tensorInner_sub_right, tensorInner_sub_right, tensorInner_comm V U]; ring
private lemma tensorInner_neg_left (U V : Tensor D) : tensorInner (-U) V = -tensorInner U V := by
  have h : (-U) = (-1 : ℝ) • U := by ext; simp
  rw [h, tensorInner_smul_left]; ring
/-- Exact second-order quadratic expansion of `subproblemF` around `X` along perturbation `H`. -/
theorem subproblemF_add (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X H : EndmemberTensor I₀ r) :
    subproblemF A Y Q lamX (X + H) =
      subproblemF A Y Q lamX X + tensorInner (gradSubproblemF A Y Q lamX X) H +
        (1 / 2) * frobNorm (einsteinProd H Y) ^ 2 + (lamX / 2) * frobNorm H ^ 2 := by
  have hres : A - einsteinProd (X + H) Y = (A - einsteinProd X Y) - einsteinProd H Y := by
    rw [add_einsteinProd, sub_sub]
  have hreg : (X + H) - Q = (X - Q) + H := by abel
  have hgrad : tensorInner (gradSubproblemF A Y Q lamX X) H =
      -tensorInner (A - einsteinProd X Y) (einsteinProd H Y) + lamX * tensorInner (X - Q) H := by
    rw [gradSubproblemF_def, tensorInner_add_left, tensorInner_neg_left, tensorInner_smul_left,
      tensorInner_einsteinProd_right]
  rw [subproblemF_def, subproblemF_def, hres, hreg, frobNorm_sub_sq, frobNorm_add_sq, hgrad]; ring
/-- Exact second-order quadratic expansion of `subproblemG` around `Y` along perturbation `K`. -/
theorem subproblemG_add (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y K : AbundanceTensor r J₀ K₀) :
    subproblemG A X P lamY (Y + K) =
      subproblemG A X P lamY Y + tensorInner (gradSubproblemG A X P lamY Y) K +
        (1 / 2) * frobNorm (einsteinProd X K) ^ 2 + (lamY / 2) * frobNorm K ^ 2 := by
  have hres : A - einsteinProd X (Y + K) = (A - einsteinProd X Y) - einsteinProd X K := by
    rw [einsteinProd_add, sub_sub]
  have hreg : (Y + K) - P = (Y - P) + K := by abel
  have hadj : tensorInner (einsteinProd (einsteinTranspose X) (A - einsteinProd X Y)) K =
      tensorInner (A - einsteinProd X Y) (einsteinProd X K) := by
    rw [tensorInner_comm, ← tensorInner_einsteinProd_left, tensorInner_comm]
  have hgrad : tensorInner (gradSubproblemG A X P lamY Y) K =
      -tensorInner (A - einsteinProd X Y) (einsteinProd X K) + lamY * tensorInner (Y - P) K := by
    rw [gradSubproblemG_def, tensorInner_add_left, tensorInner_neg_left, tensorInner_smul_left,
      hadj]
  rw [subproblemG_def, subproblemG_def, hres, hreg, frobNorm_sub_sq, frobNorm_add_sq, hgrad]; ring
private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (c₀ + t * c₁) + (t * t) * c₂) c₁ 0 := by
  simpa using ((hasDerivAt_const (0 : ℝ) c₀).fun_add ((hasDerivAt_id 0).mul_const c₁)).fun_add
    (((hasDerivAt_id 0).fun_mul (hasDerivAt_id 0)).mul_const c₂)
/-- Directional derivative characterization of `gradSubproblemF` along any perturbation `H`. -/
theorem hasDerivAt_subproblemF (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X H : EndmemberTensor I₀ r) :
    HasDerivAt (fun t : ℝ ↦ subproblemF A Y Q lamX (X + t • H))
      (tensorInner (gradSubproblemF A Y Q lamX X) H) 0 := by
  let c₀ := subproblemF A Y Q lamX X; let c₁ := tensorInner (gradSubproblemF A Y Q lamX X) H
  let c₂ := (1 / 2) * frobNorm (einsteinProd H Y) ^ 2 + (lamX / 2) * frobNorm H ^ 2
  have hfun : (fun t : ℝ ↦ subproblemF A Y Q lamX (X + t • H)) =
      fun t : ℝ ↦ (c₀ + t * c₁) + (t * t) * c₂ := by
    ext t; rw [subproblemF_add, tensorInner_smul_right, smul_einsteinProd, frobNorm_smul,
      frobNorm_smul, mul_pow, mul_pow, sq_abs, sq t]; dsimp [c₀, c₁, c₂]; ring
  rw [hfun]; exact hasDerivAt_quad_zero c₀ c₁ c₂
/-- Directional derivative characterization of `gradSubproblemG` along any perturbation `K`. -/
theorem hasDerivAt_subproblemG (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y K : AbundanceTensor r J₀ K₀) :
    HasDerivAt (fun t : ℝ ↦ subproblemG A X P lamY (Y + t • K))
      (tensorInner (gradSubproblemG A X P lamY Y) K) 0 := by
  let c₀ := subproblemG A X P lamY Y; let c₁ := tensorInner (gradSubproblemG A X P lamY Y) K
  let c₂ := (1 / 2) * frobNorm (einsteinProd X K) ^ 2 + (lamY / 2) * frobNorm K ^ 2
  have hfun : (fun t : ℝ ↦ subproblemG A X P lamY (Y + t • K)) =
      fun t : ℝ ↦ (c₀ + t * c₁) + (t * t) * c₂ := by
    ext t; rw [subproblemG_add, tensorInner_smul_right, einsteinProd_smul, frobNorm_smul,
      frobNorm_smul, mul_pow, mul_pow, sq_abs, sq t]; dsimp [c₀, c₁, c₂]; ring
  rw [hfun]; exact hasDerivAt_quad_zero c₀ c₁ c₂
private lemma eq_zero_of_forall_quad_nonneg {a c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * c) : a = 0 := by
  by_contra hne; have hapos : 0 < a := ha.lt_of_ne' hne
  rcases le_or_gt c 0 with hc | hc
  · linarith [h (-1)]
  · have hval : (-a / (2 * c)) * a + (-a / (2 * c)) ^ 2 * c = -(a ^ 2 / (4 * c)) := by
      field_simp [hc.ne']; ring
    linarith [h (-a / (2 * c)), (by positivity : 0 < a ^ 2 / (4 * c))]
/-- Global convexity and first-order optimality for `subproblemF` when `0 ≤ lamX`. -/
theorem isMinOn_subproblemF_univ_iff (A : HyperspectralTensor I₀ J₀ K₀)
    (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) {lamX : ℝ} (hlam : 0 ≤ lamX)
    (X : EndmemberTensor I₀ r) :
    IsMinOn (subproblemF A Y Q lamX) Set.univ X ↔ gradSubproblemF A Y Q lamX X = 0 := by
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun hgrad X' ↦ ?_⟩
  · let G := gradSubproblemF A Y Q lamX X
    refine frobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp ?_)
    refine eq_zero_of_forall_quad_nonneg (sq_nonneg _) (c := (1 / 2) * frobNorm (einsteinProd G Y)
      ^ 2 + (lamX / 2) * frobNorm G ^ 2) fun t ↦ ?_
    have hle := hmin (X + t • G)
    rw [subproblemF_add, tensorInner_smul_right, ← frobNorm_sq_eq_tensorInner, smul_einsteinProd,
      frobNorm_smul, frobNorm_smul, mul_pow, mul_pow, sq_abs] at hle; linarith
  · have hsplit : X' = X + (X' - X) := by abel
    have hnn : 0 ≤ (1 / 2) * frobNorm (einsteinProd (X' - X) Y) ^ 2 +
        (lamX / 2) * frobNorm (X' - X) ^ 2 := by positivity
    rw [hsplit, subproblemF_add, hgrad, tensorInner_zero_left, add_zero]; linarith
/-- Strict convexity and unique global minimizer of `subproblemF` when `0 < lamX`. -/
theorem existsUnique_isMinOn_subproblemF_univ (A : HyperspectralTensor I₀ J₀ K₀)
    (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) {lamX : ℝ} (hlam : 0 < lamX) :
    ∃! X : EndmemberTensor I₀ r, IsMinOn (subproblemF A Y Q lamX) Set.univ X := by
  let MY := unfoldMat Y; let R := unfoldMat A * MYᵀ + lamX • unfoldMat Q
  let Ir : Matrix (MultiIdx ![r]) (MultiIdx ![r]) ℝ := 1; let B := MY * MYᵀ + lamX • Ir
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp <| by
    simpa [B, Ir, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_self_mul_conjTranspose_add_smul_one MY hlam
  let Xstar : EndmemberTensor I₀ r := unfoldMat.symm (R * B⁻¹)
  have hRB : R * B⁻¹ * (MY * MYᵀ) + lamX • (R * B⁻¹) = R := by
    have hIr : R * B⁻¹ * (lamX • Ir) = lamX • (R * B⁻¹) := by
      dsimp [Ir]; rw [Matrix.mul_smul, Matrix.mul_one]
    rw [← hIr]; dsimp [B]; rw [← Matrix.mul_add, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdet,
      Matrix.mul_one]
  have hgrad_star : gradSubproblemF A Y Q lamX Xstar = 0 := by
    refine unfoldMat.injective ?_
    rw [map_zero, gradSubproblemF_def, map_add, map_neg, map_smul, map_sub, unfoldMat_einsteinProd,
      map_sub, unfoldMat_einsteinProd, unfoldMat_einsteinTranspose, unfoldMat.apply_symm_apply,
      Matrix.sub_mul, neg_sub, smul_sub, Matrix.mul_assoc (R * B⁻¹) MY MYᵀ]
    have hrew : R * B⁻¹ * (MY * MYᵀ) - unfoldMat A * MYᵀ + (lamX • (R * B⁻¹) - lamX • unfoldMat Q) =
        (R * B⁻¹ * (MY * MYᵀ) + lamX • (R * B⁻¹)) - R := by dsimp [R]; abel
    rw [hrew, hRB, sub_self]
  refine ⟨Xstar, (isMinOn_subproblemF_univ_iff A Y Q hlam.le Xstar).mpr hgrad_star, fun X hX ↦ ?_⟩
  have hexp := subproblemF_add A Y Q lamX Xstar (X - Xstar)
  have hsum : Xstar + (X - Xstar) = X := by abel
  rw [hsum, hgrad_star, tensorInner_zero_left, add_zero] at hexp
  have hle := isMinOn_univ_iff.mp hX Xstar
  have h1 : 0 ≤ (1 / 2) * frobNorm (einsteinProd (X - Xstar) Y) ^ 2 := by positivity
  exact sub_eq_zero.mp (frobNorm_eq_zero_iff.mp
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (frobNorm (X - Xstar))])))
/-- Global convexity and first-order optimality for `subproblemG` when `0 ≤ lamY`. -/
theorem isMinOn_subproblemG_univ_iff (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) {lamY : ℝ} (hlam : 0 ≤ lamY)
    (Y : AbundanceTensor r J₀ K₀) :
    IsMinOn (subproblemG A X P lamY) Set.univ Y ↔ gradSubproblemG A X P lamY Y = 0 := by
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun hgrad Y' ↦ ?_⟩
  · let G := gradSubproblemG A X P lamY Y
    refine frobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp ?_)
    refine eq_zero_of_forall_quad_nonneg (sq_nonneg _) (c := (1 / 2) * frobNorm (einsteinProd X G)
      ^ 2 + (lamY / 2) * frobNorm G ^ 2) fun t ↦ ?_
    have hle := hmin (Y + t • G)
    rw [subproblemG_add, tensorInner_smul_right, ← frobNorm_sq_eq_tensorInner, einsteinProd_smul,
      frobNorm_smul, frobNorm_smul, mul_pow, mul_pow, sq_abs] at hle; linarith
  · have hsplit : Y' = Y + (Y' - Y) := by abel
    have hnn : 0 ≤ (1 / 2) * frobNorm (einsteinProd X (Y' - Y)) ^ 2 +
        (lamY / 2) * frobNorm (Y' - Y) ^ 2 := by positivity
    rw [hsplit, subproblemG_add, hgrad, tensorInner_zero_left, add_zero]; linarith
/-- Strict convexity and unique global minimizer of `subproblemG` when `0 < lamY`. -/
theorem existsUnique_isMinOn_subproblemG_univ (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) {lamY : ℝ} (hlam : 0 < lamY) :
    ∃! Y : AbundanceTensor r J₀ K₀, IsMinOn (subproblemG A X P lamY) Set.univ Y := by
  let MX := unfoldMat X; let R := MXᵀ * unfoldMat A + lamY • unfoldMat P
  let Ir : Matrix (MultiIdx ![r]) (MultiIdx ![r]) ℝ := 1; let B := MXᵀ * MX + lamY • Ir
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp <| by
    simpa [B, Ir, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one MX hlam
  let Ystar : AbundanceTensor r J₀ K₀ := unfoldMat.symm (B⁻¹ * R)
  have hBR : (MXᵀ * MX) * (B⁻¹ * R) + lamY • (B⁻¹ * R) = R := by
    have hIr : (lamY • Ir) * (B⁻¹ * R) = lamY • (B⁻¹ * R) := by
      dsimp [Ir]; rw [Matrix.smul_mul, Matrix.one_mul]
    rw [← hIr]; dsimp [B]; rw [← Matrix.add_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdet,
      Matrix.one_mul]
  have hgrad_star : gradSubproblemG A X P lamY Ystar = 0 := by
    refine unfoldMat.injective ?_
    rw [map_zero, gradSubproblemG_def, map_add, map_neg, map_smul, map_sub, unfoldMat_einsteinProd,
      unfoldMat_einsteinTranspose, map_sub, unfoldMat_einsteinProd, unfoldMat.apply_symm_apply,
      Matrix.mul_sub, neg_sub, smul_sub, ← Matrix.mul_assoc MXᵀ MX (B⁻¹ * R)]
    have hrew : (MXᵀ * MX) * (B⁻¹ * R) - MXᵀ * unfoldMat A + (lamY • (B⁻¹ * R) - lamY • unfoldMat P)
        = ((MXᵀ * MX) * (B⁻¹ * R) + lamY • (B⁻¹ * R)) - R := by dsimp [R]; abel
    rw [hrew, hBR, sub_self]
  refine ⟨Ystar, (isMinOn_subproblemG_univ_iff A X P hlam.le Ystar).mpr hgrad_star, fun Y hY ↦ ?_⟩
  have hexp := subproblemG_add A X P lamY Ystar (Y - Ystar)
  have hsum : Ystar + (Y - Ystar) = Y := by abel
  rw [hsum, hgrad_star, tensorInner_zero_left, add_zero] at hexp
  have hle := isMinOn_univ_iff.mp hY Ystar
  have h1 : 0 ≤ (1 / 2) * frobNorm (einsteinProd X (Y - Ystar)) ^ 2 := by positivity
  exact sub_eq_zero.mp (frobNorm_eq_zero_iff.mp
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (frobNorm (Y - Ystar))])))
/-- Elementwise rescaled step-size tensor `θ_X = X ./ (X *_1 Y *_2 Y^T + λ_X (X - Q))`. -/
noncomputable def stepSizeX (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) (lamX : ℝ)
    (X : EndmemberTensor I₀ r) : EndmemberTensor I₀ r :=
  X / (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q))
theorem stepSizeX_def (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) (lamX : ℝ)
    (X : EndmemberTensor I₀ r) : stepSizeX Y Q lamX X =
      X / (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q)) := rfl
/-- Elementwise rescaled step-size tensor `θ_Y = Y ./ ((X^T *_1 X) *_1 Y + λ_Y (Y - P))`. -/
noncomputable def stepSizeY (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) (lamY : ℝ)
    (Y : AbundanceTensor r J₀ K₀) : AbundanceTensor r J₀ K₀ :=
  Y / (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P))
theorem stepSizeY_def (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) (lamY : ℝ)
    (Y : AbundanceTensor r J₀ K₀) : stepSizeY X P lamY Y =
      Y / (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P)) := rfl
/-- Multiplicative update map for the endmember factor `X`. -/
noncomputable def multUpdateX (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r) : EndmemberTensor I₀ r :=
  X * einsteinProd A (einsteinTranspose Y) /
    (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q))
theorem multUpdateX_def (A : HyperspectralTensor I₀ J₀ K₀) (Y : AbundanceTensor r J₀ K₀)
    (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r) : multUpdateX A Y Q lamX X =
      X * einsteinProd A (einsteinTranspose Y) /
        (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q)) := rfl
/-- Multiplicative update map for the abundance factor `Y`. -/
noncomputable def multUpdateY (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y : AbundanceTensor r J₀ K₀) :
    AbundanceTensor r J₀ K₀ :=
  Y * einsteinProd (einsteinTranspose X) A /
    (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P))
theorem multUpdateY_def (A : HyperspectralTensor I₀ J₀ K₀) (X : EndmemberTensor I₀ r)
    (P : AbundanceTensor r J₀ K₀) (lamY : ℝ) (Y : AbundanceTensor r J₀ K₀) :
    multUpdateY A X P lamY Y = Y * einsteinProd (einsteinTranspose X) A /
      (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P)) := rfl
private lemma gradSubproblemF_eq_denom_sub_num (A : HyperspectralTensor I₀ J₀ K₀)
    (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) (lamX : ℝ)
    (X : EndmemberTensor I₀ r) : gradSubproblemF A Y Q lamX X =
      (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q)) -
        einsteinProd A (einsteinTranspose Y) := by
  rw [gradSubproblemF_def, sub_einsteinProd]; abel
private lemma gradSubproblemG_eq_denom_sub_num (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) (lamY : ℝ)
    (Y : AbundanceTensor r J₀ K₀) : gradSubproblemG A X P lamY Y =
      (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P)) -
        einsteinProd (einsteinTranspose X) A := by
  rw [gradSubproblemG_def, einsteinProd_sub, ← einsteinProd_assoc]; abel
/-- Exact rescaled gradient-descent identity for `multUpdateX` with nonzero denominator entries. -/
theorem sub_stepSizeX_mul_gradSubproblemF (A : HyperspectralTensor I₀ J₀ K₀)
    (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) (lamX : ℝ) (X : EndmemberTensor I₀ r)
    (hden : ∀ idx,
      (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q)) idx ≠ 0) :
    X - stepSizeX Y Q lamX X * gradSubproblemF A Y Q lamX X = multUpdateX A Y Q lamX X := by
  rw [stepSizeX_def, multUpdateX_def, gradSubproblemF_eq_denom_sub_num]
  ext idx; have hd := hden idx; simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  field_simp [hd]; ring
/-- Exact rescaled gradient-descent identity for `multUpdateY` with nonzero denominator entries. -/
theorem sub_stepSizeY_mul_gradSubproblemG (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) (lamY : ℝ)
    (Y : AbundanceTensor r J₀ K₀)
    (hden : ∀ idx,
      (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P)) idx ≠ 0) :
    Y - stepSizeY X P lamY Y * gradSubproblemG A X P lamY Y = multUpdateY A X P lamY Y := by
  rw [stepSizeY_def, multUpdateY_def, gradSubproblemG_eq_denom_sub_num]
  ext idx; have hd := hden idx; simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  field_simp [hd]; ring
/-- Strictly positive fixed-point optimality for `multUpdateX`. -/
theorem multUpdateX_eq_self_iff_isMinOn (A : HyperspectralTensor I₀ J₀ K₀)
    (Y : AbundanceTensor r J₀ K₀) (Q : EndmemberTensor I₀ r) {lamX : ℝ} (hlam : 0 ≤ lamX)
    {X : EndmemberTensor I₀ r} (hX : ∀ idx, 0 < X idx)
    (hden : ∀ idx,
      (einsteinProd (einsteinProd X Y) (einsteinTranspose Y) + lamX • (X - Q)) idx ≠ 0) :
    multUpdateX A Y Q lamX X = X ↔ IsMinOn (subproblemF A Y Q lamX) Set.univ X := by
  rw [isMinOn_subproblemF_univ_iff A Y Q hlam X, gradSubproblemF_eq_denom_sub_num, multUpdateX_def,
    funext_iff, funext_iff]; refine forall_congr' fun idx ↦ ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
  rw [div_eq_iff (hden idx), mul_right_inj' (hX idx).ne', eq_comm, sub_eq_zero]
/-- Strictly positive fixed-point optimality for `multUpdateY`. -/
theorem multUpdateY_eq_self_iff_isMinOn (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (P : AbundanceTensor r J₀ K₀) {lamY : ℝ} (hlam : 0 ≤ lamY)
    {Y : AbundanceTensor r J₀ K₀} (hY : ∀ idx, 0 < Y idx)
    (hden : ∀ idx,
      (einsteinProd (einsteinProd (einsteinTranspose X) X) Y + lamY • (Y - P)) idx ≠ 0) :
    multUpdateY A X P lamY Y = Y ↔ IsMinOn (subproblemG A X P lamY) Set.univ Y := by
  rw [isMinOn_subproblemG_univ_iff A X P hlam Y, gradSubproblemG_eq_denom_sub_num, multUpdateY_def,
    funext_iff, funext_iff]; refine forall_congr' fun idx ↦ ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
  rw [div_eq_iff (hden idx), mul_right_inj' (hY idx).ne', eq_comm, sub_eq_zero]
end GradientsAndUpdates

/-! ### 3. `ℓ₁` Soft-Thresholding Proximal Operator for Subproblem `P` -/

section ProximalSubproblemP
variable {d r J₀ K₀ : ℕ} {D : Fin d → ℕ}
/-- Real sign function returning `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
noncomputable def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
theorem realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl
@[simp] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by simp [realSign_def, hx]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, not_lt.mpr hx.le, hx]
theorem realSign_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realSign x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [realSign_of_pos hpos]; norm_num
/-- Entrywise `ℓ₁` soft-thresholding proximal operator `max(|Y idx| - τ, 0) * realSign (Y idx)`. -/
noncomputable def softThresholdTensor (τ : ℝ) (Y : Tensor D) : Tensor D :=
  fun idx ↦ max (|Y idx| - τ) 0 * realSign (Y idx)
theorem softThresholdTensor_def (τ : ℝ) (Y : Tensor D) :
    softThresholdTensor τ Y = fun idx ↦ max (|Y idx| - τ) 0 * realSign (Y idx) := rfl
@[simp, grind =] theorem softThresholdTensor_apply (τ : ℝ) (Y : Tensor D) (idx : MultiIdx D) :
    softThresholdTensor τ Y idx = max (|Y idx| - τ) 0 * realSign (Y idx) := rfl
theorem softThresholdTensor_nonneg (τ : ℝ) {Y : Tensor D} (hY : 0 ≤ Y) :
    0 ≤ softThresholdTensor τ Y := fun idx ↦
  mul_nonneg (le_max_right _ _) (realSign_nonneg_of_nonneg (hY idx))
private lemma scalar_softThreshold_excess {τ : ℝ} (hτ : 0 ≤ τ) (y p : ℝ) :
    let pstar := max (|y| - τ) 0 * realSign y
    (1 / 2) * (pstar - y) ^ 2 + τ * |pstar| + (1 / 2) * (p - pstar) ^ 2 ≤
      (1 / 2) * (p - y) ^ 2 + τ * |p| := by
  intro pstar; suffices h : 0 ≤ (p - pstar) * (pstar - y) + τ * (|p| - |pstar|) by linarith
  by_cases hle : |y| ≤ τ
  · have hpstar : pstar = 0 := by dsimp [pstar]; rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
    rw [hpstar, abs_zero, sub_zero, sub_zero, zero_sub]
    have habs : p * y ≤ |p| * |y| := by rw [← abs_mul]; exact le_abs_self (p * y)
    linarith [mul_le_mul_of_nonneg_left hle (abs_nonneg p)]
  · push Not at hle
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · have hy_gt : τ < y := by rwa [abs_of_pos hy] at hle
      have hpstar : pstar = y - τ := by
        dsimp [pstar]; rw [abs_of_pos hy, max_eq_left (by linarith), realSign_of_pos hy, mul_one]
      have habs_pstar : |pstar| = y - τ := by rw [hpstar, abs_of_pos (by linarith)]
      rw [habs_pstar, hpstar]; linarith [mul_nonneg hτ (sub_nonneg.mpr (le_abs_self p))]
    · exfalso; simp at hle; linarith
    · have hy_lt : y < -τ := by rw [abs_of_neg hy] at hle; linarith
      have hpstar : pstar = y + τ := by
        dsimp [pstar]; rw [abs_of_neg hy, max_eq_left (by linarith), realSign_of_neg hy]; ring
      have habs_pstar : |pstar| = -(y + τ) := by rw [hpstar, abs_of_neg (by linarith)]
      rw [habs_pstar, hpstar]
      linarith [mul_nonneg hτ (by linarith [neg_le_abs p] : 0 ≤ |p| + p)]
/-- Strong-convexity quadratic excess bound for `softThresholdTensor τ Y` whenever `0 ≤ τ`. -/
theorem softThresholdTensor_prox_excess {τ : ℝ} (hτ : 0 ≤ τ) (Y P : Tensor D) :
    let Pstar := softThresholdTensor τ Y
    (1 / 2) * frobNorm (Pstar - Y) ^ 2 + τ * tensorL1 Pstar +
      (1 / 2) * frobNorm (P - Pstar) ^ 2 ≤ (1 / 2) * frobNorm (P - Y) ^ 2 + τ * tensorL1 P := by
  intro Pstar; rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, tensorL1_def, tensorL1_def]
  have hsum : ∑ idx : MultiIdx D,
      ((1 / 2) * (Pstar idx - Y idx) ^ 2 + τ * |Pstar idx| + (1 / 2) * (P idx - Pstar idx) ^ 2) ≤
      ∑ idx : MultiIdx D, ((1 / 2) * (P idx - Y idx) ^ 2 + τ * |P idx|) :=
    Finset.sum_le_sum fun idx _ ↦ scalar_softThreshold_excess hτ (Y idx) (P idx)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Pi.sub_apply] at hsum ⊢; linarith
/-- Strict global optimality of `softThresholdTensor (lamS / lamY) Y` for the rescaled proximal
objective `(1/2) ‖P - Y‖_F^2 + (lamS / lamY) ‖P‖₁`. -/
theorem softThresholdTensor_strict_min_prox (Y : AbundanceTensor r J₀ K₀) {lamY lamS : ℝ}
    (hlamY : 0 < lamY) (hlamS : 0 ≤ lamS) {P : AbundanceTensor r J₀ K₀}
    (hP : P ≠ softThresholdTensor (lamS / lamY) Y) :
    let Pstar := softThresholdTensor (lamS / lamY) Y
    (1 / 2) * frobNorm (Pstar - Y) ^ 2 + (lamS / lamY) * tensorL1 Pstar <
      (1 / 2) * frobNorm (P - Y) ^ 2 + (lamS / lamY) * tensorL1 P := by
  intro Pstar; have hex := softThresholdTensor_prox_excess (div_nonneg hlamS hlamY.le) Y P
  dsimp only at hex
  linarith [sq_pos_of_ne_zero (frobNorm_eq_zero_iff.not.mpr (sub_ne_zero.mpr hP))]
/-- Strict global optimality of `softThresholdTensor (lamS / lamY) Y` for `subproblemP`. -/
theorem subproblemP_softThresholdTensor_lt_of_ne (Y : AbundanceTensor r J₀ K₀) {lamY lamS : ℝ}
    (hlamY : 0 < lamY) (hlamS : 0 ≤ lamS) {P : AbundanceTensor r J₀ K₀}
    (hP : P ≠ softThresholdTensor (lamS / lamY) Y) :
    let Pstar := softThresholdTensor (lamS / lamY) Y
    (lamY / 2) * frobNorm (Y - Pstar) ^ 2 + lamS * tensorL1 Pstar <
      (lamY / 2) * frobNorm (Y - P) ^ 2 + lamS * tensorL1 P := by
  intro Pstar
  have hmul := mul_lt_mul_of_pos_left (softThresholdTensor_strict_min_prox Y hlamY hlamS hP) hlamY
  have hscale (Z : AbundanceTensor r J₀ K₀) :
      lamY * ((1 / 2) * frobNorm (Z - Y) ^ 2 + (lamS / lamY) * tensorL1 Z) =
        (lamY / 2) * frobNorm (Y - Z) ^ 2 + lamS * tensorL1 Z := by
    rw [frobNorm_sub_comm Z Y]; field_simp [hlamY.ne']
  simpa only [hscale] using hmul
/-- `softThresholdTensor (lamS / lamY) Y` is a global minimizer of `subproblemP` on `Set.univ`. -/
theorem isMinOn_subproblemP_softThresholdTensor (Y : AbundanceTensor r J₀ K₀) {lamY lamS : ℝ}
    (hlamY : 0 < lamY) (hlamS : 0 ≤ lamS) :
    IsMinOn (subproblemP Y lamY lamS) Set.univ (softThresholdTensor (lamS / lamY) Y) := by
  rw [isMinOn_univ_iff]; intro P
  by_cases hP : P = softThresholdTensor (lamS / lamY) Y
  · rw [hP]
  · exact (subproblemP_softThresholdTensor_lt_of_ne Y hlamY hlamS hP).le
/-- Unique global minimizer of `subproblemP` for `0 < lamY` and `0 ≤ lamS`. -/
theorem existsUnique_isMinOn_subproblemP (Y : AbundanceTensor r J₀ K₀) {lamY lamS : ℝ}
    (hlamY : 0 < lamY) (hlamS : 0 ≤ lamS) :
    ∃! P : AbundanceTensor r J₀ K₀, IsMinOn (subproblemP Y lamY lamS) Set.univ P := by
  let Pstar := softThresholdTensor (lamS / lamY) Y
  refine ⟨Pstar, isMinOn_subproblemP_softThresholdTensor Y hlamY hlamS, fun P hP ↦ ?_⟩
  by_contra hne
  exact not_le_of_gt (subproblemP_softThresholdTensor_lt_of_ne Y hlamY hlamS hne)
    (isMinOn_univ_iff.mp hP Pstar)
end ProximalSubproblemP

/-! ### 4. Best Rank-`r_X` Frobenius Approximation via Truncated SVD for Subproblem `Q` -/

section LowRankSubproblemQ
variable {I₀ r : ℕ}
/-- Best rank-`rX` endmember update `Q` computed via `Matrix.truncatedSVD` on `unfoldMat X`. -/
noncomputable def lowRankUpdateQ (X : EndmemberTensor I₀ r) (rX : ℕ) : EndmemberTensor I₀ r :=
  unfoldMat.symm ((unfoldMat X).truncatedSVD rX)
theorem lowRankUpdateQ_def (X : EndmemberTensor I₀ r) (rX : ℕ) :
    lowRankUpdateQ X rX = unfoldMat.symm ((unfoldMat X).truncatedSVD rX) := rfl
@[simp] theorem unfoldMat_lowRankUpdateQ (X : EndmemberTensor I₀ r) (rX : ℕ) :
    unfoldMat (lowRankUpdateQ X rX) = (unfoldMat X).truncatedSVD rX := unfoldMat.apply_symm_apply _
/-- The truncated-SVD update `lowRankUpdateQ X rX` has Einstein rank at most `rX`. -/
theorem einsteinRank_lowRankUpdateQ_le (X : EndmemberTensor I₀ r) (rX : ℕ) :
    einsteinRank (lowRankUpdateQ X rX) ≤ rX := by
  rw [einsteinRank_def, unfoldMat_lowRankUpdateQ]
  exact Matrix.rank_truncatedSVD_le (unfoldMat X) rX
/-- Mirsky–Eckart–Young Frobenius optimality of `lowRankUpdateQ X rX` over `{Q | rank Q ≤ rX}`. -/
theorem frobNorm_sub_lowRankUpdateQ_sq_le (X : EndmemberTensor I₀ r) {rX : ℕ}
    {Q : EndmemberTensor I₀ r} (hQ : einsteinRank Q ≤ rX) :
    frobNorm (X - lowRankUpdateQ X rX) ^ 2 ≤ frobNorm (X - Q) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_matrix_frobenius_norm, frobNorm_eq_matrix_frobenius_norm, map_sub, map_sub,
    unfoldMat_lowRankUpdateQ, Matrix.frobenius_norm_sub_truncatedSVD_sq]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (unfoldMat X)
    (by rwa [← einsteinRank_def])
/-- Optimality of `lowRankUpdateQ X rX` for `(lamX / 2) * frobNorm (X - Q) ^ 2` when `0 ≤ lamX`. -/
theorem subproblemQ_lowRankUpdateQ_le (X : EndmemberTensor I₀ r) {lamX : ℝ} (hlam : 0 ≤ lamX)
    {rX : ℕ} {Q : EndmemberTensor I₀ r} (hQ : einsteinRank Q ≤ rX) :
    (lamX / 2) * frobNorm (X - lowRankUpdateQ X rX) ^ 2 ≤ (lamX / 2) * frobNorm (X - Q) ^ 2 :=
  mul_le_mul_of_nonneg_left (frobNorm_sub_lowRankUpdateQ_sq_le X hQ) (by positivity)
end LowRankSubproblemQ

/-! ### 5. Alternating ENTF Iteration, Stopping Criterion, and ASC Augmentation -/

/-- Four-block iterate `(X, Y, P, Q)` for the alternating ENTF unmixing iteration. -/
abbrev EntfQuad (I₀ J₀ K₀ r : ℕ) : Type :=
  EndmemberTensor I₀ r × AbundanceTensor r J₀ K₀ ×
    AbundanceTensor r J₀ K₀ × EndmemberTensor I₀ r
section AlgorithmAndAugmentation
variable {I₀ J₀ K₀ r : ℕ}
/-- Single Gauss–Seidel alternating step of the Einstein NTF unmixing algorithm. -/
noncomputable def entfStep (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (st : EntfQuad I₀ J₀ K₀ r) : EntfQuad I₀ J₀ K₀ r :=
  let X' := 0 ⊔ multUpdateX A st.2.1 st.2.2.2 lamX st.1
  let Y' := 0 ⊔ multUpdateY A X' st.2.2.1 lamY st.2.1
  (X', Y', softThresholdTensor (lamS / lamY) Y', lowRankUpdateQ X' rX)
theorem entfStep_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (st : EntfQuad I₀ J₀ K₀ r) : entfStep A lamS lamX lamY rX st =
      let X' := 0 ⊔ multUpdateX A st.2.1 st.2.2.2 lamX st.1
      let Y' := 0 ⊔ multUpdateY A X' st.2.2.1 lamY st.2.1
      (X', Y', softThresholdTensor (lamS / lamY) Y', lowRankUpdateQ X' rX) := rfl
theorem entfStep_fst_nonneg (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (st : EntfQuad I₀ J₀ K₀ r) : 0 ≤ (entfStep A lamS lamX lamY rX st).1 := le_sup_left
theorem entfStep_snd_nonneg (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (st : EntfQuad I₀ J₀ K₀ r) : 0 ≤ (entfStep A lamS lamX lamY rX st).2.1 := le_sup_left
theorem entfStep_isAbundanceNonneg (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ)
    (rX : ℕ) (st : EntfQuad I₀ J₀ K₀ r) :
    IsAbundanceNonneg (entfStep A lamS lamX lamY rX st).2.1 := le_sup_left
theorem entfStep_auxP_nonneg (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (st : EntfQuad I₀ J₀ K₀ r) : 0 ≤ (entfStep A lamS lamX lamY rX st).2.2.1 :=
  softThresholdTensor_nonneg _ le_sup_left
theorem entfStep_einsteinRank_Q_le (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ)
    (rX : ℕ) (st : EntfQuad I₀ J₀ K₀ r) :
    einsteinRank (entfStep A lamS lamX lamY rX st).2.2.2 ≤ rX := einsteinRank_lowRankUpdateQ_le _ rX
/-- `n`-step iterate `(entfStep A lamS lamX lamY rX)^[n] init` of the ENTF algorithm. -/
noncomputable def entfIter (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (n : ℕ) (init : EntfQuad I₀ J₀ K₀ r) : EntfQuad I₀ J₀ K₀ r :=
  (entfStep A lamS lamX lamY rX)^[n] init
theorem entfIter_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ) (n : ℕ)
    (init : EntfQuad I₀ J₀ K₀ r) :
    entfIter A lamS lamX lamY rX n init = (entfStep A lamS lamX lamY rX)^[n] init := rfl
@[simp] theorem entfIter_zero (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (init : EntfQuad I₀ J₀ K₀ r) : entfIter A lamS lamX lamY rX 0 init = init := rfl
theorem entfIter_succ (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ) (n : ℕ)
    (init : EntfQuad I₀ J₀ K₀ r) : entfIter A lamS lamX lamY rX (n + 1) init =
      entfStep A lamS lamX lamY rX (entfIter A lamS lamX lamY rX n init) :=
  Function.iterate_succ_apply' _ n init
/-- Every positive ENTF iterate `n + 1` satisfies `0 ≤ X_{n+1}` and `0 ≤ Y_{n+1}`. -/
theorem entfIter_nonneg_of_succ (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ)
    (n : ℕ) (init : EntfQuad I₀ J₀ K₀ r) :
    0 ≤ (entfIter A lamS lamX lamY rX (n + 1) init).1 ∧
      0 ≤ (entfIter A lamS lamX lamY rX (n + 1) init).2.1 := by
  rw [entfIter_succ]; exact ⟨le_sup_left, le_sup_left⟩
/-- Nonnegativity invariance of `(X_n, Y_n)` across all `n : ℕ` when `0 ≤ X_0` and `0 ≤ Y_0`. -/
theorem entfIter_nonneg (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY : ℝ) (rX : ℕ) (n : ℕ)
    {init : EntfQuad I₀ J₀ K₀ r} (hX : 0 ≤ init.1) (hY : 0 ≤ init.2.1) :
    0 ≤ (entfIter A lamS lamX lamY rX n init).1 ∧
      0 ≤ (entfIter A lamS lamX lamY rX n init).2.1 := by
  cases n with
  | zero => exact ⟨hX, hY⟩
  | succ m => exact entfIter_nonneg_of_succ A lamS lamX lamY rX m init
/-- Relative Frobenius stopping criterion with nonzero-denominator guards on `Xprev` and `Yprev`. -/
def IsStoppingMet (ε : ℝ) (Xprev Xcurr : EndmemberTensor I₀ r)
    (Yprev Ycurr : AbundanceTensor r J₀ K₀) : Prop :=
  0 < frobNorm Xprev ∧ 0 < frobNorm Yprev ∧
    frobNorm (Xcurr - Xprev) / frobNorm Xprev ≤ ε ∧ frobNorm (Ycurr - Yprev) / frobNorm Yprev ≤ ε
theorem isStoppingMet_def (ε : ℝ) (Xprev Xcurr : EndmemberTensor I₀ r)
    (Yprev Ycurr : AbundanceTensor r J₀ K₀) : IsStoppingMet ε Xprev Xcurr Yprev Ycurr =
      (0 < frobNorm Xprev ∧ 0 < frobNorm Yprev ∧ frobNorm (Xcurr - Xprev) / frobNorm Xprev ≤ ε ∧
        frobNorm (Ycurr - Yprev) / frobNorm Yprev ≤ ε) := rfl
@[simp, grind =] theorem isStoppingMet_iff {ε : ℝ} {Xprev Xcurr : EndmemberTensor I₀ r}
    {Yprev Ycurr : AbundanceTensor r J₀ K₀} : IsStoppingMet ε Xprev Xcurr Yprev Ycurr ↔
      0 < frobNorm Xprev ∧ 0 < frobNorm Yprev ∧ frobNorm (Xcurr - Xprev) / frobNorm Xprev ≤ ε ∧
        frobNorm (Ycurr - Yprev) / frobNorm Yprev ≤ ε := Iff.rfl
theorem isStoppingMet_self {ε : ℝ} (hε : 0 ≤ ε) {X : EndmemberTensor I₀ r} (hX : X ≠ 0)
    {Y : AbundanceTensor r J₀ K₀} (hY : Y ≠ 0) : IsStoppingMet ε X X Y Y :=
  ⟨(frobNorm_nonneg X).lt_of_ne' (frobNorm_eq_zero_iff.not.mpr hX),
    (frobNorm_nonneg Y).lt_of_ne' (frobNorm_eq_zero_iff.not.mpr hY), by simp [hε], by simp [hε]⟩
/-- Chang–Heinz spectral-band augmentation appending a constant band `γ` to `A`. -/
def augmentHyperspectral (A : HyperspectralTensor I₀ J₀ K₀) (γ : ℝ) :
    HyperspectralTensor (I₀ + 1) J₀ K₀ := fun idx ↦
  let p := splitIdxEquiv ![I₀ + 1] ![J₀, K₀] idx
  Fin.lastCases γ (fun i₀ : Fin I₀ ↦ A (joinIdx ((singleIdxEquiv I₀).symm i₀) p.2))
    (singleIdxEquiv (I₀ + 1) p.1)
theorem augmentHyperspectral_def (A : HyperspectralTensor I₀ J₀ K₀) (γ : ℝ) :
    augmentHyperspectral A γ = fun idx ↦
      let p := splitIdxEquiv ![I₀ + 1] ![J₀, K₀] idx
      Fin.lastCases γ (fun i₀ : Fin I₀ ↦ A (joinIdx ((singleIdxEquiv I₀).symm i₀) p.2))
        (singleIdxEquiv (I₀ + 1) p.1) := rfl
@[simp, grind =] theorem augmentHyperspectral_apply_castSucc (A : HyperspectralTensor I₀ J₀ K₀)
    (γ : ℝ) (i₀ : Fin I₀) (jk : MultiIdx ![J₀, K₀]) :
    augmentHyperspectral A γ (joinIdx ((singleIdxEquiv (I₀ + 1)).symm i₀.castSucc) jk) =
      A (joinIdx ((singleIdxEquiv I₀).symm i₀) jk) := by simp [augmentHyperspectral_def]
@[simp, grind =] theorem augmentHyperspectral_apply_last (A : HyperspectralTensor I₀ J₀ K₀) (γ : ℝ)
    (jk : MultiIdx ![J₀, K₀]) :
    augmentHyperspectral A γ (joinIdx ((singleIdxEquiv (I₀ + 1)).symm (Fin.last I₀)) jk) = γ := by
  simp [augmentHyperspectral_def]
theorem augmentHyperspectral_nonneg {A : HyperspectralTensor I₀ J₀ K₀} {γ : ℝ}
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) : 0 ≤ augmentHyperspectral A γ := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]; intro i jk
  obtain ⟨k, rfl⟩ := (singleIdxEquiv (I₀ + 1)).symm.surjective i
  refine Fin.lastCases (by simp [hγ]) (fun i₀ ↦ ?_) k
  rw [augmentHyperspectral_apply_castSucc]; exact hA _
/-- Chang–Heinz endmember augmentation appending a constant row `γ` to `X`. -/
def augmentEndmember (X : EndmemberTensor I₀ r) (γ : ℝ) : EndmemberTensor (I₀ + 1) r := fun idx ↦
  let p := splitIdxEquiv ![I₀ + 1] ![r] idx
  Fin.lastCases γ (fun i₀ : Fin I₀ ↦ X (joinIdx ((singleIdxEquiv I₀).symm i₀) p.2))
    (singleIdxEquiv (I₀ + 1) p.1)
theorem augmentEndmember_def (X : EndmemberTensor I₀ r) (γ : ℝ) :
    augmentEndmember X γ = fun idx ↦
      let p := splitIdxEquiv ![I₀ + 1] ![r] idx
      Fin.lastCases γ (fun i₀ : Fin I₀ ↦ X (joinIdx ((singleIdxEquiv I₀).symm i₀) p.2))
        (singleIdxEquiv (I₀ + 1) p.1) := rfl
@[simp, grind =] theorem augmentEndmember_apply_castSucc (X : EndmemberTensor I₀ r) (γ : ℝ)
    (i₀ : Fin I₀) (l : MultiIdx ![r]) :
    augmentEndmember X γ (joinIdx ((singleIdxEquiv (I₀ + 1)).symm i₀.castSucc) l) =
      X (joinIdx ((singleIdxEquiv I₀).symm i₀) l) := by simp [augmentEndmember_def]
@[simp, grind =] theorem augmentEndmember_apply_last (X : EndmemberTensor I₀ r) (γ : ℝ)
    (l : MultiIdx ![r]) :
    augmentEndmember X γ (joinIdx ((singleIdxEquiv (I₀ + 1)).symm (Fin.last I₀)) l) = γ := by
  simp [augmentEndmember_def]
theorem augmentEndmember_nonneg {X : EndmemberTensor I₀ r} {γ : ℝ}
    (hX : 0 ≤ X) (hγ : 0 ≤ γ) : 0 ≤ augmentEndmember X γ := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]; intro i l
  obtain ⟨k, rfl⟩ := (singleIdxEquiv (I₀ + 1)).symm.surjective i
  refine Fin.lastCases (by simp [hγ]) (fun i₀ ↦ ?_) k
  rw [augmentEndmember_apply_castSucc]; exact hX _
theorem einsteinProd_augmentEndmember_castSucc (X : EndmemberTensor I₀ r) (γ : ℝ)
    (Y : AbundanceTensor r J₀ K₀) (i₀ : Fin I₀) (jk : MultiIdx ![J₀, K₀]) :
    einsteinProd (augmentEndmember X γ) Y
        (joinIdx ((singleIdxEquiv (I₀ + 1)).symm i₀.castSucc) jk) =
      einsteinProd X Y (joinIdx ((singleIdxEquiv I₀).symm i₀) jk) := by
  simp [einsteinProd_apply_joinIdx]
theorem einsteinProd_augmentEndmember_last (X : EndmemberTensor I₀ r) (γ : ℝ)
    (Y : AbundanceTensor r J₀ K₀) (jk : MultiIdx ![J₀, K₀]) :
    einsteinProd (augmentEndmember X γ) Y
        (joinIdx ((singleIdxEquiv (I₀ + 1)).symm (Fin.last I₀)) jk) =
      γ * firstModeVecProd Y 1 jk := by
  rw [einsteinProd_apply_joinIdx, firstModeVecProd_apply, ← (singleIdxEquiv r).symm.sum_comp]
  simp [Finset.mul_sum]
/-- Exact Pythagorean residual splitting for Chang–Heinz ASC augmentation. -/
theorem frobNorm_augmentHyperspectral_sub_sq (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) (γ : ℝ) :
    frobNorm (augmentHyperspectral A γ - einsteinProd (augmentEndmember X γ) Y) ^ 2 =
      frobNorm (A - einsteinProd X Y) ^ 2 + γ ^ 2 * frobNorm (1 - firstModeVecProd Y 1) ^ 2 := by
  rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, sum_multiIdx_append, sum_multiIdx_append,
    ← (singleIdxEquiv (I₀ + 1)).symm.sum_comp, ← (singleIdxEquiv I₀).symm.sum_comp,
    Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun jk _ ↦ by simp
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jk _ ↦ ?_
    simp only [Pi.sub_apply, Pi.one_apply, augmentHyperspectral_apply_last,
      einsteinProd_augmentEndmember_last]; ring
/-- For `γ ≠ 0`, exact augmented factorization holds if and only if both `A = X *_1 Y` and
`IsAbundanceSumToOne Y` hold simultaneously. -/
theorem augmentHyperspectral_eq_einsteinProd_iff (A : HyperspectralTensor I₀ J₀ K₀)
    (X : EndmemberTensor I₀ r) (Y : AbundanceTensor r J₀ K₀) {γ : ℝ} (hγ : γ ≠ 0) :
    augmentHyperspectral A γ = einsteinProd (augmentEndmember X γ) Y ↔
      A = einsteinProd X Y ∧ IsAbundanceSumToOne Y := by
  have hsq_zero {d : ℕ} {D : Fin d → ℕ} (Z : Tensor D) : frobNorm Z ^ 2 = 0 ↔ Z = 0 :=
    sq_eq_zero_iff.trans frobNorm_eq_zero_iff
  rw [← sub_eq_zero (a := augmentHyperspectral A γ), ← hsq_zero,
    frobNorm_augmentHyperspectral_sub_sq, isAbundanceSumToOne_iff]
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have h1 : 0 ≤ frobNorm (A - einsteinProd X Y) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ frobNorm (1 - firstModeVecProd Y 1) ^ 2 := sq_nonneg _
  refine ⟨fun h ↦ ?_, fun ⟨hA, hY⟩ ↦ by simp [hA, hY]⟩
  exact ⟨sub_eq_zero.mp ((hsq_zero _).mp (by nlinarith)),
    (sub_eq_zero.mp ((hsq_zero _).mp (by nlinarith))).symm⟩
end AlgorithmAndAugmentation

/-! ### 6. Sparsity Parameter and Spectral/Spatial Recovery Quality Functionals -/

section QualityMetrics
variable {I₀ J₀ K₀ r : ℕ}

/-- Two-dimensional spatial slice `A(i, :, :) : Tensor ![J₀, K₀]` of band `i : Fin I₀`. -/
def bandSlice (A : HyperspectralTensor I₀ J₀ K₀) (i : Fin I₀) : Tensor ![J₀, K₀] :=
  leftSlice A ((singleIdxEquiv I₀).symm i)
theorem bandSlice_def (A : HyperspectralTensor I₀ J₀ K₀) (i : Fin I₀) :
    bandSlice A i = leftSlice A ((singleIdxEquiv I₀).symm i) := rfl
@[simp, grind =] theorem bandSlice_apply (A : HyperspectralTensor I₀ J₀ K₀) (i : Fin I₀)
    (jk : MultiIdx ![J₀, K₀]) :
    bandSlice A i jk = A (joinIdx ((singleIdxEquiv I₀).symm i) jk) := rfl
/-- Cauchy–Schwarz bound `‖B‖₁ ≤ √(J₀ K₀) ‖B‖_F` on a two-mode spatial slice. -/
theorem tensorL1_band_le_sqrt_mul_frobNorm (B : Tensor ![J₀, K₀]) :
    tensorL1 B ≤ Real.sqrt (J₀ * K₀ : ℝ) * frobNorm B := by
  simpa [Fin.prod_univ_two] using tensorL1_le_sqrt_prod_mul_frobNorm B

/-- Data-driven Hoyer-type band sparsity parameter `λ_s` summed across the `I₀` spectral bands. -/
noncomputable def bandSparsityParam (A : HyperspectralTensor I₀ J₀ K₀) : ℝ :=
  ∑ i : Fin I₀,
    (Real.sqrt (J₀ * K₀ : ℝ) - tensorL1 (bandSlice A i) / frobNorm (bandSlice A i)) /
      ((Real.sqrt (J₀ * K₀ : ℝ) - 1) * Real.sqrt (I₀ : ℝ))
theorem bandSparsityParam_def (A : HyperspectralTensor I₀ J₀ K₀) :
    bandSparsityParam A = ∑ i : Fin I₀,
      (Real.sqrt (J₀ * K₀ : ℝ) - tensorL1 (bandSlice A i) / frobNorm (bandSlice A i)) /
        ((Real.sqrt (J₀ * K₀ : ℝ) - 1) * Real.sqrt (I₀ : ℝ)) := rfl
/-- The band sparsity parameter `bandSparsityParam A` is nonnegative for every tensor `A`. -/
theorem bandSparsityParam_nonneg (A : HyperspectralTensor I₀ J₀ K₀) :
    0 ≤ bandSparsityParam A := by
  rw [bandSparsityParam_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases Nat.lt_trichotomy (J₀ * K₀) 1 with h0 | h1 | hgt
  · have hJK : J₀ * K₀ = 0 := Nat.lt_one_iff.mp h0
    have hempty : IsEmpty (MultiIdx ![J₀, K₀]) := by
      rw [← Fintype.card_eq_zero_iff, card_multiIdx]; simpa [Fin.prod_univ_two] using hJK
    have hB0 : bandSlice A i = 0 := Subsingleton.elim _ _
    have hcast : (J₀ : ℝ) * (K₀ : ℝ) = 0 := by exact_mod_cast hJK
    rw [hB0, hcast]; simp
  · have hcast : (J₀ : ℝ) * (K₀ : ℝ) = 1 := by exact_mod_cast h1
    rw [hcast]; simp
  · have hcast : (1 : ℝ) < (J₀ : ℝ) * (K₀ : ℝ) := by exact_mod_cast hgt
    have hsqrt_gt : 1 < Real.sqrt (J₀ * K₀ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hcast
    refine div_nonneg ?_ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    by_cases hB : bandSlice A i = 0
    · rw [hB, tensorL1_zero, frobNorm_zero, zero_div, sub_zero]; exact Real.sqrt_nonneg _
    · have hnorm_pos : 0 < frobNorm (bandSlice A i) :=
        (frobNorm_nonneg _).lt_of_ne' (frobNorm_eq_zero_iff.not.mpr hB)
      linarith [(div_le_iff₀ hnorm_pos).mpr (tensorL1_band_le_sqrt_mul_frobNorm (bandSlice A i))]

/-- When every spectral band slice of `A` is nonzero, `1 < J₀ * K₀`, and `0 < I₀`, the sparsity
parameter satisfies `bandSparsityParam A ≤ √I₀`. -/
theorem bandSparsityParam_le_sqrt (A : HyperspectralTensor I₀ J₀ K₀) (hI : 0 < I₀)
    (hJK : 1 < J₀ * K₀) (hbands : ∀ i : Fin I₀, bandSlice A i ≠ 0) :
    bandSparsityParam A ≤ Real.sqrt (I₀ : ℝ) := by
  have hI_pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI
  have hsqrtI_pos : 0 < Real.sqrt (I₀ : ℝ) := Real.sqrt_pos.mpr hI_pos
  have hsqrtJK_sub_pos : 0 < Real.sqrt (J₀ * K₀ : ℝ) - 1 := by
    have h1 : 1 < Real.sqrt (J₀ * K₀ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hJK)
    linarith
  have hden_pos : 0 < (Real.sqrt (J₀ * K₀ : ℝ) - 1) * Real.sqrt (I₀ : ℝ) :=
    mul_pos hsqrtJK_sub_pos hsqrtI_pos
  rw [bandSparsityParam_def]
  have hterm (i : Fin I₀) :
      (Real.sqrt (J₀ * K₀ : ℝ) - tensorL1 (bandSlice A i) / frobNorm (bandSlice A i)) /
          ((Real.sqrt (J₀ * K₀ : ℝ) - 1) * Real.sqrt (I₀ : ℝ)) ≤ 1 / Real.sqrt (I₀ : ℝ) := by
    have hnorm_pos : 0 < frobNorm (bandSlice A i) :=
      (frobNorm_nonneg _).lt_of_ne' (frobNorm_eq_zero_iff.not.mpr (hbands i))
    have hone_le := (one_le_div hnorm_pos).mpr (frobNorm_le_tensorL1 (bandSlice A i))
    refine (div_le_div_of_nonneg_right (sub_le_sub_left hone_le _) hden_pos.le).trans_eq ?_
    field_simp [hsqrtJK_sub_pos.ne', hsqrtI_pos.ne']
  calc _ ≤ ∑ _ : Fin I₀, (1 / Real.sqrt (I₀ : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (I₀ : ℝ) * (1 / Real.sqrt (I₀ : ℝ)) := by simp
    _ = Real.sqrt (I₀ : ℝ) := by
      have hsq := Real.mul_self_sqrt hI_pos.le; field_simp [hsqrtI_pos.ne']; linarith
/-- Normalized Frobenius reconstruction error `‖A - Ahat‖_F / (I₀ J₀ K₀)`. -/
noncomputable def tensorMSE (A Ahat : HyperspectralTensor I₀ J₀ K₀) : ℝ :=
  frobNorm (A - Ahat) / (I₀ * J₀ * K₀ : ℝ)
theorem tensorMSE_def (A Ahat : HyperspectralTensor I₀ J₀ K₀) :
    tensorMSE A Ahat = frobNorm (A - Ahat) / (I₀ * J₀ * K₀ : ℝ) := rfl
@[simp] theorem tensorMSE_self (A : HyperspectralTensor I₀ J₀ K₀) : tensorMSE A A = 0 := by
  simp [tensorMSE_def]
theorem tensorMSE_nonneg (A Ahat : HyperspectralTensor I₀ J₀ K₀) : 0 ≤ tensorMSE A Ahat :=
  div_nonneg (frobNorm_nonneg _) (by positivity)
theorem tensorMSE_comm (A Ahat : HyperspectralTensor I₀ J₀ K₀) :
    tensorMSE A Ahat = tensorMSE Ahat A := by rw [tensorMSE_def, tensorMSE_def, frobNorm_sub_comm]
theorem tensorMSE_triangle (A B C : HyperspectralTensor I₀ J₀ K₀) :
    tensorMSE A C ≤ tensorMSE A B + tensorMSE B C := by
  rw [tensorMSE_def, tensorMSE_def, tensorMSE_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsplit : A - C = (A - B) + (B - C) := by abel
  rw [hsplit]; exact frobNorm_add_le (A - B) (B - C)
theorem tensorMSE_eq_zero_iff {A Ahat : HyperspectralTensor I₀ J₀ K₀}
    (hI : 0 < I₀) (hJ : 0 < J₀) (hK : 0 < K₀) : tensorMSE A Ahat = 0 ↔ A = Ahat := by
  have hpos : (0 : ℝ) < (I₀ : ℝ) * J₀ * K₀ := by positivity
  rw [tensorMSE_def, div_eq_zero_iff, or_iff_left hpos.ne', frobNorm_eq_zero_iff, sub_eq_zero]
/-- Normalized Frobenius abundance error `‖Y - Yhat‖_F / (I₀ J₀ K₀)`. -/
noncomputable def abundanceMSE (I₀ : ℕ) (Y Yhat : AbundanceTensor r J₀ K₀) : ℝ :=
  frobNorm (Y - Yhat) / (I₀ * J₀ * K₀ : ℝ)
theorem abundanceMSE_def (I₀ : ℕ) (Y Yhat : AbundanceTensor r J₀ K₀) :
    abundanceMSE I₀ Y Yhat = frobNorm (Y - Yhat) / (I₀ * J₀ * K₀ : ℝ) := rfl
@[simp] theorem abundanceMSE_self (I₀ : ℕ) (Y : AbundanceTensor r J₀ K₀) :
    abundanceMSE I₀ Y Y = 0 := by simp [abundanceMSE_def]
theorem abundanceMSE_nonneg (I₀ : ℕ) (Y Yhat : AbundanceTensor r J₀ K₀) :
    0 ≤ abundanceMSE I₀ Y Yhat := div_nonneg (frobNorm_nonneg _) (by positivity)
theorem abundanceMSE_comm (I₀ : ℕ) (Y Yhat : AbundanceTensor r J₀ K₀) :
    abundanceMSE I₀ Y Yhat = abundanceMSE I₀ Yhat Y := by
  rw [abundanceMSE_def, abundanceMSE_def, frobNorm_sub_comm]
theorem abundanceMSE_triangle (I₀ : ℕ) (Y₁ Y₂ Y₃ : AbundanceTensor r J₀ K₀) :
    abundanceMSE I₀ Y₁ Y₃ ≤ abundanceMSE I₀ Y₁ Y₂ + abundanceMSE I₀ Y₂ Y₃ := by
  rw [abundanceMSE_def, abundanceMSE_def, abundanceMSE_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsplit : Y₁ - Y₃ = (Y₁ - Y₂) + (Y₂ - Y₃) := by abel
  rw [hsplit]; exact frobNorm_add_le (Y₁ - Y₂) (Y₂ - Y₃)
theorem abundanceMSE_eq_zero_iff {Y Yhat : AbundanceTensor r J₀ K₀}
    (hI : 0 < I₀) (hJ : 0 < J₀) (hK : 0 < K₀) : abundanceMSE I₀ Y Yhat = 0 ↔ Y = Yhat := by
  have hpos : (0 : ℝ) < (I₀ : ℝ) * J₀ * K₀ := by positivity
  rw [abundanceMSE_def, div_eq_zero_iff, or_iff_left hpos.ne', frobNorm_eq_zero_iff, sub_eq_zero]
/-- Spectral Angle Mapper `SAM_j` for the `j`-th endmember column of `X` and `Xhat`. -/
noncomputable def endmemberSAM (X Xhat : EndmemberTensor I₀ r) (j : Fin r) : ℝ :=
  let x := rightSlice X ((singleIdxEquiv r).symm j)
  let xhat := rightSlice Xhat ((singleIdxEquiv r).symm j)
  Real.arccos (tensorInner x xhat / (frobNorm x * frobNorm xhat))
theorem endmemberSAM_def (X Xhat : EndmemberTensor I₀ r) (j : Fin r) :
    endmemberSAM X Xhat j =
      let x := rightSlice X ((singleIdxEquiv r).symm j)
      let xhat := rightSlice Xhat ((singleIdxEquiv r).symm j)
      Real.arccos (tensorInner x xhat / (frobNorm x * frobNorm xhat)) := rfl
/-- Mean Spectral Angle Mapper `(1 / r) ∑ j, endmemberSAM X Xhat j` across all `r` endmembers. -/
noncomputable def meanSAM (X Xhat : EndmemberTensor I₀ r) : ℝ :=
  (1 / (r : ℝ)) * ∑ j : Fin r, endmemberSAM X Xhat j
theorem meanSAM_def (X Xhat : EndmemberTensor I₀ r) :
    meanSAM X Xhat = (1 / (r : ℝ)) * ∑ j : Fin r, endmemberSAM X Xhat j := rfl
theorem endmemberSAM_nonneg (X Xhat : EndmemberTensor I₀ r) (j : Fin r) :
    0 ≤ endmemberSAM X Xhat j := Real.arccos_nonneg _
theorem endmemberSAM_le_pi (X Xhat : EndmemberTensor I₀ r) (j : Fin r) :
    endmemberSAM X Xhat j ≤ Real.pi := Real.arccos_le_pi _
theorem meanSAM_nonneg (X Xhat : EndmemberTensor I₀ r) : 0 ≤ meanSAM X Xhat :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ endmemberSAM_nonneg X Xhat j)
theorem meanSAM_le_pi (X Xhat : EndmemberTensor I₀ r) : meanSAM X Xhat ≤ Real.pi := by
  rw [meanSAM_def]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Real.pi_pos.le]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    calc (1 / (r : ℝ)) * ∑ j : Fin r, endmemberSAM X Xhat j
        ≤ (1 / (r : ℝ)) * ∑ _ : Fin r, Real.pi :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ endmemberSAM_le_pi X Xhat j)
            (by positivity)
      _ = Real.pi := by simp [hr_pos.ne']
theorem endmemberSAM_comm (X Xhat : EndmemberTensor I₀ r) (j : Fin r) :
    endmemberSAM X Xhat j = endmemberSAM Xhat X j := by
  rw [endmemberSAM_def, endmemberSAM_def]; dsimp only
  rw [tensorInner_comm, mul_comm (frobNorm _)]
theorem meanSAM_comm (X Xhat : EndmemberTensor I₀ r) : meanSAM X Xhat = meanSAM Xhat X := by
  simp only [meanSAM_def, endmemberSAM_comm X Xhat]
/-- Nonnegative endmembers have acute spectral angle `endmemberSAM X Xhat j ≤ π / 2`. -/
theorem endmemberSAM_le_pi_div_two_of_nonneg {X Xhat : EndmemberTensor I₀ r}
    (hX : 0 ≤ X) (hXhat : 0 ≤ Xhat) (j : Fin r) : endmemberSAM X Xhat j ≤ Real.pi / 2 := by
  rw [endmemberSAM_def]; dsimp only; rw [Real.arccos_le_pi_div_two]
  refine div_nonneg (Finset.sum_nonneg fun idx _ ↦ mul_nonneg
    (nonneg_iff_forall_rightSlice.mp hX _ idx) (nonneg_iff_forall_rightSlice.mp hXhat _ idx))
    (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
/-- Positive scale invariance of `endmemberSAM` in both endmember arguments. -/
theorem endmemberSAM_smul_pos (X Xhat : EndmemberTensor I₀ r) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (j : Fin r) :
    endmemberSAM (a • X) (b • Xhat) j = endmemberSAM X Xhat j := by
  let x := rightSlice X ((singleIdxEquiv r).symm j)
  let xhat := rightSlice Xhat ((singleIdxEquiv r).symm j)
  rw [endmemberSAM_def, endmemberSAM_def]; dsimp only
  rw [rightSlice_smul, rightSlice_smul, tensorInner_smul_left, tensorInner_smul_right,
    frobNorm_smul, frobNorm_smul, abs_of_pos ha, abs_of_pos hb]; congr 1
  change a * (b * tensorInner x xhat) / (a * frobNorm x * (b * frobNorm xhat)) =
    tensorInner x xhat / (frobNorm x * frobNorm xhat)
  have hab : a * b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  calc a * (b * tensorInner x xhat) / (a * frobNorm x * (b * frobNorm xhat))
      = (a * b) * tensorInner x xhat / ((a * b) * (frobNorm x * frobNorm xhat)) := by ring
    _ = _ := mul_div_mul_left _ _ hab
theorem meanSAM_smul_pos (X Xhat : EndmemberTensor I₀ r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    meanSAM (a • X) (b • Xhat) = meanSAM X Xhat := by
  simp only [meanSAM_def, endmemberSAM_smul_pos X Xhat ha hb]
/-- For nonzero `j`-th endmember columns, `endmemberSAM X Xhat j = 0` if and only if the `j`-th
column of `Xhat` is a strictly positive real scalar multiple of the `j`-th column of `X`. -/
theorem endmemberSAM_eq_zero_iff {X Xhat : EndmemberTensor I₀ r} {j : Fin r}
    (hx : rightSlice X ((singleIdxEquiv r).symm j) ≠ 0)
    (hxhat : rightSlice Xhat ((singleIdxEquiv r).symm j) ≠ 0) :
    endmemberSAM X Xhat j = 0 ↔
      ∃ c : ℝ, 0 < c ∧ rightSlice Xhat ((singleIdxEquiv r).symm j) =
        c • rightSlice X ((singleIdxEquiv r).symm j) := by
  let x := rightSlice X ((singleIdxEquiv r).symm j)
  let xhat := rightSlice Xhat ((singleIdxEquiv r).symm j)
  have hx_pos : 0 < frobNorm x := (frobNorm_nonneg x).lt_of_ne' (frobNorm_eq_zero_iff.not.mpr hx)
  have hxhat_pos : 0 < frobNorm xhat :=
    (frobNorm_nonneg xhat).lt_of_ne' (frobNorm_eq_zero_iff.not.mpr hxhat)
  have hprod_pos : 0 < frobNorm x * frobNorm xhat := mul_pos hx_pos hxhat_pos
  have hcs_le : tensorInner x xhat / (frobNorm x * frobNorm xhat) ≤ 1 := (div_le_one hprod_pos).mpr
    ((le_abs_self (tensorInner x xhat)).trans (abs_tensorInner_le_mul_frobNorm x xhat))
  rw [endmemberSAM_def]
  change Real.arccos (tensorInner x xhat / (frobNorm x * frobNorm xhat)) = 0 ↔
    ∃ c : ℝ, 0 < c ∧ xhat = c • x
  rw [Real.arccos_eq_zero]; refine ⟨fun hge ↦ ?_, ?_⟩
  · have hinner : tensorInner x xhat = frobNorm x * frobNorm xhat :=
      (div_eq_one_iff_eq hprod_pos.ne').mp (le_antisymm hcs_le hge)
    let c : ℝ := frobNorm xhat / frobNorm x
    refine ⟨c, div_pos hxhat_pos hx_pos, sub_eq_zero.mp (frobNorm_eq_zero_iff.mp ?_)⟩
    refine sq_eq_zero_iff.mp ?_
    rw [frobNorm_sub_sq, tensorInner_smul_right, frobNorm_smul,
      abs_of_pos (div_pos hxhat_pos hx_pos), tensorInner_comm xhat x, hinner]
    dsimp [c]; field_simp [hx_pos.ne']; ring
  · rintro ⟨c, hc, hscale⟩
    rw [hscale, tensorInner_smul_right, ← frobNorm_sq_eq_tensorInner, frobNorm_smul, abs_of_pos hc]
    have h1 : c * frobNorm x ^ 2 / (frobNorm x * (c * frobNorm x)) = 1 := by
      field_simp [hx_pos.ne', hc.ne']
    linarith
end QualityMetrics

end Papers.arxiv_2406_11471
