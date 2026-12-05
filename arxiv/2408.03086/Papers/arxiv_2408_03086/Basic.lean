/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Hilbert–Schmidt Algebra, Matrix Identifications, Operator Cones, and Partial Traces

Foundational Hilbert-space, Hilbert–Schmidt operator, operator-cone, tensor-product, and
partial-trace definitions and lemmas for `GCI_8.tex`
(arXiv:2408.03086).

## Main declarations

- **Hilbert–Schmidt algebra and bases**: `hsInner`, `IsHSOrthonormal`, `IsHSOrthonormalBasis`,
  `hs_sum_repr`, `matrixUnitOp`, `matrixUnitBasis`, `opToMatrix`, `opToCStarMatrix`.
- **Operator subspaces, cones, and superoperator properties**: `hermitianSubspace`,
  `tracelessHermitianSubspace`, `IsDensityOp`, `IsUnitaryOp`, `IsHermiticityPreserving`,
  `IsTracePreservingOp`, `IsTraceAnnihilatingOp`.
- **Tensor identification and partial traces**: `tensorOpEquiv`, `partialTraceTwo`,
  `partialTraceOne`.

## Source correspondence

Cites `GCI_8.tex`:  (`hsInner`),
 (`tensorOpEquiv`),  (`partialTraceTwo`,
`partialTraceOne`),  (`matrixUnitBasis`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Kronecker Matrix
  MatrixOrder TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Hilbert–Schmidt space, bases, matrix identifications, and operator cones -/

section HilbertSchmidt
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The Hilbert–Schmidt inner product $\langle X \mid Y \rangle = \mathrm{Tr}(X^* Y)$ on
endomorphisms of a finite-dimensional complex inner product space. -/
def hsInner (X Y : H →ₗ[ℂ] H) : ℂ := (star X ∘ₗ Y).trace ℂ H

theorem hsInner_def (X Y : H →ₗ[ℂ] H) : hsInner X Y = (star X ∘ₗ Y).trace ℂ H := rfl
@[simp, grind =] theorem hsInner_zero_left (Y : H →ₗ[ℂ] H) :
    hsInner (0 : H →ₗ[ℂ] H) Y = 0 := by simp [hsInner_def]
@[simp, grind =] theorem hsInner_zero_right (X : H →ₗ[ℂ] H) :
    hsInner X (0 : H →ₗ[ℂ] H) = 0 := by simp [hsInner_def]
@[simp, grind =] theorem hsInner_add_left (X₁ X₂ Y : H →ₗ[ℂ] H) :
    hsInner (X₁ + X₂) Y = hsInner X₁ Y + hsInner X₂ Y := by
  simp [hsInner_def, LinearMap.add_comp, map_add]
@[simp, grind =] theorem hsInner_add_right (X Y₁ Y₂ : H →ₗ[ℂ] H) :
    hsInner X (Y₁ + Y₂) = hsInner X Y₁ + hsInner X Y₂ := by
  simp [hsInner_def, LinearMap.comp_add, map_add]
@[simp, grind =] theorem hsInner_sub_left (X₁ X₂ Y : H →ₗ[ℂ] H) :
    hsInner (X₁ - X₂) Y = hsInner X₁ Y - hsInner X₂ Y := by
  simp [hsInner_def, LinearMap.sub_comp, map_sub]
@[simp, grind =] theorem hsInner_sub_right (X Y₁ Y₂ : H →ₗ[ℂ] H) :
    hsInner X (Y₁ - Y₂) = hsInner X Y₁ - hsInner X Y₂ := by
  simp [hsInner_def, LinearMap.comp_sub, map_sub]
@[simp, grind =] theorem hsInner_smul_left (c : ℂ) (X Y : H →ₗ[ℂ] H) :
    hsInner (c • X) Y = star c * hsInner X Y := by
  simp [hsInner_def, star_smul, LinearMap.smul_comp]
@[simp, grind =] theorem hsInner_smul_right (c : ℂ) (X Y : H →ₗ[ℂ] H) :
    hsInner X (c • Y) = c * hsInner X Y := by simp [hsInner_def, LinearMap.comp_smul]
@[simp, grind =] theorem hsInner_sum_left {ι : Type*} (s : Finset ι) (X : ι → H →ₗ[ℂ] H)
    (Y : H →ₗ[ℂ] H) : hsInner (∑ i ∈ s, X i) Y = ∑ i ∈ s, hsInner (X i) Y := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]
@[simp, grind =] theorem hsInner_sum_right {ι : Type*} (s : Finset ι) (X : H →ₗ[ℂ] H)
    (Y : ι → H →ₗ[ℂ] H) : hsInner X (∑ i ∈ s, Y i) = ∑ i ∈ s, hsInner X (Y i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]

/-- Conjugate symmetry of `hsInner`: $\overline{\langle X \mid Y \rangle} =
\langle Y \mid X \rangle$. -/
theorem hsInner_conj_symm (X Y : H →ₗ[ℂ] H) : star (hsInner X Y) = hsInner Y X := by
  rw [hsInner_def, hsInner_def]
  change (starRingEnd ℂ) ((star X ∘ₗ Y).trace ℂ H) = (star Y ∘ₗ X).trace ℂ H
  rw [← LinearMap.trace_adjoint, ← LinearMap.star_eq_adjoint]
  change (star (star X * Y)).trace ℂ H = (star Y * X).trace ℂ H; rw [star_mul, star_star]
@[simp] theorem hsInner_one_left (Y : H →ₗ[ℂ] H) : hsInner (1 : H →ₗ[ℂ] H) Y = Y.trace ℂ H := by
  rw [hsInner_def, star_one, Module.End.one_eq_id, LinearMap.id_comp]
@[simp] theorem hsInner_one_right (X : H →ₗ[ℂ] H) :
    hsInner X (1 : H →ₗ[ℂ] H) = star (X.trace ℂ H) := by rw [← hsInner_conj_symm, hsInner_one_left]
/-- Left composition moves to the right slot as the adjoint in `hsInner`. -/
theorem hsInner_comp_left (A X Y : H →ₗ[ℂ] H) : hsInner (A ∘ₗ X) Y = hsInner X (star A ∘ₗ Y) := by
  simp only [hsInner_def]
  change (star (A * X) * Y).trace ℂ H = (star X * (star A * Y)).trace ℂ H; rw [star_mul, mul_assoc]
/-- Right composition moves to the right slot as right multiplication by the adjoint. -/
theorem hsInner_comp_right (A X Y : H →ₗ[ℂ] H) : hsInner (X ∘ₗ A) Y = hsInner X (Y ∘ₗ star A) := by
  simp only [hsInner_def]
  change (star (X * A) * Y).trace ℂ H = (star X * (Y * star A)).trace ℂ H
  rw [star_mul, mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc]
/-- Coordinate formula for `hsInner` in an orthonormal basis of $H$. -/
theorem hsInner_eq_sum_inner {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (X Y : H →ₗ[ℂ] H) : hsInner X Y = ∑ i, ⟪X (e i), Y (e i)⟫_ℂ := by
  rw [hsInner_def, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
/-- Diagonal Hilbert–Schmidt pairing as the sum of squared norms on an orthonormal basis. -/
theorem hsInner_self_eq_sum_norm_sq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (X : H →ₗ[ℂ] H) : hsInner X X = ∑ i, ((‖X (e i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [hsInner_eq_sum_inner e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
@[simp] theorem hsInner_self_im (X : H →ₗ[ℂ] H) : (hsInner X X).im = 0 := by
  let b := stdOrthonormalBasis ℂ H; rw [hsInner_self_eq_sum_norm_sq b, Complex.im_sum]
  exact Finset.sum_eq_zero fun _ _ ↦ Complex.ofReal_im _
/-- Nonnegativity of the real part of $\langle X \mid X \rangle$. -/
theorem hsInner_self_re_nonneg (X : H →ₗ[ℂ] H) : 0 ≤ (hsInner X X).re := by
  let b := stdOrthonormalBasis ℂ H; rw [hsInner_self_eq_sum_norm_sq b, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [Complex.ofReal_re]; exact sq_nonneg _
@[simp] theorem hsInner_self_eq_zero_iff (X : H →ₗ[ℂ] H) : hsInner X X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  let b := stdOrthonormalBasis ℂ H; rw [hsInner_self_eq_sum_norm_sq b] at h
  have hre : ∑ i, ‖X (b i)‖ ^ 2 = 0 := by
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hre
  exact b.toBasis.ext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hre i (Finset.mem_univ i)))
/-- Left extensionality for `hsInner`. -/
theorem hsInner_ext_left {X Y : H →ₗ[ℂ] H} (h : ∀ Z, hsInner Z X = hsInner Z Y) : X = Y := by
  rw [← sub_eq_zero, ← hsInner_self_eq_zero_iff, hsInner_sub_right, h (X - Y), sub_self]
/-- Right extensionality for `hsInner`. -/
theorem hsInner_ext_right {X Y : H →ₗ[ℂ] H} (h : ∀ Z, hsInner X Z = hsInner Y Z) : X = Y := by
  rw [← sub_eq_zero, ← hsInner_self_eq_zero_iff, hsInner_sub_left, h (X - Y), sub_self]
/-- A family `F : ι → H →ₗ[ℂ] H` is Hilbert–Schmidt orthonormal if its elements are unit and
pairwise orthogonal for `hsInner`. -/
def IsHSOrthonormal {ι : Type*} (F : ι → H →ₗ[ℂ] H) : Prop :=
  (∀ α, hsInner (F α) (F α) = 1) ∧ Pairwise fun α β ↦ hsInner (F α) (F β) = 0
theorem isHSOrthonormal_def {ι : Type*} (F : ι → H →ₗ[ℂ] H) :
    IsHSOrthonormal F =
      ((∀ α, hsInner (F α) (F α) = 1) ∧ Pairwise fun α β ↦ hsInner (F α) (F β) = 0) := rfl
@[simp, grind =] theorem isHSOrthonormal_iff {ι : Type*} (F : ι → H →ₗ[ℂ] H) :
    IsHSOrthonormal F ↔
      (∀ α, hsInner (F α) (F α) = 1) ∧ Pairwise fun α β ↦ hsInner (F α) (F β) = 0 := Iff.rfl
/-- Kronecker-delta characterization of Hilbert–Schmidt orthonormality. -/
theorem isHSOrthonormal_iff_ite {ι : Type*} [DecidableEq ι] (F : ι → H →ₗ[ℂ] H) :
    IsHSOrthonormal F ↔ ∀ α β, hsInner (F α) (F β) = if α = β then 1 else 0 := by
  refine ⟨fun h α β ↦ ?_, fun h ↦ ⟨fun α ↦ by simpa using h α α, fun α β hab ↦ ?_⟩⟩
  · by_cases hab : α = β
    · subst hab; simp [h.1]
    · simp [hab, h.2 hab]
  · simpa [hab] using h α β
/-- Every Hilbert–Schmidt orthonormal family is $\mathbb{C}$-linearly independent. -/
theorem IsHSOrthonormal.linearIndependent {ι : Type*} {F : ι → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormal F) : LinearIndependent ℂ F := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg α hα ↦ ?_
  have h0 : hsInner (F α) (∑ β ∈ s, g β • F β) = 0 := by rw [hg, hsInner_zero_right]
  rw [hsInner_sum_right] at h0
  simp_rw [hsInner_smul_right, (isHSOrthonormal_iff_ite F).mp hF] at h0
  rw [Finset.sum_eq_single α] at h0
  · simpa using h0
  · intro β _ hβα; simp [hβα.symm]
  · intro hmem; exact False.elim (hmem hα)
/-- A family `F : ι → H →ₗ[ℂ] H` is a Hilbert–Schmidt orthonormal basis if it is
Hilbert–Schmidt orthonormal and spans `H →ₗ[ℂ] H`. -/
def IsHSOrthonormalBasis {ι : Type*} (F : ι → H →ₗ[ℂ] H) : Prop :=
  IsHSOrthonormal F ∧ Submodule.span ℂ (Set.range F) = ⊤
theorem isHSOrthonormalBasis_def {ι : Type*} (F : ι → H →ₗ[ℂ] H) :
    IsHSOrthonormalBasis F = (IsHSOrthonormal F ∧ Submodule.span ℂ (Set.range F) = ⊤) := rfl
@[simp, grind =] theorem isHSOrthonormalBasis_iff {ι : Type*} (F : ι → H →ₗ[ℂ] H) :
    IsHSOrthonormalBasis F ↔ IsHSOrthonormal F ∧ Submodule.span ℂ (Set.range F) = ⊤ := Iff.rfl
/-- Underlying `Module.Basis` of a Hilbert–Schmidt orthonormal basis. -/
def IsHSOrthonormalBasis.toBasis {ι : Type*} {F : ι → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) : Module.Basis ι ℂ (H →ₗ[ℂ] H) :=
  Module.Basis.mk hF.1.linearIndependent hF.2.ge
@[simp] theorem IsHSOrthonormalBasis.coe_toBasis {ι : Type*}
    {F : ι → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) : ⇑hF.toBasis = F :=
  Module.Basis.coe_mk _ _
/-- A finite Hilbert–Schmidt orthonormal family is a basis iff its cardinality equals
$(\dim H)^2$. -/
theorem isHSOrthonormalBasis_iff_card {ι : Type*} [Fintype ι] (F : ι → H →ₗ[ℂ] H) :
    IsHSOrthonormalBasis F ↔ IsHSOrthonormal F ∧ Fintype.card ι = Module.finrank ℂ H ^ 2 := by
  constructor
  · intro hF; refine ⟨hF.1, ?_⟩
    rw [← Module.finrank_eq_card_basis hF.toBasis, Module.finrank_linearMap, sq]
  · rintro ⟨hF, hcard⟩; refine ⟨hF, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [finrank_span_eq_card hF.linearIndependent, hcard, Module.finrank_linearMap, sq]
/-- Uniqueness of expansion coefficients in a Hilbert–Schmidt orthonormal basis. -/
theorem hs_sum_repr_unique {ι : Type*} [Fintype ι] {F : ι → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {X : H →ₗ[ℂ] H} {c : ι → ℂ}
    (hc : X = ∑ α, c α • F α) (β : ι) : c β = hsInner (F β) X := by
  classical
  rw [hc, hsInner_sum_right]; simp_rw [hsInner_smul_right, (isHSOrthonormal_iff_ite F).mp hF.1]
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hαβ; simp [hαβ.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ β))
/-- Unique coordinate expansion of an operator in a Hilbert–Schmidt orthonormal basis. -/
theorem hs_sum_repr {ι : Type*} [Fintype ι] {F : ι → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (X : H →ₗ[ℂ] H) : ∑ α, hsInner (F α) X • F α = X := by
  have hrep : ∑ α, hF.toBasis.repr X α • F α = X := by
    simpa [hF.coe_toBasis] using hF.toBasis.sum_repr X
  have hcoeff (β : ι) : hF.toBasis.repr X β = hsInner (F β) X :=
    hs_sum_repr_unique hF hrep.symm β
  simpa [hcoeff] using hrep
/-- Trace of a linear superoperator computed in a Hilbert–Schmidt orthonormal basis. -/
theorem trace_eq_sum_hsInner {ι : Type*} [Fintype ι] {F : ι → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    ℰ.trace ℂ (H →ₗ[ℂ] H) = ∑ α, hsInner (F α) (ℰ (F α)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ hF.toBasis ℰ, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hF.coe_toBasis]
  exact hs_sum_repr_unique hF (c := hF.toBasis.repr (ℰ (F α)))
    (by simpa [hF.coe_toBasis] using (hF.toBasis.sum_repr (ℰ (F α))).symm) α
end HilbertSchmidt

section MatrixUnits
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The rank-one matrix unit operator $|i\rangle\langle j| = v \mapsto \langle e_j, v \rangle e_i$
associated with an orthonormal basis $e$. -/
def matrixUnitOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) (i j : ι) : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ (e i) (e j)).toLinearMap
theorem matrixUnitOp_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) (i j : ι) :
    matrixUnitOp e i j = (InnerProductSpace.rankOne ℂ (e i) (e j)).toLinearMap := rfl
@[simp, grind =] theorem matrixUnitOp_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (i j : ι) (v : H) : matrixUnitOp e i j v = ⟪e j, v⟫_ℂ • e i :=
  rfl
@[simp] theorem matrixUnitOp_comp_matrixUnitOp_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (i j k l : ι) :
    matrixUnitOp e i j ∘ₗ matrixUnitOp e k l = if j = k then matrixUnitOp e i l else 0 := by
  ext v; by_cases h : j = k
  · subst h; simp
  · simp [h, e.inner_eq_ite]
@[simp] theorem sum_matrixUnitOp_diag {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    ∑ i, matrixUnitOp e i i = (1 : H →ₗ[ℂ] H) := by ext v; simp [e.sum_repr' v]
/-- Expansion of any operator in the matrix unit basis $\{|i\rangle\langle j|\}$. -/
theorem op_eq_sum_matrixUnitOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (X : H →ₗ[ℂ] H) : X = ∑ i, ∑ j, ⟪e i, X (e j)⟫_ℂ • matrixUnitOp e i j := by
  ext v; simp only [LinearMap.sum_apply, LinearMap.smul_apply, matrixUnitOp_apply]
  conv_lhs => rw [← e.sum_repr' v, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hXj := e.sum_repr' (X (e j))
  rw [map_smul]; nth_rw 1 [← hXj]; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, mul_comm]

/-- The reordered matrix unit basis $E_{(i, j)} = |j\rangle\langle i|$ with reversed indices. -/
def matrixUnitBasis {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) (p : ι × ι) :
    H →ₗ[ℂ] H := matrixUnitOp e p.2 p.1
theorem matrixUnitBasis_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) (p : ι × ι) :
    matrixUnitBasis e p = matrixUnitOp e p.2 p.1 := rfl
@[simp, grind =] theorem matrixUnitBasis_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (p : ι × ι) (v : H) :
    matrixUnitBasis e p v = ⟪e p.1, v⟫_ℂ • e p.2 := rfl
/-- A linear operator $\rho$ on $\mathcal{H}$ is a density operator if it is positive and has
unit trace ($\rho \in \mathsf{B}_1^+(\mathcal{H})$), reusing
`QuantumInformation.IsDensityOperator`. -/
def IsDensityOp (ρ : H →ₗ[ℂ] H) : Prop :=
  QuantumInformation.IsDensityOperator ρ
theorem isDensityOp_def (ρ : H →ₗ[ℂ] H) :
    IsDensityOp ρ = (ρ.IsPositive ∧ ρ.trace ℂ H = 1) := rfl
@[simp, grind =] theorem isDensityOp_iff (ρ : H →ₗ[ℂ] H) :
    IsDensityOp ρ ↔ ρ.IsPositive ∧ ρ.trace ℂ H = 1 := Iff.rfl
end MatrixUnits

section MatrixUnitsFD
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

@[simp] theorem star_matrixUnitOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (i j : ι) : star (matrixUnitOp e i j) = matrixUnitOp e j i := by
  rw [LinearMap.star_eq_adjoint]; symm; rw [LinearMap.eq_adjoint_iff]; intro x y
  simp only [matrixUnitOp_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  exact mul_comm _ _
@[simp] theorem hsInner_matrixUnitOp_left {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (i j : ι) (X : H →ₗ[ℂ] H) :
    hsInner (matrixUnitOp e i j) X = ⟪e i, X (e j)⟫_ℂ := by
  classical
  rw [hsInner_eq_sum_inner e]; simp_rw [matrixUnitOp_apply, e.inner_eq_ite, inner_smul_left]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
theorem hsInner_matrixUnitOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (i j k l : ι) :
    hsInner (matrixUnitOp e i j) (matrixUnitOp e k l) = if i = k ∧ j = l then 1 else 0 := by
  rw [hsInner_matrixUnitOp_left, matrixUnitOp_apply, inner_smul_right, e.inner_eq_ite,
    e.inner_eq_ite]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]
/-- The matrix units $\{|i\rangle\langle j|\}$ form a Hilbert–Schmidt orthonormal basis. -/
theorem isHSOrthonormalBasis_matrixUnitOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    IsHSOrthonormalBasis (fun p : ι × ι ↦ matrixUnitOp e p.1 p.2) := by
  classical
  refine ⟨(isHSOrthonormal_iff_ite _).mpr fun p q ↦ ?_, Submodule.eq_top_iff'.mpr fun X ↦ ?_⟩
  · rw [hsInner_matrixUnitOp]; simp [Prod.ext_iff]
  · rw [op_eq_sum_matrixUnitOp e X]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
/-- The reordered matrix unit basis $E_{(i,j)} = |j\rangle\langle i|$ is a Hilbert–Schmidt
orthonormal basis. -/
theorem isHSOrthonormalBasis_matrixUnitBasis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) : IsHSOrthonormalBasis (matrixUnitBasis e) := by
  classical
  have hcard : Fintype.card (ι × ι) = Module.finrank ℂ H ^ 2 := by
    rw [Fintype.card_prod, ← sq, Module.finrank_eq_card_basis e.toBasis]
  refine (isHSOrthonormalBasis_iff_card _).mpr ⟨(isHSOrthonormal_iff_ite _).mpr fun p q ↦ ?_, hcard⟩
  rw [matrixUnitBasis_def, matrixUnitBasis_def, hsInner_matrixUnitOp]
  simp [Prod.ext_iff, and_comm]
/-- Canonical $\star$-algebra isomorphism $L(\mathcal{H}) \simeq_{\star} M_\iota(\mathbb{C})$
induced by an orthonormal basis $e$. -/
def opToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) :
    (H →ₗ[ℂ] H) ≃⋆ₐ[ℂ] Matrix ι ι ℂ := LinearMap.toMatrixOrthonormal e
theorem opToMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) :
    opToMatrix e = LinearMap.toMatrixOrthonormal e := rfl
@[simp, grind =] theorem opToMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H) (i j : ι) :
    opToMatrix e X i j = ⟪e i, X (e j)⟫_ℂ := LinearMap.toMatrixOrthonormal_apply_apply e X i j
@[simp, grind =] theorem opToMatrix_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (A : Matrix ι ι ℂ) (j : ι) :
    (opToMatrix e).symm A (e j) = ∑ i, A i j • e i := Matrix.toLin_self e.toBasis e.toBasis A j
@[simp] theorem opToMatrix_matrixUnitOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (i j : ι) :
    opToMatrix e (matrixUnitOp e i j) = Matrix.single i j 1 := by
  ext k l; rw [opToMatrix_apply, matrixUnitOp_apply, inner_smul_right, e.inner_eq_ite,
    e.inner_eq_ite, Matrix.single_apply]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]
@[simp] theorem trace_opToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H) : (opToMatrix e X).trace = X.trace ℂ H := by
  rw [opToMatrix_def]; exact (LinearMap.trace_eq_matrix_trace ℂ e.toBasis X).symm
open scoped Matrix.Norms.Frobenius in
theorem frobenius_inner_opToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (X Y : H →ₗ[ℂ] H) :
    ⟪opToMatrix e X, opToMatrix e Y⟫_ℂ = hsInner X Y := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  change (star (opToMatrix e X) * opToMatrix e Y).trace = hsInner X Y
  rw [← map_star, ← map_mul, trace_opToMatrix]; rfl
@[simp] theorem posSemidef_opToMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H) :
    (opToMatrix e X).PosSemidef ↔ X.IsPositive := LinearMap.posSemidef_toMatrix_iff e
@[simp] theorem opToMatrix_basisFun_symm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : (opToMatrix (EuclideanSpace.basisFun n ℂ)).symm A = A.toEuclideanLin :=
  rfl
/-- Canonical $\star$-algebra isomorphism $L(\mathcal{H}) \simeq_{\star}
\mathrm{CStarMatrix}\,\iota\,\iota\,\mathbb{C}$ induced by an orthonormal basis $e$. -/
def opToCStarMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) :
    (H →ₗ[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix ι ι ℂ := (opToMatrix e).trans CStarMatrix.ofMatrixStarAlgEquiv
theorem opToCStarMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) :
    opToCStarMatrix e = (opToMatrix e).trans CStarMatrix.ofMatrixStarAlgEquiv := rfl
@[simp, grind =] theorem opToCStarMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H) (i j : ι) :
    opToCStarMatrix e X i j = ⟪e i, X (e j)⟫_ℂ := opToMatrix_apply e X i j
@[simp] theorem opToCStarMatrix_matrixUnitOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (i j : ι) :
    opToCStarMatrix e (matrixUnitOp e i j) = CStarMatrix.stdBasis i j := by
  ext k l; rw [opToCStarMatrix_apply, matrixUnitOp_apply, inner_smul_right, e.inner_eq_ite,
    e.inner_eq_ite, CStarMatrix.stdBasis_apply]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]
@[simp] theorem nonneg_opToCStarMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H) : 0 ≤ opToCStarMatrix e X ↔ X.IsPositive := by
  rw [CStarMatrix.nonneg_iff_posSemidef]; exact posSemidef_opToMatrix_iff e X
variable (H) in
/-- The real subspace $\mathsf{B}(\mathcal{H})$ of self-adjoint operators on $\mathcal{H}$. -/
def hermitianSubspace : Submodule ℝ (H →ₗ[ℂ] H) where
  carrier := {X | IsSelfAdjoint X}; add_mem' ha hb := ha.add hb
  zero_mem' := IsSelfAdjoint.zero _; smul_mem' r _ ha := (IsSelfAdjoint.all r).smul ha
theorem hermitianSubspace_def :
    (hermitianSubspace H : Set (H →ₗ[ℂ] H)) = {X | IsSelfAdjoint X} := rfl
@[simp, grind =] theorem mem_hermitianSubspace_iff (X : H →ₗ[ℂ] H) :
    X ∈ hermitianSubspace H ↔ IsSelfAdjoint X := Iff.rfl
variable (H) in
/-- The real subspace $\mathsf{B}_0(\mathcal{H})$ of trace-zero self-adjoint operators on
$\mathcal{H}$. -/
def tracelessHermitianSubspace : Submodule ℝ (H →ₗ[ℂ] H) where
  carrier := {X | IsSelfAdjoint X ∧ X.trace ℂ H = 0}
  add_mem' ha hb := ⟨ha.1.add hb.1, by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨IsSelfAdjoint.zero _, by simp⟩
  smul_mem' r X ha := ⟨(IsSelfAdjoint.all r).smul ha.1, by
    change (r • X).trace ℂ H = 0; rw [← Complex.coe_smul, map_smul, ha.2, smul_zero]⟩
theorem tracelessHermitianSubspace_def :
    (tracelessHermitianSubspace H : Set (H →ₗ[ℂ] H)) =
      {X | IsSelfAdjoint X ∧ X.trace ℂ H = 0} := rfl
@[simp, grind =] theorem mem_tracelessHermitianSubspace_iff (X : H →ₗ[ℂ] H) :
    X ∈ tracelessHermitianSubspace H ↔ IsSelfAdjoint X ∧ X.trace ℂ H = 0 := Iff.rfl
/-- A linear operator $U$ on $\mathcal{H}$ is unitary ($U \in \mathsf{U}(\mathcal{H})$) if
$U^* U = 1$ and $U U^* = 1$. -/
def IsUnitaryOp (U : H →ₗ[ℂ] H) : Prop := star U ∘ₗ U = 1 ∧ U ∘ₗ star U = 1
theorem isUnitaryOp_def (U : H →ₗ[ℂ] H) :
    IsUnitaryOp U = (star U ∘ₗ U = 1 ∧ U ∘ₗ star U = 1) := rfl
@[simp, grind =] theorem isUnitaryOp_iff (U : H →ₗ[ℂ] H) :
    IsUnitaryOp U ↔ star U ∘ₗ U = 1 ∧ U ∘ₗ star U = 1 := Iff.rfl
/-- Equivalence between `IsUnitaryOp U` and membership in `unitary (H →ₗ[ℂ] H)`. -/
theorem isUnitaryOp_iff_mem_unitary (U : H →ₗ[ℂ] H) :
    IsUnitaryOp U ↔ U ∈ unitary (H →ₗ[ℂ] H) := by
  simp only [isUnitaryOp_iff, Unitary.mem_iff, Module.End.mul_eq_comp, and_comm]
end MatrixUnitsFD

section SuperoperatorPredicates
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma cartesian_decomp [FiniteDimensional ℂ H₁] (X : H₁ →ₗ[ℂ] H₁) :
    ∃ A B : H₁ →ₗ[ℂ] H₁, IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
      X = A + Complex.I • B ∧ star X = A - Complex.I • B := by
  let A : H₁ →ₗ[ℂ] H₁ := (2⁻¹ : ℂ) • (X + star X)
  let B : H₁ →ₗ[ℂ] H₁ := (-(Complex.I * 2⁻¹) : ℂ) • (X - star X)
  have hA : IsSelfAdjoint A := by
    have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm, h2]
  have hB : IsSelfAdjoint B := by
    have hc : star (-(Complex.I * 2⁻¹) : ℂ) = Complex.I * 2⁻¹ := by simp
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, hc, ← neg_sub, smul_neg, ← neg_smul]
  have hX : X = A + Complex.I • B := by
    ext v
    have hI : Complex.I * -(Complex.I * 2⁻¹) = (2⁻¹ : ℂ) := by
      calc Complex.I * -(Complex.I * 2⁻¹) = -(Complex.I * Complex.I) * 2⁻¹ := by ring
        _ = 2⁻¹ := by simp [Complex.I_mul_I]
    simp only [A, B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_smul, hI]
    module
  have hstarX : star X = A - Complex.I • B := by
    rw [hX, star_add, hA.star_eq, star_smul, hB.star_eq]; simp [sub_eq_add_neg]
  exact ⟨A, B, hA, hB, hX, hstarX⟩

/-- A linear superoperator $\mathcal{E} : L(\mathcal{H}_1) \to L(\mathcal{H}_2)$ is
Hermiticity-preserving if it maps self-adjoint operators to self-adjoint operators. -/
def IsHermiticityPreserving [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ X, IsSelfAdjoint X → IsSelfAdjoint (ℰ X)

theorem isHermiticityPreserving_def [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsHermiticityPreserving ℰ = ∀ X, IsSelfAdjoint X → IsSelfAdjoint (ℰ X) := rfl
@[simp, grind =] theorem isHermiticityPreserving_iff [FiniteDimensional ℂ H₁]
    [FiniteDimensional ℂ H₂] (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsHermiticityPreserving ℰ ↔ ∀ X, IsSelfAdjoint X → IsSelfAdjoint (ℰ X) := Iff.rfl

/-- A complex-linear superoperator is Hermiticity-preserving iff it commutes with `star`. -/
theorem isHermiticityPreserving_iff_map_star [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsHermiticityPreserving ℰ ↔ ∀ X, ℰ (star X) = star (ℰ X) := by
  refine ⟨fun h X ↦ ?_, fun h X hX ↦ by rw [IsSelfAdjoint, ← h X, hX.star_eq]⟩
  obtain ⟨A, B, hA, hB, hX, hstarX⟩ := cartesian_decomp X
  rw [hstarX, hX, sub_eq_add_neg]
  simp only [map_add, map_neg, map_smul, star_add, star_smul, (h A hA).star_eq, (h B hB).star_eq,
    Complex.star_def, Complex.conj_I, neg_smul]

/-- A linear superoperator $\mathcal{E} : L(\mathcal{H}_1) \to L(\mathcal{H}_2)$ is
trace-preserving if $\mathrm{Tr}(\mathcal{E}(X)) = \mathrm{Tr}(X)$ for all $X$. -/
def IsTracePreservingOp (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ X, (ℰ X).trace ℂ H₂ = X.trace ℂ H₁

theorem isTracePreservingOp_def (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsTracePreservingOp ℰ = ∀ X, (ℰ X).trace ℂ H₂ = X.trace ℂ H₁ := rfl
@[simp, grind =] theorem isTracePreservingOp_iff (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsTracePreservingOp ℰ ↔ ∀ X, (ℰ X).trace ℂ H₂ = X.trace ℂ H₁ := Iff.rfl

/-- A linear superoperator $\mathcal{E} : L(\mathcal{H}_1) \to L(\mathcal{H}_2)$ is
trace-annihilating if $\mathrm{Tr}(\mathcal{E}(X)) = 0$ for all $X$. -/
def IsTraceAnnihilatingOp (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ X, (ℰ X).trace ℂ H₂ = 0

theorem isTraceAnnihilatingOp_def (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsTraceAnnihilatingOp ℰ = ∀ X, (ℰ X).trace ℂ H₂ = 0 := rfl
@[simp, grind =] theorem isTraceAnnihilatingOp_iff (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsTraceAnnihilatingOp ℰ ↔ ∀ X, (ℰ X).trace ℂ H₂ = 0 := Iff.rfl

end SuperoperatorPredicates

/-! ### 2. Canonical tensor isomorphism and partial traces -/

section TensorOpAndPartialTrace
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

variable (H₁ H₂) in
/-- Canonical $\star$-algebra equivalence
$\imath : L(\mathcal{H}_1) \otimes_{\mathbb{C}} L(\mathcal{H}_2) \xrightarrow{\sim}_\star
L(\mathcal{H}_1 \otimes_{\mathbb{C}} \mathcal{H}_2)$ sending $A \otimes B$ to
`TensorProduct.map A B`. -/
def tensorOpEquiv :
    ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃⋆ₐ[ℂ] ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :=
  { _root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ with
    map_mul' x y := by
      change _root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ (x * y) =
        _root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ x * _root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ y
      refine TensorProduct.inductionOn x (fun A₁ B₁ ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
        rw [add_mul, map_add, h₁, h₂, map_add, add_mul])
      refine TensorProduct.inductionOn y (fun A₂ B₂ ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ by
        rw [mul_add, map_add, h₁, h₂, map_add, mul_add])
      rw [Algebra.TensorProduct.tmul_mul_tmul]; ext u v; rfl
    map_star' x := by
      change _root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ (star x) =
        star (_root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ x)
      refine TensorProduct.inductionOn x (fun A B ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
        rw [star_add, map_add, h₁, h₂, map_add, star_add])
      rw [TensorProduct.star_tmul]
      change TensorProduct.map (star A) (star B) = star (TensorProduct.map A B)
      rw [LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
        TensorProduct.adjoint_map] }

theorem tensorOpEquiv_def (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    tensorOpEquiv H₁ H₂ x = _root_.homTensorHomEquiv ℂ H₁ H₂ H₁ H₂ x := rfl
@[simp, grind =] theorem tensorOpEquiv_tmul (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    tensorOpEquiv H₁ H₂ (A ⊗ₜ[ℂ] B) = TensorProduct.map A B := rfl
@[simp] theorem tensorOpEquiv_symm_tensorMap (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    (tensorOpEquiv H₁ H₂).symm (TensorProduct.map A B) = A ⊗ₜ[ℂ] B := by
  rw [StarAlgEquiv.symm_apply_eq, tensorOpEquiv_tmul]
/-- Trace factorizes on pure tensor operators. -/
theorem trace_tensorOpEquiv_tmul (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    (TensorProduct.map A B).trace ℂ (H₁ ⊗[ℂ] H₂) = A.trace ℂ H₁ * B.trace ℂ H₂ := by
  simpa using LinearMap.ext_iff.mp
    (LinearMap.ext_iff.mp (LinearMap.trace_tensorProduct ℂ H₁ H₂) A) B
@[simp] theorem opToMatrix_tensorMap {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e₁ : OrthonormalBasis ι₁ ℂ H₁)
    (e₂ : OrthonormalBasis ι₂ ℂ H₂) (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    opToMatrix (e₁.tensorProduct e₂) (TensorProduct.map A B) =
      opToMatrix e₁ A ⊗ₖ opToMatrix e₂ B := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
/-- Compatibility of `tensorOpEquiv` with `Matrix.kroneckerStarAlgEquiv` under `opToMatrix`. -/
theorem opToMatrix_tensorOpEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e₁ : OrthonormalBasis ι₁ ℂ H₁)
    (e₂ : OrthonormalBasis ι₂ ℂ H₂) (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    opToMatrix (e₁.tensorProduct e₂) (tensorOpEquiv H₁ H₂ x) =
      Matrix.kroneckerStarAlgEquiv ι₁ ι₂ ℂ
        (Algebra.TensorProduct.map
          (opToMatrix e₁).toAlgEquiv.toAlgHom (opToMatrix e₂).toAlgEquiv.toAlgHom x) := by
  refine TensorProduct.inductionOn x (fun A B ↦ ?_) (fun _ _ hx hy ↦ by simp [map_add, hx, hy])
  simp
/-- The partial trace $\mathrm{Tr}_2 : L(\mathcal{H}_1 \otimes \mathcal{H}_2) \to
L(\mathcal{H}_1)$ tracing out the second subsystem. -/
def partialTraceTwo : ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁) :=
  ((LinearMap.lsmul ℂ (H₁ →ₗ[ℂ] H₁)).flip.compl₁₂
    (LinearMap.id : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] _) (LinearMap.trace ℂ H₂) |> TensorProduct.lift) ∘ₗ
    (tensorOpEquiv H₁ H₂).symm.toAlgEquiv.toLinearEquiv.toLinearMap
theorem partialTraceTwo_def (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceTwo X = TensorProduct.lift
      ((LinearMap.lsmul ℂ (H₁ →ₗ[ℂ] H₁)).flip.compl₁₂
        (LinearMap.id : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] _) (LinearMap.trace ℂ H₂))
      ((tensorOpEquiv H₁ H₂).symm X) := rfl
@[simp, grind =] theorem partialTraceTwo_tensorMap (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    partialTraceTwo (TensorProduct.map A B) = B.trace ℂ H₂ • A := by
  rw [partialTraceTwo_def, tensorOpEquiv_symm_tensorMap]; simp
/-- The partial trace $\mathrm{Tr}_1 : L(\mathcal{H}_1 \otimes \mathcal{H}_2) \to
L(\mathcal{H}_2)$ tracing out the first subsystem. -/
def partialTraceOne : ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂) :=
  ((LinearMap.lsmul ℂ (H₂ →ₗ[ℂ] H₂)).compl₁₂
    (LinearMap.trace ℂ H₁) (LinearMap.id : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] _) |> TensorProduct.lift) ∘ₗ
    (tensorOpEquiv H₁ H₂).symm.toAlgEquiv.toLinearEquiv.toLinearMap
theorem partialTraceOne_def (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceOne X = TensorProduct.lift
      ((LinearMap.lsmul ℂ (H₂ →ₗ[ℂ] H₂)).compl₁₂
        (LinearMap.trace ℂ H₁) (LinearMap.id : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] _))
      ((tensorOpEquiv H₁ H₂).symm X) := rfl
@[simp, grind =] theorem partialTraceOne_tensorMap (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    partialTraceOne (TensorProduct.map A B) = A.trace ℂ H₁ • B := by
  rw [partialTraceOne_def, tensorOpEquiv_symm_tensorMap]; simp
/-- Induction principle for bipartite operators on $\mathcal{H}_1 \otimes \mathcal{H}_2$
via pure tensor operators `TensorProduct.map A B` and addition. -/
theorem forall_bipartite_of_tensorMap {P : ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) → Prop}
    (htmul : ∀ (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂), P (TensorProduct.map A B))
    (hadd : ∀ X Y, P X → P Y → P (X + Y)) (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) : P X := by
  rw [← (tensorOpEquiv H₁ H₂).apply_symm_apply X]
  refine TensorProduct.inductionOn ((tensorOpEquiv H₁ H₂).symm X)
    (fun A B ↦ by simpa using htmul A B) (fun x y hx hy ↦ by simpa [map_add] using hadd _ _ hx hy)
@[simp] theorem trace_partialTraceTwo (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (partialTraceTwo X).trace ℂ H₁ = X.trace ℂ (H₁ ⊗[ℂ] H₂) := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B => simp [trace_tensorOpEquiv_tmul, mul_comm]
  | hadd _ _ h₁ h₂ => simp [map_add, h₁, h₂]
@[simp] theorem trace_partialTraceOne (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (partialTraceOne X).trace ℂ H₂ = X.trace ℂ (H₁ ⊗[ℂ] H₂) := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B => simp [trace_tensorOpEquiv_tmul]
  | hadd _ _ h₁ h₂ => simp [map_add, h₁, h₂]
@[simp] theorem partialTraceTwo_star (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceTwo (star X) = star (partialTraceTwo X) := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B =>
    rw [LinearMap.star_eq_adjoint, TensorProduct.adjoint_map, ← LinearMap.star_eq_adjoint,
      ← LinearMap.star_eq_adjoint, partialTraceTwo_tensorMap, partialTraceTwo_tensorMap,
      star_smul, LinearMap.star_eq_adjoint, LinearMap.trace_adjoint]; rfl
  | hadd _ _ h₁ h₂ => simp [star_add, map_add, h₁, h₂]
@[simp] theorem partialTraceOne_star (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceOne (star X) = star (partialTraceOne X) := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B =>
    rw [LinearMap.star_eq_adjoint, TensorProduct.adjoint_map, ← LinearMap.star_eq_adjoint,
      ← LinearMap.star_eq_adjoint, partialTraceOne_tensorMap, partialTraceOne_tensorMap,
      star_smul, LinearMap.star_eq_adjoint, LinearMap.trace_adjoint]; rfl
  | hadd _ _ h₁ h₂ => simp [star_add, map_add, h₁, h₂]
/-- Left bimodule property of `partialTraceTwo` over the first subsystem. -/
theorem partialTraceTwo_tensorMap_id_comp (A : H₁ →ₗ[ℂ] H₁)
    (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceTwo (TensorProduct.map A 1 ∘ₗ X) = A ∘ₗ partialTraceTwo X := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul C D => rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.id_comp,
      partialTraceTwo_tensorMap, partialTraceTwo_tensorMap, LinearMap.comp_smul]
  | hadd _ _ h₁ h₂ => simp [LinearMap.comp_add, map_add, h₁, h₂]
/-- Right bimodule property of `partialTraceTwo` over the first subsystem. -/
theorem partialTraceTwo_comp_tensorMap_id (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂))
    (B : H₁ →ₗ[ℂ] H₁) : partialTraceTwo (X ∘ₗ TensorProduct.map B 1) = partialTraceTwo X ∘ₗ B := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul C D => rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id,
      partialTraceTwo_tensorMap, partialTraceTwo_tensorMap, LinearMap.smul_comp]
  | hadd _ _ h₁ h₂ => simp [LinearMap.add_comp, map_add, h₁, h₂]
/-- Left bimodule property of `partialTraceOne` over the second subsystem. -/
theorem partialTraceOne_id_tensorMap_comp (B : H₂ →ₗ[ℂ] H₂)
    (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceOne (TensorProduct.map 1 B ∘ₗ X) = B ∘ₗ partialTraceOne X := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul C D => rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.id_comp,
      partialTraceOne_tensorMap, partialTraceOne_tensorMap, LinearMap.comp_smul]
  | hadd _ _ h₁ h₂ => simp [LinearMap.comp_add, map_add, h₁, h₂]
/-- Right bimodule property of `partialTraceOne` over the second subsystem. -/
theorem partialTraceOne_comp_id_tensorMap (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂))
    (B : H₂ →ₗ[ℂ] H₂) : partialTraceOne (X ∘ₗ TensorProduct.map 1 B) = partialTraceOne X ∘ₗ B := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul C D => rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id,
      partialTraceOne_tensorMap, partialTraceOne_tensorMap, LinearMap.smul_comp]
  | hadd _ _ h₁ h₂ => simp [LinearMap.add_comp, map_add, h₁, h₂]
/-- Bridge between `partialTraceTwo` and `Matrix.partialTraceRight`. -/
theorem opToMatrix_partialTraceTwo {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e₁ : OrthonormalBasis ι₁ ℂ H₁)
    (e₂ : OrthonormalBasis ι₂ ℂ H₂) (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    opToMatrix e₁ (partialTraceTwo X) = (opToMatrix (e₁.tensorProduct e₂) X).partialTraceRight := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B => simp [Matrix.partialTraceRight_kronecker]
  | hadd _ _ h₁ h₂ => simp [map_add, h₁, h₂]
/-- Bridge between `partialTraceOne` and `Matrix.partialTraceLeft`. -/
theorem opToMatrix_partialTraceOne {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e₁ : OrthonormalBasis ι₁ ℂ H₁)
    (e₂ : OrthonormalBasis ι₂ ℂ H₂) (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    opToMatrix e₂ (partialTraceOne X) = (opToMatrix (e₁.tensorProduct e₂) X).partialTraceLeft := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B => simp [Matrix.partialTraceLeft_kronecker]
  | hadd _ _ h₁ h₂ => simp [map_add, h₁, h₂]
/-- `partialTraceTwo` preserves operator positivity. -/
theorem IsPositive.partialTraceTwo {X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)} (hX : X.IsPositive) :
    (partialTraceTwo X).IsPositive := by
  let e₁ := stdOrthonormalBasis ℂ H₁; let e₂ := stdOrthonormalBasis ℂ H₂
  rw [← posSemidef_opToMatrix_iff e₁, opToMatrix_partialTraceTwo e₁ e₂ X]
  exact ((posSemidef_opToMatrix_iff (e₁.tensorProduct e₂) X).mpr hX).partialTraceRight
/-- `partialTraceOne` preserves operator positivity. -/
theorem IsPositive.partialTraceOne {X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)} (hX : X.IsPositive) :
    (partialTraceOne X).IsPositive := by
  let e₁ := stdOrthonormalBasis ℂ H₁; let e₂ := stdOrthonormalBasis ℂ H₂
  rw [← posSemidef_opToMatrix_iff e₂, opToMatrix_partialTraceOne e₁ e₂ X]
  exact ((posSemidef_opToMatrix_iff (e₁.tensorProduct e₂) X).mpr hX).partialTraceLeft
end TensorOpAndPartialTrace

end Papers.arxiv_2408_03086
