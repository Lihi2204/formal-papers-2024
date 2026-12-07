module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Differential Inversion of the
   Implicit Euler Method: Symbolic Analysis", arXiv:2409.05445,
   https://arxiv.org/abs/2409.05445v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.ArmijoResidual
public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Composite Differentiable Programs, Matrix Product Inversion, AD Modes, and Matrix-Free Newton

Foundational calculus and matrix algebra for differential inversion of composite differentiable
programs $f = f_m \circ \cdots \circ f_1 : \mathbb{R}^n \to \mathbb{R}^n$ in Lean with standard
axioms: differential invertibility and differential inverse (`IsDifferentiallyInvertibleAt`,
`differentialInverse`), ordered finite matrix products (`forwardMatrixProd`, `reverseMatrixProd`)
with determinant, transpose, unit, and telescoping inversion identities plus matrix-vector/matrix
sweeps (`reverseMulVec`, `reverseMulMat`, `forwardMulMat`), elemental subprogram composition
(`compositeState`, `compositeProgram`, `elementalJacobian`) and chain-rule differential inversion,
vector tangent and adjoint Algorithmic Differentiation (`tangentAD`, `adjointAD`), and matrix-free
factored Newton steps (`newtonDirection`, `newtonUpdate`, `newtonIterates`,
`IsResidualBelowThreshold`).

## Main declarations
- Differential invertibility: `IsDifferentiallyInvertibleAt`, `differentialInverse`,
  `jacobianMatrix_mulVec_differentialInverse`, `differentialInverse_jacobianMatrix_mulVec`,
  `eq_differentialInverse_iff`.
- Ordered matrix products & sweeps: `forwardMatrixProd`, `reverseMatrixProd`,
  `det_forwardMatrixProd`, `det_reverseMatrixProd`, `isUnit_forwardMatrixProd_iff`,
  `isUnit_reverseMatrixProd_iff`, `transpose_forwardMatrixProd`, `transpose_reverseMatrixProd`,
  `reverseMatrixProd_inv_mul_forwardMatrixProd`, `forwardMatrixProd_inv`, `reverseMatrixProd_inv`,
  `forwardMatrixProd_inv_inv`, `reverseMulVec`, `reverseMulMat`, `reverseMatrixProd_mulVec`,
  `reverseMatrixProd_mul`, `forwardMulMat`, `forwardMulMat_eq_forwardMatrixProd_mul`.
- Composite programs & chain rule: `compositeState`, `compositeProgram`,
  `eventuallyEq_compositeProgram`, `elementalJacobian`, `differentiableAt_compositeProgram`,
  `hasStrictFDerivAt_compositeProgram`, `jacobianMatrix_compositeProgram`,
  `isUnit_elementalJacobian_of_composite`, `isDifferentiallyInvertibleAt_elemental_of_composite`,
  `isDifferentiallyInvertibleAt_compositeProgram_iff`, `jacobianMatrix_compositeProgram_inv`,
  `differentialInverse_compositeProgram`.
- Vector tangent & adjoint AD: `tangentAD`, `tangentAD_snd_one`, `tangentAD_compositeProgram_snd`,
  `adjointAD`, `adjointAD_snd_one`, `adjointAD_compositeProgram_snd`.
- Newton's method & matrix-free step: `newtonDirection`, `newtonUpdate`, `newtonUpdate_eq_sub`,
  `newtonIterates`, `IsResidualBelowThreshold`, `isResidualBelowThreshold_zero_iff`,
  `newtonDirection_compositeProgram`, `newtonDirection_compositeProgram_matrixFree`,
  `exists_noncommuting_compositeProgram_fin2`.

## Source correspondence
Anchored to `paper.tex` (`arXiv:2409.05445v2`):
- Abstract (lines 61–67), `\label{sec:1}` (lines 217–223), `\label{sec:6}` (lines 712–722):
  `IsDifferentiallyInvertibleAt`, `differentialInverse`,
  `jacobianMatrix_mulVec_differentialInverse`, `differentialInverse_jacobianMatrix_mulVec`,
  `eq_differentialInverse_iff`.
- `\label{sec:0}`, `\label{eqn:1}` (lines 86–101), `\label{lem:1}`
  (lines 153–167, 178–179): `forwardMatrixProd`, `reverseMatrixProd`, `det_forwardMatrixProd`,
  `det_reverseMatrixProd`, `isUnit_forwardMatrixProd_iff`, `isUnit_reverseMatrixProd_iff`,
  `reverseMatrixProd_inv_mul_forwardMatrixProd`, `forwardMatrixProd_inv`, `reverseMatrixProd_inv`,
  `forwardMatrixProd_inv_inv`, `reverseMulVec`, `reverseMatrixProd_mulVec`, `forwardMulMat`,
  `forwardMulMat_eq_forwardMatrixProd_mul`, `compositeState`, `compositeProgram`,
  `eventuallyEq_compositeProgram`, `elementalJacobian`, `differentiableAt_compositeProgram`,
  `hasStrictFDerivAt_compositeProgram`, `jacobianMatrix_compositeProgram`,
  `isUnit_elementalJacobian_of_composite`, `isDifferentiallyInvertibleAt_elemental_of_composite`,
  `isDifferentiallyInvertibleAt_compositeProgram_iff`, `jacobianMatrix_compositeProgram_inv`,
  `differentialInverse_compositeProgram`, `exists_noncommuting_compositeProgram_fin2`.
- `\label{sec:0}` (lines 128–143) and `\label{sec:3}` (lines 439–450):
  `transpose_forwardMatrixProd`, `transpose_reverseMatrixProd`, `reverseMulMat`,
  `reverseMatrixProd_mul`, `tangentAD`, `tangentAD_snd_one`, `tangentAD_compositeProgram_snd`,
  `adjointAD`, `adjointAD_snd_one`, `adjointAD_compositeProgram_snd`.
- `\label{sec:0}`, `\label{eqn:newton}` (lines 78–85, 112–120), `\label{eqn:3}`
  (lines 168–186): `newtonDirection`, `newtonUpdate`, `newtonUpdate_eq_sub`, `newtonIterates`,
  `newtonUpdate_eq_self_iff`, `isMatrixNewtonStep_newtonDirection`, `IsResidualBelowThreshold`,
  `isResidualBelowThreshold_zero_iff`, `newtonDirection_compositeProgram`,
  `newtonDirection_compositeProgram_matrixFree`, `newtonUpdate_compositeProgram_matrixFree`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2409_05445

/-! ### 1. Differential Invertibility and Differential Inverse -/

section DifferentialInversion
variable {n : ℕ}
/-- A map $f : \mathbb{R}^n \to \mathbb{R}^n$ is differentially invertible at $x$ if it is Fréchet
differentiable at $x$ and its coordinate Jacobian matrix $f'(x)$ is a unit. -/
def IsDifferentiallyInvertibleAt (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ IsUnit (NumericalAnalysis.jacobianMatrix f x)
theorem isDifferentiallyInvertibleAt_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsDifferentiallyInvertibleAt f x =
      (DifferentiableAt ℝ f x ∧ IsUnit (NumericalAnalysis.jacobianMatrix f x)) := rfl
@[simp, grind =] theorem isDifferentiallyInvertibleAt_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} : IsDifferentiallyInvertibleAt f x ↔
      DifferentiableAt ℝ f x ∧ IsUnit (NumericalAnalysis.jacobianMatrix f x) := Iff.rfl
/-- Fréchet differentiability extracted from `IsDifferentiallyInvertibleAt`. -/
theorem IsDifferentiallyInvertibleAt.differentiableAt {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : IsDifferentiallyInvertibleAt f x) : DifferentiableAt ℝ f x := hf.1
/-- Invertibility of the coordinate Jacobian extracted from `IsDifferentiallyInvertibleAt`. -/
theorem IsDifferentiallyInvertibleAt.isUnit_jacobianMatrix {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : IsDifferentiallyInvertibleAt f x) :
    IsUnit (NumericalAnalysis.jacobianMatrix f x) := hf.2
/-- Unit determinant of the coordinate Jacobian matrix at a differentially invertible point. -/
theorem IsDifferentiallyInvertibleAt.isUnit_det_jacobianMatrix {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : IsDifferentiallyInvertibleAt f x) :
    IsUnit (NumericalAnalysis.jacobianMatrix f x).det := (Matrix.isUnit_iff_isUnit_det _).mp hf.2
/-- Nonvanishing Jacobian determinant at a differentially invertible point. -/
theorem IsDifferentiallyInvertibleAt.det_jacobianMatrix_ne_zero {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : IsDifferentiallyInvertibleAt f x) :
    (NumericalAnalysis.jacobianMatrix f x).det ≠ 0 :=
  isUnit_iff_ne_zero.mp hf.isUnit_det_jacobianMatrix
/-- Characterization of `IsDifferentiallyInvertibleAt` via nonvanishing Jacobian determinant. -/
theorem isDifferentiallyInvertibleAt_iff_det_ne_zero {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} : IsDifferentiallyInvertibleAt f x ↔
      DifferentiableAt ℝ f x ∧ (NumericalAnalysis.jacobianMatrix f x).det ≠ 0 := by
  rw [isDifferentiallyInvertibleAt_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
/-- The identity map on `Fin n → ℝ` is differentially invertible at every point. -/
theorem isDifferentiallyInvertibleAt_id (x : Fin n → ℝ) :
    IsDifferentiallyInvertibleAt (id : (Fin n → ℝ) → (Fin n → ℝ)) x :=
  ⟨differentiableAt_id, by rw [NumericalAnalysis.jacobianMatrix_id]; exact isUnit_one⟩
/-- A linear matrix-vector map `z ↦ A *ᵥ z` is differentially invertible at `x` iff `IsUnit A`. -/
theorem isDifferentiallyInvertibleAt_mulVec_iff (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    IsDifferentiallyInvertibleAt (fun z : Fin n → ℝ ↦ A *ᵥ z) x ↔ IsUnit A := by
  rw [isDifferentiallyInvertibleAt_iff,
    and_iff_right (NumericalAnalysis.differentiableAt_mulVec A x),
    NumericalAnalysis.jacobianMatrix_mulVec_map]
/-- Differential invertibility is preserved under composition of maps. -/
theorem IsDifferentiallyInvertibleAt.comp {g f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hg : IsDifferentiallyInvertibleAt g (f x)) (hf : IsDifferentiallyInvertibleAt f x) :
    IsDifferentiallyInvertibleAt (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [NumericalAnalysis.jacobianMatrix_comp hg.1 hf.1]; exact hg.2.mul hf.2

/-- Differential inverse $(f'(x))^{-1} v \in \mathbb{R}^n$ of $f$ at $x$ applied to $v$. -/
noncomputable def differentialInverse (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ) :
    Fin n → ℝ := (NumericalAnalysis.jacobianMatrix f x)⁻¹ *ᵥ v
theorem differentialInverse_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ) :
    differentialInverse f x v = (NumericalAnalysis.jacobianMatrix f x)⁻¹ *ᵥ v := rfl
@[grind =] theorem differentialInverse_apply (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ)
    (i : Fin n) : differentialInverse f x v i = ((NumericalAnalysis.jacobianMatrix f x)⁻¹ *ᵥ v) i :=
  rfl
@[simp, grind =] theorem differentialInverse_zero (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : differentialInverse f x 0 = 0 := by
  rw [differentialInverse_def, Matrix.mulVec_zero]
@[simp, grind =] theorem differentialInverse_neg (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x v : Fin n → ℝ) : differentialInverse f x (-v) = -differentialInverse f x v := by
  simp_rw [differentialInverse_def]; exact Matrix.mulVec_neg _ _
@[simp, grind =] theorem differentialInverse_add (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x u v : Fin n → ℝ) : differentialInverse f x (u + v) =
      differentialInverse f x u + differentialInverse f x v := by
  simp_rw [differentialInverse_def]; exact Matrix.mulVec_add _ _ _
@[simp, grind =] theorem differentialInverse_sub (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x u v : Fin n → ℝ) : differentialInverse f x (u - v) =
      differentialInverse f x u - differentialInverse f x v := by
  simp_rw [differentialInverse_def]; exact Matrix.mulVec_sub _ _ _
@[simp, grind =] theorem differentialInverse_smul (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (c : ℝ) (v : Fin n → ℝ) : differentialInverse f x (c • v) = c • differentialInverse f x v := by
  simp_rw [differentialInverse_def]; exact Matrix.mulVec_smul _ _ _
@[simp, grind =] theorem differentialInverse_id (x v : Fin n → ℝ) :
    differentialInverse (id : (Fin n → ℝ) → (Fin n → ℝ)) x v = v := by
  simp [differentialInverse_def]
/-- Right-inverse identity $f'(x) \cdot ((f'(x))^{-1} v) = v$ when $f$ is differentially
invertible at $x$. -/
theorem jacobianMatrix_mulVec_differentialInverse {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : IsDifferentiallyInvertibleAt f x) (v : Fin n → ℝ) :
    NumericalAnalysis.jacobianMatrix f x *ᵥ differentialInverse f x v = v := by
  rw [differentialInverse_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hf.isUnit_det_jacobianMatrix, Matrix.one_mulVec]
/-- Left-inverse identity $(f'(x))^{-1} (f'(x) w) = w$ when $f$ is differentially invertible at
$x$. -/
theorem differentialInverse_jacobianMatrix_mulVec {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : IsDifferentiallyInvertibleAt f x) (w : Fin n → ℝ) :
    differentialInverse f x (NumericalAnalysis.jacobianMatrix f x *ᵥ w) = w := by
  rw [differentialInverse_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hf.isUnit_det_jacobianMatrix, Matrix.one_mulVec]
/-- Linear-system characterization of the differential inverse: $w = (f'(x))^{-1} v$ holds if and
only if $f'(x) w = v$. -/
theorem eq_differentialInverse_iff {f : (Fin n → ℝ) → (Fin n → ℝ)} {x w v : Fin n → ℝ}
    (hf : IsDifferentiallyInvertibleAt f x) :
    w = differentialInverse f x v ↔ NumericalAnalysis.jacobianMatrix f x *ᵥ w = v := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact jacobianMatrix_mulVec_differentialInverse hf v
  · rintro rfl; exact (differentialInverse_jacobianMatrix_mulVec hf w).symm
end DifferentialInversion

/-! ### 2. Ordered Finite Matrix Products and Order-Reversing Inversion -/

section OrderedMatrixProducts
variable {n k : ℕ}
/-- Forward chain-rule matrix product $M_{m-1} \cdots M_1 M_0$ of $m$ matrices in
$\mathbb{R}^{n \times n}$, corresponding to 1-based $M_m \cdots M_1$. -/
def forwardMatrixProd {m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  match m with
  | 0 => 1
  | m + 1 => M (Fin.last m) * forwardMatrixProd (fun i : Fin m ↦ M i.castSucc)
@[simp, grind =] theorem forwardMatrixProd_zero (M : Fin 0 → Matrix (Fin n) (Fin n) ℝ) :
    forwardMatrixProd M = 1 := rfl
@[simp, grind =] theorem forwardMatrixProd_succ {m : ℕ}
    (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    forwardMatrixProd M = M (Fin.last m) * forwardMatrixProd (fun i : Fin m ↦ M i.castSucc) := rfl
/-- Characterization of `forwardMatrixProd` as a left fold over `Fin m`. -/
theorem forwardMatrixProd_def {m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    forwardMatrixProd M = Fin.foldl m (fun P i ↦ M i * P) 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [forwardMatrixProd_succ, Fin.foldl_succ_last, ← ih]
/-- Single-factor evaluation of `forwardMatrixProd`. -/
theorem forwardMatrixProd_one (M : Fin 1 → Matrix (Fin n) (Fin n) ℝ) :
    forwardMatrixProd M = M 0 := by simp
/-- Two-factor evaluation `forwardMatrixProd M = M 1 * M 0`. -/
theorem forwardMatrixProd_two (M : Fin 2 → Matrix (Fin n) (Fin n) ℝ) :
    forwardMatrixProd M = M 1 * M 0 := by simp [Fin.last]
/-- Front-peel identity `forwardMatrixProd M = forwardMatrixProd (fun i ↦ M i.succ) * M 0`. -/
theorem forwardMatrixProd_cons {m : ℕ} (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    forwardMatrixProd M = forwardMatrixProd (fun i : Fin m ↦ M i.succ) * M 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [forwardMatrixProd_succ, ih (fun i : Fin (m + 1) ↦ M i.castSucc)]
    simp_rw [← Fin.succ_castSucc]
    rw [Fin.castSucc_zero, ← Fin.succ_last, ← Matrix.mul_assoc,
      ← forwardMatrixProd_succ (fun i : Fin (m + 1) ↦ M i.succ)]

/-- Reverse-ordered matrix product $M_0 M_1 \cdots M_{m-1}$ of $m$ matrices in
$\mathbb{R}^{n \times n}$, corresponding to 1-based $M_1 \cdots M_m$. -/
def reverseMatrixProd {m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  match m with
  | 0 => 1
  | m + 1 => reverseMatrixProd (fun i : Fin m ↦ M i.castSucc) * M (Fin.last m)
@[simp, grind =] theorem reverseMatrixProd_zero (M : Fin 0 → Matrix (Fin n) (Fin n) ℝ) :
    reverseMatrixProd M = 1 := rfl
@[simp, grind =] theorem reverseMatrixProd_succ {m : ℕ}
    (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    reverseMatrixProd M = reverseMatrixProd (fun i : Fin m ↦ M i.castSucc) * M (Fin.last m) := rfl
variable {m : ℕ}
/-- Characterization of `reverseMatrixProd` as a left fold over `Fin m`. -/
theorem reverseMatrixProd_def (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    reverseMatrixProd M = Fin.foldl m (fun P i ↦ P * M i) 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [reverseMatrixProd_succ, Fin.foldl_succ_last, ← ih]
/-- Single-factor evaluation of `reverseMatrixProd`. -/
theorem reverseMatrixProd_one (M : Fin 1 → Matrix (Fin n) (Fin n) ℝ) :
    reverseMatrixProd M = M 0 := by simp
/-- Two-factor evaluation `reverseMatrixProd M = M 0 * M 1`. -/
theorem reverseMatrixProd_two (M : Fin 2 → Matrix (Fin n) (Fin n) ℝ) :
    reverseMatrixProd M = M 0 * M 1 := by simp [Fin.last]
/-- Front-peel identity `reverseMatrixProd M = M 0 * reverseMatrixProd (fun i ↦ M i.succ)`. -/
theorem reverseMatrixProd_cons (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    reverseMatrixProd M = M 0 * reverseMatrixProd (fun i : Fin m ↦ M i.succ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [reverseMatrixProd_succ, ih (fun i : Fin (m + 1) ↦ M i.castSucc)]
    simp_rw [← Fin.succ_castSucc]
    rw [Fin.castSucc_zero, ← Fin.succ_last, Matrix.mul_assoc,
      ← reverseMatrixProd_succ (fun i : Fin (m + 1) ↦ M i.succ)]

/-- Determinant of a forward matrix product equals the product of the factor determinants. -/
theorem det_forwardMatrixProd (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (forwardMatrixProd M).det = ∏ i : Fin m, (M i).det := by
  induction m with
  | zero => simp
  | succ m ih => rw [forwardMatrixProd_succ, Matrix.det_mul, ih, Fin.prod_univ_castSucc, mul_comm]
/-- Determinant of a reverse matrix product equals the product of the factor determinants. -/
theorem det_reverseMatrixProd (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (reverseMatrixProd M).det = ∏ i : Fin m, (M i).det := by
  induction m with
  | zero => simp
  | succ m ih => rw [reverseMatrixProd_succ, Matrix.det_mul, ih, Fin.prod_univ_castSucc]
/-- A forward matrix product is invertible if and only if every factor matrix is invertible. -/
theorem isUnit_forwardMatrixProd_iff (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (forwardMatrixProd M) ↔ ∀ i : Fin m, IsUnit (M i) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_forwardMatrixProd, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
/-- A reverse matrix product is invertible if and only if every factor matrix is invertible. -/
theorem isUnit_reverseMatrixProd_iff (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (reverseMatrixProd M) ↔ ∀ i : Fin m, IsUnit (M i) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_reverseMatrixProd, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
/-- Transposing a forward matrix product reverses the multiplication order of the transposes. -/
theorem transpose_forwardMatrixProd (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (forwardMatrixProd M)ᵀ = reverseMatrixProd (fun i ↦ (M i)ᵀ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [forwardMatrixProd_succ, Matrix.transpose_mul, ih, reverseMatrixProd_succ]
/-- Transposing a reverse matrix product produces the forward product of the transposes. -/
theorem transpose_reverseMatrixProd (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (reverseMatrixProd M)ᵀ = forwardMatrixProd (fun i ↦ (M i)ᵀ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [reverseMatrixProd_succ, Matrix.transpose_mul, ih, forwardMatrixProd_succ]

/-- Telescoping cancellation $(M_0^{-1} \cdots M_{m-1}^{-1}) (M_{m-1} \cdots M_0) = I_n$ when every
factor $M_i$ is invertible. -/
theorem reverseMatrixProd_inv_mul_forwardMatrixProd {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i : Fin m, IsUnit (M i)) :
    reverseMatrixProd (fun i ↦ (M i)⁻¹) * forwardMatrixProd M = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hLast : IsUnit (M (Fin.last m)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hM (Fin.last m))
    rw [reverseMatrixProd_succ, forwardMatrixProd_succ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (M (Fin.last m))⁻¹, Matrix.nonsing_inv_mul _ hLast, Matrix.one_mul]
    exact ih (fun i ↦ hM i.castSucc)
private theorem forwardMatrixProd_inv_mul_reverseMatrixProd {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i : Fin m, IsUnit (M i)) :
    forwardMatrixProd (fun i ↦ (M i)⁻¹) * reverseMatrixProd M = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hZero : IsUnit (M 0).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM 0)
    rw [forwardMatrixProd_cons, reverseMatrixProd_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (M 0)⁻¹, Matrix.nonsing_inv_mul _ hZero, Matrix.one_mul]
    exact ih (fun i ↦ hM i.succ)
/-- Order-reversing inversion $(M_{m-1} \cdots M_0)^{-1} = M_0^{-1} \cdots M_{m-1}^{-1}$. -/
theorem forwardMatrixProd_inv {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (forwardMatrixProd M)) :
    (forwardMatrixProd M)⁻¹ = reverseMatrixProd (fun i ↦ (M i)⁻¹) :=
  Matrix.inv_eq_left_inv
    (reverseMatrixProd_inv_mul_forwardMatrixProd ((isUnit_forwardMatrixProd_iff M).mp h))
/-- Order-reversing inversion $(M_0 \cdots M_{m-1})^{-1} = M_{m-1}^{-1} \cdots M_0^{-1}$. -/
theorem reverseMatrixProd_inv {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (reverseMatrixProd M)) :
    (reverseMatrixProd M)⁻¹ = forwardMatrixProd (fun i ↦ (M i)⁻¹) :=
  Matrix.inv_eq_left_inv
    (forwardMatrixProd_inv_mul_reverseMatrixProd ((isUnit_reverseMatrixProd_iff M).mp h))
private theorem nonsing_inv_nonsing_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A⁻¹⁻¹ = A :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA))
private theorem isUnit_nonsing_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ :=
  IsUnit.of_mul_eq_one A (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA))
/-- Inverting the forward product of factor inverses recovers the reverse product of the original
factors: $(M_{m-1}^{-1} \cdots M_0^{-1})^{-1} = M_0 \cdots M_{m-1}$. -/
theorem forwardMatrixProd_inv_inv {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i : Fin m, IsUnit (M i)) :
    (forwardMatrixProd (fun i ↦ (M i)⁻¹))⁻¹ = reverseMatrixProd M := by
  have hInvUnit : IsUnit (forwardMatrixProd (fun i ↦ (M i)⁻¹)) :=
    (isUnit_forwardMatrixProd_iff _).mpr (fun i ↦ isUnit_nonsing_inv_of_isUnit (hM i))
  rw [forwardMatrixProd_inv hInvUnit]; congr 1; ext i : 1
  exact nonsing_inv_nonsing_inv_of_isUnit (hM i)

/-- Right-associated matrix-vector sweep $M_0 (M_1 (\cdots (M_{m-1} v) \cdots))$. -/
def reverseMulVec (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  Fin.foldr m (fun i w ↦ M i *ᵥ w) v
theorem reverseMulVec_def (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    reverseMulVec M v = Fin.foldr m (fun i w ↦ M i *ᵥ w) v := rfl
@[simp, grind =] theorem reverseMulVec_zero (M : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    reverseMulVec M v = v := rfl
@[simp, grind =] theorem reverseMulVec_succ (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : reverseMulVec M v = M 0 *ᵥ reverseMulVec (fun i : Fin m ↦ M i.succ) v :=
  Fin.foldr_succ _ _
/-- Last-step peel for `reverseMulVec`: applies `M (Fin.last m)` first, then sweeps `castSucc`. -/
theorem reverseMulVec_succ_last (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    reverseMulVec M v = reverseMulVec (fun i : Fin m ↦ M i.castSucc) (M (Fin.last m) *ᵥ v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [reverseMulVec_succ, ih (fun i : Fin (m + 1) ↦ M i.succ), ← Fin.succ_last]
    exact (reverseMulVec_succ (fun i : Fin (m + 1) ↦ M i.castSucc)
      (M (Fin.last m).succ *ᵥ v)).symm
/-- Right-associated matrix-matrix sweep $M_0 (M_1 (\cdots (M_{m-1} Y) \cdots))$. -/
def reverseMulMat (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ := Fin.foldr m (fun i W ↦ M i * W) Y
theorem reverseMulMat_def (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    reverseMulMat M Y = Fin.foldr m (fun i W ↦ M i * W) Y := rfl
@[simp, grind =] theorem reverseMulMat_zero (M : Fin 0 → Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin k) ℝ) : reverseMulMat M Y = Y := rfl
@[simp, grind =] theorem reverseMulMat_succ (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    reverseMulMat M Y = M 0 * reverseMulMat (fun i : Fin m ↦ M i.succ) Y := Fin.foldr_succ _ _
/-- Right-associated matrix-vector sweep equals multiplication by `reverseMatrixProd M`. -/
theorem reverseMatrixProd_mulVec (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    reverseMatrixProd M *ᵥ v = reverseMulVec M v := by
  induction m with
  | zero => simp
  | succ m ih => rw [reverseMatrixProd_cons, ← Matrix.mulVec_mulVec, ih, reverseMulVec_succ]
/-- Right-associated matrix-matrix sweep equals multiplication by `reverseMatrixProd M`. -/
theorem reverseMatrixProd_mul (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin k) ℝ) : reverseMatrixProd M * Y = reverseMulMat M Y := by
  induction m with
  | zero => simp
  | succ m ih => rw [reverseMatrixProd_cons, Matrix.mul_assoc, ih, reverseMulMat_succ]

/-- Forward-associated matrix-matrix sweep $M_{m-1} (\cdots (M_0 X) \cdots)$ via `Fin.foldl`. -/
def forwardMulMat (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ := Fin.foldl m (fun Xacc i ↦ M i * Xacc) X
theorem forwardMulMat_def (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    forwardMulMat M X = Fin.foldl m (fun Xacc i ↦ M i * Xacc) X := rfl
@[simp, grind =] theorem forwardMulMat_zero (M : Fin 0 → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : forwardMulMat M X = X := rfl
@[simp, grind =] theorem forwardMulMat_succ (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    forwardMulMat M X = M (Fin.last m) * forwardMulMat (fun i : Fin m ↦ M i.castSucc) X :=
  Fin.foldl_succ_last _ _
/-- Front-peel step for `forwardMulMat`: applies `M 0` first, then sweeps `M i.succ`. -/
theorem forwardMulMat_cons (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    forwardMulMat M X = forwardMulMat (fun i : Fin m ↦ M i.succ) (M 0 * X) := Fin.foldl_succ _ _
/-- Forward-associated matrix sweep equals left-multiplication by `forwardMatrixProd M`. -/
theorem forwardMulMat_eq_forwardMatrixProd_mul (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : forwardMulMat M X = forwardMatrixProd M * X := by
  induction m with
  | zero => simp
  | succ m ih => rw [forwardMulMat_succ, ih, forwardMatrixProd_succ, Matrix.mul_assoc]
end OrderedMatrixProducts

/-! ### 3. Elemental Subprogram Composition, Chain Rule, and Composite Inversion -/

section CompositeProgram
variable {m n : ℕ}
/-- Intermediate state trajectory $x_0, x_1, \ldots, x_m \in \mathbb{R}^n$ generated by sequential
evaluation $x_{i+1} = f_i(x_i)$ of $m$ elemental subprograms starting from $x_0$. -/
def compositeState (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    Fin (m + 1) → (Fin n → ℝ) := Fin.induction x₀ (fun i prev ↦ f i prev)
theorem compositeState_def (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    compositeState f x₀ = Fin.induction x₀ (fun i prev ↦ f i prev) := rfl
@[simp, grind =] theorem compositeState_zero (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : compositeState f x₀ 0 = x₀ := rfl
@[simp, grind =] theorem compositeState_succ (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (i : Fin m) :
    compositeState f x₀ i.succ = f i (compositeState f x₀ i.castSucc) := rfl
/-- Prefix invariance of `compositeState` along `Fin.castSucc`. -/
theorem compositeState_castSucc (f : Fin (m + 1) → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (j : Fin (m + 1)) :
    compositeState f x₀ j.castSucc = compositeState (fun i : Fin m ↦ f i.castSucc) x₀ j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← Fin.succ_castSucc, compositeState_succ, ih, compositeState_succ]
/-- Tail shift of `compositeState`: step `j.succ` from `x₀` equals step `j` of the tail subprograms
starting from `f 0 x₀`. -/
theorem compositeState_tail (f : Fin (m + 1) → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (j : Fin (m + 1)) :
    compositeState f x₀ j.succ = compositeState (fun i : Fin m ↦ f i.succ) (f 0 x₀) j := by
  induction j using Fin.induction with
  | zero => rw [compositeState_succ, Fin.castSucc_zero, compositeState_zero, compositeState_zero]
  | succ i ih => rw [compositeState_succ, compositeState_succ, ← Fin.succ_castSucc, ih]

/-- Composite program evaluation $x_m = f_{m-1}(\cdots(f_0(x_0))\cdots) \in \mathbb{R}^n$. -/
def compositeProgram (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  compositeState f x₀ (Fin.last m)
theorem compositeProgram_def (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    compositeProgram f x₀ = compositeState f x₀ (Fin.last m) := rfl
@[simp, grind =] theorem compositeProgram_zero (f : Fin 0 → (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : compositeProgram f x₀ = x₀ := rfl
@[simp, grind =] theorem compositeProgram_succ (f : Fin (m + 1) → (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : compositeProgram f x₀ =
      f (Fin.last m) (compositeProgram (fun i : Fin m ↦ f i.castSucc) x₀) := by
  rw [compositeProgram_def, ← Fin.succ_last, compositeState_succ, compositeState_castSucc,
    ← compositeProgram_def]
/-- Single-step evaluation `compositeProgram f x₀ = f 0 x₀`. -/
theorem compositeProgram_one (f : Fin 1 → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    compositeProgram f x₀ = f 0 x₀ := by simp
/-- Two-step evaluation `compositeProgram f x₀ = f 1 (f 0 x₀)`. -/
theorem compositeProgram_two (f : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    compositeProgram f x₀ = f 1 (f 0 x₀) := by simp [Fin.last]
/-- Front-peel identity `compositeProgram f x₀ = compositeProgram (fun i ↦ f i.succ) (f 0 x₀)`. -/
theorem compositeProgram_cons (f : Fin (m + 1) → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    compositeProgram f x₀ = compositeProgram (fun i : Fin m ↦ f i.succ) (f 0 x₀) := by
  rw [compositeProgram_def, ← Fin.succ_last, compositeState_tail, ← compositeProgram_def]
/-- Function-level composition peel for `compositeProgram` on `m + 1` elemental subprograms. -/
theorem compositeProgram_succ_comp (f : Fin (m + 1) → (Fin n → ℝ) → (Fin n → ℝ)) :
    compositeProgram f = f (Fin.last m) ∘ compositeProgram (fun i : Fin m ↦ f i.castSucc) :=
  funext (compositeProgram_succ f)

/-- Continuity of `compositeProgram f` at `x₀` when each `f i` is continuous at its visited
intermediate state. -/
theorem continuousAt_compositeProgram {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hCont : ∀ i : Fin m, ContinuousAt (f i) (compositeState f x₀ i.castSucc)) :
    ContinuousAt (compositeProgram f) x₀ := by
  induction m with
  | zero => change ContinuousAt id x₀; exact continuousAt_id
  | succ m ih =>
    rw [compositeProgram_succ_comp]
    refine ContinuousAt.comp ?_ (ih fun i ↦ by rw [← compositeState_castSucc]; exact hCont _)
    rw [compositeProgram_def, ← compositeState_castSucc]; exact hCont (Fin.last m)
/-- Local germ congruence for `compositeProgram`: if each `f i` is continuous at its visited state
and `g i` agrees with `f i` on a neighborhood of that state, then `compositeProgram g` agrees with
`compositeProgram f` on a neighborhood of `x₀`. -/
theorem eventuallyEq_compositeProgram {f g : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hCont : ∀ i : Fin m, ContinuousAt (f i) (compositeState f x₀ i.castSucc))
    (hEq : ∀ i : Fin m, g i =ᶠ[𝓝 (compositeState f x₀ i.castSucc)] f i) :
    compositeProgram g =ᶠ[𝓝 x₀] compositeProgram f := by
  induction m with
  | zero => exact Filter.EventuallyEq.rfl
  | succ m ih =>
    let fInit : Fin m → (Fin n → ℝ) → (Fin n → ℝ) := fun i ↦ f i.castSucc
    let gInit : Fin m → (Fin n → ℝ) → (Fin n → ℝ) := fun i ↦ g i.castSucc
    have hContInit : ∀ i : Fin m, ContinuousAt (fInit i) (compositeState fInit x₀ i.castSucc) :=
      fun i ↦ by rw [← compositeState_castSucc]; exact hCont i.castSucc
    have ihEq : compositeProgram gInit =ᶠ[𝓝 x₀] compositeProgram fInit :=
      ih hContInit (fun i ↦ by rw [← compositeState_castSucc]; exact hEq i.castSucc)
    have hLastEq : g (Fin.last m) =ᶠ[𝓝 (compositeProgram fInit x₀)] f (Fin.last m) := by
      rw [compositeProgram_def, ← compositeState_castSucc]; exact hEq (Fin.last m)
    refine (Filter.EventuallyEq.of_eq (funext (compositeProgram_succ g))).trans ?_
    exact ((ihEq.fun_comp (g (Fin.last m))).trans
      (hLastEq.comp_tendsto (continuousAt_compositeProgram hContInit).tendsto)).trans
      (Filter.EventuallyEq.of_eq (funext (compositeProgram_succ f)).symm)

/-- Elemental Jacobian matrix $f'_i(x_i) \in \mathbb{R}^{n \times n}$ evaluated along the primal
trajectory of `f` starting at `x₀`. -/
noncomputable def elementalJacobian (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (i : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  NumericalAnalysis.jacobianMatrix (f i) (compositeState f x₀ i.castSucc)
theorem elementalJacobian_def (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (i : Fin m) : elementalJacobian f x₀ i =
      NumericalAnalysis.jacobianMatrix (f i) (compositeState f x₀ i.castSucc) := rfl
/-- Prefix invariance of `elementalJacobian` along `Fin.castSucc`. -/
theorem elementalJacobian_castSucc (f : Fin (m + 1) → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (i : Fin m) : elementalJacobian f x₀ i.castSucc =
      elementalJacobian (fun j : Fin m ↦ f j.castSucc) x₀ i := by
  rw [elementalJacobian_def, compositeState_castSucc, elementalJacobian_def]
/-- Fréchet differentiability of `compositeProgram f` at `x₀` when each elemental subprogram `f i`
is Fréchet differentiable at its visited intermediate state. -/
theorem differentiableAt_compositeProgram {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc)) :
    DifferentiableAt ℝ (compositeProgram f) x₀ := by
  induction m with
  | zero => change DifferentiableAt ℝ id x₀; exact differentiableAt_id
  | succ m ih =>
    rw [compositeProgram_succ_comp]
    refine DifferentiableAt.comp x₀ ?_ (ih fun i ↦ by rw [← compositeState_castSucc]; exact hDiff _)
    rw [compositeProgram_def, ← compositeState_castSucc]; exact hDiff (Fin.last m)
/-- Strict Fréchet differentiability of `compositeProgram f` at `x₀` when each elemental subprogram
`f i` has a strict Fréchet derivative at its visited intermediate state. -/
theorem hasStrictFDerivAt_compositeProgram {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin m → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (f i) (L i) (compositeState f x₀ i.castSucc)) :
    HasStrictFDerivAt (compositeProgram f) (fderiv ℝ (compositeProgram f) x₀) x₀ := by
  induction m with
  | zero =>
    change HasStrictFDerivAt id (fderiv ℝ id x₀) x₀
    rw [fderiv_id]; exact hasStrictFDerivAt_id x₀
  | succ m ih =>
    let fInit : Fin m → (Fin n → ℝ) → (Fin n → ℝ) := fun i ↦ f i.castSucc
    have hInner := ih (f := fInit) (L := fun i ↦ L i.castSucc) fun i ↦ by
      rw [← compositeState_castSucc]; exact hStrict i.castSucc
    have hOuter : HasStrictFDerivAt (f (Fin.last m)) (L (Fin.last m))
        (compositeProgram fInit x₀) := by
      rw [compositeProgram_def, ← compositeState_castSucc]; exact hStrict (Fin.last m)
    have hComp := hOuter.comp x₀ hInner
    rw [funext (compositeProgram_succ f), hComp.hasFDerivAt.fderiv]; exact hComp
/-- Chain rule for `compositeProgram`: the coordinate Jacobian matrix of `compositeProgram f` at
`x₀` equals `forwardMatrixProd (elementalJacobian f x₀)`. -/
theorem jacobianMatrix_compositeProgram {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc)) :
    NumericalAnalysis.jacobianMatrix (compositeProgram f) x₀ =
      forwardMatrixProd (elementalJacobian f x₀) := by
  induction m with
  | zero =>
    change NumericalAnalysis.jacobianMatrix id x₀ = _
    rw [NumericalAnalysis.jacobianMatrix_id, forwardMatrixProd_zero]
  | succ m ih =>
    let fInit : Fin m → (Fin n → ℝ) → (Fin n → ℝ) := fun i ↦ f i.castSucc
    have hDiffInit : ∀ i : Fin m,
        DifferentiableAt ℝ (fInit i) (compositeState fInit x₀ i.castSucc) :=
      fun i ↦ by rw [← compositeState_castSucc]; exact hDiff i.castSucc
    have hLastDiff : DifferentiableAt ℝ (f (Fin.last m)) (compositeProgram fInit x₀) := by
      rw [compositeProgram_def, ← compositeState_castSucc]; exact hDiff (Fin.last m)
    rw [compositeProgram_succ_comp,
      NumericalAnalysis.jacobianMatrix_comp hLastDiff (differentiableAt_compositeProgram hDiffInit),
      ih hDiffInit, forwardMatrixProd_succ]
    congr 1
    · rw [elementalJacobian_def, compositeProgram_def, compositeState_castSucc]
    · congr 1; ext i : 1; exact (elementalJacobian_castSucc f x₀ i).symm
/-- Equivalence between composite differential invertibility and unit invertibility of every
elemental Jacobian along the primal trajectory. -/
theorem isDifferentiallyInvertibleAt_compositeProgram_iff {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc)) :
    IsDifferentiallyInvertibleAt (compositeProgram f) x₀ ↔
      ∀ i : Fin m, IsUnit (elementalJacobian f x₀ i) := by
  rw [isDifferentiallyInvertibleAt_iff, and_iff_right (differentiableAt_compositeProgram hDiff),
    jacobianMatrix_compositeProgram hDiff, isUnit_forwardMatrixProd_iff]
/-- Invertibility of the composite Jacobian implies invertibility of every elemental Jacobian. -/
theorem isUnit_elementalJacobian_of_composite {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) x₀) :
    ∀ i : Fin m, IsUnit (elementalJacobian f x₀ i) :=
  (isDifferentiallyInvertibleAt_compositeProgram_iff hDiff).mp hInv
/-- Differential invertibility of `compositeProgram f` at `x₀` implies differential invertibility
of every elemental subprogram `f i` at `compositeState f x₀ i.castSucc`. -/
theorem isDifferentiallyInvertibleAt_elemental_of_composite
    {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) x₀) :
    ∀ i : Fin m, IsDifferentiallyInvertibleAt (f i) (compositeState f x₀ i.castSucc) :=
  fun i ↦ ⟨hDiff i, isUnit_elementalJacobian_of_composite hDiff hInv i⟩
/-- If every elemental subprogram `f i` is differentially invertible at its visited state, then
`compositeProgram f` is differentially invertible at `x₀`. -/
theorem isDifferentiallyInvertibleAt_compositeProgram_of_elemental
    {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hElem : ∀ i : Fin m, IsDifferentiallyInvertibleAt (f i) (compositeState f x₀ i.castSucc)) :
    IsDifferentiallyInvertibleAt (compositeProgram f) x₀ :=
  (isDifferentiallyInvertibleAt_compositeProgram_iff (fun i ↦ (hElem i).1)).mpr fun i ↦ (hElem i).2
/-- Order-reversing Jacobian inversion for composite programs:
$(f'(x_0))^{-1} = (f'_0(x_0))^{-1} \cdots (f'_{m-1}(x_{m-1}))^{-1}$. -/
theorem jacobianMatrix_compositeProgram_inv {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) x₀) :
    (NumericalAnalysis.jacobianMatrix (compositeProgram f) x₀)⁻¹ =
      reverseMatrixProd (fun i ↦ (elementalJacobian f x₀ i)⁻¹) := by
  have hUnit : IsUnit (forwardMatrixProd (elementalJacobian f x₀)) := by
    rw [← jacobianMatrix_compositeProgram hDiff]; exact hInv.isUnit_jacobianMatrix
  rw [jacobianMatrix_compositeProgram hDiff, forwardMatrixProd_inv hUnit]
/-- Differential inverse of a composite program as a right-associated reverse sweep of elemental
inverse Jacobians: $(f'(x_0))^{-1} v = (f'_0(x_0))^{-1} (\cdots ((f'_{m-1}(x_{m-1}))^{-1} v))$. -/
theorem differentialInverse_compositeProgram {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) x₀) (v : Fin n → ℝ) :
    differentialInverse (compositeProgram f) x₀ v =
      reverseMulVec (fun i ↦ (elementalJacobian f x₀ i)⁻¹) v := by
  rw [differentialInverse_def, jacobianMatrix_compositeProgram_inv hDiff hInv,
    reverseMatrixProd_mulVec]
end CompositeProgram

/-! ### 4. Vector Tangent AD and Vector Adjoint AD -/

section AlgorithmicDifferentiation
variable {m n k : ℕ}
/-- Vector tangent-mode Algorithmic Differentiation $\dot{f}(x, \dot{X}) = (f(x), f'(x) \dot{X})$
for seed matrix $\dot{X} \in \mathbb{R}^{n \times k}$. -/
noncomputable def tangentAD (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Xdot : Matrix (Fin n) (Fin k) ℝ) : (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ :=
  (f x, NumericalAnalysis.jacobianMatrix f x * Xdot)
theorem tangentAD_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Xdot : Matrix (Fin n) (Fin k) ℝ) :
    tangentAD f x Xdot = (f x, NumericalAnalysis.jacobianMatrix f x * Xdot) := rfl
@[simp, grind =] theorem tangentAD_fst (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Xdot : Matrix (Fin n) (Fin k) ℝ) : (tangentAD f x Xdot).1 = f x := rfl
@[simp, grind =] theorem tangentAD_snd (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Xdot : Matrix (Fin n) (Fin k) ℝ) :
    (tangentAD f x Xdot).2 = NumericalAnalysis.jacobianMatrix f x * Xdot := rfl
/-- Seeding vector tangent AD with $I_n$ accumulates the dense Jacobian matrix $f'(x)$. -/
theorem tangentAD_snd_one (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    (tangentAD f x (1 : Matrix (Fin n) (Fin n) ℝ)).2 = NumericalAnalysis.jacobianMatrix f x := by
  simp
/-- Forward-sweep evaluation of vector tangent AD on a composite program via `forwardMulMat`. -/
theorem tangentAD_compositeProgram_snd {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc))
    (Xdot : Matrix (Fin n) (Fin k) ℝ) :
    (tangentAD (compositeProgram f) x₀ Xdot).2 = forwardMulMat (elementalJacobian f x₀) Xdot := by
  rw [tangentAD_snd, jacobianMatrix_compositeProgram hDiff, forwardMulMat_eq_forwardMatrixProd_mul]

/-- Vector adjoint-mode Algorithmic Differentiation
$\bar{f}(x, \bar{Y}) = (f(x), (f'(x))^{\mathsf{T}} \bar{Y})$ for seed
$\bar{Y} \in \mathbb{R}^{n \times k}$. -/
noncomputable def adjointAD (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Ybar : Matrix (Fin n) (Fin k) ℝ) : (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ :=
  (f x, (NumericalAnalysis.jacobianMatrix f x)ᵀ * Ybar)
theorem adjointAD_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Ybar : Matrix (Fin n) (Fin k) ℝ) :
    adjointAD f x Ybar = (f x, (NumericalAnalysis.jacobianMatrix f x)ᵀ * Ybar) := rfl
@[simp, grind =] theorem adjointAD_fst (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Ybar : Matrix (Fin n) (Fin k) ℝ) : (adjointAD f x Ybar).1 = f x := rfl
@[simp, grind =] theorem adjointAD_snd (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (Ybar : Matrix (Fin n) (Fin k) ℝ) :
    (adjointAD f x Ybar).2 = (NumericalAnalysis.jacobianMatrix f x)ᵀ * Ybar := rfl
/-- Seeding vector adjoint AD with $I_n$ accumulates $(f'(x))^{\mathsf{T}}$. -/
theorem adjointAD_snd_one (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    (adjointAD f x (1 : Matrix (Fin n) (Fin n) ℝ)).2 =
      (NumericalAnalysis.jacobianMatrix f x)ᵀ := by simp
/-- Right-associated reverse-mode identity for vector adjoint AD on a composite program. -/
theorem adjointAD_compositeProgram_snd {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc))
    (Ybar : Matrix (Fin n) (Fin k) ℝ) :
    (adjointAD (compositeProgram f) x₀ Ybar).2 =
      reverseMulMat (fun i ↦ (elementalJacobian f x₀ i)ᵀ) Ybar := by
  rw [adjointAD_snd, jacobianMatrix_compositeProgram hDiff, transpose_forwardMatrixProd,
    reverseMatrixProd_mul]
end AlgorithmicDifferentiation

/-! ### 5. Newton's Method and Matrix-Free Factored Newton Step -/

section NewtonMethod
variable {m n : ℕ}
/-- Newton step direction $\Delta x = -(f'(x))^{-1} f(x)$ at state $x \in \mathbb{R}^n$. -/
noncomputable def newtonDirection (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  -differentialInverse f x (f x)
theorem newtonDirection_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    newtonDirection f x = -differentialInverse f x (f x) := rfl
/-- Explicit inverse-Jacobian form of `newtonDirection`. -/
theorem newtonDirection_eq_neg_inv_mulVec (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    newtonDirection f x = -((NumericalAnalysis.jacobianMatrix f x)⁻¹ *ᵥ f x) := rfl
/-- At a root $f(x) = 0$, the Newton direction vanishes. -/
theorem newtonDirection_eq_zero_of_apply_eq_zero {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hfx : f x = 0) : newtonDirection f x = 0 := by simp [newtonDirection_def, hfx]
/-- When $f$ is differentially invertible at $x$, `newtonDirection f x` satisfies the linearized
matrix Newton equation $f'(x) \Delta x = -f(x)$. -/
theorem isMatrixNewtonStep_newtonDirection {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : IsDifferentiallyInvertibleAt f x) :
    NumericalAnalysis.NonlinearEquations.IsMatrixNewtonStep
      (NumericalAnalysis.jacobianMatrix f) f x (newtonDirection f x) := by
  rw [NumericalAnalysis.NonlinearEquations.isMatrixNewtonStep_iff, newtonDirection_def,
    Matrix.mulVec_neg, jacobianMatrix_mulVec_differentialInverse hf]
/-- Uniqueness characterization of `newtonDirection` via `IsMatrixNewtonStep`. -/
theorem eq_newtonDirection_iff_isMatrixNewtonStep {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x d : Fin n → ℝ} (hf : IsDifferentiallyInvertibleAt f x) :
    d = newtonDirection f x ↔
      NumericalAnalysis.NonlinearEquations.IsMatrixNewtonStep
        (NumericalAnalysis.jacobianMatrix f) f x d := by
  rw [newtonDirection_def, ← differentialInverse_neg, eq_differentialInverse_iff hf,
    NumericalAnalysis.NonlinearEquations.isMatrixNewtonStep_iff]
/-- When $f$ is differentially invertible at $x$, `newtonDirection f x = 0` holds iff $f(x) = 0$. -/
theorem newtonDirection_eq_zero_iff {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : IsDifferentiallyInvertibleAt f x) : newtonDirection f x = 0 ↔ f x = 0 := by
  rw [eq_comm, eq_newtonDirection_iff_isMatrixNewtonStep hf,
    NumericalAnalysis.NonlinearEquations.isMatrixNewtonStep_iff, Matrix.mulVec_zero, eq_comm,
    neg_eq_zero]

/-- Single Newton iteration update $x + \Delta x = x - (f'(x))^{-1} f(x)$. -/
noncomputable def newtonUpdate (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  x + newtonDirection f x
theorem newtonUpdate_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    newtonUpdate f x = x + newtonDirection f x := rfl
/-- Subtraction formula $x - (f'(x))^{-1} f(x)$ for `newtonUpdate`. -/
theorem newtonUpdate_eq_sub (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    newtonUpdate f x = x - (NumericalAnalysis.jacobianMatrix f x)⁻¹ *ᵥ f x := by
  rw [newtonUpdate_def, newtonDirection_eq_neg_inv_mulVec, sub_eq_add_neg]
/-- Fixed-point root characterization: at a differentially invertible point $x$, `newtonUpdate f`
fixes $x$ if and only if $f(x) = 0$. -/
theorem newtonUpdate_eq_self_iff {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : IsDifferentiallyInvertibleAt f x) : newtonUpdate f x = x ↔ f x = 0 := by
  rw [newtonUpdate_def, add_eq_left, newtonDirection_eq_zero_iff hf]

/-- Newton iterate sequence $x_p = (\mathrm{newtonUpdate}\;f)^{[p]}(x_0)$ starting from $x_0$. -/
noncomputable def newtonIterates (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (p : ℕ) :
    Fin n → ℝ := (newtonUpdate f)^[p] x₀
theorem newtonIterates_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (p : ℕ) :
    newtonIterates f x₀ p = (newtonUpdate f)^[p] x₀ := rfl
@[simp, grind =] theorem newtonIterates_zero (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    newtonIterates f x₀ 0 = x₀ := rfl
@[simp, grind =] theorem newtonIterates_succ (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (p : ℕ) : newtonIterates f x₀ (p + 1) = newtonUpdate f (newtonIterates f x₀ p) :=
  Function.iterate_succ_apply' (newtonUpdate f) p x₀
/-- Explicit Newton recurrence $x_{p+1} = x_p - (f'(x_p))^{-1} f(x_p)$. -/
theorem newtonIterates_succ_eq_sub (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (p : ℕ) :
    newtonIterates f x₀ (p + 1) = newtonIterates f x₀ p -
      (NumericalAnalysis.jacobianMatrix f (newtonIterates f x₀ p))⁻¹ *ᵥ
        f (newtonIterates f x₀ p) := by
  rw [newtonIterates_succ, newtonUpdate_eq_sub]

/-- Euclidean residual-norm stopping criterion $\|f(x)\|_2 \le \delta$ for Newton's method. -/
def IsResidualBelowThreshold (f : (Fin n → ℝ) → (Fin n → ℝ)) (δ : ℝ) (x : Fin n → ℝ) : Prop :=
  NumericalAnalysis.NonlinearEquations.l2ResidualNorm (f x) ≤ δ
theorem isResidualBelowThreshold_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (δ : ℝ) (x : Fin n → ℝ) :
    IsResidualBelowThreshold f δ x =
      (NumericalAnalysis.NonlinearEquations.l2ResidualNorm (f x) ≤ δ) := rfl
@[simp, grind =] theorem isResidualBelowThreshold_iff {f : (Fin n → ℝ) → (Fin n → ℝ)} {δ : ℝ}
    {x : Fin n → ℝ} : IsResidualBelowThreshold f δ x ↔
      NumericalAnalysis.NonlinearEquations.l2ResidualNorm (f x) ≤ δ := Iff.rfl
/-- Monotonicity of `IsResidualBelowThreshold` in the threshold parameter `δ`. -/
theorem IsResidualBelowThreshold.mono {f : (Fin n → ℝ) → (Fin n → ℝ)} {δ₁ δ₂ : ℝ} {x : Fin n → ℝ}
    (hδ : δ₁ ≤ δ₂) (h : IsResidualBelowThreshold f δ₁ x) : IsResidualBelowThreshold f δ₂ x :=
  le_trans h hδ
/-- At threshold $\delta = 0$, `IsResidualBelowThreshold f 0 x` holds iff $f(x) = 0$. -/
theorem isResidualBelowThreshold_zero_iff {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsResidualBelowThreshold f 0 x ↔ f x = 0 := by
  rw [isResidualBelowThreshold_iff]
  refine ⟨fun h ↦ NumericalAnalysis.NonlinearEquations.l2ResidualNorm_eq_zero_iff.mp
    (le_antisymm h (NumericalAnalysis.NonlinearEquations.l2ResidualNorm_nonneg (f x))),
    fun h ↦ by simp [h]⟩

/-- Factored reverse-product formula for the Newton direction of a composite program. -/
theorem newtonDirection_compositeProgram {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {xⱼ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f xⱼ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) xⱼ) :
    newtonDirection (compositeProgram f) xⱼ =
      -(reverseMatrixProd (fun i ↦ (elementalJacobian f xⱼ i)⁻¹) *ᵥ compositeProgram f xⱼ) := by
  rw [newtonDirection_def, differentialInverse_def, jacobianMatrix_compositeProgram_inv hDiff hInv]
/-- Right-bracketed matrix-free evaluation of the Newton direction of a composite program via
sequential elemental linear solves. -/
theorem newtonDirection_compositeProgram_matrixFree {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {xⱼ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f xⱼ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) xⱼ) :
    newtonDirection (compositeProgram f) xⱼ =
      -reverseMulVec (fun i ↦ (elementalJacobian f xⱼ i)⁻¹) (compositeProgram f xⱼ) := by
  rw [newtonDirection_compositeProgram hDiff hInv, reverseMatrixProd_mulVec]
/-- Matrix-free Newton update formula for a composite program. -/
theorem newtonUpdate_compositeProgram_matrixFree {f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {xⱼ : Fin n → ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (f i) (compositeState f xⱼ i.castSucc))
    (hInv : IsDifferentiallyInvertibleAt (compositeProgram f) xⱼ) :
    newtonUpdate (compositeProgram f) xⱼ =
      xⱼ - reverseMulVec (fun i ↦ (elementalJacobian f xⱼ i)⁻¹) (compositeProgram f xⱼ) := by
  rw [newtonUpdate_def, newtonDirection_compositeProgram_matrixFree hDiff hInv, sub_eq_add_neg]
end NewtonMethod

/-! ### 6. Non-Commutativity Witness for Composite Differential Inversion -/

section Witness
private def witnessMat0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
private def witnessMat1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
private def witnessSubprog (i : Fin 2) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  if i = 0 then fun z ↦ witnessMat0 *ᵥ z else fun z ↦ witnessMat1 *ᵥ z
/-- Concrete 2-step differentially invertible composite program on $\mathbb{R}^2$ whose elemental
Jacobians do not commute, witnessing joint satisfiability of the composite inversion hypotheses and
strict necessity of order reversal in `(jacobianMatrix (compositeProgram f) x₀)⁻¹`. -/
theorem exists_noncommuting_compositeProgram_fin2 :
    ∃ (f : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x₀ : Fin 2 → ℝ),
      (∀ i : Fin 2, DifferentiableAt ℝ (f i) (compositeState f x₀ i.castSucc)) ∧
      IsDifferentiallyInvertibleAt (compositeProgram f) x₀ ∧
      (NumericalAnalysis.jacobianMatrix (compositeProgram f) x₀)⁻¹ ≠
        forwardMatrixProd (fun i ↦ (elementalJacobian f x₀ i)⁻¹) := by
  have hElem : ∀ i : Fin 2,
      IsDifferentiallyInvertibleAt (witnessSubprog i)
        (compositeState witnessSubprog ![1, 0] i.castSucc) := fun i ↦ by
    fin_cases i
    · change IsDifferentiallyInvertibleAt (fun z ↦ witnessMat0 *ᵥ z) _
      rw [isDifferentiallyInvertibleAt_mulVec_iff, Matrix.isUnit_iff_isUnit_det]; simp [witnessMat0]
    · change IsDifferentiallyInvertibleAt (fun z ↦ witnessMat1 *ᵥ z) _
      rw [isDifferentiallyInvertibleAt_mulVec_iff, Matrix.isUnit_iff_isUnit_det]; simp [witnessMat1]
  have hDiff := fun i ↦ (hElem i).differentiableAt
  have hInv := isDifferentiallyInvertibleAt_compositeProgram_of_elemental hElem
  refine ⟨witnessSubprog, ![1, 0], hDiff, hInv, ?_⟩
  rw [jacobianMatrix_compositeProgram_inv hDiff hInv]
  have hJ0 : elementalJacobian witnessSubprog ![1, 0] 0 = witnessMat0 :=
    NumericalAnalysis.jacobianMatrix_mulVec_map witnessMat0 _
  have hJ1 : elementalJacobian witnessSubprog ![1, 0] 1 = witnessMat1 :=
    NumericalAnalysis.jacobianMatrix_mulVec_map witnessMat1 _
  have hInv0 : witnessMat0⁻¹ = !![1, -1; 0, 1] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMat0])
  have hInv1 : witnessMat1⁻¹ = !![1, 0; -1, 1] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMat1])
  intro hEq
  have h00 := congr_fun (congr_fun hEq 0) 0
  rw [reverseMatrixProd_two, forwardMatrixProd_two, hJ0, hJ1, hInv0, hInv1] at h00
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00
end Witness

end Papers.arxiv_2409_05445
