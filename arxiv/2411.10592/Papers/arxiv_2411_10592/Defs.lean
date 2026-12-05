module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Henrique Silva Coutinho, Iury Bessa,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, "A Systematic LMI Approach to Design
   Multivariable Sliding Mode Controllers", arXiv:2411.10592, https://arxiv.org/abs/2411.10592v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Robust Multivariable Sliding Mode Control: Models, Filippov Inclusions, and Lyapunov Foundations

This module formalizes, under standard Lean axioms, the uncertain multi-input multi-output (MIMO)
plant model, variable structure control (VSC) and unit vector control (UVC) laws, closed-loop
Filippov differential inclusions, global solution existence, nonlinear state transformations,
extended equivalent control, Persidskii and UVC Lyapunov functions, initial-condition sublevel sets,
and the reusable almost-everywhere Lyapunov dissipation engine for global finite-time stability.

## Main declarations

- **Polytopic uncertainty**: `unitSimplex`, `polytopicSet`, `convex_unitSimplex`,
  `isCompact_unitSimplex`, `unitSimplex_nonempty`, `vertex_mem_polytopicSet`, `convex_polytopicSet`,
  `polytopicSet_eq_convexHull_range`.
- **VSC Filippov dynamics**: `vscSgnVec`, `one_le_norm_of_mem_euclideanSetValuedSgn_of_ne_zero`,
  `vscLaw`, `vscClosedLoopField`, `vscClosedLoopField_eq_plant_image`,
  `isMarchaudMap_vscClosedLoopField`, `IsVSCSolutionOn`, `IsVSCSolution`, `exists_isVSCSolution`.
- **VSC coordinates, equivalent control, and Persidskii Lyapunov function**: `vscSqrtCoord`,
  `vscDiagScale`, `toEuclideanLin_vscDiagScale_vscSqrtCoord`,
  `hasDerivAt_vscSqrtCoord_vscClosedLoop`, `extendedEquivControl`,
  `intervalIntegrable_extendedEquivControl`, `ae_extendedEquivControl_mem`, `persidskiiLyapunov`,
  `persidskiiLyapunov_eq_quadForm_vscSqrtCoord`, `lipschitzWith_persidskiiLyapunov`,
  `minEigenvalue_mul_norm_le_persidskiiLyapunov`, `ae_deriv_persidskiiLyapunov_eq`, `vscOmegaSet`,
  `vscBallCoordSet`, `vscBallSigmaSet`.
- **UVC Filippov dynamics, projection matrix, and Lyapunov function**: `uvcLaw`,
  `unitVectorFilippov`, `unitVectorFilippov_zero`, `unitVectorFilippov_of_ne_zero`,
  `isMarchaudMap_unitVectorFilippov`, `uvcClosedLoopField`, `isMarchaudMap_uvcClosedLoopField`,
  `IsUVCSolutionOn`, `IsUVCSolution`, `exists_isUVCSolution`, `uvcScale`, `uvcCoord`, `projMatrix`,
  `transpose_projMatrix`, `projMatrix_mul_self`, `toEuclideanLin_projMatrix_apply`,
  `opNorm_toEuclideanLin_projMatrix_le_one`, `opNorm_toEuclideanLin_projMatrix_eq_one`,
  `hasDerivAt_uvcCoord_uvcClosedLoop`, `uvcLyapunov`, `uvcLyapunov_eq_quadForm_uvcCoord`,
  `lipschitzWith_uvcLyapunov`, `minEigenvalue_mul_norm_le_uvcLyapunov`, `uvcOmegaSet`,
  `uvcBallCoordSet`, `uvcBallSigmaSet`.
- **Global stability and finite-time convergence engine**: `IsGloballyLyapunovStable`,
  `IsGloballyAttractive`, `IsGloballyAsymptoticallyStable`, `IsGloballyFiniteTimeStable`,
  `antitoneOn_lyapunov_of_ae_dissipation`, `lyapunov_le_sub_mul_of_forall_ne_zero`,
  `lyapunov_le_sub_mul_of_ne_zero`, `eq_zero_of_lyapunov_ae_dissipation`,
  `isGloballyFiniteTimeStable_of_lyapunov_ae_dissipation`.

## Source correspondence

- `autosam.tex`:
  - `\eqref{eq:plant}` (`autosam.tex:139–155`): `unitSimplex`, `polytopicSet`,
    `polytopicSet_eq_convexHull_range`.
  - `\eqref{eq:controller}`, `\eqref{eq:closed-loop}`, `\label{problem:1}` (`autosam.tex:156–170`):
    `vscSgnVec`, `vscLaw`, `vscClosedLoopField`, `IsVSCSolutionOn`, `IsVSCSolution`,
    `exists_isVSCSolution`, `IsGloballyFiniteTimeStable`.
  - Coordinate change, `\eqref{eq:proof-thm1-6}`, `\eqref{eq:Omega-set}`
    (`autosam.tex:195–224`, `382–386`): `vscSqrtCoord`, `vscDiagScale`, `extendedEquivControl`,
    `persidskiiLyapunov`, `vscOmegaSet`, `vscBallCoordSet`, `vscBallSigmaSet`.
  - `\eqref{eq:control-uvc}`, `\eqref{eq:closed-loop-uvc}`,
    `\eqref{eq:Lyap-uvc-1}`, `\eqref{eq:Lyap-uvc-2}`, `\eqref{eq:Omega-set-2}`
    (`autosam.tex:414–448`, `528–532`): `uvcLaw`, `unitVectorFilippov`, `uvcClosedLoopField`,
    `IsUVCSolutionOn`, `IsUVCSolution`, `exists_isUVCSolution`, `uvcScale`, `uvcCoord`,
    `projMatrix`, `uvcLyapunov`, `uvcOmegaSet`, `uvcBallCoordSet`, `uvcBallSigmaSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_10592

noncomputable section

/-! ### 1. Polytopic Uncertainty Domain -/

/-- Standard unit simplex $\Lambda = \{\alpha \in \mathbb{R}^N : \forall i,\, 0 \le \alpha_i
\text{ and } \sum_{i=1}^N \alpha_i = 1\}$. -/
def unitSimplex (N : ℕ) : Set (Fin N → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}

/-- Definitional unfolding of `unitSimplex`. -/
theorem unitSimplex_def (N : ℕ) : unitSimplex N = {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1} := rfl

/-- Membership characterization for `unitSimplex`. -/
@[simp, grind =]
theorem mem_unitSimplex_iff {N : ℕ} {α : Fin N → ℝ} :
    α ∈ unitSimplex N ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 := Iff.rfl

private lemma apply_le_one_of_mem_unitSimplex {N : ℕ} {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (i : Fin N) : α i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ i)).trans_eq hα.2

/-- The unit simplex `unitSimplex N` is convex. -/
theorem convex_unitSimplex (N : ℕ) : Convex ℝ (unitSimplex N) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hα.2, hβ.2, hab]

/-- The unit simplex `unitSimplex N` is compact. -/
theorem isCompact_unitSimplex (N : ℕ) : IsCompact (unitSimplex N) := by
  have hclosed : IsClosed (unitSimplex N) := by
    have heq : unitSimplex N =
        (⋂ i : Fin N, {α : Fin N → ℝ | 0 ≤ α i}) ∩ {α : Fin N → ℝ | ∑ i, α i = 1} := by
      ext α; simp
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun α hα i _ ↦ ⟨hα.1 i, apply_le_one_of_mem_unitSimplex hα i⟩

/-- For positive vertex count `N`, the unit simplex `unitSimplex N` is nonempty. -/
theorem unitSimplex_nonempty {N : ℕ} [NeZero N] : (unitSimplex N).Nonempty :=
  ⟨Pi.single 0 1, fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

/-- Polytopic uncertainty set $\mathcal{B} = \{\sum_{i=1}^N \alpha_i B_i : \alpha \in \Lambda\}$. -/
def polytopicSet {n m N : ℕ} (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ) :
    Set (Matrix (Fin n) (Fin m) ℝ) := {B | ∃ α ∈ unitSimplex N, B = ∑ i, α i • B_vert i}

/-- Definitional unfolding of `polytopicSet`. -/
theorem polytopicSet_def {n m N : ℕ} (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ) :
    polytopicSet B_vert = {B | ∃ α ∈ unitSimplex N, B = ∑ i, α i • B_vert i} := rfl

/-- Membership characterization for `polytopicSet`. -/
@[simp, grind =]
theorem mem_polytopicSet_iff {n m N : ℕ} {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    B ∈ polytopicSet B_vert ↔ ∃ α ∈ unitSimplex N, B = ∑ i, α i • B_vert i := Iff.rfl

/-- Every vertex matrix `B_vert i` belongs to `polytopicSet B_vert`. -/
theorem vertex_mem_polytopicSet {n m N : ℕ} (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (i : Fin N) : B_vert i ∈ polytopicSet B_vert :=
  ⟨Pi.single i 1, ⟨fun j ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩,
    by simp [Pi.single_apply]⟩

/-- The polytopic matrix uncertainty set `polytopicSet B_vert` is convex. -/
theorem convex_polytopicSet {n m N : ℕ} (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ) :
    Convex ℝ (polytopicSet B_vert) := by
  rintro _ ⟨α₁, hα₁, rfl⟩ _ ⟨α₂, hα₂, rfl⟩ a b ha hb hab
  refine ⟨a • α₁ + b • α₂, convex_unitSimplex N hα₁ hα₂ ha hb hab, ?_⟩
  simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]

/-- `polytopicSet B_vert` coincides with `convexHull ℝ (Set.range B_vert)`. -/
theorem polytopicSet_eq_convexHull_range {n m N : ℕ}
    (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ) :
    polytopicSet B_vert = convexHull ℝ (Set.range B_vert) := by
  refine Subset.antisymm (fun _ ⟨α, hα, hB⟩ ↦ hB ▸
    (convex_convexHull ℝ (Set.range B_vert)).sum_mem (fun i _ ↦ hα.1 i) hα.2
      fun i _ ↦ subset_convexHull ℝ (Set.range B_vert) ⟨i, rfl⟩)
    (convexHull_min ?_ (convex_polytopicSet B_vert))
  rintro _ ⟨i, rfl⟩; exact vertex_mem_polytopicSet B_vert i

/-! ### 2. VSC Relay Law, Closed-Loop Filippov Inclusion, and Global Existence -/

/-- Coordinatewise single-valued signum vector $\mathrm{sgn}(\sigma)$. -/
def vscSgnVec {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ODE.scalarSgn (σ i)

/-- Definitional unfolding of `vscSgnVec`. -/
theorem vscSgnVec_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    vscSgnVec σ = WithLp.toLp 2 fun i ↦ ODE.scalarSgn (σ i) := rfl

/-- Coordinatewise evaluation of `vscSgnVec`. -/
@[simp, grind =]
theorem vscSgnVec_apply {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vscSgnVec σ i = ODE.scalarSgn (σ i) := rfl

/-- `vscSgnVec` vanishes at the origin. -/
@[simp, grind =]
theorem vscSgnVec_zero {n : ℕ} : vscSgnVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp

/-- `vscSgnVec σ` is a canonical selection of `ODE.euclideanSetValuedSgn σ`. -/
theorem vscSgnVec_mem_euclideanSetValuedSgn {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    vscSgnVec σ ∈ ODE.euclideanSetValuedSgn σ :=
  ODE.mem_euclideanSetValuedSgn_iff.mpr fun i ↦ ODE.scalarSgn_mem_setValuedSgn (σ i)

/-- Every selection `η ∈ ODE.euclideanSetValuedSgn σ` at `σ ≠ 0` satisfies `1 ≤ ‖η‖`. -/
theorem one_le_norm_of_mem_euclideanSetValuedSgn_of_ne_zero {n : ℕ}
    {σ η : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) (hη : η ∈ ODE.euclideanSetValuedSgn σ) :
    1 ≤ ‖η‖ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, σ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hσ (by ext i; exact hall i)
  have hmem := ODE.mem_setValuedSgn_iff.mp ((ODE.mem_euclideanSetValuedSgn_iff.mp hη) i)
  have hηi_sq : ‖η i‖ ^ 2 = 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    have hmul : (σ i) ^ 2 * (η i) ^ 2 = (σ i) ^ 2 := by
      rw [← mul_pow, hmem.2, sq_abs]
    nlinarith [sq_pos_of_ne_zero hi]
  have hsq : 1 ≤ ‖η‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hηi_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖η j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg η]

/-- Multivariable variable structure control (VSC) relay law $u = K\,\mathrm{sgn}(\sigma)$. -/
def vscLaw {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := K.toEuclideanLin (vscSgnVec σ)

/-- Definitional unfolding of `vscLaw`. -/
theorem vscLaw_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    vscLaw K σ = K.toEuclideanLin (vscSgnVec σ) := rfl

/-- The VSC relay law vanishes at the origin. -/
@[simp, grind =]
theorem vscLaw_zero {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) : vscLaw K 0 = 0 := by
  simp [vscLaw_def]

/-- Closed-loop Filippov set-valued vector field $(BK)\,\mathrm{Sgn}(\sigma)$. -/
def vscClosedLoopField {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (B * K).toEuclideanLin '' ODE.euclideanSetValuedSgn σ

/-- Definitional unfolding of `vscClosedLoopField`. -/
theorem vscClosedLoopField_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    vscClosedLoopField B K σ = (B * K).toEuclideanLin '' ODE.euclideanSetValuedSgn σ := rfl

/-- Membership characterization for `vscClosedLoopField`. -/
@[simp, grind =]
theorem mem_vscClosedLoopField_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ v : EuclideanSpace ℝ (Fin n)} :
    v ∈ vscClosedLoopField B K σ ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn σ, (B * K).toEuclideanLin η = v := Iff.rfl

/-- Plant-input factorization of `vscClosedLoopField`. -/
theorem vscClosedLoopField_eq_plant_image {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    vscClosedLoopField B K σ =
      B.toEuclideanLin '' (K.toEuclideanLin '' ODE.euclideanSetValuedSgn σ) := by
  rw [vscClosedLoopField_def, Set.image_image]
  exact Set.image_congr' fun η ↦ by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- `vscClosedLoopField B K` is a Marchaud map. -/
theorem isMarchaudMap_vscClosedLoopField {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : ODE.IsMarchaudMap (vscClosedLoopField B K) :=
  ODE.isMarchaudMap_image_clm ODE.isMarchaudMap_euclideanSetValuedSgn
    ((B * K).toEuclideanLin).toContinuousLinearMap

/-- Uniform Euclidean norm bound on `vscClosedLoopField B K σ`. -/
theorem norm_le_of_mem_vscClosedLoopField {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ vscClosedLoopField B K σ) :
    ‖v‖ ≤ ‖((B * K).toEuclideanLin).toContinuousLinearMap‖ * Real.sqrt n := by
  obtain ⟨η, hη, rfl⟩ := mem_vscClosedLoopField_iff.mp hv
  let L := ((B * K).toEuclideanLin).toContinuousLinearMap
  have hη_le : ‖η‖ ≤ Real.sqrt n := by
    simpa using ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
  exact (L.le_opNorm η).trans (mul_le_mul_of_nonneg_left hη_le (norm_nonneg L))

/-- Finite-horizon Filippov solution of $\dot{\sigma}(t) \in B K\,\mathrm{Sgn}(\sigma(t))$ on
`[a, b]`. -/
def IsVSCSolutionOn {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsNonautDiffInclusionSolOn (fun _ ↦ vscClosedLoopField B K) a b σ

/-- Definitional unfolding of `IsVSCSolutionOn`. -/
theorem isVSCSolutionOn_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsVSCSolutionOn B K a b σ =
      ODE.IsNonautDiffInclusionSolOn (fun _ ↦ vscClosedLoopField B K) a b σ := rfl

/-- Characterization of `IsVSCSolutionOn`. -/
@[simp, grind =]
theorem isVSCSolutionOn_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsVSCSolutionOn B K a b σ ↔
      ODE.IsNonautDiffInclusionSolOn (fun _ ↦ vscClosedLoopField B K) a b σ := Iff.rfl

/-- Global forward Filippov solution of $\dot{\sigma}(t) \in B K\,\mathrm{Sgn}(\sigma(t))$ on
`[0, ∞)`. -/
def IsVSCSolution {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ vscClosedLoopField B K) 0 σ

/-- Definitional unfolding of `IsVSCSolution`. -/
theorem isVSCSolution_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsVSCSolution B K σ =
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ vscClosedLoopField B K) 0 σ := rfl

/-- Characterization of `IsVSCSolution`. -/
@[simp, grind =]
theorem isVSCSolution_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsVSCSolution B K σ ↔
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ vscClosedLoopField B K) 0 σ := Iff.rfl

/-- Global Filippov existence for the closed-loop VSC system from any initial state `σ₀`. -/
theorem exists_isVSCSolution {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin n), σ 0 = σ₀ ∧ IsVSCSolution B K σ := by
  have hR : 0 ≤ ‖((B * K).toEuclideanLin).toContinuousLinearMap‖ * Real.sqrt n :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨σ, hσ₀, hsol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (isMarchaudMap_vscClosedLoopField B K) hR
    (fun _ _ hv ↦ norm_le_of_mem_vscClosedLoopField hv) (t₀ := 0) (g := fun _ ↦ 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) σ₀
  have hfield : (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      {y | ∃ w ∈ vscClosedLoopField B K x,
        y = (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x + 0 + w}) =
      fun _ ↦ vscClosedLoopField B K := by ext t x y; simp
  rw [hfield] at hsol
  exact ⟨σ, hσ₀, hsol⟩

/-! ### 3. VSC Coordinate Transformation, Extended Equivalent Control, and Persidskii Lyapunov -/

private lemma rpow_three_halves_eq_mul_sqrt {a : ℝ} (ha : 0 ≤ a) :
    a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rcases ha.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma hasDerivAt_sqrt_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt |y|) ((1 / 2 : ℝ) * (x / |x| ^ (3 / 2 : ℝ))) x := by
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hsqrt_pos : 0 < Real.sqrt |x| := Real.sqrt_pos.mpr habs_pos
  have hd_abs : HasDerivAt abs (x / |x|) x := by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt, div_neg, div_self hx]
      exact (hasDerivAt_id x).neg.congr_of_eventuallyEq
        ((gt_mem_nhds hlt).mono fun _ hy ↦ abs_of_neg hy)
    · exact absurd rfl hx
    · rw [abs_of_pos hgt, div_self hx]
      exact (hasDerivAt_id x).congr_of_eventuallyEq
        ((lt_mem_nhds hgt).mono fun _ hy ↦ abs_of_pos hy)
  refine ((Real.hasDerivAt_sqrt habs_pos.ne').comp x hd_abs).congr_deriv ?_
  rw [rpow_three_halves_eq_mul_sqrt habs_pos.le]; field_simp [habs_pos.ne', hsqrt_pos.ne']

/-- Elementwise square-root state transformation
$x = (\sqrt{|\sigma_1|}, \ldots, \sqrt{|\sigma_n|})$. -/
def vscSqrtCoord {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Real.sqrt |σ i|

/-- Definitional unfolding of `vscSqrtCoord`. -/
theorem vscSqrtCoord_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    vscSqrtCoord σ = WithLp.toLp 2 fun i ↦ Real.sqrt |σ i| := rfl

/-- Coordinatewise evaluation of `vscSqrtCoord`. -/
@[simp, grind =]
theorem vscSqrtCoord_apply {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vscSqrtCoord σ i = Real.sqrt |σ i| := rfl

/-- `vscSqrtCoord` maps `0` to `0`. -/
@[simp, grind =]
theorem vscSqrtCoord_zero {n : ℕ} : vscSqrtCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp

/-- The squared Euclidean norm of `vscSqrtCoord σ` equals $\sum_i |\sigma_i|$. -/
theorem norm_sq_vscSqrtCoord {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    ‖vscSqrtCoord σ‖ ^ 2 = ∑ i : Fin n, |σ i| := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [vscSqrtCoord_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]

/-- Diagonal scaling matrix $L(\sigma) = \mathrm{diag}(\sigma_1 / |\sigma_1|^{3/2}, \ldots,
\sigma_n / |\sigma_n|^{3/2})$. -/
def vscDiagScale {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ σ i / |σ i| ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `vscDiagScale`. -/
theorem vscDiagScale_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    vscDiagScale σ = Matrix.diagonal fun i ↦ σ i / |σ i| ^ (3 / 2 : ℝ) := rfl

/-- Diagonal entry of `vscDiagScale`. -/
@[simp, grind =]
theorem vscDiagScale_apply_same {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vscDiagScale σ i i = σ i / |σ i| ^ (3 / 2 : ℝ) := by simp [vscDiagScale_def]

/-- `vscDiagScale σ` is diagonal. -/
theorem isDiag_vscDiagScale {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : (vscDiagScale σ).IsDiag :=
  Matrix.isDiag_diagonal _

/-- `vscDiagScale σ` is symmetric. -/
@[simp, grind =]
theorem transpose_vscDiagScale {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    (vscDiagScale σ)ᵀ = vscDiagScale σ := Matrix.diagonal_transpose _

/-- Algebraic factorization $L(\sigma) x(\sigma) = \mathrm{sgn}(\sigma)$ holding for all
$\sigma \in \mathbb{R}^n$. -/
theorem toEuclideanLin_vscDiagScale_vscSqrtCoord {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    (vscDiagScale σ).toEuclideanLin (vscSqrtCoord σ) = vscSgnVec σ := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, vscDiagScale_def, Matrix.mulVec_diagonal,
    vscSqrtCoord_apply, vscSgnVec_apply]
  rcases lt_trichotomy (σ i) 0 with hneg | hzero | hpos
  · have hpos_abs : 0 < |σ i| := abs_pos.mpr hneg.ne
    have hsqrt_pos : 0 < Real.sqrt |σ i| := Real.sqrt_pos.mpr hpos_abs
    rw [ODE.scalarSgn_of_neg hneg, rpow_three_halves_eq_mul_sqrt hpos_abs.le]
    field_simp [hpos_abs.ne', hsqrt_pos.ne']; linarith [abs_of_neg hneg]
  · simp [hzero]
  · have habs : |σ i| = σ i := abs_of_pos hpos
    have hsqrt_pos : 0 < Real.sqrt (σ i) := Real.sqrt_pos.mpr hpos
    rw [ODE.scalarSgn_of_pos hpos, rpow_three_halves_eq_mul_sqrt (abs_nonneg _), habs]
    field_simp [hpos.ne', hsqrt_pos.ne']

/-- Off the switching hyperplanes (`∀ i, σ t i ≠ 0`), `HasDerivAt σ v t` transforms to
`HasDerivAt (vscSqrtCoord ∘ σ) ((1 / 2) • L(σ(t)) v) t`. -/
theorem hasDerivAt_vscSqrtCoord {n : ℕ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hσ : ∀ i, σ t i ≠ 0) (hd : HasDerivAt σ v t) :
    HasDerivAt (vscSqrtCoord ∘ σ) ((1 / 2 : ℝ) • (vscDiagScale (σ t)).toEuclideanLin v) t := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hcoord : HasDerivAt (fun s ↦ fun i : Fin n ↦ Real.sqrt |σ s i|)
      (fun i : Fin n ↦ ((1 / 2 : ℝ) * (σ t i / |σ t i| ^ (3 / 2 : ℝ))) * v i) t := by
    rw [hasDerivAt_pi]; intro i
    have hdi : HasDerivAt (fun s ↦ σ s i) (v i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    exact ((hasDerivAt_sqrt_abs (hσ i)).comp t hdi).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hcoord).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  ext i
  simp only [e, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, PiLp.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    vscDiagScale_def, Matrix.mulVec_diagonal, smul_eq_mul]
  ring

/-- Transformed $x$-coordinate dynamics $\dot{x} = \frac{1}{2} L(\sigma) B K L(\sigma) x$ off the
switching hyperplanes (`∀ i, σ t i ≠ 0`). -/
theorem hasDerivAt_vscSqrtCoord_vscClosedLoop {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hσ : ∀ i, σ t i ≠ 0)
    (hd : HasDerivAt σ ((B * K).toEuclideanLin (vscSgnVec (σ t))) t) :
    HasDerivAt (vscSqrtCoord ∘ σ)
      ((1 / 2 : ℝ) • (vscDiagScale (σ t) * B * K * vscDiagScale (σ t)).toEuclideanLin
        (vscSqrtCoord (σ t))) t := by
  refine (hasDerivAt_vscSqrtCoord hσ hd).congr_deriv ?_
  rw [← toEuclideanLin_vscDiagScale_vscSqrtCoord (σ t)]
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Extended equivalent control $u_{\mathrm{eq}}(t) = (BK)^{-1}\dot{\sigma}(t)$. -/
def extendedEquivControl {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := (B * K)⁻¹.toEuclideanLin (deriv σ t)

/-- Definitional unfolding of `extendedEquivControl`. -/
theorem extendedEquivControl_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    extendedEquivControl B K σ t = (B * K)⁻¹.toEuclideanLin (deriv σ t) := rfl

/-- When `B * K` is nonsingular, `(B * K).toEuclideanLin` left-inverts `extendedEquivControl`. -/
theorem toEuclideanLin_extendedEquivControl {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hdet : IsUnit (B * K).det)
    (σ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (B * K).toEuclideanLin (extendedEquivControl B K σ t) = deriv σ t := by
  ext i
  change ((B * K) *ᵥ ((B * K)⁻¹ *ᵥ (deriv σ t).ofLp)) i = deriv σ t i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (B * K) hdet, Matrix.one_mulVec]

/-- For any finite-horizon VSC Filippov solution `σ` on `[a, b]` (`a ≤ b`),
`extendedEquivControl B K σ` is Bochner interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_extendedEquivControl {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hab : a ≤ b) (hsol : IsVSCSolutionOn B K a b σ) :
    IntervalIntegrable (extendedEquivControl B K σ) volume a b := by
  have hd := hsol.isAbsolutelyContinuousOn.intervalIntegrable_deriv hab
  let L := ((B * K)⁻¹.toEuclideanLin).toContinuousLinearMap
  exact ⟨L.integrable_comp hd.1, L.integrable_comp hd.2⟩

/-- When `IsUnit (B * K).det` and `IsVSCSolutionOn B K a b σ` (`a ≤ b`), almost everywhere on
`[a, b]`, `(B * K) u_eq(t) = deriv σ t` and `u_eq(t) ∈ ODE.euclideanSetValuedSgn (σ t)`. -/
theorem ae_extendedEquivControl_mem {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hdet : IsUnit (B * K).det) (hab : a ≤ b) (hsol : IsVSCSolutionOn B K a b σ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      (B * K).toEuclideanLin (extendedEquivControl B K σ t) = deriv σ t ∧
        extendedEquivControl B K σ t ∈ ODE.euclideanSetValuedSgn (σ t) := by
  filter_upwards [hsol.ae_hasDerivAt_mem hab] with t ⟨_, hmem⟩
  refine ⟨toEuclideanLin_extendedEquivControl hdet σ t, ?_⟩
  obtain ⟨η, hη, hBKη⟩ := mem_vscClosedLoopField_iff.mp hmem
  have heq : extendedEquivControl B K σ t = η := by
    rw [extendedEquivControl_def, ← hBKη]; ext i
    change ((B * K)⁻¹ *ᵥ ((B * K) *ᵥ η.ofLp)) i = η i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (B * K) hdet, Matrix.one_mulVec]
  rwa [heq]

/-- Diagonal-type Persidskii Lyapunov function $V(\sigma) = \sum_{i=1}^n P_{ii} |\sigma_i|$. -/
def persidskiiLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, P i i * |σ i|

/-- Definitional unfolding of `persidskiiLyapunov`. -/
theorem persidskiiLyapunov_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : persidskiiLyapunov P σ = ∑ i : Fin n, P i i * |σ i| := rfl

/-- `persidskiiLyapunov P` vanishes at `0`. -/
@[simp, grind =]
theorem persidskiiLyapunov_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    persidskiiLyapunov P 0 = 0 := by simp [persidskiiLyapunov_def]

/-- For diagonal `P`, `persidskiiLyapunov P σ` equals the quadratic form in `vscSqrtCoord σ`. -/
theorem persidskiiLyapunov_eq_quadForm_vscSqrtCoord {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsDiag) (σ : EuclideanSpace ℝ (Fin n)) :
    persidskiiLyapunov P σ =
      inner ℝ (vscSqrtCoord σ) (P.toEuclideanLin (vscSqrtCoord σ)) := by
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct, persidskiiLyapunov_def]
  conv_rhs => rw [← hP.diagonal_diag]
  simp only [Matrix.mulVec_diagonal, dotProduct, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : vscSqrtCoord σ i * vscSqrtCoord σ i = |σ i| := Real.mul_self_sqrt (abs_nonneg (σ i))
  change P i i * |σ i| = vscSqrtCoord σ i * (P i i * vscSqrtCoord σ i)
  rw [← hsq]; ring

/-- Global Lipschitz continuity of `persidskiiLyapunov P`. -/
theorem lipschitzWith_persidskiiLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    LipschitzWith (∑ i : Fin n, ‖P i i‖₊) (persidskiiLyapunov P) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro σ₁ σ₂
  rw [Real.dist_eq, persidskiiLyapunov_def, persidskiiLyapunov_def, ← Finset.sum_sub_distrib]
  push_cast
  calc |∑ i : Fin n, (P i i * |σ₁ i| - P i i * |σ₂ i|)|
      ≤ ∑ i : Fin n, |P i i * (|σ₁ i| - |σ₂ i|)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [← mul_sub])
    _ ≤ ∑ i : Fin n, ‖P i i‖ * dist σ₁ σ₂ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs (P i i)]
        exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans
          (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (σ₁ - σ₂) i))
          (norm_nonneg _)
    _ = (∑ i : Fin n, ‖P i i‖) * dist σ₁ σ₂ := (Finset.sum_mul _ _ _).symm

/-- Every diagonal entry of a positive-definite real matrix `P` is strictly positive. -/
theorem diag_pos_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (i : Fin n) :
    0 < P i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 :=
    fun h ↦ one_ne_zero (α := ℝ) (by have hi := congrFun h i; simp at hi)
  simpa using hP.dotProduct_mulVec_pos hne

/-- For positive-definite `P`, `0 ≤ persidskiiLyapunov P σ`. -/
theorem persidskiiLyapunov_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (σ : EuclideanSpace ℝ (Fin n)) : 0 ≤ persidskiiLyapunov P σ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (diag_pos_of_posDef hP i).le (abs_nonneg _)

/-- For positive-definite `P`, `persidskiiLyapunov P σ = 0 ↔ σ = 0`. -/
theorem persidskiiLyapunov_eq_zero_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {σ : EuclideanSpace ℝ (Fin n)} : persidskiiLyapunov P σ = 0 ↔ σ = 0 := by
  rw [persidskiiLyapunov_def, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ mul_nonneg (diag_pos_of_posDef hP i).le (abs_nonneg _)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩
  ext i
  exact abs_eq_zero.mp
    ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (diag_pos_of_posDef hP i).ne')

private lemma norm_le_sum_abs {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    ‖σ‖ ≤ ∑ i : Fin n, |σ i| := by
  have hnn : 0 ≤ ∑ i : Fin n, |σ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hsq : ‖σ‖ ^ 2 ≤ (∑ i : Fin n, |σ i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq]
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (abs_nonneg (σ i)) (abs_nonneg (σ j))) (Finset.mem_univ i)
  nlinarith [norm_nonneg σ]

/-- Lower norm bound `Matrix.minEigenvalue P * ‖σ‖ ≤ persidskiiLyapunov P σ` for positive-definite
`P`. -/
theorem minEigenvalue_mul_norm_le_persidskiiLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (σ : EuclideanSpace ℝ (Fin n)) :
    Matrix.minEigenvalue P * ‖σ‖ ≤ persidskiiLyapunov P σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim σ 0]
  · have : NeZero n := ⟨hn.ne'⟩
    have hmin_pos : 0 < Matrix.minEigenvalue P :=
      (Matrix.minEigenvalue_pos_iff_posDef hP.isHermitian.isSymm).mpr hP
    have hmin_diag : ∀ i : Fin n, Matrix.minEigenvalue P ≤ P i i := fun i ↦ by
      have hv : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
      simpa using Matrix.minEigenvalue_le_dotProduct P hv
    calc Matrix.minEigenvalue P * ‖σ‖
        ≤ Matrix.minEigenvalue P * ∑ i : Fin n, |σ i| :=
          mul_le_mul_of_nonneg_left (norm_le_sum_abs σ) hmin_pos.le
      _ = ∑ i : Fin n, Matrix.minEigenvalue P * |σ i| := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, P i i * |σ i| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin_diag i) (abs_nonneg _)

/-- Upper norm bound `persidskiiLyapunov P σ ≤ (∑ i, |P i i|) * ‖σ‖`. -/
theorem persidskiiLyapunov_le_sum_abs_mul_norm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    persidskiiLyapunov P σ ≤ (∑ i : Fin n, |P i i|) * ‖σ‖ := by
  have h := (lipschitzWith_persidskiiLyapunov P).dist_le_mul σ 0
  simpa [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] using le_of_abs_le h

private lemma deriv_abs_eq_mul_of_mem_setValuedSgn {f : ℝ → ℝ} {t f' η : ℝ}
    (hdf : HasDerivAt f f' t) (hdabs : HasDerivAt (fun s ↦ |f s|) (deriv (|f ·|) t) t)
    (hη : η ∈ ODE.setValuedSgn (f t)) : deriv (fun s ↦ |f s|) t = η * f' := by
  rcases lt_trichotomy (f t) 0 with hneg | hzero | hpos
  · have hη1 : η = -1 := by simpa [ODE.setValuedSgn_of_neg hneg] using hη
    have hev : (fun s ↦ |f s|) =ᶠ[𝓝 t] fun s ↦ -f s :=
      (hdf.continuousAt.eventually (gt_mem_nhds hneg)).mono fun _ hs ↦ abs_of_neg hs
    rw [(hdf.neg.congr_of_eventuallyEq hev).deriv, hη1, neg_one_mul]
  · have hmin : IsLocalMin (fun s ↦ |f s|) t :=
      Eventually.of_forall fun _ ↦ by simp [hzero, abs_nonneg]
    have hd0 : deriv (fun s ↦ |f s|) t = 0 := IsLocalMin.deriv_eq_zero hmin
    have hsl1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (|f (t + h)| - |f t|)) (𝓝[>] 0) (𝓝 0) := by
      simpa [hd0, slope, smul_eq_mul] using hdabs.tendsto_slope_zero_right
    have hsl2 : Tendsto (fun h : ℝ ↦ |h⁻¹ * (f (t + h) - f t)|) (𝓝[>] 0) (𝓝 |f'|) :=
      (by simpa [slope, smul_eq_mul] using hdf.tendsto_slope_zero_right :
        Tendsto (fun h : ℝ ↦ h⁻¹ * (f (t + h) - f t)) (𝓝[>] 0) (𝓝 f')).abs
    have heq_sl : (fun h : ℝ ↦ |h⁻¹ * (f (t + h) - f t)|) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ h⁻¹ * (|f (t + h)| - |f t|) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [hzero, sub_zero, abs_zero, sub_zero, abs_mul, abs_inv, abs_of_pos hh]
    rw [hd0, abs_eq_zero.mp (tendsto_nhds_unique (hsl2.congr' heq_sl) hsl1), mul_zero]
  · have hη1 : η = 1 := by simpa [ODE.setValuedSgn_of_pos hpos] using hη
    have hev : (fun s ↦ |f s|) =ᶠ[𝓝 t] f :=
      (hdf.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ hs ↦ abs_of_pos hs
    rw [(hdf.congr_of_eventuallyEq hev).deriv, hη1, one_mul]

/-- Along any AC curve `σ` on `[a, b]` (`a ≤ b`), `persidskiiLyapunov P ∘ σ` is AC on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_persidskiiLyapunov_comp {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hσ : ODE.IsAbsolutelyContinuousOn σ a b) :
    ODE.IsAbsolutelyContinuousOn (persidskiiLyapunov P ∘ σ) a b :=
  ODE.isAbsolutelyContinuousOn_comp_lipschitz hab
    (lipschitzWith_persidskiiLyapunov P).lipschitzOnWith (mapsTo_univ _ _) hσ

/-- Almost-everywhere chain rule for `persidskiiLyapunov P ∘ σ`: when `P` is diagonal and `σ` is
AC on `[a, b]` (`a ≤ b`), for a.e. `t ∈ [a, b]` and every `η ∈ ODE.euclideanSetValuedSgn (σ t)`,
`deriv (persidskiiLyapunov P ∘ σ) t = ⟪P.toEuclideanLin η, deriv σ t⟫_ℝ`. -/
theorem ae_deriv_persidskiiLyapunov_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsDiag)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hσ : ODE.IsAbsolutelyContinuousOn σ a b) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      ∀ η ∈ ODE.euclideanSetValuedSgn (σ t),
        deriv (persidskiiLyapunov P ∘ σ) t = inner ℝ (P.toEuclideanLin η) (deriv σ t) := by
  have habs_ac : ∀ i : Fin n, ODE.IsAbsolutelyContinuousOn (fun s ↦ |σ s i|) a b := fun i ↦ by
    have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i|) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
          (abs_abs_sub_abs_le_abs_sub (x i) (y i)).trans (PiLp.norm_apply_le (x - y) i)
    exact ODE.isAbsolutelyContinuousOn_comp_lipschitz hab hlip.lipschitzOnWith (mapsTo_univ _ _) hσ
  have hae_all : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      ∀ i : Fin n, HasDerivAt (fun s ↦ |σ s i|) (deriv (fun s ↦ |σ s i|) t) t :=
    eventually_all.mpr fun i ↦ (habs_ac i).ae_hasDerivAt_deriv hab
  filter_upwards [hσ.ae_hasDerivAt_deriv hab, hae_all] with t hdσ hdabs η hη
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s ↦ σ s i) (deriv σ t i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hdσ
  have hsum : HasDerivAt (persidskiiLyapunov P ∘ σ)
      (∑ i : Fin n, P i i * deriv (fun s ↦ |σ s i|) t) t :=
    (HasDerivAt.sum fun i _ ↦ (hdabs i).const_mul (P i i)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [persidskiiLyapunov_def])
  rw [hsum.deriv, real_inner_comm, Matrix.inner_toEuclideanLin_eq_dotProduct]
  conv_rhs => rw [← hP.diagonal_diag]
  simp only [Matrix.mulVec_diagonal, dotProduct, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_abs_eq_mul_of_mem_setValuedSgn (hcoord i) (hdabs i)
    ((ODE.mem_euclideanSetValuedSgn_iff.mp hη) i)]; ring

/-- Unit Persidskii Lyapunov sublevel set $\Omega_{\mathrm{vsc}} = \{\sigma : V(\sigma) \le 1\}$. -/
def vscOmegaSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {σ | persidskiiLyapunov P σ ≤ 1}

/-- Definitional unfolding of `vscOmegaSet`. -/
theorem vscOmegaSet_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    vscOmegaSet P = {σ | persidskiiLyapunov P σ ≤ 1} := rfl

/-- Membership characterization for `vscOmegaSet`. -/
@[simp, grind =]
theorem mem_vscOmegaSet_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {σ : EuclideanSpace ℝ (Fin n)} : σ ∈ vscOmegaSet P ↔ persidskiiLyapunov P σ ≤ 1 := Iff.rfl

/-- Guaranteed initial-condition ball $\mathcal{B}_{\mathrm{vsc}}$ in $x$-coordinates. -/
def vscBallCoordSet (n : ℕ) (φ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | inner ℝ x x ≤ φ⁻¹}

/-- Definitional unfolding of `vscBallCoordSet`. -/
theorem vscBallCoordSet_def (n : ℕ) (φ : ℝ) :
    vscBallCoordSet n φ = {x | inner ℝ x x ≤ φ⁻¹} := rfl

/-- Membership characterization for `vscBallCoordSet`. -/
@[simp, grind =]
theorem mem_vscBallCoordSet_iff {n : ℕ} {φ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ vscBallCoordSet n φ ↔ inner ℝ x x ≤ φ⁻¹ := Iff.rfl

/-- Guaranteed initial-condition set $\mathcal{B}_{\mathrm{vsc}}$ in $\sigma$-coordinates. -/
def vscBallSigmaSet (n : ℕ) (φ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {σ | inner ℝ (vscSqrtCoord σ) (vscSqrtCoord σ) ≤ φ⁻¹}

/-- Definitional unfolding of `vscBallSigmaSet`. -/
theorem vscBallSigmaSet_def (n : ℕ) (φ : ℝ) :
    vscBallSigmaSet n φ = {σ | inner ℝ (vscSqrtCoord σ) (vscSqrtCoord σ) ≤ φ⁻¹} := rfl

/-- Membership characterization for `vscBallSigmaSet`. -/
@[simp, grind =]
theorem mem_vscBallSigmaSet_iff {n : ℕ} {φ : ℝ} {σ : EuclideanSpace ℝ (Fin n)} :
    σ ∈ vscBallSigmaSet n φ ↔ inner ℝ (vscSqrtCoord σ) (vscSqrtCoord σ) ≤ φ⁻¹ := Iff.rfl

/-- Explicit $\ell^1$ characterization `σ ∈ vscBallSigmaSet n φ ↔ ∑ i, |σ i| ≤ φ⁻¹`. -/
theorem mem_vscBallSigmaSet_iff_sum_abs_le {n : ℕ} {φ : ℝ} {σ : EuclideanSpace ℝ (Fin n)} :
    σ ∈ vscBallSigmaSet n φ ↔ ∑ i : Fin n, |σ i| ≤ φ⁻¹ := by
  rw [mem_vscBallSigmaSet_iff, real_inner_self_eq_norm_sq, norm_sq_vscSqrtCoord]

/-! ### 4. UVC Law, Filippov Unit-Vector Map, Projection Matrix, and UVC Lyapunov Function -/

/-- Multivariable unit vector control (UVC) law $u = K (\sigma / \|\sigma\|)$. -/
def uvcLaw {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := K.toEuclideanLin (‖σ‖⁻¹ • σ)

/-- Definitional unfolding of `uvcLaw`. -/
theorem uvcLaw_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLaw K σ = K.toEuclideanLin (‖σ‖⁻¹ • σ) := rfl

/-- The UVC law vanishes at `0`. -/
@[simp, grind =]
theorem uvcLaw_zero {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) : uvcLaw K 0 = 0 := by
  simp [uvcLaw_def]

/-- Filippov regularization of the unit-vector map $\sigma \mapsto \sigma / \|\sigma\|$. -/
def unitVectorFilippov {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {η | ‖η‖ ≤ 1 ∧ inner ℝ σ η = ‖σ‖}

/-- Definitional unfolding of `unitVectorFilippov`. -/
theorem unitVectorFilippov_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    unitVectorFilippov σ = {η | ‖η‖ ≤ 1 ∧ inner ℝ σ η = ‖σ‖} := rfl

/-- Membership characterization for `unitVectorFilippov`. -/
@[simp, grind =]
theorem mem_unitVectorFilippov_iff {n : ℕ} {σ η : EuclideanSpace ℝ (Fin n)} :
    η ∈ unitVectorFilippov σ ↔ ‖η‖ ≤ 1 ∧ inner ℝ σ η = ‖σ‖ := Iff.rfl

/-- At the origin, `unitVectorFilippov 0` is the closed Euclidean unit ball. -/
@[simp, grind =]
theorem unitVectorFilippov_zero {n : ℕ} :
    unitVectorFilippov (0 : EuclideanSpace ℝ (Fin n)) = Metric.closedBall 0 1 := by
  ext η; simp [Metric.mem_closedBall, dist_zero_right]

/-- `‖σ‖⁻¹ • σ ∈ unitVectorFilippov σ` for all `σ`. -/
theorem inv_norm_smul_mem_unitVectorFilippov {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    ‖σ‖⁻¹ • σ ∈ unitVectorFilippov σ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    rw [mem_unitVectorFilippov_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact ⟨le_rfl, by field_simp [hpos.ne']⟩

/-- Away from the origin (`σ ≠ 0`), `unitVectorFilippov σ = {‖σ‖⁻¹ • σ}`. -/
theorem unitVectorFilippov_of_ne_zero {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    unitVectorFilippov σ = {‖σ‖⁻¹ • σ} := by
  ext η; rw [Set.mem_singleton_iff]
  refine ⟨fun hη ↦ ?_, fun h ↦ h ▸ inv_norm_smul_mem_unitVectorFilippov σ⟩
  rw [mem_unitVectorFilippov_iff] at hη
  have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  let u : EuclideanSpace ℝ (Fin n) := ‖σ‖⁻¹ • σ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hinner : inner ℝ η u = 1 := by
    rw [real_inner_comm, real_inner_smul_left, hη.2, inv_mul_cancel₀ hpos.ne']
  have hsub_sq : ‖η - u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hinner, hu_norm]; nlinarith [norm_nonneg η, hη.1]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖η - u‖, norm_nonneg (η - u)]))

/-- `unitVectorFilippov` is a Marchaud set-valued map on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMarchaudMap_unitVectorFilippov {n : ℕ} :
    ODE.IsMarchaudMap (unitVectorFilippov (n := n)) := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun σ ↦ ⟨‖σ‖⁻¹ • σ, inv_norm_smul_mem_unitVectorFilippov σ⟩, ?_, ?_, ?_⟩
  · intro σ η₁ h₁ η₂ h₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc ‖a • η₁ + b • η₂‖ ≤ ‖a • η₁‖ + ‖b • η₂‖ := norm_add_le _ _
        _ = a * ‖η₁‖ + b * ‖η₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha)
            (mul_le_mul_of_nonneg_left h₂.1 hb)
        _ = 1 := by linarith
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₁.2, h₂.2, ← add_mul,
        hab, one_mul]
  · rw [ODE.hasClosedGraphSetValued_iff]
    have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.2 ∈ unitVectorFilippov p.1} =
        {p | ‖p.2‖ ≤ 1} ∩ {p | inner ℝ p.1 p.2 = ‖p.1‖} := by ext p; simp
    rw [heq]
    exact (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_fst.inner continuous_snd) (continuous_norm.comp continuous_fst))
  · rw [ODE.isLocallyBoundedSetValued_iff]
    exact fun _ ↦ ⟨Set.univ, Filter.univ_mem, 1, fun _ _ _ hη ↦ hη.1⟩

/-- Closed-loop Filippov set-valued vector field for the multivariable UVC system. -/
def uvcClosedLoopField {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (B * K).toEuclideanLin '' unitVectorFilippov σ

/-- Definitional unfolding of `uvcClosedLoopField`. -/
theorem uvcClosedLoopField_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    uvcClosedLoopField B K σ = (B * K).toEuclideanLin '' unitVectorFilippov σ := rfl

/-- Membership characterization for `uvcClosedLoopField`. -/
@[simp, grind =]
theorem mem_uvcClosedLoopField_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ v : EuclideanSpace ℝ (Fin n)} :
    v ∈ uvcClosedLoopField B K σ ↔
      ∃ η ∈ unitVectorFilippov σ, (B * K).toEuclideanLin η = v := Iff.rfl

/-- Plant-input factorization of `uvcClosedLoopField`. -/
theorem uvcClosedLoopField_eq_plant_image {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    uvcClosedLoopField B K σ =
      B.toEuclideanLin '' (K.toEuclideanLin '' unitVectorFilippov σ) := by
  rw [uvcClosedLoopField_def, Set.image_image]
  refine Set.image_congr' fun η ↦ ?_
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- `uvcClosedLoopField B K` is a Marchaud map. -/
theorem isMarchaudMap_uvcClosedLoopField {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : ODE.IsMarchaudMap (uvcClosedLoopField B K) :=
  ODE.isMarchaudMap_image_clm isMarchaudMap_unitVectorFilippov
    ((B * K).toEuclideanLin).toContinuousLinearMap

/-- Uniform Euclidean norm bound on `uvcClosedLoopField B K σ`. -/
theorem norm_le_of_mem_uvcClosedLoopField {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ uvcClosedLoopField B K σ) :
    ‖v‖ ≤ ‖((B * K).toEuclideanLin).toContinuousLinearMap‖ := by
  obtain ⟨η, hη, rfl⟩ := mem_uvcClosedLoopField_iff.mp hv
  let L := ((B * K).toEuclideanLin).toContinuousLinearMap
  exact (L.le_opNorm η).trans
    ((mul_le_mul_of_nonneg_left hη.1 (norm_nonneg L)).trans_eq (mul_one _))

/-- Finite-horizon Filippov solution of the closed-loop UVC differential inclusion on `[a, b]`. -/
def IsUVCSolutionOn {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsNonautDiffInclusionSolOn (fun _ ↦ uvcClosedLoopField B K) a b σ

/-- Definitional unfolding of `IsUVCSolutionOn`. -/
theorem isUVCSolutionOn_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsUVCSolutionOn B K a b σ =
      ODE.IsNonautDiffInclusionSolOn (fun _ ↦ uvcClosedLoopField B K) a b σ := rfl

/-- Characterization of `IsUVCSolutionOn`. -/
@[simp, grind =]
theorem isUVCSolutionOn_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsUVCSolutionOn B K a b σ ↔
      ODE.IsNonautDiffInclusionSolOn (fun _ ↦ uvcClosedLoopField B K) a b σ := Iff.rfl

/-- Global forward Filippov solution of the closed-loop UVC differential inclusion on `[0, ∞)`. -/
def IsUVCSolution {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ uvcClosedLoopField B K) 0 σ

/-- Definitional unfolding of `IsUVCSolution`. -/
theorem isUVCSolution_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsUVCSolution B K σ =
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ uvcClosedLoopField B K) 0 σ := rfl

/-- Characterization of `IsUVCSolution`. -/
@[simp, grind =]
theorem isUVCSolution_iff {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsUVCSolution B K σ ↔
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ uvcClosedLoopField B K) 0 σ := Iff.rfl

/-- Global Filippov existence for the closed-loop UVC system from any initial state `σ₀`. -/
theorem exists_isUVCSolution {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin n), σ 0 = σ₀ ∧ IsUVCSolution B K σ := by
  obtain ⟨σ, hσ₀, hsol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (isMarchaudMap_uvcClosedLoopField B K) (norm_nonneg _)
    (fun _ _ hv ↦ norm_le_of_mem_uvcClosedLoopField hv) (t₀ := 0) (g := fun _ ↦ 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) σ₀
  have hfield : (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      {y | ∃ w ∈ uvcClosedLoopField B K x,
        y = (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x + 0 + w}) =
      fun _ ↦ uvcClosedLoopField B K := by ext t x y; simp
  rw [hfield] at hsol
  exact ⟨σ, hσ₀, hsol⟩

/-- Radial UVC scaling factor $R(\sigma) = 1 / \sqrt{\|\sigma\|}$. -/
def uvcScale {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : ℝ := (Real.sqrt ‖σ‖)⁻¹

/-- Definitional unfolding of `uvcScale`. -/
theorem uvcScale_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcScale σ = (Real.sqrt ‖σ‖)⁻¹ := rfl

/-- `uvcScale` vanishes at `0`. -/
@[simp, grind =]
theorem uvcScale_zero {n : ℕ} : uvcScale (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [uvcScale_def]

/-- `(uvcScale σ) ^ 2 = ‖σ‖⁻¹` for every `σ`. -/
@[simp, grind =]
theorem uvcScale_sq {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : uvcScale σ ^ 2 = ‖σ‖⁻¹ := by
  rw [uvcScale_def, inv_pow, Real.sq_sqrt (norm_nonneg σ)]

/-- Transformed UVC state vector $z(\sigma) = R(\sigma)\sigma = \sigma / \sqrt{\|\sigma\|}$. -/
def uvcCoord {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := uvcScale σ • σ

/-- Definitional unfolding of `uvcCoord`. -/
theorem uvcCoord_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : uvcCoord σ = uvcScale σ • σ := rfl

/-- `uvcCoord` maps `0` to `0`. -/
@[simp, grind =]
theorem uvcCoord_zero {n : ℕ} : uvcCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [uvcCoord_def]

/-- Rescaling `uvcCoord σ` by `uvcScale σ` recovers `‖σ‖⁻¹ • σ` for all `σ`. -/
theorem uvcScale_smul_uvcCoord {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcScale σ • uvcCoord σ = ‖σ‖⁻¹ • σ := by rw [uvcCoord_def, smul_smul, ← sq, uvcScale_sq]

/-- Exact norm identity `‖uvcCoord σ‖ ^ 2 = ‖σ‖` for all `σ`. -/
@[simp, grind =]
theorem norm_sq_uvcCoord {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : ‖uvcCoord σ‖ ^ 2 = ‖σ‖ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    have hnn : 0 ≤ uvcScale σ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [uvcCoord_def, norm_smul, Real.norm_of_nonneg hnn, mul_pow, uvcScale_sq]
    field_simp [hpos.ne']

/-- Orthogonal rank-one radial projection matrix $\Pi_\sigma = \sigma \sigma^\top / \|\sigma\|^2$.
-/
def projMatrix {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (‖σ‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ σ i * σ j

/-- Definitional unfolding of `projMatrix`. -/
theorem projMatrix_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    projMatrix σ = (‖σ‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ σ i * σ j := rfl

/-- Entrywise formula for `projMatrix`. -/
@[simp, grind =]
theorem projMatrix_apply {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    projMatrix σ i j = (‖σ‖ ^ 2)⁻¹ * (σ i * σ j) := rfl

/-- At `σ = 0`, `projMatrix 0 = 0`. -/
@[simp, grind =]
theorem projMatrix_zero {n : ℕ} : projMatrix (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i j; simp

/-- Symmetry of the projection matrix: `(projMatrix σ)ᵀ = projMatrix σ`. -/
@[simp, grind =]
theorem transpose_projMatrix {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    (projMatrix σ)ᵀ = projMatrix σ := by ext i j; simp [projMatrix_def, mul_comm]

/-- Idempotence of the projection matrix: `projMatrix σ * projMatrix σ = projMatrix σ`. -/
@[simp, grind =]
theorem projMatrix_mul_self {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    projMatrix σ * projMatrix σ = projMatrix σ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hsq_pos : 0 < ‖σ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hσ)
    have hsum_sq : ∑ k : Fin n, σ k * σ k = ‖σ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    ext i j; simp only [Matrix.mul_apply, projMatrix_apply]
    have hpull : (∑ k : Fin n, (‖σ‖ ^ 2)⁻¹ * (σ i * σ k) * ((‖σ‖ ^ 2)⁻¹ * (σ k * σ j))) =
        (‖σ‖ ^ 2)⁻¹ * (‖σ‖ ^ 2)⁻¹ * (σ i * σ j) * ∑ k : Fin n, σ k * σ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, hsum_sq]; field_simp [hsq_pos.ne']

/-- Action of `projMatrix σ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanLin_projMatrix_apply {n : ℕ} (σ v : EuclideanSpace ℝ (Fin n)) :
    (projMatrix σ).toEuclideanLin v = (‖σ‖ ^ 2)⁻¹ • inner ℝ σ v • σ := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    projMatrix_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The Euclidean operator norm of `projMatrix σ` is at most `1` for every `σ`. -/
theorem opNorm_toEuclideanLin_projMatrix_le_one {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    ‖((projMatrix σ).toEuclideanLin).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; change ‖(projMatrix σ).toEuclideanLin v‖ ≤ ‖v‖
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    rw [toEuclideanLin_projMatrix_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), Real.norm_eq_abs]
    calc (‖σ‖ ^ 2)⁻¹ * (|inner ℝ σ v| * ‖σ‖)
        ≤ (‖σ‖ ^ 2)⁻¹ * ((‖σ‖ * ‖v‖) * ‖σ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm σ v) hpos.le)
            (inv_nonneg.mpr (sq_nonneg _))
      _ = ‖v‖ := by field_simp [hpos.ne']

/-- For every nonzero state `σ ≠ 0`, the Euclidean operator norm of `projMatrix σ` equals `1`. -/
theorem opNorm_toEuclideanLin_projMatrix_eq_one {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)}
    (hσ : σ ≠ 0) : ‖((projMatrix σ).toEuclideanLin).toContinuousLinearMap‖ = 1 := by
  refine le_antisymm (opNorm_toEuclideanLin_projMatrix_le_one σ) ?_
  have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  let L := ((projMatrix σ).toEuclideanLin).toContinuousLinearMap
  let u : EuclideanSpace ℝ (Fin n) := ‖σ‖⁻¹ • σ
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hLu : L u = u := by
    change (projMatrix σ).toEuclideanLin u = u
    rw [toEuclideanLin_projMatrix_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      smul_smul]
    congr 1; field_simp [hpos.ne']
  have hbd := L.le_opNorm u
  rwa [hLu, hu, mul_one] at hbd

/-- Away from the origin (`σ t ≠ 0`), `HasDerivAt σ v t` transforms to `HasDerivAt (uvcCoord ∘ σ)`.
-/
theorem hasDerivAt_uvcCoord {n : ℕ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hσ : σ t ≠ 0) (hd : HasDerivAt σ v t) :
    HasDerivAt (uvcCoord ∘ σ)
      (-(1 / 2 : ℝ) • uvcScale (σ t) • (projMatrix (σ t)).toEuclideanLin v +
        uvcScale (σ t) • v) t := by
  have hpos : 0 < ‖σ t‖ := norm_pos_iff.mpr hσ
  have hsq_pos : 0 < ‖σ t‖ ^ 2 := sq_pos_of_pos hpos
  have hsqrt_pos : 0 < Real.sqrt ‖σ t‖ := Real.sqrt_pos.mpr hpos
  have hd_norm_sq : HasDerivAt (fun s ↦ ‖σ s‖ ^ 2) (2 * inner ℝ (σ t) v) t :=
    (by simpa only [real_inner_self_eq_norm_sq] using hd.inner ℝ hd :
      HasDerivAt (fun s ↦ ‖σ s‖ ^ 2) (inner ℝ (σ t) v + inner ℝ v (σ t)) t).congr_deriv
      (by rw [real_inner_comm v (σ t), two_mul])
  have hd_norm : HasDerivAt (fun s ↦ ‖σ s‖) (inner ℝ (σ t) v / ‖σ t‖) t := by
    have heq : (fun s ↦ ‖σ s‖) = fun s ↦ Real.sqrt (‖σ s‖ ^ 2) :=
      funext fun s ↦ (Real.sqrt_sq (norm_nonneg (σ s))).symm
    rw [heq]
    refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp t hd_norm_sq).congr_deriv ?_
    rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']
  have hd_sqrt : HasDerivAt (fun s ↦ Real.sqrt ‖σ s‖)
      (inner ℝ (σ t) v / (2 * ‖σ t‖ * Real.sqrt ‖σ t‖)) t :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp t hd_norm).congr_deriv
      (by field_simp [hpos.ne', hsqrt_pos.ne'])
  have hd_scale : HasDerivAt (fun s ↦ uvcScale (σ s))
      (-(1 / 2 : ℝ) * uvcScale (σ t) * (‖σ t‖ ^ 2)⁻¹ * inner ℝ (σ t) v) t := by
    refine ((hasDerivAt_inv hsqrt_pos.ne').comp t hd_sqrt).congr_deriv ?_
    rw [uvcScale_def, Real.sq_sqrt hpos.le]; field_simp [hpos.ne', hsqrt_pos.ne']
  refine (hd_scale.smul hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    |>.congr_deriv ?_
  rw [add_comm, toEuclideanLin_projMatrix_apply, smul_smul, smul_smul, smul_smul]

/-- Transformed $z$-coordinate dynamics
$\dot{z} = -\frac{1}{2} R(\sigma) \Pi_\sigma B K R(\sigma) z + R(\sigma) B K R(\sigma) z$
away from the origin (`σ t ≠ 0`). -/
theorem hasDerivAt_uvcCoord_uvcClosedLoop {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hσ : σ t ≠ 0) (hd : HasDerivAt σ ((B * K).toEuclideanLin (‖σ t‖⁻¹ • σ t)) t) :
    HasDerivAt (uvcCoord ∘ σ)
      (-(1 / 2 : ℝ) • uvcScale (σ t) •
          (projMatrix (σ t) * (B * K)).toEuclideanLin (uvcScale (σ t) • uvcCoord (σ t)) +
        uvcScale (σ t) • (B * K).toEuclideanLin (uvcScale (σ t) • uvcCoord (σ t))) t := by
  refine (hasDerivAt_uvcCoord hσ hd).congr_deriv ?_
  rw [uvcScale_smul_uvcCoord (σ t)]; congr 1; congr 2; ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- UVC homogeneous Lyapunov function $U(\sigma) = \|\sigma\|^{-1} \sigma^\top P \sigma$. -/
def uvcLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖σ‖⁻¹ * inner ℝ σ (P.toEuclideanLin σ)

/-- Definitional unfolding of `uvcLyapunov`. -/
theorem uvcLyapunov_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLyapunov P σ = ‖σ‖⁻¹ * inner ℝ σ (P.toEuclideanLin σ) := rfl

/-- `uvcLyapunov P` vanishes at `0`. -/
@[simp, grind =]
theorem uvcLyapunov_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : uvcLyapunov P 0 = 0 := by
  simp [uvcLyapunov_def]

/-- Quadratic-form representation $U(\sigma) = z(\sigma)^\top P z(\sigma)$ holding for all `σ`. -/
theorem uvcLyapunov_eq_quadForm_uvcCoord {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLyapunov P σ = inner ℝ (uvcCoord σ) (P.toEuclideanLin (uvcCoord σ)) := by
  rw [uvcCoord_def, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    uvcScale_sq, uvcLyapunov_def]

/-- Lower norm bound `Matrix.minEigenvalue P * ‖σ‖ ≤ uvcLyapunov P σ`. -/
theorem minEigenvalue_mul_norm_le_uvcLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : Matrix.minEigenvalue P * ‖σ‖ ≤ uvcLyapunov P σ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    have hdot : σ.ofLp ⬝ᵥ σ.ofLp = ‖σ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    have hle := Matrix.minEigenvalue_mul_dotProduct_le P σ.ofLp
    rw [hdot, ← Matrix.inner_toEuclideanLin_eq_dotProduct] at hle
    calc Matrix.minEigenvalue P * ‖σ‖
        = ‖σ‖⁻¹ * (Matrix.minEigenvalue P * ‖σ‖ ^ 2) := by field_simp [hpos.ne']
      _ ≤ ‖σ‖⁻¹ * inner ℝ σ (P.toEuclideanLin σ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)

/-- Absolute upper norm bound `|uvcLyapunov P σ| ≤ ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖σ‖`.
-/
theorem abs_uvcLyapunov_le_opNorm_mul_norm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    |uvcLyapunov P σ| ≤ ‖(P.toEuclideanLin).toContinuousLinearMap‖ * ‖σ‖ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    let L := (P.toEuclideanLin).toContinuousLinearMap
    rw [uvcLyapunov_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hinner : |inner ℝ σ (P.toEuclideanLin σ)| ≤ ‖σ‖ * (‖L‖ * ‖σ‖) :=
      (abs_real_inner_le_norm σ (L σ)).trans
        (mul_le_mul_of_nonneg_left (L.le_opNorm σ) hpos.le)
    calc ‖σ‖⁻¹ * |inner ℝ σ (P.toEuclideanLin σ)|
        ≤ ‖σ‖⁻¹ * (‖σ‖ * (‖L‖ * ‖σ‖)) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hpos.le)
      _ = ‖L‖ * ‖σ‖ := by field_simp [hpos.ne']

/-- Upper norm bound `uvcLyapunov P σ ≤ ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖σ‖`. -/
theorem uvcLyapunov_le_opNorm_mul_norm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLyapunov P σ ≤ ‖(P.toEuclideanLin).toContinuousLinearMap‖ * ‖σ‖ :=
  (le_abs_self _).trans (abs_uvcLyapunov_le_opNorm_mul_norm P σ)

/-- For positive-definite `P`, `0 ≤ uvcLyapunov P σ`. -/
theorem uvcLyapunov_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (σ : EuclideanSpace ℝ (Fin n)) : 0 ≤ uvcLyapunov P σ := by
  rw [uvcLyapunov_def, Matrix.inner_toEuclideanLin_eq_dotProduct]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg σ))
    (by simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg σ.ofLp)

/-- For positive-definite `P`, `uvcLyapunov P σ = 0 ↔ σ = 0`. -/
theorem uvcLyapunov_eq_zero_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {σ : EuclideanSpace ℝ (Fin n)} : uvcLyapunov P σ = 0 ↔ σ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hσ
  have hpos_norm : 0 < ‖σ‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hσ)
  have hne_lp : σ.ofLp ≠ 0 := fun h ↦ hσ (WithLp.ofLp_injective 2 h)
  have hpos_quad : 0 < inner ℝ σ (P.toEuclideanLin σ) := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hne_lp
  exact (mul_pos hpos_norm hpos_quad).ne' h0

/-- Global Lipschitz continuity of `uvcLyapunov P` across all of `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_uvcLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    LipschitzWith (3 * ‖(P.toEuclideanLin).toContinuousLinearMap‖₊) (uvcLyapunov P) := by
  let L := (P.toEuclideanLin).toContinuousLinearMap
  have hstep : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ →
      |uvcLyapunov P x - uvcLyapunov P y| ≤ 3 * ‖L‖ * ‖x - y‖ := by
    intro x y hxy
    rcases eq_or_ne x 0 with rfl | hx
    · simpa [uvcLyapunov_zero, abs_neg] using (abs_uvcLyapunov_le_opNorm_mul_norm P y).trans
        (by nlinarith [norm_nonneg L, norm_nonneg y])
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy_pos : 0 < ‖y‖ := hx_pos.trans_le hxy
      have hsplit : uvcLyapunov P x - uvcLyapunov P y =
          ‖y‖⁻¹ * (inner ℝ (x - y) (L x) + inner ℝ y (L (x - y))) +
            inner ℝ x (L x) * (‖x‖⁻¹ - ‖y‖⁻¹) := by
        have hq : inner ℝ x (L x) - inner ℝ y (L y) =
            inner ℝ (x - y) (L x) + inner ℝ y (L (x - y)) := by
          rw [inner_sub_left, map_sub, inner_sub_right]; ring
        change ‖x‖⁻¹ * inner ℝ x (L x) - ‖y‖⁻¹ * inner ℝ y (L y) = _
        linear_combination ‖y‖⁻¹ * hq
      have hq_bd : |inner ℝ (x - y) (L x) + inner ℝ y (L (x - y))| ≤
          ‖L‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
        have h1 := (abs_real_inner_le_norm (x - y) (L x)).trans
          (mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _))
        have h2 := (abs_real_inner_le_norm y (L (x - y))).trans
          (mul_le_mul_of_nonneg_left (L.le_opNorm (x - y)) hy_pos.le)
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have ht1 : |‖y‖⁻¹ * (inner ℝ (x - y) (L x) + inner ℝ y (L (x - y)))| ≤
          2 * ‖L‖ * ‖x - y‖ := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hy_pos.le)]
        calc ‖y‖⁻¹ * |inner ℝ (x - y) (L x) + inner ℝ y (L (x - y))|
            ≤ ‖y‖⁻¹ * (‖L‖ * (‖x‖ + ‖y‖) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left hq_bd (inv_nonneg.mpr hy_pos.le)
          _ ≤ ‖y‖⁻¹ * (‖L‖ * (2 * ‖y‖) * ‖x - y‖) := by gcongr; linarith
          _ = 2 * ‖L‖ * ‖x - y‖ := by field_simp [hy_pos.ne']
      have ht2 : |inner ℝ x (L x) * (‖x‖⁻¹ - ‖y‖⁻¹)| ≤ ‖L‖ * ‖x - y‖ := by
        have hinv : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
          field_simp [hx_pos.ne', hy_pos.ne']
        have hxL := (abs_real_inner_le_norm x (L x)).trans
          (mul_le_mul_of_nonneg_left (L.le_opNorm x) hx_pos.le)
        have hndiff : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := abs_sub_comm ‖y‖ ‖x‖ ▸ abs_norm_sub_norm_le x y
        rw [hinv, abs_mul, abs_div, abs_of_pos (mul_pos hx_pos hy_pos)]
        calc |inner ℝ x (L x)| * (|‖y‖ - ‖x‖| / (‖x‖ * ‖y‖))
            ≤ (‖x‖ * (‖L‖ * ‖x‖)) * (‖x - y‖ / (‖x‖ * ‖y‖)) :=
              mul_le_mul hxL (div_le_div_of_nonneg_right hndiff (mul_pos hx_pos hy_pos).le)
                (div_nonneg (abs_nonneg _) (mul_pos hx_pos hy_pos).le)
                (mul_nonneg hx_pos.le (mul_nonneg (norm_nonneg L) hx_pos.le))
          _ = ‖L‖ * (‖x‖ / ‖y‖) * ‖x - y‖ := by field_simp [hx_pos.ne', hy_pos.ne']
          _ ≤ ‖L‖ * 1 * ‖x - y‖ := by gcongr; exact (div_le_one hy_pos).mpr hxy
          _ = ‖L‖ * ‖x - y‖ := by ring
      rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [Real.dist_eq, dist_eq_norm]; push_cast
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact hstep x y hxy
  · rw [abs_sub_comm, norm_sub_rev]; exact hstep y x hyx

/-- Along any AC curve `σ` on `[a, b]` (`a ≤ b`), `uvcLyapunov P ∘ σ` is AC on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_uvcLyapunov_comp {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hσ : ODE.IsAbsolutelyContinuousOn σ a b) :
    ODE.IsAbsolutelyContinuousOn (uvcLyapunov P ∘ σ) a b :=
  ODE.isAbsolutelyContinuousOn_comp_lipschitz hab
    (lipschitzWith_uvcLyapunov P).lipschitzOnWith (mapsTo_univ _ _) hσ

/-- Away from the origin (`σ t ≠ 0`), for symmetric `P`, differentiating `uvcLyapunov P ∘ σ` along
`HasDerivAt σ v t` yields
`2 * ⟪uvcCoord (σ t), P.toEuclideanLin (-(1 / 2) • R(σ(t)) • Π_{σ(t)} v + R(σ(t)) • v)⟫_ℝ`. -/
theorem hasDerivAt_uvcLyapunov_comp {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hσ : σ t ≠ 0) (hd : HasDerivAt σ v t) :
    HasDerivAt (uvcLyapunov P ∘ σ)
      (2 * inner ℝ (uvcCoord (σ t))
        (P.toEuclideanLin
          (-(1 / 2 : ℝ) • uvcScale (σ t) • (projMatrix (σ t)).toEuclideanLin v +
            uvcScale (σ t) • v))) t := by
  let z : ℝ → EuclideanSpace ℝ (Fin n) := uvcCoord ∘ σ
  let w : EuclideanSpace ℝ (Fin n) :=
    -(1 / 2 : ℝ) • uvcScale (σ t) • (projMatrix (σ t)).toEuclideanLin v + uvcScale (σ t) • v
  have hdz : HasDerivAt z w t := hasDerivAt_uvcCoord hσ hd
  let L := (P.toEuclideanLin).toContinuousLinearMap
  have hd_inner : HasDerivAt (fun s ↦ inner ℝ (z s) (L (z s)))
      (inner ℝ (z t) (L w) + inner ℝ w (L (z t))) t :=
    hdz.inner ℝ (L.hasFDerivAt.comp_hasDerivAt t hdz)
  have hsymm_inner : inner ℝ w (L (z t)) = inner ℝ (z t) (L w) := by
    change inner ℝ w (P.toEuclideanLin (z t)) = inner ℝ (z t) (P.toEuclideanLin w)
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  have heq : uvcLyapunov P ∘ σ = fun s ↦ inner ℝ (z s) (L (z s)) :=
    funext fun s ↦ uvcLyapunov_eq_quadForm_uvcCoord P (σ s)
  rw [heq]; refine hd_inner.congr_deriv ?_; rw [hsymm_inner, ← two_mul]; rfl

/-- Unit UVC Lyapunov sublevel set $\Omega_{\mathrm{uvc}} = \{\sigma : U(\sigma) \le 1\}$. -/
def uvcOmegaSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {σ | uvcLyapunov P σ ≤ 1}

/-- Definitional unfolding of `uvcOmegaSet`. -/
theorem uvcOmegaSet_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    uvcOmegaSet P = {σ | uvcLyapunov P σ ≤ 1} := rfl

/-- Membership characterization for `uvcOmegaSet`. -/
@[simp, grind =]
theorem mem_uvcOmegaSet_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {σ : EuclideanSpace ℝ (Fin n)} : σ ∈ uvcOmegaSet P ↔ uvcLyapunov P σ ≤ 1 := Iff.rfl

/-- Guaranteed initial-condition ball $\mathcal{B}_{\mathrm{uvc}}$ in $z$-coordinates. -/
def uvcBallCoordSet (n : ℕ) (φ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {z | inner ℝ z z ≤ φ⁻¹}

/-- Definitional unfolding of `uvcBallCoordSet`. -/
theorem uvcBallCoordSet_def (n : ℕ) (φ : ℝ) :
    uvcBallCoordSet n φ = {z | inner ℝ z z ≤ φ⁻¹} := rfl

/-- Membership characterization for `uvcBallCoordSet`. -/
@[simp, grind =]
theorem mem_uvcBallCoordSet_iff {n : ℕ} {φ : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ uvcBallCoordSet n φ ↔ inner ℝ z z ≤ φ⁻¹ := Iff.rfl

/-- Guaranteed initial-condition set $\mathcal{B}_{\mathrm{uvc}}$ in $\sigma$-coordinates. -/
def uvcBallSigmaSet (n : ℕ) (φ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {σ | inner ℝ (uvcCoord σ) (uvcCoord σ) ≤ φ⁻¹}

/-- Definitional unfolding of `uvcBallSigmaSet`. -/
theorem uvcBallSigmaSet_def (n : ℕ) (φ : ℝ) :
    uvcBallSigmaSet n φ = {σ | inner ℝ (uvcCoord σ) (uvcCoord σ) ≤ φ⁻¹} := rfl

/-- Membership characterization for `uvcBallSigmaSet`. -/
@[simp, grind =]
theorem mem_uvcBallSigmaSet_iff {n : ℕ} {φ : ℝ} {σ : EuclideanSpace ℝ (Fin n)} :
    σ ∈ uvcBallSigmaSet n φ ↔ inner ℝ (uvcCoord σ) (uvcCoord σ) ≤ φ⁻¹ := Iff.rfl

/-- Explicit Euclidean-norm characterization `σ ∈ uvcBallSigmaSet n φ ↔ ‖σ‖ ≤ φ⁻¹`. -/
theorem mem_uvcBallSigmaSet_iff_norm_le {n : ℕ} {φ : ℝ} {σ : EuclideanSpace ℝ (Fin n)} :
    σ ∈ uvcBallSigmaSet n φ ↔ ‖σ‖ ≤ φ⁻¹ := by
  rw [mem_uvcBallSigmaSet_iff, real_inner_self_eq_norm_sq, norm_sq_uvcCoord]

/-- In $\sigma$-coordinates, `uvcBallSigmaSet n φ = {σ | ‖σ‖ ≤ φ⁻¹}`. -/
theorem uvcBallSigmaSet_eq (n : ℕ) (φ : ℝ) : uvcBallSigmaSet n φ = {σ | ‖σ‖ ≤ φ⁻¹} := by
  ext σ; exact mem_uvcBallSigmaSet_iff_norm_le

/-- Inclusion `vscBallSigmaSet n φ ⊆ uvcBallSigmaSet n φ` at any threshold `φ`. -/
theorem vscBallSigmaSet_subset_uvcBallSigmaSet (n : ℕ) (φ : ℝ) :
    vscBallSigmaSet n φ ⊆ uvcBallSigmaSet n φ := fun σ hσ ↦
  mem_uvcBallSigmaSet_iff_norm_le.mpr
    ((norm_le_sum_abs σ).trans (mem_vscBallSigmaSet_iff_sum_abs_le.mp hσ))

/-! ### 5. Global Stability and Finite-Time Convergence Engine -/

/-- Global Lyapunov stability of the origin for $\dot{\sigma}(t) \in F(\sigma(t))$. -/
def IsGloballyLyapunovStable {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
    ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → ‖σ 0‖ < δ → ∀ t ≥ 0, ‖σ t‖ < ε

/-- Definitional unfolding of `IsGloballyLyapunovStable`. -/
theorem isGloballyLyapunovStable_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) :
    IsGloballyLyapunovStable F = (∀ ε > 0, ∃ δ > 0, ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → ‖σ 0‖ < δ → ∀ t ≥ 0, ‖σ t‖ < ε) := rfl

/-- Characterization of `IsGloballyLyapunovStable`. -/
@[simp, grind =]
theorem isGloballyLyapunovStable_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} :
    IsGloballyLyapunovStable F ↔ ∀ ε > 0, ∃ δ > 0, ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → ‖σ 0‖ < δ → ∀ t ≥ 0, ‖σ t‖ < ε := Iff.rfl

/-- Global attractivity of the origin for $\dot{\sigma}(t) \in F(\sigma(t))$. -/
def IsGloballyAttractive {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
    ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → Tendsto σ atTop (𝓝 0)

/-- Definitional unfolding of `IsGloballyAttractive`. -/
theorem isGloballyAttractive_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) :
    IsGloballyAttractive F = (∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → Tendsto σ atTop (𝓝 0)) := rfl

/-- Characterization of `IsGloballyAttractive`. -/
@[simp, grind =]
theorem isGloballyAttractive_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} :
    IsGloballyAttractive F ↔ ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → Tendsto σ atTop (𝓝 0) := Iff.rfl

/-- Global asymptotic stability of the origin for $\dot{\sigma}(t) \in F(\sigma(t))$. -/
def IsGloballyAsymptoticallyStable {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ σ₀, ∃ σ, σ 0 = σ₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ) ∧
    IsGloballyLyapunovStable F ∧ IsGloballyAttractive F

/-- Definitional unfolding of `IsGloballyAsymptoticallyStable`. -/
theorem isGloballyAsymptoticallyStable_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) :
    IsGloballyAsymptoticallyStable F =
      ((∀ σ₀, ∃ σ, σ 0 = σ₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ) ∧
        IsGloballyLyapunovStable F ∧ IsGloballyAttractive F) := rfl

/-- Characterization of `IsGloballyAsymptoticallyStable`. -/
@[simp, grind =]
theorem isGloballyAsymptoticallyStable_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} :
    IsGloballyAsymptoticallyStable F ↔
      (∀ σ₀, ∃ σ, σ 0 = σ₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ) ∧
        IsGloballyLyapunovStable F ∧ IsGloballyAttractive F := Iff.rfl

/-- Global finite-time stability of the origin for $\dot{\sigma}(t) \in F(\sigma(t))$. -/
def IsGloballyFiniteTimeStable {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsGloballyAsymptoticallyStable F ∧ ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
    ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → ∃ T ≥ 0, ∀ t ≥ T, σ t = 0

/-- Definitional unfolding of `IsGloballyFiniteTimeStable`. -/
theorem isGloballyFiniteTimeStable_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))) :
    IsGloballyFiniteTimeStable F = (IsGloballyAsymptoticallyStable F ∧
      ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → ∃ T ≥ 0, ∀ t ≥ T, σ t = 0) := rfl

/-- Characterization of `IsGloballyFiniteTimeStable`. -/
@[simp, grind =]
theorem isGloballyFiniteTimeStable_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} :
    IsGloballyFiniteTimeStable F ↔ IsGloballyAsymptoticallyStable F ∧
      ∀ σ : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ → ∃ T ≥ 0, ∀ t ≥ T, σ t = 0 := Iff.rfl

/-- Global finite-time stability implies global asymptotic stability. -/
theorem IsGloballyFiniteTimeStable.isGloballyAsymptoticallyStable {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (h : IsGloballyFiniteTimeStable F) : IsGloballyAsymptoticallyStable F := h.1

/-- Antitonicity on `[0, ∞)` from local AC and a.e. nonpositive derivative on `[0, T]`. -/
theorem antitoneOn_of_isAbsolutelyContinuousOn_ae_deriv_nonpos {f : ℝ → ℝ}
    (hf_ac : ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn f 0 T)
    (hf_nonpos : ∀ T ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv f t ≤ 0) :
    AntitoneOn f (Set.Ici 0) := fun _ hs t ht hst ↦
  ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hst ((hf_ac t ht).mono hs hst le_rfl)
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc hs le_rfl) (hf_nonpos t ht))

/-- For nonnegative `W` with `W 0 = 0`, `σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α` (`α ≥ 0`) implies
`deriv (W ∘ σ) t ≤ 0` almost everywhere on `[0, T]`. -/
theorem ae_deriv_lyapunov_nonpos_of_ae_dissipation {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} {T α : ℝ}
    (hα : 0 ≤ α) (hW0 : W 0 = 0) (hW_nn : ∀ x, 0 ≤ W x)
    (hdiss : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv (W ∘ σ) t ≤ 0 := by
  filter_upwards [hdiss] with t ht
  by_cases hσt : σ t = 0
  · have hmin : IsLocalMin (W ∘ σ) t :=
      Eventually.of_forall fun _ ↦ by simp [Function.comp_apply, hσt, hW0, hW_nn]
    rw [IsLocalMin.deriv_eq_zero hmin]
  · linarith [ht hσt]

/-- Antitonicity of `W ∘ σ` on `[0, ∞)` from local AC and a.e. dissipation away from `0`. -/
theorem antitoneOn_lyapunov_of_ae_dissipation {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hα : 0 ≤ α) (hW0 : W 0 = 0) (hW_nn : ∀ x, 0 ≤ W x)
    (hW_ac : ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn (W ∘ σ) 0 T)
    (hdiss : ∀ T ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α) :
    AntitoneOn (W ∘ σ) (Set.Ici 0) :=
  antitoneOn_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hW_ac fun T hT ↦
    ae_deriv_lyapunov_nonpos_of_ae_dissipation hα hW0 hW_nn (hdiss T hT)

/-- Linear Lyapunov decay `W (σ T) ≤ W (σ 0) - α * T` when `σ` remains nonzero on `[0, T)`. -/
theorem lyapunov_le_sub_mul_of_forall_ne_zero {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} {T α : ℝ}
    (hT : 0 ≤ T) (hW_ac : ODE.IsAbsolutelyContinuousOn (W ∘ σ) 0 T)
    (hdiss : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α)
    (hne : ∀ t ∈ Set.Ico 0 T, σ t ≠ 0) : W (σ T) ≤ W (σ 0) - α * T := by
  rcases hT.eq_or_lt with rfl | _
  · simp
  · have hlin_ac : ODE.IsAbsolutelyContinuousOn (fun t : ℝ ↦ α * t) 0 T :=
      ⟨fun _ ↦ α, intervalIntegrable_const, fun t _ ↦ by simp [mul_comm]⟩
    have hg_ac := ODE.isAbsolutelyContinuousOn_add hW_ac hlin_ac
    have hae_neT : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), t ≠ T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t ht _
      exact ht
    have hg_nonpos : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (fun s ↦ (W ∘ σ) s + α * s) t ≤ 0 := by
      filter_upwards [hW_ac.ae_hasDerivAt_deriv hT, hdiss, hae_neT,
        ae_restrict_mem measurableSet_Icc] with t hdW ht_diss ht_neT ht_mem
      have hd_lin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have hsum : HasDerivAt (fun s ↦ (W ∘ σ) s + α * s) (deriv (W ∘ σ) t + α) t := hdW.add hd_lin
      rw [hsum.deriv]; linarith [ht_diss (hne t ⟨ht_mem.1, ht_mem.2.lt_of_ne ht_neT⟩)]
    have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hT hg_ac hg_nonpos
    dsimp only [Function.comp_apply] at hle; linarith

/-- Linear Lyapunov decay `W (σ T) ≤ W (σ 0) - α * T` whenever `σ T ≠ 0`. -/
theorem lyapunov_le_sub_mul_of_ne_zero {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} {T c₁ α : ℝ}
    (hT : 0 ≤ T) (hc₁ : 0 < c₁) (hα : 0 ≤ α) (hW0 : W 0 = 0) (hW_low : ∀ x, c₁ * ‖x‖ ≤ W x)
    (hW_ac : ∀ S ≥ 0, ODE.IsAbsolutelyContinuousOn (W ∘ σ) 0 S)
    (hdiss : ∀ S ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 S), σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α)
    (hσT : σ T ≠ 0) : W (σ T) ≤ W (σ 0) - α * T := by
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ (mul_nonneg hc₁.le (norm_nonneg x)).trans (hW_low x)
  have hanti := antitoneOn_lyapunov_of_ae_dissipation hα hW0 hW_nn hW_ac hdiss
  have hWT_pos : 0 < W (σ T) := (mul_pos hc₁ (norm_pos_iff.mpr hσT)).trans_le (hW_low (σ T))
  refine lyapunov_le_sub_mul_of_forall_ne_zero hT (hW_ac T hT) (hdiss T hT) fun t ht h0 ↦ ?_
  have hle : W (σ T) ≤ W (σ t) := hanti ht.1 hT ht.2.le
  rw [h0, hW0] at hle; linarith

/-- **Explicit finite-time reaching bound**: `σ t = 0` for all `t ≥ W (σ 0) / α`. -/
theorem eq_zero_of_lyapunov_ae_dissipation {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)} {c₁ α : ℝ}
    (hc₁ : 0 < c₁) (hα : 0 < α) (hW0 : W 0 = 0) (hW_low : ∀ x, c₁ * ‖x‖ ≤ W x)
    (hW_ac : ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn (W ∘ σ) 0 T)
    (hdiss : ∀ T ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α)
    {t : ℝ} (ht : W (σ 0) / α ≤ t) : σ t = 0 := by
  have hW0_nn : 0 ≤ W (σ 0) := (mul_nonneg hc₁.le (norm_nonneg _)).trans (hW_low (σ 0))
  have ht_nn : 0 ≤ t := (div_nonneg hW0_nn hα.le).trans ht
  by_contra hσt
  have hWt_pos : 0 < W (σ t) := (mul_pos hc₁ (norm_pos_iff.mpr hσt)).trans_le (hW_low (σ t))
  have hdecay := lyapunov_le_sub_mul_of_ne_zero ht_nn hc₁ hα.le hW0 hW_low hW_ac hdiss hσt
  linarith [(div_le_iff₀ hα).mp ht]

/-- **Global finite-time stability criterion from homogeneous-one Lyapunov dissipation.** -/
theorem isGloballyFiniteTimeStable_of_lyapunov_ae_dissipation {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α)
    (hW_low : ∀ x, c₁ * ‖x‖ ≤ W x) (hW_up : ∀ x, W x ≤ c₂ * ‖x‖)
    (hex : ∀ σ₀, ∃ σ, σ 0 = σ₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ)
    (hW_ac : ∀ σ, ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ →
      ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn (W ∘ σ) 0 T)
    (hdiss : ∀ σ, ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ →
      ∀ T ≥ 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), σ t ≠ 0 → deriv (W ∘ σ) t ≤ -α) :
    IsGloballyFiniteTimeStable F := by
  have hW0 : W 0 = 0 := le_antisymm (by simpa using hW_up 0) (by simpa using hW_low 0)
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ (mul_nonneg hc₁.le (norm_nonneg x)).trans (hW_low x)
  have hreach : ∀ σ, ODE.IsNonautDiffInclusionSolFrom (fun _ ↦ F) 0 σ →
      ∀ t ≥ W (σ 0) / α, σ t = 0 := fun σ hσ _ ht ↦
    eq_zero_of_lyapunov_ae_dissipation hc₁ hα hW0 hW_low (hW_ac σ hσ) (hdiss σ hσ) ht
  refine ⟨⟨hex, ?_, ?_⟩, fun σ hσ ↦
    ⟨W (σ 0) / α, div_nonneg (hW_nn (σ 0)) hα.le, hreach σ hσ⟩⟩
  · rw [isGloballyLyapunovStable_iff]; intro ε hε
    refine ⟨(c₁ / c₂) * ε, mul_pos (div_pos hc₁ hc₂) hε, fun σ hσ hinit t ht ↦ ?_⟩
    have hanti := antitoneOn_lyapunov_of_ae_dissipation hα.le hW0 hW_nn (hW_ac σ hσ) (hdiss σ hσ)
    have h1 : c₁ * ‖σ t‖ ≤ c₂ * ‖σ 0‖ :=
      (hW_low (σ t)).trans ((hanti le_rfl ht ht).trans (hW_up (σ 0)))
    have h2 : c₂ * ‖σ 0‖ < c₁ * ε :=
      (mul_lt_mul_of_pos_left hinit hc₂).trans_eq (by field_simp [hc₂.ne'])
    exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hc₁.le
  · rw [isGloballyAttractive_iff]; intro σ hσ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (W (σ 0) / α)] with t ht
    exact (hreach σ hσ t ht).symm

end

end Papers.arxiv_2411_10592
