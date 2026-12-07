module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Adaptive Finite Element Interpolated Neural Networks", arXiv:2403.14054 (v2),
   https://arxiv.org/abs/2403.14054v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConstrainedGalerkin
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Papers.arxiv_2403_14054.NeuralSpaces

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# ReLU Emulation, Hyperbolic-Tangent Quasi-Emulation, and Cone-Scaling Density

This module formalizes Section 3.2 (`Quasi-emulation`) and the non-conforming multi-point
hanging-node interpolation framework of Section 4.2 of Badia, Li, and Martín (`arXiv:2403.14054v2`).

## Main declarations

- `Papers.arxiv_2403_14054.pointEvalLinear`,
  `Papers.arxiv_2403_14054.IsAdaptiveNodalInterpolant`,
  `Papers.arxiv_2403_14054.isAdaptiveNodalInterpolant_of_isUnisolvent`,
  `Papers.arxiv_2403_14054.hangingProlongedBasis`,
  `Papers.arxiv_2403_14054.hangingConstrainedSpace`,
  `Papers.arxiv_2403_14054.hangingNodalInterpolant`,
  `Papers.arxiv_2403_14054.isAdaptiveNodalInterpolant_of_hangingConstraints`:
  nodal evaluation, conforming unisolvent Lagrange spaces, and non-conforming adaptive spaces with
  hanging-node multi-point constraints (`FiniteElement.echelonProlongationMatrix`).
- `Papers.arxiv_2403_14054.reluHat1D`, `Papers.arxiv_2403_14054.reluNodalHiddenChain`,
  `Papers.arxiv_2403_14054.reluNodalHiddenParams`,
  `Papers.arxiv_2403_14054.hiddenFeatures_reluNodalHiddenParams_at_node`,
  `Papers.arxiv_2403_14054.surjective_interp_relu`,
  `Papers.arxiv_2403_14054.interpLastLayerSpace_relu_eq_of_isAdaptiveNodalInterpolant`,
  `Papers.arxiv_2403_14054.interpManifold_relu_eq_of_isAdaptiveNodalInterpolant`,
  `Papers.arxiv_2403_14054.interpManifold_relu_eq_hangingConstrainedSpace`:
  Proposition 3.8 and Remark 3.9 (`(3dN, dN, N)` ReLU exact emulation of conforming and
  hanging-node constrained adaptive finite element spaces on a single fixed hidden-layer parameter
  bundle).
- `Papers.arxiv_2403_14054.IsDeltaEmulator`: Definition 3.10 (`δ`-emulator).
- `Papers.arxiv_2403_14054.tanhBump`, `Papers.arxiv_2403_14054.tanhBumpHiddenChain`,
  `Papers.arxiv_2403_14054.tanhBumpHiddenParams`,
  `Papers.arxiv_2403_14054.tanhBump_mem_nnManifold`,
  `Papers.arxiv_2403_14054.strictAntiOn_tanhBump_Ici`,
  `Papers.arxiv_2403_14054.tendsto_tanhBump_of_abs_le_quarter`,
  `Papers.arxiv_2403_14054.tendsto_tanhBump_of_quarter_lt_abs`,
  `Papers.arxiv_2403_14054.isDeltaEmulator_tanh_1d`: Example 3.11 smooth `tanh` bump
  realizations, asymptotic indicator limits, and 1D `δ`-emulation for arbitrary `δ > 0`.
- `Papers.arxiv_2403_14054.closure_interpManifold_eq_of_isDeltaEmulator`,
  `Papers.arxiv_2403_14054.sInf_dist_interpManifold_eq_of_closure_eq`,
  `Papers.arxiv_2403_14054.sInf_dist_interpManifold_eq_of_isDeltaEmulator`,
  `Papers.arxiv_2403_14054.isFEINNMinimizer_iff_of_interpManifold_eq`,
  `Papers.arxiv_2403_14054.exists_feinnMinimizer_of_interpManifold_eq`:
  cone-scaling closure density `closure N_h = U_h`, equality of best-approximation infima for
  Corollary 3.12, and exact-emulation global minimiser characterization.

## Source correspondence

- `implmt.tex` (`arXiv:2403.14054v2`),
  `\label{subsec:nonconforming_interpolation}`: `hangingProlongedBasis`,
  `hangingConstrainedSpace`, `hangingNodalInterpolant`,
  `isAdaptiveNodalInterpolant_of_hangingConstraints`,
  `interpManifold_relu_eq_hangingConstrainedSpace`.
- `analysis.tex` (`arXiv:2403.14054v2`),
  `\label{sec:quasi_emulation}`:
  - Proposition 3.8 (`\label{prop:emulation-1}`, `analysis.tex:130-136`) and Remark 3.9
    (`analysis.tex:138-140`): `reluHat1D`, `reluNodalHiddenChain`, `reluNodalHiddenParams`,
    `hiddenFeatures_reluNodalHiddenParams_at_node`, `surjective_interp_relu`,
    `interpLastLayerSpace_relu_eq_of_isAdaptiveNodalInterpolant`,
    `interpManifold_relu_eq_of_isAdaptiveNodalInterpolant`,
    `interpManifold_relu_eq_hangingConstrainedSpace`.
  - Definition 3.10 (`analysis.tex:145-147`): `IsDeltaEmulator`, `IsDeltaEmulator.mono`,
    `isDeltaEmulator_zero_relu`.
  - Example 3.11 (`\label{ex:tanh}`, `analysis.tex:149-159`): `tanhBump`, `tanhBumpHiddenChain`,
    `tanhBumpHiddenParams`, `tanhBump_mem_nnManifold`, `tanhBump_neg`, `tanhBump_zero_pos`,
    `tanhBump_lt_one`, `strictAntiOn_tanhBump_Ici`, `strictMonoOn_tanhBump_Iic`,
    `tendsto_tanhBump_of_abs_le_quarter`, `tendsto_tanhBump_of_quarter_lt_abs`,
    `isDeltaEmulator_tanh_1d`.
  - Cone-scaling density, exact-emulation minimisers, and Corollary 3.12 distance equality
    (`analysis.tex:161-173`): `sInf_dist_interpManifold_eq_of_closure_eq`,
    `closure_interpManifold_eq_of_isDeltaEmulator`,
    `sInf_dist_interpManifold_eq_of_isDeltaEmulator`,
    `feinnInfLoss_eq_sInf_subspace_of_closure_eq`,
    `isFEINNMinimizer_iff_of_interpManifold_eq`,
    `exists_feinnMinimizer_of_interpManifold_eq`.

## Formalization Notes

In Example 3.11 (`\label{ex:tanh}`, `analysis.tex:154-156` of `arXiv:2403.14054v2`):
1. The displayed realization formula writes `ρ ∘ (W₂ (ρ ∘ (W₁ x + b₁) + b₂))` with `b₂ ∈ ℝ¹`
   added inside `W₂ (·)` rather than outside; the standard feed-forward evaluation
   (`eq:nn_structure`) is `f_m(x) = ρ(W₂ ρ(W₁ x + b₁) + b₂) =
   tanh(m (tanh(m x + m / 4) + tanh(-m * x + m / 4)))` (since `b₂ = [0]`).
2. As `m → ∞`, `f_m(x)` converges pointwise to `1` for `|x| ≤ 1 / 4` and to `0` for `|x| > 1 / 4`
   (the indicator of `[-1 / 4, 1 / 4]`, proved in `tendsto_tanhBump_of_abs_le_quarter` and
   `tendsto_tanhBump_of_quarter_lt_abs`), rather than to the piecewise-linear hat function `h(x)`
   supported on `[-1, 1]`. Because nodal interpolation `π_h` depends only on point evaluations at
   the mesh nodes, rescaling and translating `f_m` around each node still yields asymptotic
   Kronecker-delta nodal evaluations and proves `δ`-emulation for every `δ > 0`
   (`isDeltaEmulator_tanh_1d`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_14054

open NeuralNetwork
open PaperLib.NumericalAnalysis

/-! ### 1. Adaptive and Hanging-Node Lagrangian Finite Element Spaces -/

section AdaptiveNodalFE

/-- Point-evaluation linear functional `f ↦ f x` on scalar functions on `ℝ^d`. -/
def pointEvalLinear {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma pointEvalLinear_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pointEvalLinear x f = f x := by rfl

/-- Abstract nodal interpolation specification for a conforming or hanging-node constrained
Lagrangian finite element subspace `U_h ≤ U` associated with `N` mesh nodes in `ℝ^d`. -/
def IsAdaptiveNodalInterpolant {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin d))
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (U_h : Submodule ℝ U) : Prop :=
  (∀ f, π_h f ∈ U_h) ∧
    (∀ f g, (∀ i, f (nodes i) = g (nodes i)) → π_h f = π_h g) ∧
    (∀ u_h ∈ U_h, ∃ y : Fin N → ℝ, ∀ f, (∀ i, f (nodes i) = y i) → π_h f = u_h)

lemma isAdaptiveNodalInterpolant_def {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin d))
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (U_h : Submodule ℝ U) :
    IsAdaptiveNodalInterpolant nodes π_h U_h =
      ((∀ f, π_h f ∈ U_h) ∧
        (∀ f g, (∀ i, f (nodes i) = g (nodes i)) → π_h f = π_h g) ∧
        (∀ u_h ∈ U_h, ∃ y : Fin N → ℝ, ∀ f, (∀ i, f (nodes i) = y i) → π_h f = u_h)) := by rfl

@[simp]
lemma isAdaptiveNodalInterpolant_iff {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U} :
    IsAdaptiveNodalInterpolant nodes π_h U_h ↔
      (∀ f, π_h f ∈ U_h) ∧
        (∀ f g, (∀ i, f (nodes i) = g (nodes i)) → π_h f = π_h g) ∧
        (∀ u_h ∈ U_h, ∃ y : Fin N → ℝ, ∀ f, (∀ i, f (nodes i) = y i) → π_h f = u_h) := by rfl

/-- Under `IsAdaptiveNodalInterpolant`, `π_h` maps every function into `U_h`. -/
theorem IsAdaptiveNodalInterpolant.map_mem {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : IsAdaptiveNodalInterpolant nodes π_h U_h) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    π_h f ∈ U_h :=
  (isAdaptiveNodalInterpolant_iff.mp hπ).1 f

/-- Point-evaluation unisolvency implies that the evaluation nodes are pairwise distinct. -/
theorem injective_of_isUnisolvent_pointEvalLinear {d : ℕ} {ι : Type*}
    {nodes : ι → EuclideanSpace ℝ (Fin d)}
    {U_h : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hU : U_h.IsUnisolvent (fun i : ι ↦ pointEvalLinear (nodes i))) :
    Function.Injective nodes := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨p, hp⟩ := hU.surjective (Pi.single i (1 : ℝ))
  have hi : p.1 (nodes i) = 1 := by simpa [Pi.single_eq_same] using congrFun hp i
  have hj : p.1 (nodes j) = 0 := by simpa [Pi.single_eq_of_ne (Ne.symm hne)] using congrFun hp j
  rw [hij] at hi
  linarith

/-- Any Ciarlet-unisolvent nodal subspace `(U_h, pointEvalLinear ∘ nodes)` satisfies
`IsAdaptiveNodalInterpolant` under its canonical nodal interpolant `hU.nodalInterpolant`. -/
theorem isAdaptiveNodalInterpolant_of_isUnisolvent {d N : ℕ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)}
    {U_h : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hU : U_h.IsUnisolvent (fun i : Fin N ↦ pointEvalLinear (nodes i))) :
    IsAdaptiveNodalInterpolant nodes hU.nodalInterpolant U_h := by
  rw [isAdaptiveNodalInterpolant_iff]
  refine ⟨fun f ↦ hU.nodalInterpolant_mem f, fun f g hfg ↦ ?_, fun u_h hu_h ↦ ?_⟩
  · rw [hU.nodalInterpolant_def, hU.nodalInterpolant_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [pointEvalLinear_apply, hfg i]
  · refine ⟨fun i ↦ u_h (nodes i), fun f hf ↦ ?_⟩
    have heq : hU.nodalInterpolant f = hU.nodalInterpolant u_h := by
      rw [hU.nodalInterpolant_def, hU.nodalInterpolant_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [pointEvalLinear_apply, hf i]
    rw [heq, hU.nodalInterpolant_of_mem hu_h]

section HangingNodeSpace

variable {d N : ℕ} {r k : Type*} [Fintype r] [Fintype k]
  {nodes : Fin N → EuclideanSpace ℝ (Fin d)}
  {U_amb : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}

/-- Prolonged shape function `ψ_j = ∑ m : r ⊕ k, P_{m, j} • φ_m` associated with free DOF `j : k`
under a multi-point hanging-node constraint matrix `C_mat : Matrix r k ℝ`. -/
def hangingProlongedBasis [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (j : k) : EuclideanSpace ℝ (Fin d) → ℝ :=
  ∑ m : r ⊕ k,
    FiniteElement.echelonProlongationMatrix C_mat m j •
      (hU_amb.nodalBasis m : EuclideanSpace ℝ (Fin d) → ℝ)

lemma hangingProlongedBasis_def [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (j : k) :
    hangingProlongedBasis e hU_amb C_mat j =
      ∑ m : r ⊕ k,
        FiniteElement.echelonProlongationMatrix C_mat m j •
          (hU_amb.nodalBasis m : EuclideanSpace ℝ (Fin d) → ℝ) := by rfl

/-- Every prolonged basis function belongs to the ambient finite element space `U_amb`. -/
theorem hangingProlongedBasis_mem_ambient [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (j : k) :
    hangingProlongedBasis e hU_amb C_mat j ∈ U_amb :=
  U_amb.sum_mem fun m _ ↦
    U_amb.smul_mem (FiniteElement.echelonProlongationMatrix C_mat m j) (hU_amb.nodalBasis m).2

/-- Nodal evaluation of the `j`-th prolonged basis function at ambient node `nodes (e m')` equals
the `(m', j)` entry of `FiniteElement.echelonProlongationMatrix C_mat`. -/
@[simp]
theorem hangingProlongedBasis_eval_node [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (j : k) (m' : r ⊕ k) :
    hangingProlongedBasis e hU_amb C_mat j (nodes (e m')) =
      FiniteElement.echelonProlongationMatrix C_mat m' j := by
  classical
  change pointEvalLinear (nodes (e m')) (hangingProlongedBasis e hU_amb C_mat j) = _
  rw [hangingProlongedBasis_def, map_sum]
  have hterm : ∀ m : r ⊕ k,
      pointEvalLinear (nodes (e m'))
        (FiniteElement.echelonProlongationMatrix C_mat m j •
          (hU_amb.nodalBasis m : EuclideanSpace ℝ (Fin d) → ℝ)) =
      FiniteElement.echelonProlongationMatrix C_mat m j * (if m = m' then 1 else 0) := by
    intro m
    rw [map_smul, smul_eq_mul]
    by_cases hm : m = m'
    · subst hm; simp [hU_amb.apply_nodalBasis_self]
    · simp [hm, hU_amb.apply_nodalBasis_of_ne hm]
  simp [hterm]

/-- Constrained adaptive finite element subspace `U_h ≤ U_amb` spanned by
`hangingProlongedBasis`. -/
def hangingConstrainedSpace [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range (hangingProlongedBasis e hU_amb C_mat))

lemma hangingConstrainedSpace_def [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) :
    hangingConstrainedSpace e hU_amb C_mat =
      Submodule.span ℝ (Set.range (hangingProlongedBasis e hU_amb C_mat)) := by rfl

/-- The hanging-node constrained space lies inside the ambient finite element space `U_amb`. -/
theorem hangingConstrainedSpace_le_ambient [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) :
    hangingConstrainedSpace e hU_amb C_mat ≤ U_amb := by
  rw [hangingConstrainedSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hangingProlongedBasis_mem_ambient e hU_amb C_mat j

/-- Non-conforming finite element interpolant `π_h f = ∑ j : k, f(x_{free, j}) • ψ_j` evaluating
`f` at the unconstrained (free) mesh nodes and resolving hanging DOFs via prolongation. -/
def hangingNodalInterpolant [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun f := ∑ j : k, f (nodes (e (Sum.inr j))) • hangingProlongedBasis e hU_amb C_mat j
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

@[simp]
lemma hangingNodalInterpolant_apply [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    hangingNodalInterpolant e hU_amb C_mat f =
      ∑ j : k, f (nodes (e (Sum.inr j))) • hangingProlongedBasis e hU_amb C_mat j := by rfl

/-- At every free node `e (Sum.inr j₀)`, `hangingNodalInterpolant` reproduces `f` exactly. -/
@[simp]
theorem hangingNodalInterpolant_eval_free [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (j₀ : k) :
    hangingNodalInterpolant e hU_amb C_mat f (nodes (e (Sum.inr j₀))) =
      f (nodes (e (Sum.inr j₀))) := by
  change pointEvalLinear (nodes (e (Sum.inr j₀))) (hangingNodalInterpolant e hU_amb C_mat f) = _
  rw [hangingNodalInterpolant_apply, map_sum]
  simp [pointEvalLinear_apply, Matrix.one_apply]

/-- At every hanging node `e (Sum.inl i)`, `hangingNodalInterpolant` evaluates to the constrained
linear combination `- ∑ j : k, C_mat i j * f (nodes (e (Sum.inr j)))` of adjacent free nodal
values. -/
theorem hangingNodalInterpolant_eval_hanging [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : r) :
    hangingNodalInterpolant e hU_amb C_mat f (nodes (e (Sum.inl i))) =
      -∑ j : k, C_mat i j * f (nodes (e (Sum.inr j))) := by
  change pointEvalLinear (nodes (e (Sum.inl i))) (hangingNodalInterpolant e hU_amb C_mat f) = _
  rw [hangingNodalInterpolant_apply, map_sum]
  simp only [map_smul, pointEvalLinear_apply, hangingProlongedBasis_eval_node,
    FiniteElement.echelonProlongationMatrix_apply_inl, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, neg_inj]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Membership in `hangingConstrainedSpace` is equivalent to belonging to `U_amb` and satisfying
the multi-point hanging-node constraint `(echelonConstraintMatrix C_mat) *ᵥ u_dof = 0`. -/
theorem mem_hangingConstrainedSpace_iff [DecidableEq r] [DecidableEq k] (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) {u_h : EuclideanSpace ℝ (Fin d) → ℝ} :
    u_h ∈ hangingConstrainedSpace e hU_amb C_mat ↔
      u_h ∈ U_amb ∧
        (FiniteElement.echelonConstraintMatrix C_mat).mulVec
          (fun m : r ⊕ k ↦ u_h (nodes (e m))) = 0 := by
  constructor
  · intro hu_h
    refine ⟨hangingConstrainedSpace_le_ambient e hU_amb C_mat hu_h, ?_⟩
    rw [hangingConstrainedSpace_def] at hu_h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_h
    · rintro _ ⟨j, rfl⟩
      have hcol : (fun m : r ⊕ k ↦ hangingProlongedBasis e hU_amb C_mat j (nodes (e m))) =
          (FiniteElement.echelonProlongationMatrix C_mat).mulVec (Pi.single j 1) := by
        ext m; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, Matrix.mulVec_mulVec, FiniteElement.echelonConstraintMatrix_mul_prolongation,
        Matrix.zero_mulVec]
    · change (FiniteElement.echelonConstraintMatrix C_mat).mulVec 0 = 0
      exact Matrix.mulVec_zero _
    · intro x y _ _ hx hy
      change (FiniteElement.echelonConstraintMatrix C_mat).mulVec
        ((fun m ↦ x (nodes (e m))) + (fun m ↦ y (nodes (e m)))) = 0
      rw [Matrix.mulVec_add, hx, hy, add_zero]
    · intro c x _ hx
      change (FiniteElement.echelonConstraintMatrix C_mat).mulVec
        (c • fun m ↦ x (nodes (e m))) = 0
      rw [Matrix.mulVec_smul, hx, smul_zero]
  · rintro ⟨hamb, hker⟩
    have hmem_ker : (fun m : r ⊕ k ↦ u_h (nodes (e m))) ∈
        LinearMap.ker (FiniteElement.echelonConstraintMatrix C_mat).mulVecLin := hker
    rw [← FiniteElement.range_echelonProlongation_eq_ker] at hmem_ker
    rcases hmem_ker with ⟨y, hy⟩
    let v : EuclideanSpace ℝ (Fin d) → ℝ :=
      ∑ j : k, y j • hangingProlongedBasis e hU_amb C_mat j
    have hv_mem : v ∈ hangingConstrainedSpace e hU_amb C_mat := by
      rw [hangingConstrainedSpace_def]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (y j) (Submodule.subset_span ⟨j, rfl⟩)
    have hv_amb : v ∈ U_amb := hangingConstrainedSpace_le_ambient e hU_amb C_mat hv_mem
    have heq : u_h = v := by
      refine hU_amb.eq_of_forall_apply_eq hamb hv_amb fun m ↦ ?_
      have hm := congrFun hy m
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hm
      change u_h (nodes (e m)) = pointEvalLinear (nodes (e m)) v
      rw [← hm, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, pointEvalLinear_apply, hangingProlongedBasis_eval_node, smul_eq_mul, mul_comm]
    rwa [heq]

/-- Multi-point hanging-node finite element instantiation: the prolonged subspace
`hangingConstrainedSpace` and non-conforming interpolant `hangingNodalInterpolant` simultaneously
enforce `(echelonConstraintMatrix C_mat) *ᵥ u_dof = 0` on ambient DOFs and satisfy
`IsAdaptiveNodalInterpolant`. -/
theorem isAdaptiveNodalInterpolant_of_hangingConstraints [DecidableEq r] [DecidableEq k]
    (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) :
    (∀ u_h ∈ hangingConstrainedSpace e hU_amb C_mat,
      (FiniteElement.echelonConstraintMatrix C_mat).mulVec
        (fun m : r ⊕ k ↦ u_h (nodes (e m))) = 0) ∧
      IsAdaptiveNodalInterpolant nodes
        (hangingNodalInterpolant e hU_amb C_mat)
        (hangingConstrainedSpace e hU_amb C_mat) := by
  refine ⟨fun u_h hu_h ↦ ((mem_hangingConstrainedSpace_iff e hU_amb C_mat).mp hu_h).2, ?_⟩
  rw [isAdaptiveNodalInterpolant_iff]
  refine ⟨fun f ↦ ?_, fun f g hfg ↦ ?_, fun u_h hu_h ↦ ?_⟩
  · rw [hangingNodalInterpolant_apply, hangingConstrainedSpace_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [hangingNodalInterpolant_apply, hangingNodalInterpolant_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hfg (e (Sum.inr j))]
  · obtain ⟨hamb, hker⟩ := (mem_hangingConstrainedSpace_iff e hU_amb C_mat).mp hu_h
    refine ⟨fun idx ↦ u_h (nodes idx), fun f hf ↦ ?_⟩
    have hf_eq : hangingNodalInterpolant e hU_amb C_mat f =
        hangingNodalInterpolant e hU_amb C_mat u_h := by
      rw [hangingNodalInterpolant_apply, hangingNodalInterpolant_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hf (e (Sum.inr j))]
    rw [hf_eq]
    have hmem_pi : hangingNodalInterpolant e hU_amb C_mat u_h ∈ U_amb := by
      apply hangingConstrainedSpace_le_ambient e hU_amb C_mat
      rw [hangingNodalInterpolant_apply, hangingConstrainedSpace_def]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine hU_amb.eq_of_forall_apply_eq hmem_pi hamb fun m ↦ ?_
    rcases m with i | j
    · simp only [pointEvalLinear_apply, hangingNodalInterpolant_eval_hanging]
      have hi := congrFun hker i
      rw [Pi.zero_apply, FiniteElement.echelonConstraintMatrix_mulVec] at hi
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at hi
      linarith
    · exact hangingNodalInterpolant_eval_free e hU_amb C_mat u_h j

end HangingNodeSpace

end AdaptiveNodalFE

/-! ### 2. Proposition 3.8 & Remark 3.9: Exact ReLU Emulation (`prop:emulation-1`) -/

section ReLUEmulation

/-- One-dimensional piecewise-linear hat function
`t ↦ relu(t + 1) - 2 * relu(t) + relu(t - 1)` supported on `[-1, 1]` with peak value `1` at `0`. -/
def reluHat1D (t : ℝ) : ℝ :=
  NeuralNetwork.relu (t + 1) - 2 * NeuralNetwork.relu t + NeuralNetwork.relu (t - 1)

lemma reluHat1D_def (t : ℝ) :
    reluHat1D t =
      NeuralNetwork.relu (t + 1) - 2 * NeuralNetwork.relu t + NeuralNetwork.relu (t - 1) := by rfl

/-- Closed-form identity `reluHat1D t = max (1 - |t|) 0`. -/
theorem reluHat1D_eq_max (t : ℝ) : reluHat1D t = max (1 - |t|) 0 := by
  rw [reluHat1D_def, NeuralNetwork.relu_def, NeuralNetwork.relu_def, NeuralNetwork.relu_def]
  rcases le_total t (-1) with ht1 | ht1
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_total t 0 with ht0 | ht0
    · rw [abs_of_nonpos ht0, max_eq_left (by linarith), max_eq_right ht0,
        max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rcases le_total t 1 with htpos | htpos
      · rw [abs_of_nonneg ht0, max_eq_left (by linarith), max_eq_left ht0,
          max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg ht0, max_eq_left (by linarith), max_eq_left ht0,
          max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- Peak value `reluHat1D 0 = 1` at the origin. -/
@[simp]
theorem reluHat1D_zero : reluHat1D 0 = 1 := by rw [reluHat1D_eq_max]; norm_num

/-- Nonnegativity `0 ≤ reluHat1D t` for all `t : ℝ`. -/
theorem reluHat1D_nonneg (t : ℝ) : 0 ≤ reluHat1D t := by
  rw [reluHat1D_eq_max]; exact le_max_right _ _

/-- Upper bound `reluHat1D t ≤ 1` for all `t : ℝ`. -/
theorem reluHat1D_le_one (t : ℝ) : reluHat1D t ≤ 1 := by
  rw [reluHat1D_eq_max]; exact max_le (by linarith [abs_nonneg t]) zero_le_one

/-- Support bound: `reluHat1D t = 0` whenever `1 ≤ |t|`. -/
theorem reluHat1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : reluHat1D t = 0 := by
  rw [reluHat1D_eq_max]; exact max_eq_right (by linarith)

private def coordSupDist {d : ℕ} (hd : 1 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k : Fin d ↦ |x.ofLp k - y.ofLp k|

private def offDiagPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

private def nodeCoordSep {d N : ℕ} (hd : 1 ≤ d)
    (nodes : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (offDiagPairs N).Nonempty then
    (offDiagPairs N).inf' h fun p ↦ coordSupDist hd (nodes p.1) (nodes p.2)
  else
    1

private lemma nodeCoordSep_pos {d N : ℕ} (hd : 1 ≤ d)
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (hnodes : Function.Injective nodes) :
    0 < nodeCoordSep hd nodes := by
  unfold nodeCoordSep
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hcoord : ∃ k : Fin d, (nodes p.1).ofLp k ≠ (nodes p.2).ofLp k := by
      by_contra h_all
      push Not at h_all
      exact hne (hnodes ((WithLp.ofLp_injective 2) (funext h_all)))
    rcases hcoord with ⟨k, hk⟩
    exact (abs_pos.mpr (sub_ne_zero.mpr hk)).trans_le
      (Finset.le_sup' (fun k : Fin d ↦ |(nodes p.1).ofLp k - (nodes p.2).ofLp k|)
        (Finset.mem_univ k))
  · exact zero_lt_one

private lemma exists_coord_ge_nodeCoordSep {d N : ℕ} (hd : 1 ≤ d)
    (nodes : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : i ≠ j) :
    ∃ k : Fin d, nodeCoordSep hd nodes ≤ |(nodes j).ofLp k - (nodes i).ofLp k| := by
  have hmem : (j, i) ∈ offDiagPairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
  have hne : (offDiagPairs N).Nonempty := ⟨(j, i), hmem⟩
  have hle : nodeCoordSep hd nodes ≤ coordSupDist hd (nodes j) (nodes i) := by
    unfold nodeCoordSep
    split_ifs
    exact Finset.inf'_le _ hmem
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun k : Fin d ↦ |(nodes j).ofLp k - (nodes i).ofLp k|)
  exact ⟨k, hle.trans_eq hk⟩

private def reluLayer1Equiv (d N : ℕ) : (Fin N × Fin d × Fin 3) ≃ Fin (3 * d * N) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)

private def reluLayer2Equiv (d N : ℕ) : (Fin N × Fin d) ≃ Fin (d * N) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)

private def reluShiftBias : Fin 3 → ℝ :=
  fun s ↦ if s = 0 then 1 else if s = 1 then 0 else -1

private def reluHatCoeff : Fin 3 → ℝ :=
  fun s ↦ if s = 0 then 1 else if s = 1 then -2 else 1

private def reluHiddenLayer1 {d N : ℕ} (hd : 1 ≤ d)
    (nodes : Fin N → EuclideanSpace ℝ (Fin d)) : AffineLayer d (3 * d * N) :=
  { weight := Matrix.of fun row col ↦
      if col = ((reluLayer1Equiv d N).symm row).2.1 then (nodeCoordSep hd nodes)⁻¹ else 0
    bias := fun row ↦
      -((nodeCoordSep hd nodes)⁻¹ *
          (nodes ((reluLayer1Equiv d N).symm row).1).ofLp
            ((reluLayer1Equiv d N).symm row).2.1) +
        reluShiftBias ((reluLayer1Equiv d N).symm row).2.2 }

private def reluHiddenLayer2 (d N : ℕ) : AffineLayer (3 * d * N) (d * N) :=
  { weight := Matrix.of fun row col ↦
      if ((reluLayer1Equiv d N).symm col).1 = ((reluLayer2Equiv d N).symm row).1 then
        if ((reluLayer1Equiv d N).symm col).2.1 = ((reluLayer2Equiv d N).symm row).2 then
          reluHatCoeff ((reluLayer1Equiv d N).symm col).2.2
        else 0
      else 0
    bias := 0 }

private def reluHiddenLayer3 (d N : ℕ) : AffineLayer (d * N) N :=
  { weight := Matrix.of fun i col ↦
      if ((reluLayer2Equiv d N).symm col).1 = i then 1 else 0
    bias := fun _ ↦ -((d : ℝ) - 1) }

/-- Explicit 3-hidden-layer affine chain `HiddenChain d N [3 * d * N, d * N, N]` generating
Kronecker-delta ReLU nodal features at `N` distinct mesh nodes in `ℝ^d`. -/
def reluNodalHiddenChain {d N : ℕ} (hd : 1 ≤ d)
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (_hnodes : Function.Injective nodes) :
    HiddenChain d N [3 * d * N, d * N, N] :=
  .cons (reluHiddenLayer1 hd nodes)
    (.cons (reluHiddenLayer2 d N) (.cons (reluHiddenLayer3 d N) .nil))

/-- Explicit 3-hidden-layer parameter bundle `HiddenParams d [3 * d * N, d * N, N]` generating
Kronecker-delta ReLU nodal features at `N` distinct mesh nodes in `ℝ^d`. -/
abbrev reluNodalHiddenParams {d N : ℕ} (hd : 1 ≤ d)
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (hnodes : Function.Injective nodes) :
    HiddenParams d [3 * d * N, d * N, N] :=
  ⟨N, reluNodalHiddenChain hd hnodes⟩

private lemma eval_reluHiddenLayer2_layer1 {d N : ℕ} (hd : 1 ≤ d)
    (nodes : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) (i : Fin N) (k : Fin d) :
    multidimAct NeuralNetwork.relu
        ((reluHiddenLayer2 d N).eval
          (multidimAct NeuralNetwork.relu ((reluHiddenLayer1 hd nodes).eval x)))
        (reluLayer2Equiv d N (i, k)) =
      reluHat1D ((nodeCoordSep hd nodes)⁻¹ * (x k - (nodes i).ofLp k)) := by
  let t : ℝ := (nodeCoordSep hd nodes)⁻¹ * (x k - (nodes i).ofLp k)
  let y₁ := multidimAct NeuralNetwork.relu ((reluHiddenLayer1 hd nodes).eval x)
  have h1 : ∀ s : Fin 3, y₁ (reluLayer1Equiv d N (i, k, s)) =
      NeuralNetwork.relu (t + reluShiftBias s) := by
    intro s
    change NeuralNetwork.relu (((reluHiddenLayer1 hd nodes).eval x)
      (reluLayer1Equiv d N (i, k, s))) = _
    rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    dsimp only [reluHiddenLayer1]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1
    dsimp only [t]
    ring
  change NeuralNetwork.relu (((reluHiddenLayer2 d N).eval y₁) (reluLayer2Equiv d N (i, k))) =
    reluHat1D t
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ← (reluLayer1Equiv d N).sum_comp]
  dsimp only [reluHiddenLayer2]
  simp only [Pi.zero_apply, add_zero, Matrix.of_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  have hcollapse : ∀ F : Fin N → Fin d → Fin 3 → ℝ,
      (∑ i' : Fin N, ∑ k' : Fin d, ∑ s : Fin 3,
        (if i' = i then if k' = k then reluHatCoeff s else 0 else 0) * F i' k' s) =
      reluHatCoeff 0 * F i k 0 + reluHatCoeff 1 * F i k 1 + reluHatCoeff 2 * F i k 2 := fun F ↦ by
    simp [Fin.sum_univ_three, add_assoc]
  rw [hcollapse, h1 0, h1 1, h1 2]
  dsimp only [reluHatCoeff, reluShiftBias]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have harg :
      1 * NeuralNetwork.relu (t + 1) + -2 * NeuralNetwork.relu (t + 0) +
          1 * NeuralNetwork.relu (t + -1) =
        reluHat1D t := by
    rw [add_zero, ← sub_eq_add_neg, reluHat1D_def]
    ring
  rw [harg]
  exact NeuralNetwork.relu_eq_self_of_nonneg (reluHat1D_nonneg t)

/-- Kronecker-delta nodal property of the `(3dN, dN, N)` ReLU hidden features: the `i`-th
last-layer feature evaluates at `nodes j` to `1` if `i = j` and `0` if `i ≠ j`. -/
theorem hiddenFeatures_reluNodalHiddenParams_at_node {d N : ℕ} (hd : 1 ≤ d)
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (hnodes : Function.Injective nodes)
    (i j : Fin N) :
    hiddenFeatures NeuralNetwork.relu (reluNodalHiddenParams hd hnodes).chain
        (nodes j).ofLp i =
      if i = j then 1 else 0 := by
  let z₂ := multidimAct NeuralNetwork.relu
    ((reluHiddenLayer2 d N).eval
      (multidimAct NeuralNetwork.relu ((reluHiddenLayer1 hd nodes).eval (nodes j).ofLp)))
  have hfeat :
      hiddenFeatures NeuralNetwork.relu (reluNodalHiddenParams hd hnodes).chain
        (nodes j).ofLp i =
      NeuralNetwork.relu
        ((∑ k : Fin d,
          reluHat1D ((nodeCoordSep hd nodes)⁻¹ * ((nodes j).ofLp k - (nodes i).ofLp k))) -
          ((d : ℝ) - 1)) := by
    dsimp only [reluNodalHiddenParams, reluNodalHiddenChain]
    rw [hiddenFeatures_cons, hiddenFeatures_cons, hiddenFeatures_cons, hiddenFeatures_nil,
      multidimAct_apply]
    change NeuralNetwork.relu (((reluHiddenLayer3 d N).eval z₂) i) = _
    rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ← (reluLayer2Equiv d N).sum_comp]
    dsimp only [reluHiddenLayer3]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, ite_mul, one_mul,
      zero_mul]
    congr 1
    have hcollapse2 :
        (∑ x : Fin N, ∑ k : Fin d, if x = i then z₂ (reluLayer2Equiv d N (x, k)) else 0) =
          ∑ k : Fin d, z₂ (reluLayer2Equiv d N (i, k)) := by simp
    have h2 : ∑ k : Fin d, z₂ (reluLayer2Equiv d N (i, k)) =
        ∑ k : Fin d,
          reluHat1D ((nodeCoordSep hd nodes)⁻¹ * ((nodes j).ofLp k - (nodes i).ofLp k)) :=
      Finset.sum_congr rfl fun k _ ↦ eval_reluHiddenLayer2_layer1 hd nodes (nodes j).ofLp i k
    rw [hcollapse2, h2]
    ring
  rw [hfeat]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, sub_self, mul_zero, reluHat1D_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_sub_cancel]
    exact NeuralNetwork.relu_eq_self_of_nonneg zero_le_one
  · simp only [hij, ↓reduceIte]
    obtain ⟨k₀, hk₀⟩ := exists_coord_ge_nodeCoordSep hd nodes hij
    have hη : 0 < nodeCoordSep hd nodes := nodeCoordSep_pos hd hnodes
    have habs : 1 ≤ |(nodeCoordSep hd nodes)⁻¹ * ((nodes j).ofLp k₀ - (nodes i).ofLp k₀)| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hη)]
      calc
        (1 : ℝ) = (nodeCoordSep hd nodes)⁻¹ * nodeCoordSep hd nodes :=
          (inv_mul_cancel₀ hη.ne').symm
        _ ≤ (nodeCoordSep hd nodes)⁻¹ * |(nodes j).ofLp k₀ - (nodes i).ofLp k₀| :=
          mul_le_mul_of_nonneg_left hk₀ (inv_nonneg.mpr hη.le)
    have hk₀_zero :
        reluHat1D ((nodeCoordSep hd nodes)⁻¹ * ((nodes j).ofLp k₀ - (nodes i).ofLp k₀)) = 0 :=
      reluHat1D_eq_zero_of_one_le_abs habs
    have hsum_le :
        (∑ k : Fin d,
          reluHat1D ((nodeCoordSep hd nodes)⁻¹ * ((nodes j).ofLp k - (nodes i).ofLp k))) ≤
          (d : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀_zero, zero_add]
      calc
        ∑ k ∈ Finset.univ.erase k₀,
            reluHat1D ((nodeCoordSep hd nodes)⁻¹ * ((nodes j).ofLp k - (nodes i).ofLp k))
          ≤ ∑ _k ∈ Finset.univ.erase k₀, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ reluHat1D_le_one _
        _ = ((Finset.univ.erase k₀).card : ℝ) := by simp
        _ = (d : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub hd, Nat.cast_one]
    exact NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)

/-- For any `d ≥ 1`, any `N` distinct mesh nodes in `ℝ^d`, and any adaptive nodal interpolant `π_h`
onto a real submodule `U_h ≤ U` (including non-conforming meshes with hanging nodes), `π_h` maps
`nnManifold d [3 * d * N, d * N, N] NeuralNetwork.relu` surjectively onto `U_h`. -/
theorem surjective_interp_relu {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    (hd : 1 ≤ d) {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (hnodes : Function.Injective nodes)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : IsAdaptiveNodalInterpolant nodes π_h U_h) :
    Function.Surjective
      (fun w : nnManifold d [3 * d * N, d * N, N] NeuralNetwork.relu ↦
        (⟨π_h w.1, hπ.map_mem w.1⟩ : U_h)) := by
  rintro ⟨u_h, hu_h⟩
  obtain ⟨_, _, hπ_surj⟩ := isAdaptiveNodalInterpolant_iff.mp hπ
  obtain ⟨y, hy⟩ := hπ_surj u_h hu_h
  let θ_ll : AffineLayer N 1 := ⟨Matrix.of fun _ i ↦ y i, 0⟩
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    evalHiddenLast NeuralNetwork.relu (reluNodalHiddenParams hd hnodes) θ_ll
  have hw_mem : w ∈ nnManifold d [3 * d * N, d * N, N] NeuralNetwork.relu :=
    mem_nnManifold_iff.mpr ⟨reluNodalHiddenParams hd hnodes, θ_ll, rfl⟩
  have hw_eval : ∀ j : Fin N, w (nodes j) = y j := by
    intro j
    change evalHiddenLast NeuralNetwork.relu (reluNodalHiddenParams hd hnodes) θ_ll (nodes j) = y j
    rw [evalHiddenLast_def, AffineLayer.eval_apply]
    dsimp only [θ_ll]
    simp [Matrix.mulVec, dotProduct, hiddenFeatures_reluNodalHiddenParams_at_node hd hnodes]
  exact ⟨⟨w, hw_mem⟩, Subtype.ext (hy w hw_eval)⟩

/-- Already the single fixed hidden-layer parameter bundle `reluNodalHiddenParams hd hnodes`
achieves `interpLastLayerSpace (reluNodalHiddenParams hd hnodes) NeuralNetwork.relu π_h = U_h` for
any real module `U` and adaptive nodal interpolant `π_h` onto `U_h`. -/
theorem interpLastLayerSpace_relu_eq_of_isAdaptiveNodalInterpolant
    {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    (hd : 1 ≤ d) {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (hnodes : Function.Injective nodes)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : IsAdaptiveNodalInterpolant nodes π_h U_h) :
    interpLastLayerSpace (reluNodalHiddenParams hd hnodes) NeuralNetwork.relu π_h = U_h := by
  obtain ⟨hπ_mem, _, hπ_surj⟩ := isAdaptiveNodalInterpolant_iff.mp hπ
  apply le_antisymm
  · exact interpLastLayerSpace_le (reluNodalHiddenParams hd hnodes) NeuralNetwork.relu hπ_mem
  · intro u_h hu_h
    rw [mem_interpLastLayerSpace_iff]
    obtain ⟨y, hy⟩ := hπ_surj u_h hu_h
    let θ_ll : AffineLayer N 1 := ⟨Matrix.of fun _ i ↦ y i, 0⟩
    refine ⟨evalHiddenLast NeuralNetwork.relu (reluNodalHiddenParams hd hnodes) θ_ll,
      mem_lastLayerSpace_iff.mpr ⟨θ_ll, rfl⟩, hy _ fun j ↦ ?_⟩
    rw [evalHiddenLast_def, AffineLayer.eval_apply]
    dsimp only [θ_ll]
    simp [Matrix.mulVec, dotProduct, hiddenFeatures_reluNodalHiddenParams_at_node hd hnodes]

/-- For any real module `U`, distinct mesh nodes in `ℝ^d` (`1 ≤ d`), and adaptive nodal interpolant
`π_h` onto `U_h`, the `[3 * d * N, d * N, N]` ReLU interpolated manifold coincides with `U_h`:
`interpManifold d [3 * d * N, d * N, N] NeuralNetwork.relu π_h = (U_h : Set U)`. -/
theorem interpManifold_relu_eq_of_isAdaptiveNodalInterpolant
    {U : Type*} [AddCommGroup U] [Module ℝ U] {d N : ℕ}
    (hd : 1 ≤ d) {nodes : Fin N → EuclideanSpace ℝ (Fin d)} (hnodes : Function.Injective nodes)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : IsAdaptiveNodalInterpolant nodes π_h U_h) :
    interpManifold d [3 * d * N, d * N, N] NeuralNetwork.relu π_h = (U_h : Set U) := by
  ext u_h
  rw [mem_interpManifold_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact hπ.map_mem w
  · intro hu_h
    obtain ⟨⟨w, hw⟩, hpi⟩ := surjective_interp_relu hd hnodes hπ ⟨u_h, hu_h⟩
    exact ⟨w, hw, congrArg Subtype.val hpi⟩

/-- Direct instantiation of exact `(3dN, dN, N)` ReLU emulation on non-conforming adaptive
Lagrangian finite element function spaces `hangingConstrainedSpace` with multi-point hanging-node
constraints. -/
theorem interpManifold_relu_eq_hangingConstrainedSpace {d N : ℕ} (hd : 1 ≤ d)
    {r k : Type*} [Fintype r] [Fintype k] [DecidableEq k]
    {nodes : Fin N → EuclideanSpace ℝ (Fin d)}
    {U_amb : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (e : r ⊕ k ≃ Fin N)
    (hU_amb : U_amb.IsUnisolvent (fun m : r ⊕ k ↦ pointEvalLinear (nodes (e m))))
    (C_mat : Matrix r k ℝ) :
    interpManifold d [3 * d * N, d * N, N] NeuralNetwork.relu
        (hangingNodalInterpolant e hU_amb C_mat) =
      (hangingConstrainedSpace e hU_amb C_mat : Set (EuclideanSpace ℝ (Fin d) → ℝ)) := by
  classical
  have hnodes_e : Function.Injective (fun m : r ⊕ k ↦ nodes (e m)) :=
    injective_of_isUnisolvent_pointEvalLinear hU_amb
  have hnodes : Function.Injective nodes := fun i j hij ↦ by
    apply e.symm.injective
    apply hnodes_e
    simpa using hij
  exact interpManifold_relu_eq_of_isAdaptiveNodalInterpolant hd hnodes
    (isAdaptiveNodalInterpolant_of_hangingConstraints e hU_amb C_mat).2

end ReLUEmulation

/-! ### 3. Definition 3.10: `δ`-Emulators (`sec:quasi_emulation`) -/

section DeltaEmulator

/-- A neural network architecture `(d, ws, ρ)` is a `δ`-emulator of a finite element subspace
`U_h ≤ U` under `π_h` if for every `w_h ∈ U_h` there exists `w ∈ nnManifold d ws ρ` such that
`‖π_h w - w_h‖ ≤ δ`. -/
def IsDeltaEmulator {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U]
    (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (U_h : Submodule ℝ U) (δ : ℝ) : Prop :=
  ∀ w_h ∈ U_h, ∃ w ∈ nnManifold d ws ρ, ‖π_h w - w_h‖ ≤ δ

lemma isDeltaEmulator_def {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U]
    (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ)
    (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) (U_h : Submodule ℝ U) (δ : ℝ) :
    IsDeltaEmulator d ws ρ π_h U_h δ =
      (∀ w_h ∈ U_h, ∃ w ∈ nnManifold d ws ρ, ‖π_h w - w_h‖ ≤ δ) := by rfl

@[simp]
lemma isDeltaEmulator_iff {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U]
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U} {δ : ℝ} :
    IsDeltaEmulator d ws ρ π_h U_h δ ↔
      ∀ w_h ∈ U_h, ∃ w ∈ nnManifold d ws ρ, ‖π_h w - w_h‖ ≤ δ := by rfl

/-- Monotonicity of `IsDeltaEmulator` in the tolerance `δ`. -/
theorem IsDeltaEmulator.mono {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U]
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U} {δ₁ δ₂ : ℝ}
    (h : IsDeltaEmulator d ws ρ π_h U_h δ₁) (hδ : δ₁ ≤ δ₂) :
    IsDeltaEmulator d ws ρ π_h U_h δ₂ := by
  rw [isDeltaEmulator_iff] at h ⊢
  intro w_h hw_h
  obtain ⟨w, hw, hnorm⟩ := h w_h hw_h
  exact ⟨w, hw, hnorm.trans hδ⟩

/-- Exact `[3 * d * N, d * N, N]` ReLU emulation of an adaptive nodal finite element space gives
`0`-emulation. -/
theorem isDeltaEmulator_zero_relu {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U]
    {d N : ℕ} (hd : 1 ≤ d) {nodes : Fin N → EuclideanSpace ℝ (Fin d)}
    (hnodes : Function.Injective nodes)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : IsAdaptiveNodalInterpolant nodes π_h U_h) :
    IsDeltaEmulator d [3 * d * N, d * N, N] NeuralNetwork.relu π_h U_h 0 := by
  rw [isDeltaEmulator_iff]
  intro w_h hw_h
  obtain ⟨⟨w, hw⟩, hpi⟩ := surjective_interp_relu hd hnodes hπ ⟨w_h, hw_h⟩
  refine ⟨w, hw, ?_⟩
  have heq : π_h w = w_h := congrArg Subtype.val hpi
  rw [heq, sub_self, norm_zero]

end DeltaEmulator

/-! ### 4. Example 3.11: Smooth `tanh` Bump Realizations and 1D Quasi-Emulation (`ex:tanh`) -/

section TanhQuasiEmulation

private lemma tendsto_sum_nhds {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {l : Filter α} {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Smooth 1D `tanh` bump realization
`f_m(x) = tanh(m * (tanh(m * x + m / 4) + tanh(-m * x + m / 4)))`. -/
def tanhBump (m : ℝ) (x : ℝ) : ℝ :=
  Real.tanh (m * (Real.tanh (m * x + m / 4) + Real.tanh (-m * x + m / 4)))

lemma tanhBump_def (m x : ℝ) :
    tanhBump m x =
      Real.tanh (m * (Real.tanh (m * x + m / 4) + Real.tanh (-m * x + m / 4))) := by rfl

/-- Hidden-layer affine chain `HiddenChain 1 1 [2, 1]` with weights `W₁ = [m, -m]ᵀ`,
`b₁ = [m / 4, m / 4]ᵀ`, `W₂ = [m, m]`, and `b₂ = [0]`. -/
def tanhBumpHiddenChain (m : ℝ) : HiddenChain 1 1 [2, 1] :=
  let L₁ : AffineLayer 1 2 :=
    { weight := Matrix.of fun i _ ↦ if i = 0 then m else -m
      bias := fun _ ↦ m / 4 }
  let L₂ : AffineLayer 2 1 :=
    { weight := Matrix.of fun _ _ ↦ m
      bias := 0 }
  .cons L₁ (.cons L₂ .nil)

/-- Hidden-layer parameters `HiddenParams 1 [2, 1]` realizing `tanhBump m`. -/
abbrev tanhBumpHiddenParams (m : ℝ) : HiddenParams 1 [2, 1] :=
  ⟨1, tanhBumpHiddenChain m⟩

/-- For every `m : ℝ`, `x ↦ tanhBump m (x 0)` belongs to `nnManifold 1 [2, 1] Real.tanh`. -/
theorem tanhBump_mem_nnManifold (m : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ tanhBump m (x.ofLp 0)) ∈
      nnManifold 1 [2, 1] Real.tanh := by
  rw [mem_nnManifold_iff]
  refine ⟨tanhBumpHiddenParams m, ⟨1, 0⟩, ?_⟩
  ext x
  rw [evalHiddenLast_def, tanhBump_def]
  simp only [tanhBumpHiddenParams, tanhBumpHiddenChain, hiddenFeatures_cons, hiddenFeatures_nil,
    multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.one_apply_eq,
    one_mul, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, Pi.zero_apply, add_zero]
  congr 1
  have ha : m * x.ofLp 0 + m / 4 = m * (1 / 4) + m * x.ofLp 0 := by ring
  have hb : -m * x.ofLp 0 + m / 4 = m * (1 / 4) - m * x.ofLp 0 := by ring
  rw [ha, hb]
  ring

/-- Even symmetry `f_m(-x) = f_m(x)` of `tanhBump`. -/
@[simp]
theorem tanhBump_neg (m x : ℝ) : tanhBump m (-x) = tanhBump m x := by
  rw [tanhBump_def, tanhBump_def]
  congr 1
  have h1 : m * (-x) + m / 4 = -m * x + m / 4 := by ring
  have h2 : -m * (-x) + m / 4 = m * x + m / 4 := by ring
  rw [h1, h2, add_comm (Real.tanh (-m * x + m / 4))]

/-- Strict upper bound `tanhBump m x < 1` for all `m, x : ℝ`. -/
theorem tanhBump_lt_one (m x : ℝ) : tanhBump m x < 1 := by
  rw [tanhBump_def]
  have hsub : 0 < 1 - Real.tanh (m * (Real.tanh (m * x + m / 4) + Real.tanh (-m * x + m / 4))) := by
    rw [Real.one_sub_tanh]
    exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
  linarith

/-- For `0 < m`, the peak value at `0` satisfies `0 < tanhBump m 0` and `tanhBump m 0 < 1`. -/
theorem tanhBump_zero_pos {m : ℝ} (hm : 0 < m) : 0 < tanhBump m 0 ∧ tanhBump m 0 < 1 := by
  refine ⟨?_, tanhBump_lt_one m 0⟩
  rw [tanhBump_def]
  simp only [mul_zero, zero_add]
  have hm4 : 0 < Real.tanh (m / 4) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono (by positivity)
  have harg : 0 < m * (Real.tanh (m / 4) + Real.tanh (m / 4)) := mul_pos hm (add_pos hm4 hm4)
  rw [← Real.tanh_zero]
  exact Real.tanh_strictMono harg

/-- For `0 < m`, `tanhBump m` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_tanhBump_Ici {m : ℝ} (hm : 0 < m) :
    StrictAntiOn (tanhBump m) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.tanh (m * x + m / 4) + Real.tanh (-m * x + m / 4)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hc : Continuous g :=
      (Real.continuous_tanh.comp ((continuous_const.mul continuous_id).add continuous_const)).add
        (Real.continuous_tanh.comp ((continuous_const.mul continuous_id).add continuous_const))
    exact hc.continuousOn
  have hg_anti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.tanh (m * y + m / 4))
        ((1 / Real.cosh (m * x + m / 4) ^ 2) * m) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ m * y + m / 4) m x := by
        simpa using ((hasDerivAt_id x).const_mul m).add_const (m / 4)
      exact (Real.hasDerivAt_tanh (m * x + m / 4)).comp x hlin
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.tanh (-m * y + m / 4))
        ((1 / Real.cosh (-m * x + m / 4) ^ 2) * (-m)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -m * y + m / 4) (-m) x := by
        simpa using ((hasDerivAt_id x).const_mul (-m)).add_const (m / 4)
      exact (Real.hasDerivAt_tanh (-m * x + m / 4)).comp x hlin
    have hg_deriv : HasDerivAt g
        ((1 / Real.cosh (m * x + m / 4) ^ 2) * m +
          (1 / Real.cosh (-m * x + m / 4) ^ 2) * (-m)) x := h1.add h2
    have hgd : deriv g x =
        m * (1 / Real.cosh (m * x + m / 4) ^ 2 - 1 / Real.cosh (-m * x + m / 4) ^ 2) := by
      rw [hg_deriv.deriv]; ring
    rw [hgd]
    let u := m * x + m / 4
    let v := -m * x + m / 4
    have hcosh_diff : Real.cosh u - Real.cosh v =
        (Real.exp u - Real.exp v) * (1 - Real.exp (-(u + v))) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have hexp_u : Real.exp u * Real.exp (-(u + v)) = Real.exp (-v) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_v : Real.exp v * Real.exp (-(u + v)) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (Real.exp u + Real.exp (-u)) / 2 - (Real.exp v + Real.exp (-v)) / 2
          = (Real.exp u - Real.exp (-v) - Real.exp v + Real.exp (-u)) / 2 := by ring
        _ = (Real.exp u - Real.exp u * Real.exp (-(u + v)) - Real.exp v +
              Real.exp v * Real.exp (-(u + v))) / 2 := by rw [hexp_u, hexp_v]
        _ = (Real.exp u - Real.exp v) * (1 - Real.exp (-(u + v))) / 2 := by ring
    have hv_lt_u : v < u := by change -m * x + m / 4 < m * x + m / 4; nlinarith
    have hexp1 : 0 < Real.exp u - Real.exp v := sub_pos.mpr (Real.exp_lt_exp.mpr hv_lt_u)
    have huv_neg : -(u + v) < 0 := by change -(m * x + m / 4 + (-m * x + m / 4)) < 0; linarith
    have hexp2 : 0 < 1 - Real.exp (-(u + v)) := by
      have hlt1 : Real.exp (-(u + v)) < 1 := by simpa using Real.exp_lt_exp.mpr huv_neg
      linarith
    have hcosh_lt : Real.cosh v < Real.cosh u := by
      have hpos : 0 < Real.cosh u - Real.cosh v := by rw [hcosh_diff]; positivity
      linarith
    have hcv_pos : 0 < Real.cosh v := Real.cosh_pos v
    have hsq_lt : Real.cosh v ^ 2 < Real.cosh u ^ 2 :=
      pow_lt_pow_left₀ hcosh_lt hcv_pos.le (by decide)
    have hinv_lt : 1 / Real.cosh u ^ 2 < 1 / Real.cosh v ^ 2 :=
      one_div_lt_one_div_of_lt (pow_pos hcv_pos 2) hsq_lt
    exact mul_neg_of_pos_of_neg hm (sub_neg.mpr hinv_lt)
  intro x hx y hy hxy
  rw [tanhBump_def, tanhBump_def]
  exact Real.tanh_strictMono (mul_lt_mul_of_pos_left (hg_anti hx hy hxy) hm)

/-- For `0 < m`, `tanhBump m` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_tanhBump_Iic {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (tanhBump m) (Set.Iic 0) := by
  intro x hx y hy hxy
  rw [← tanhBump_neg m x, ← tanhBump_neg m y]
  exact strictAntiOn_tanhBump_Ici hm (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)

/-- Inside `[-1 / 4, 1 / 4]`, `tanhBump m x → 1` as `m → ∞`. -/
theorem tendsto_tanhBump_of_abs_le_quarter {x : ℝ} (hx : |x| ≤ 1 / 4) :
    Filter.Tendsto (fun m : ℝ ↦ tanhBump m x) Filter.atTop (nhds 1) := by
  obtain ⟨hx_low, hx_high⟩ := abs_le.mp hx
  have htanh1_pos : 0 < Real.tanh 1 := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono zero_lt_one
  have hinner :
      Filter.Tendsto
        (fun m : ℝ ↦ m * (Real.tanh (m * x + m / 4) + Real.tanh (-m * x + m / 4)))
        Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (Filter.tendsto_id.atTop_mul_const htanh1_pos)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with m hm
    have hm_nonneg : 0 ≤ m := by linarith
    have ha_nonneg : 0 ≤ m * x + m / 4 := by
      have : m * x + m / 4 = m * (x + 1 / 4) := by ring
      rw [this]; exact mul_nonneg hm_nonneg (by linarith)
    have hb_nonneg : 0 ≤ -m * x + m / 4 := by
      have : -m * x + m / 4 = m * (-x + 1 / 4) := by ring
      rw [this]; exact mul_nonneg hm_nonneg (by linarith)
    rcases le_total 0 x with hx0 | hx0
    · have ht1 : Real.tanh 1 ≤ Real.tanh (m * x + m / 4) :=
        Real.tanh_strictMono.monotone (by nlinarith)
      have ht2 : 0 ≤ Real.tanh (-m * x + m / 4) := Real.tanh_nonneg hb_nonneg
      change id m * Real.tanh 1 ≤ _; simp only [id_eq]; nlinarith
    · have ht1 : 0 ≤ Real.tanh (m * x + m / 4) := Real.tanh_nonneg ha_nonneg
      have ht2 : Real.tanh 1 ≤ Real.tanh (-m * x + m / 4) :=
        Real.tanh_strictMono.monotone (by nlinarith)
      change id m * Real.tanh 1 ≤ _; simp only [id_eq]; nlinarith
  exact Real.tendsto_tanh_atTop.comp hinner

/-- Outside `[-1 / 4, 1 / 4]`, `tanhBump m x → 0` as `m → ∞`. -/
theorem tendsto_tanhBump_of_quarter_lt_abs {x : ℝ} (hx : 1 / 4 < |x|) :
    Filter.Tendsto (fun m : ℝ ↦ tanhBump m x) Filter.atTop (nhds 0) := by
  have heq_abs : ∀ m : ℝ, tanhBump m x = tanhBump m |x| := fun m ↦ by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_nonpos hx0, tanhBump_neg]
  simp_rw [heq_abs]
  let c : ℝ := |x| - 1 / 4
  have hc : 0 < c := sub_pos.mpr hx
  have hinner :
      Filter.Tendsto
        (fun m : ℝ ↦ m * (Real.tanh (m * |x| + m / 4) + Real.tanh (-m * |x| + m / 4)))
        Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun m : ℝ ↦ (2 / c ^ 2) * m⁻¹) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (2 / c ^ 2)
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with m hm
      have hneg_arg : -m * |x| + m / 4 = -(m * c) := by simp only [c]; ring
      rw [hneg_arg, Real.tanh_neg]
      have ht_le : Real.tanh (m * c) ≤ Real.tanh (m * |x| + m / 4) :=
        Real.tanh_strictMono.monotone (by simp only [c]; nlinarith)
      exact mul_nonneg hm (sub_nonneg.mpr ht_le)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
      have hneg_arg : -m * |x| + m / 4 = -(m * c) := by simp only [c]; ring
      rw [hneg_arg, Real.tanh_neg]
      have ht1 : Real.tanh (m * |x| + m / 4) ≤ 1 := by
        have hsub : 0 < 1 - Real.tanh (m * |x| + m / 4) := by
          rw [Real.one_sub_tanh]; exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
        linarith
      have hdiff_le :
          Real.tanh (m * |x| + m / 4) + -Real.tanh (m * c) ≤ 2 * Real.exp (-(2 * (m * c))) :=
        (by linarith : Real.tanh (m * |x| + m / 4) + -Real.tanh (m * c) ≤
          1 - Real.tanh (m * c)).trans (Real.one_sub_tanh_le (m * c))
      have hmc_pos : 0 < m * c := mul_pos hm hc
      have hexp_sq : (m * c) ^ 2 ≤ Real.exp (2 * (m * c)) := by
        have h1 : m * c ≤ Real.exp (m * c) := by linarith [Real.add_one_le_exp (m * c)]
        have h2 : Real.exp (m * c) * Real.exp (m * c) = Real.exp (2 * (m * c)) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
      have hexp_neg_le : Real.exp (-(2 * (m * c))) ≤ 1 / (m * c) ^ 2 := by
        rw [Real.exp_neg]; simpa [one_div] using inv_anti₀ (pow_pos hmc_pos 2) hexp_sq
      calc
        m * (Real.tanh (m * |x| + m / 4) + -Real.tanh (m * c))
          ≤ m * (2 * Real.exp (-(2 * (m * c)))) := mul_le_mul_of_nonneg_left hdiff_le hm.le
        _ ≤ m * (2 * (1 / (m * c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_neg_le zero_le_two) hm.le
        _ = (2 / c ^ 2) * m⁻¹ := by field_simp [hm.ne', hc.ne']
  have htanh0 : Filter.Tendsto Real.tanh (nhds 0) (nhds 0) := by
    simpa [Real.tanh_zero] using Real.continuous_tanh.tendsto 0
  exact htanh0.comp hinner

private def tanh1DEquiv (N : ℕ) : (Fin N × Fin 2) ≃ Fin (2 * N) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)

private def tanhNodalHiddenChain {N : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin 1)) (m : ℝ) :
    HiddenChain 1 N [2 * N, N] :=
  let s : ℝ := (2 * nodeCoordSep (le_refl 1) nodes)⁻¹
  let L₁ : AffineLayer 1 (2 * N) :=
    { weight := Matrix.of fun row _ ↦
        if ((tanh1DEquiv N).symm row).2 = 0 then m * s else -(m * s)
      bias := fun row ↦
        if ((tanh1DEquiv N).symm row).2 = 0 then
          -(m * s * (nodes ((tanh1DEquiv N).symm row).1).ofLp 0) + m / 4
        else
          m * s * (nodes ((tanh1DEquiv N).symm row).1).ofLp 0 + m / 4 }
  let L₂ : AffineLayer (2 * N) N :=
    { weight := Matrix.of fun i col ↦
        if ((tanh1DEquiv N).symm col).1 = i then m else 0
      bias := 0 }
  .cons L₁ (.cons L₂ .nil)

private abbrev tanhNodalHiddenParams {N : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin 1)) (m : ℝ) :
    HiddenParams 1 [2 * N, N] :=
  ⟨N, tanhNodalHiddenChain nodes m⟩

private lemma hiddenFeatures_tanhNodalHiddenParams {N : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin 1)) (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin N) :
    hiddenFeatures Real.tanh (tanhNodalHiddenParams nodes m).chain x.ofLp i =
      tanhBump m ((2 * nodeCoordSep (le_refl 1) nodes)⁻¹ * (x.ofLp 0 - (nodes i).ofLp 0)) := by
  simp only [tanhNodalHiddenParams, tanhNodalHiddenChain, hiddenFeatures_cons, hiddenFeatures_nil,
    multidimAct_apply, AffineLayer.eval_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_one]
  rw [← (tanh1DEquiv N).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hcollapse : ∀ G : Fin N → Fin 2 → ℝ,
      (∑ i' : Fin N, ∑ b : Fin 2, (if i' = i then m else 0) * G i' b) =
        m * (G i 0 + G i 1) := fun G ↦ by
    simp [ite_mul, zero_mul, Fin.sum_univ_two, mul_add]
  rw [hcollapse]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  rw [tanhBump_def]
  congr 1
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring

/-- For any real seminormed space `U`, any `N` distinct nodes in `ℝ¹`, any adaptive nodal
interpolant `π_h` onto `U_h`, and every tolerance `δ > 0`, the `[2 * N, N]` architecture with
`Real.tanh` activation is a `δ`-emulator of `U_h`. -/
theorem isDeltaEmulator_tanh_1d {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} {nodes : Fin N → EuclideanSpace ℝ (Fin 1)} (hnodes : Function.Injective nodes)
    {π_h : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hπ : IsAdaptiveNodalInterpolant nodes π_h U_h) {δ : ℝ} (hδ : 0 < δ) :
    IsDeltaEmulator 1 [2 * N, N] Real.tanh π_h U_h δ := by
  classical
  rw [isDeltaEmulator_iff]
  obtain ⟨_, hπ_eq, hπ_surj⟩ := isAdaptiveNodalInterpolant_iff.mp hπ
  intro w_h hw_h
  obtain ⟨y, hy⟩ := hπ_surj w_h hw_h
  let ind : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ := fun j x ↦ if x = nodes j then 1 else 0
  let φ : Fin N → U := fun j ↦ π_h (ind j)
  have heval_ind : ∀ (v : Fin N → ℝ) (k : Fin N),
      (∑ j : Fin N, v j • ind j) (nodes k) = v k := by
    intro v k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
    have hsum :
        ∑ j : Fin N, v j * (if nodes k = nodes j then (1 : ℝ) else 0) =
          ∑ j : Fin N, if j = k then v j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : nodes k ≠ nodes j := fun heq ↦ hjk (hnodes heq.symm)
        simp [hjk, hne]
    rw [hsum]; simp
  have hpi_decomp : ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      π_h f = ∑ j : Fin N, f (nodes j) • φ j := fun f ↦ by
    rw [hπ_eq f _ fun k ↦ (heval_ind (fun j ↦ f (nodes j)) k).symm, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul π_h (f (nodes j)) (ind j)
  have hw_decomp : w_h = ∑ j : Fin N, y j • φ j := by
    rw [← hy _ (heval_ind y), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul π_h (y j) (ind j)
  let θ_ll : AffineLayer N 1 := ⟨Matrix.of fun _ i ↦ y i, 0⟩
  let w_seq : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦
    evalHiddenLast Real.tanh (tanhNodalHiddenParams nodes m) θ_ll
  have hw_mem : ∀ m : ℝ, w_seq m ∈ nnManifold 1 [2 * N, N] Real.tanh :=
    fun m ↦ mem_nnManifold_iff.mpr ⟨tanhNodalHiddenParams nodes m, θ_ll, rfl⟩
  have hfeat_lim : ∀ i j : Fin N,
      Filter.Tendsto
        (fun m : ℝ ↦ hiddenFeatures Real.tanh (tanhNodalHiddenParams nodes m).chain
          (nodes j).ofLp i)
        Filter.atTop (nhds (if i = j then 1 else 0)) := by
    intro i j
    have hfn :
        (fun m : ℝ ↦ hiddenFeatures Real.tanh (tanhNodalHiddenParams nodes m).chain
          (nodes j).ofLp i) =
        fun m : ℝ ↦
          tanhBump m ((2 * nodeCoordSep (le_refl 1) nodes)⁻¹ *
            ((nodes j).ofLp 0 - (nodes i).ofLp 0)) :=
      funext fun m ↦ hiddenFeatures_tanhNodalHiddenParams nodes m (nodes j) i
    rw [hfn]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_self, mul_zero]
      exact tendsto_tanhBump_of_abs_le_quarter (by norm_num)
    · simp only [hij, ↓reduceIte]
      obtain ⟨k₀, hk₀⟩ := exists_coord_ge_nodeCoordSep (le_refl 1) nodes hij
      fin_cases k₀
      have hη : 0 < nodeCoordSep (le_refl 1) nodes := nodeCoordSep_pos (le_refl 1) hnodes
      have hgt :
          1 / 4 < |(2 * nodeCoordSep (le_refl 1) nodes)⁻¹ *
            ((nodes j).ofLp 0 - (nodes i).ofLp 0)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
        have hhalf :
            1 / 2 ≤ (2 * nodeCoordSep (le_refl 1) nodes)⁻¹ *
              |(nodes j).ofLp 0 - (nodes i).ofLp 0| := by
          calc
            (1 / 2 : ℝ) =
                (2 * nodeCoordSep (le_refl 1) nodes)⁻¹ * nodeCoordSep (le_refl 1) nodes := by
              field_simp [hη.ne']
            _ ≤ (2 * nodeCoordSep (le_refl 1) nodes)⁻¹ *
                |(nodes j).ofLp 0 - (nodes i).ofLp 0| :=
              mul_le_mul_of_nonneg_left hk₀ (inv_nonneg.mpr (by positivity))
        linarith
      exact tendsto_tanhBump_of_quarter_lt_abs hgt
  have hnode_lim : ∀ j : Fin N,
      Filter.Tendsto (fun m : ℝ ↦ w_seq m (nodes j) - y j) Filter.atTop (nhds 0) := by
    intro j
    have hw_eval : ∀ m : ℝ, w_seq m (nodes j) =
        ∑ i : Fin N, y i *
          hiddenFeatures Real.tanh (tanhNodalHiddenParams nodes m).chain (nodes j).ofLp i := by
      intro m
      change evalHiddenLast Real.tanh (tanhNodalHiddenParams nodes m) θ_ll (nodes j) = _
      rw [evalHiddenLast_def, AffineLayer.eval_apply]
      dsimp only [θ_ll]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hw_eval]
    have hsum_lim :
        Filter.Tendsto
          (fun m : ℝ ↦ ∑ i : Fin N, y i *
            hiddenFeatures Real.tanh (tanhNodalHiddenParams nodes m).chain (nodes j).ofLp i)
          Filter.atTop (nhds (y j)) := by
      have hyj : y j = ∑ i : Fin N, y i * (if i = j then (1 : ℝ) else 0) := by simp
      rw [hyj]
      exact tendsto_sum_nhds Finset.univ fun i _ ↦ (hfeat_lim i j).const_mul (y i)
    simpa [sub_self] using hsum_lim.sub (tendsto_const_nhds (x := y j))
  have hdiff_lim :
      Filter.Tendsto (fun m : ℝ ↦ ‖π_h (w_seq m) - w_h‖) Filter.atTop (nhds 0) := by
    have hvec_eq : ∀ m : ℝ, π_h (w_seq m) - w_h =
        ∑ j : Fin N, (w_seq m (nodes j) - y j) • φ j := fun m ↦ by
      rw [hpi_decomp (w_seq m), hw_decomp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    simp_rw [hvec_eq]
    have hvec_lim :
        Filter.Tendsto (fun m : ℝ ↦ ∑ j : Fin N, (w_seq m (nodes j) - y j) • φ j)
          Filter.atTop (nhds 0) := by
      have hzero_sum : (0 : U) = ∑ _j : Fin N, (0 : U) := by simp
      rw [hzero_sum]
      refine tendsto_sum_nhds Finset.univ fun j _ ↦ ?_
      simpa [zero_smul] using (hnode_lim j).smul_const (φ j)
    simpa [Function.comp_def, norm_zero] using (continuous_norm.tendsto (0 : U)).comp hvec_lim
  obtain ⟨m, hm⟩ := (hdiff_lim.eventually (Iio_mem_nhds hδ)).exists
  exact ⟨w_seq m, hw_mem m, hm.le⟩

end TanhQuasiEmulation

/-! ### 5. Cone-Scaling Density and Exact-Emulation Minimisers -/

section ConeDensitySeminormed

variable {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U]

/-- Whenever `closure (interpManifold d ws ρ π_h) = (U_h : Set U)`, the best-approximation
distance from any `u : U` to `interpManifold d ws ρ π_h` equals its distance to `U_h`. -/
theorem sInf_dist_interpManifold_eq_of_closure_eq {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hclos : closure (interpManifold d ws ρ π_h) = (U_h : Set U)) (u : U) :
    sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) =
      sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U)) := by
  let S := interpManifold d ws ρ π_h
  let g : U → ℝ := fun w_h ↦ ‖u - w_h‖
  rw [← hclos]
  have hcont : Continuous g := continuous_norm.comp (continuous_const.sub continuous_id)
  have hne : S.Nonempty := interpManifold_nonempty d ws ρ π_h
  have hbdd_clos : BddBelow (g '' closure S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · refine le_csInf (hne.closure.image g) ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    have hmem : g w_h ∈ closure (g '' S) :=
      image_closure_subset_closure_image hcont ⟨w_h, hw_h, rfl⟩
    have hlow : ∀ y ∈ g '' S, sInf (g '' S) ≤ y := fun y hy ↦
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ hy
    exact (mem_closure_iff_seq_limit.mp hmem).elim fun seq ⟨hseq, hlim⟩ ↦
      ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hlow _ (hseq n))
  · exact csInf_le_csInf hbdd_clos (hne.image g) (Set.image_mono subset_closure)

end ConeDensitySeminormed

section ConeDensityNormed

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Cone-scaling closure density: because `interpManifold d ws ρ π_h` is closed under scalar
multiplication (`smul_mem_interpManifold`), `δ`-emulation for any fixed `δ : ℝ` implies
`closure (interpManifold d ws ρ π_h) = (U_h : Set U)` whenever `U_h` is complete and `π_h` maps
into `U_h`. -/
theorem closure_interpManifold_eq_of_isDeltaEmulator {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U} [CompleteSpace U_h]
    {δ : ℝ} (hπ : ∀ f, π_h f ∈ U_h) (hδ : IsDeltaEmulator d ws ρ π_h U_h δ) :
    closure (interpManifold d ws ρ π_h) = (U_h : Set U) := by
  rw [isDeltaEmulator_iff] at hδ
  apply Set.Subset.antisymm (closure_interpManifold_subset hπ)
  intro w_h hw_h
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M : ℝ := max δ 0 + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_right δ 0) zero_lt_one
  let t : ℝ := M / ε
  have ht : 0 < t := div_pos hM hε
  obtain ⟨w, hw, hnorm⟩ := hδ (t • w_h) (U_h.smul_mem t hw_h)
  have hpi_mem : π_h w ∈ interpManifold d ws ρ π_h := mem_interpManifold_iff.mpr ⟨w, hw, rfl⟩
  refine ⟨t⁻¹ • π_h w, smul_mem_interpManifold t⁻¹ hpi_mem, ?_⟩
  have hdiff : w_h - t⁻¹ • π_h w = -(t⁻¹ • (π_h w - t • w_h)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_sub]
  rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have hlt_M : ‖π_h w - t • w_h‖ < M := by linarith [le_max_left δ 0]
  calc
    t⁻¹ * ‖π_h w - t • w_h‖ < t⁻¹ * M := mul_lt_mul_of_pos_left hlt_M (inv_pos.mpr ht)
    _ = ε := by simp only [t]; field_simp [hM.ne', hε.ne']

/-- Under `IsDeltaEmulator d ws ρ π_h U_h δ` on a complete subspace `U_h`, the best-approximation
infimum over `interpManifold d ws ρ π_h` equals the best-approximation infimum over `U_h`. -/
theorem sInf_dist_interpManifold_eq_of_isDeltaEmulator {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U} [CompleteSpace U_h]
    {δ : ℝ} (hπ : ∀ f, π_h f ∈ U_h) (hδ : IsDeltaEmulator d ws ρ π_h U_h δ) (u : U) :
    sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) =
      sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (U_h : Set U)) :=
  sInf_dist_interpManifold_eq_of_closure_eq
    (closure_interpManifold_eq_of_isDeltaEmulator hπ hδ) u

end ConeDensityNormed

section ConeDensityHilbert

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- When `closure (interpManifold d ws ρ π_h) = (U_h : Set U)`, `feinnInfLoss` equals the discrete
residual infimum over the full finite element space `U_h`. -/
theorem feinnInfLoss_eq_sInf_subspace_of_closure_eq (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U) [CompleteSpace V_h] {d : ℕ} {ws : List ℕ}
    {ρ : ℝ → ℝ} {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hclos : closure (interpManifold d ws ρ π_h) = (U_h : Set U)) :
    feinnInfLoss B ℓbar V_h d ws ρ π_h =
      sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' (U_h : Set U)) := by
  rw [feinnInfLoss_def, hclos]

/-- Exact-emulation global minimiser characterization: when
`interpManifold d ws ρ π_h = (U_h : Set U)` and `u_h ∈ U_h` is the unique residual minimiser on
`U_h`, global FEINN minimisers coincide strictly with those `u_N ∈ nnManifold d ws ρ` satisfying
`π_h u_N = u_h`. -/
theorem isFEINNMinimizer_iff_of_interpManifold_eq (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U) [CompleteSpace V_h] {d : ℕ} {ws : List ℕ}
    {ρ : ℝ → ℝ} {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U)) {u_h : U} (hu_h : u_h ∈ U_h)
    (hmin : ∀ w_h ∈ U_h, ‖rieszResidual B ℓbar V_h u_h‖ ≤ ‖rieszResidual B ℓbar V_h w_h‖)
    (huniq : ∀ w_h ∈ U_h, ‖rieszResidual B ℓbar V_h w_h‖ ≤ ‖rieszResidual B ℓbar V_h u_h‖ →
      w_h = u_h)
    {u_N : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFEINNMinimizer B ℓbar V_h d ws ρ π_h u_N ↔
      u_N ∈ nnManifold d ws ρ ∧ π_h u_N = u_h := by
  have hinf : feinnInfLoss B ℓbar V_h d ws ρ π_h = ‖rieszResidual B ℓbar V_h u_h‖ := by
    rw [feinnInfLoss_eq_sInf_interpManifold, hemul]
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨u_h, hu_h, rfl⟩
    · refine le_csInf ⟨‖rieszResidual B ℓbar V_h u_h‖, u_h, hu_h, rfl⟩ ?_
      rintro _ ⟨w_h, hw_h, rfl⟩
      exact hmin w_h hw_h
  rw [isFEINNMinimizer_iff, feinnLoss_def, hinf]
  constructor
  · rintro ⟨hu_N, hloss⟩
    have hpi_mem : π_h u_N ∈ U_h := by
      have h1 : π_h u_N ∈ interpManifold d ws ρ π_h := mem_interpManifold_iff.mpr ⟨u_N, hu_N, rfl⟩
      rwa [hemul] at h1
    exact ⟨hu_N, huniq (π_h u_N) hpi_mem hloss.le⟩
  · rintro ⟨hu_N, hpi⟩
    exact ⟨hu_N, by rw [hpi]⟩

/-- Under exact emulation (`interpManifold d ws ρ π_h = (U_h : Set U)`), any residual minimiser
`u_h ∈ U_h` is attained by at least one global FEINN minimiser `u_N ∈ nnManifold d ws ρ` with
`π_h u_N = u_h`. -/
theorem exists_feinnMinimizer_of_interpManifold_eq (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U) [CompleteSpace V_h] {d : ℕ} {ws : List ℕ}
    {ρ : ℝ → ℝ} {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {U_h : Submodule ℝ U}
    (hemul : interpManifold d ws ρ π_h = (U_h : Set U)) {u_h : U} (hu_h : u_h ∈ U_h)
    (hmin : ∀ w_h ∈ U_h, ‖rieszResidual B ℓbar V_h u_h‖ ≤ ‖rieszResidual B ℓbar V_h w_h‖) :
    ∃ u_N, IsFEINNMinimizer B ℓbar V_h d ws ρ π_h u_N ∧ π_h u_N = u_h := by
  have hmem : u_h ∈ interpManifold d ws ρ π_h := hemul.symm ▸ hu_h
  rcases mem_interpManifold_iff.mp hmem with ⟨u_N, hu_N, hpi⟩
  refine ⟨u_N, isFEINNMinimizer_iff.mpr ⟨hu_N, ?_⟩, hpi⟩
  apply le_antisymm
  · rw [feinnInfLoss_eq_sInf_interpManifold, hemul, feinnLoss_def, hpi]
    refine le_csInf ⟨‖rieszResidual B ℓbar V_h u_h‖, u_h, hu_h, rfl⟩ ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    exact hmin w_h hw_h
  · exact feinnInfLoss_le_feinnLoss B ℓbar V_h π_h hu_N

end ConeDensityHilbert

end Papers.arxiv_2403_14054
