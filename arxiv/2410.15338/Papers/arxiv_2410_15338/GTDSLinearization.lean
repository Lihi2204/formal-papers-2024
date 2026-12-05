module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v1), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Sym2
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2410_15338.BlockMatrixSpectrum
public import Papers.arxiv_2410_15338.GTDSDynamics

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Combinatorics.Graph.Eulerian
import PaperLib.Combinatorics.NowhereZeroFlow.Basic
import PaperLib.Combinatorics.NowhereZeroFlow.Reconfiguration
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Combinatorics.Graph.Simple

/-!
# Linearized GTDS Dynamics, MSF Dirac Decoupling, and Simplicial Existence Criteria

This module formalizes the odd-map Fréchet linearization, Master Stability Function (MSF) Dirac
projector decoupling (Appendix A), singular-mode `M(b_α)` reduction, the `K = 1` Eulerian graph
characterization, and the unweighted `K ≥ 2` simplicial impossibility theorem from Sections 5,
6.3, 7.1, 7.3, and Appendix A of Carletti–Giambagli–Muolo–Bianconi, *Global Topological Dirac
Synchronization* (`arXiv:2410.15338v1`), under standard Lean axioms.

## Main declarations

- Odd-map linearization and MSF Dirac decoupling: `gtdsHasFDerivAt_neg_of_odd`,
  `gtdsHasFDerivAt_smul_sign_of_odd`, `gtdsHasFDerivAt_liftMap_tensorVec`,
  `diracProjectorOne_mulVec_component_mem_range`, `diracProjectorTwo_mulVec_component_mem_range`,
  `gtdsProjectorOne`, `gtdsProjectorTwo`, `gtdsHarmonicProjector`, `gtdsJacobianOne`,
  `gtdsJacobianTwo`, `gtdsHasFDerivAt_gtdsRHS`, `gtdsProjectorOne_mul_coupledDiracOp`,
  `gtdsProjectorTwo_mul_coupledDiracOp`, `gtdsHarmonicProjector_mul_coupledDiracOp`,
  `gtdsLinearizedODE_decoupling_iff`.
- Singular-mode MSF projection and simplicial existence/impossibility: `gtdsModeProj`,
  `gtdsSingularMode_linearizedODE`, `gtdsSingularMode_charpoly_eq_map_eval_sq`,
  `simpleGraph1ComplexBoundary`, `simpleGraph1ComplexBoundary_transpose_mulVec_one`,
  `simpleGraph1Complex_exists_sign_ker_iff_even_degree`,
  `simpleGraph1Complex_exists_gtdsSignVec_iff_even_degree`,
  `unweightedSimplicial_transpose_boundary_one_mulVec_ne_zero`,
  `unweightedSimplicial_diracOp_spinorVec_ne_zero`, `unweightedSimplicial_not_exists_gtds`.

## Source correspondence

- Section 5 (`arXiv:2410.15338v1`): componentwise range characterization of `P_{[1]} X` and
  `P_{[2]} X` (`diracProjectorOne_mulVec_component_mem_range`,
  `diracProjectorTwo_mulVec_component_mem_range`).
- Section 6.3 and Appendix A (`arXiv:2410.15338v1`): odd-map Fréchet derivative at GTDS states
  (`gtdsHasFDerivAt_gtdsRHS`) and three-way Dirac projector decoupling of the linearized MSF
  dynamics (`gtdsLinearizedODE_decoupling_iff`).
- Sections 7.1 and 7.3 (`arXiv:2410.15338v1`): singular-vector projection onto `M(b_α)`
  (`gtdsSingularMode_linearizedODE`, `gtdsSingularMode_charpoly_eq_map_eval_sq`), `1`-simplicial
  Eulerian degree criterion on `SimpleGraph`
  (`simpleGraph1Complex_exists_sign_ker_iff_even_degree`,
  `simpleGraph1Complex_exists_gtdsSignVec_iff_even_degree`), and unweighted `K ≥ 2` impossibility
  on `AbstractSimplicialComplex` (`unweightedSimplicial_transpose_boundary_one_mulVec_ne_zero`,
  `unweightedSimplicial_diracOp_spinorVec_ne_zero`, `unweightedSimplicial_not_exists_gtds`).
-/

public section

noncomputable section

open Matrix Polynomial

open scoped Kronecker

namespace Papers.arxiv_2410_15338

private theorem hasDerivAt_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {Y : ℝ → n → ℝ} {Z : n → ℝ} {t : ℝ} (hY : HasDerivAt Y Z t) :
    HasDerivAt (fun s ↦ M *ᵥ Y s) (M *ᵥ Z) t := by
  rw [hasDerivAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply] using
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.const_mul (M i j) ((hasDerivAt_pi.mp hY) j)

/-! ### 1. Odd-map linearization and MSF Dirac decoupling -/

section LinearizationAndDecoupling

variable {V₀ V₁ V₂ D : Type*}

/-- Odd-map Jacobian invariance: if `g` is odd and has Fréchet derivative `J` at `x`, then `g`
has the same Fréchet derivative `J` at `-x`. -/
theorem gtdsHasFDerivAt_neg_of_odd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Function.Odd g) {J : E →L[ℝ] F} {x : E} (hJ : HasFDerivAt g J x) :
    HasFDerivAt g J (-x) := by
  have hcomp : HasFDerivAt (fun y : E ↦ g (-y)) (J.comp (-ContinuousLinearMap.id ℝ E)) (-x) :=
    HasFDerivAt.comp (-x) (by simpa using hJ) (-ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hfn : -(fun y : E ↦ g (-y)) = g := by ext y; simp [hg y]
  have hclm : -(J.comp (-ContinuousLinearMap.id ℝ E)) = J := by ext y; simp
  simpa only [hfn, hclm] using hcomp.neg

/-- Sign-scaled odd-map Jacobian invariance: for `c ∈ {1, -1}` and odd `g`, `HasFDerivAt g J x`
implies `HasFDerivAt g J (c • x)`. -/
theorem gtdsHasFDerivAt_smul_sign_of_odd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Function.Odd g) {J : E →L[ℝ] F} {x : E}
    (hJ : HasFDerivAt g J x) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    HasFDerivAt g J (c • x) := by
  rcases hc with rfl | rfl <;> [simpa using hJ; simpa using gtdsHasFDerivAt_neg_of_odd hg hJ]

/-- Fréchet derivative of `gtdsLiftMap g` at `gtdsTensorVec u s` when `g` is odd and `u` takes
values in `{1, -1}`. -/
theorem gtdsHasFDerivAt_liftMap_tensorVec {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
    {g : (D → ℝ) → (D → ℝ)} (hg : Function.Odd g)
    {Jg : Matrix D D ℝ} {s : D → ℝ}
    (hJg : HasFDerivAt g Jg.mulVecLin.toContinuousLinearMap s)
    {u : ι → ℝ} (hu : ∀ c, u c = 1 ∨ u c = -1) :
    HasFDerivAt (gtdsLiftMap g)
      (((1 : Matrix ι ι ℝ) ⊗ₖ Jg).mulVecLin.toContinuousLinearMap) (gtdsTensorVec u s) := by
  rw [hasFDerivAt_pi']; rintro ⟨c, a⟩
  let Sc : (ι × D → ℝ) →L[ℝ] (D → ℝ) :=
    ContinuousLinearMap.pi fun b : D ↦ ContinuousLinearMap.proj (R := ℝ) (c, b)
  let pa : (D → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) a
  have hSc : Sc (gtdsTensorVec u s) = u c • s := by ext b; simp [Sc, gtdsTensorVec_apply]
  have hgSc := gtdsHasFDerivAt_smul_sign_of_odd hg hJg (hu c); rw [← hSc] at hgSc
  have hfn : (fun X : ι × D → ℝ ↦ pa (g (Sc X))) = fun X ↦ gtdsLiftMap g X (c, a) := by
    ext X; simp [pa, Sc, gtdsLiftMap_apply]
  have h2 : HasFDerivAt (fun X : ι × D → ℝ ↦ gtdsLiftMap g X (c, a))
      (pa.comp (Jg.mulVecLin.toContinuousLinearMap.comp Sc)) (gtdsTensorVec u s) := by
    rw [← hfn]
    exact pa.hasFDerivAt.comp (gtdsTensorVec u s) (hgSc.comp (gtdsTensorVec u s) Sc.hasFDerivAt)
  have hclm : (ContinuousLinearMap.proj (R := ℝ) (c, a)).comp
      (((1 : Matrix ι ι ℝ) ⊗ₖ Jg).mulVecLin.toContinuousLinearMap) =
      pa.comp (Jg.mulVecLin.toContinuousLinearMap.comp Sc) := by
    ext δX; simp [pa, Sc, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  rwa [hclm]

/-- Componentwise image characterization of `P_{[1]} X`: its `0`-cell part lies in `range B₁`,
its `1`-cell part lies in `range B₁ᵀ`, and its `2`-cell part vanishes. -/
theorem diracProjectorOne_mulVec_component_mem_range [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (X : SpinorIdx V₀ V₁ V₂ → ℝ) :
    (fun i ↦ (diracProjectorOne (V₂ := V₂) B₁ *ᵥ X) (Sum.inl i)) ∈ LinearMap.range B₁.mulVecLin ∧
      (fun e ↦ (diracProjectorOne (V₂ := V₂) B₁ *ᵥ X) (Sum.inr (Sum.inl e))) ∈
        LinearMap.range B₁ᵀ.mulVecLin ∧
      ∀ r : V₂, (diracProjectorOne (V₂ := V₂) B₁ *ᵥ X) (Sum.inr (Sum.inr r)) = 0 := by
  obtain ⟨Y, hY⟩ := mul_pinv_mulVec_mem_range (diracOne (V₂ := V₂) B₁) X
  change diracOne (V₂ := V₂) B₁ *ᵥ Y = diracProjectorOne (V₂ := V₂) B₁ *ᵥ X at hY
  rw [eq_spinorVec Y, diracOne_def, spinorFromBlocks_mulVec] at hY
  simp only [Matrix.zero_mulVec, zero_add, add_zero] at hY
  exact ⟨⟨_, funext fun i ↦ congrFun hY (Sum.inl i)⟩,
    ⟨_, funext fun e ↦ congrFun hY (Sum.inr (Sum.inl e))⟩,
    fun r ↦ (congrFun hY (Sum.inr (Sum.inr r))).symm⟩

/-- Componentwise image characterization of `P_{[2]} X`: its `0`-cell part vanishes, its `1`-cell
part lies in `range B₂`, and its `2`-cell part lies in `range B₂ᵀ`. -/
theorem diracProjectorTwo_mulVec_component_mem_range [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₂ : Matrix V₁ V₂ ℝ) (X : SpinorIdx V₀ V₁ V₂ → ℝ) :
    (∀ i : V₀, (diracProjectorTwo (V₀ := V₀) B₂ *ᵥ X) (Sum.inl i) = 0) ∧
      (fun e ↦ (diracProjectorTwo (V₀ := V₀) B₂ *ᵥ X) (Sum.inr (Sum.inl e))) ∈
        LinearMap.range B₂.mulVecLin ∧
      (fun r ↦ (diracProjectorTwo (V₀ := V₀) B₂ *ᵥ X) (Sum.inr (Sum.inr r))) ∈
        LinearMap.range B₂ᵀ.mulVecLin := by
  obtain ⟨Y, hY⟩ := mul_pinv_mulVec_mem_range (diracTwo (V₀ := V₀) B₂) X
  change diracTwo (V₀ := V₀) B₂ *ᵥ Y = diracProjectorTwo (V₀ := V₀) B₂ *ᵥ X at hY
  rw [eq_spinorVec Y, diracTwo_def, spinorFromBlocks_mulVec] at hY
  simp only [Matrix.zero_mulVec, zero_add, add_zero] at hY
  exact ⟨fun i ↦ (congrFun hY (Sum.inl i)).symm,
    ⟨_, funext fun e ↦ congrFun hY (Sum.inr (Sum.inl e))⟩,
    ⟨_, funext fun r ↦ congrFun hY (Sum.inr (Sum.inr r))⟩⟩

/-- Lifted first Dirac projector `Π_{[1]} = P_{[1]} ⊗ I_d`. -/
def gtdsProjectorOne [Fintype V₀] [Fintype V₁] [Fintype V₂] [DecidableEq D]
    (B₁ : Matrix V₀ V₁ ℝ) : Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  diracProjectorOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)
/-- Definitional equation for `gtdsProjectorOne`. -/
theorem gtdsProjectorOne_def [Fintype V₀] [Fintype V₁] [Fintype V₂] [DecidableEq D]
    (B₁ : Matrix V₀ V₁ ℝ) : gtdsProjectorOne (V₂ := V₂) (D := D) B₁ =
      diracProjectorOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ) := by rfl
@[simp, grind =] theorem gtdsProjectorOne_apply [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq D] (B₁ : Matrix V₀ V₁ ℝ) (p q : SpinorIdx V₀ V₁ V₂ × D) :
    gtdsProjectorOne (V₂ := V₂) (D := D) B₁ p q =
      diracProjectorOne (V₂ := V₂) B₁ p.1 q.1 * (1 : Matrix D D ℝ) p.2 q.2 := by rfl

/-- Lifted second Dirac projector `Π_{[2]} = P_{[2]} ⊗ I_d`. -/
def gtdsProjectorTwo [Fintype V₀] [Fintype V₁] [Fintype V₂] [DecidableEq D]
    (B₂ : Matrix V₁ V₂ ℝ) : Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  diracProjectorTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)
/-- Definitional equation for `gtdsProjectorTwo`. -/
theorem gtdsProjectorTwo_def [Fintype V₀] [Fintype V₁] [Fintype V₂] [DecidableEq D]
    (B₂ : Matrix V₁ V₂ ℝ) : gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ =
      diracProjectorTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ) := by rfl
@[simp, grind =] theorem gtdsProjectorTwo_apply [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq D] (B₂ : Matrix V₁ V₂ ℝ) (p q : SpinorIdx V₀ V₁ V₂ × D) :
    gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ p q =
      diracProjectorTwo (V₀ := V₀) B₂ p.1 q.1 * (1 : Matrix D D ℝ) p.2 q.2 := by rfl

/-- Lifted harmonic projector `Π_{harm} = P_{harm} ⊗ I_d`. -/
def gtdsHarmonicProjector [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  harmonicProjector B₁ B₂ ⊗ₖ (1 : Matrix D D ℝ)
/-- Definitional equation for `gtdsHarmonicProjector`. -/
theorem gtdsHarmonicProjector_def [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) : gtdsHarmonicProjector (D := D) B₁ B₂ =
      harmonicProjector B₁ B₂ ⊗ₖ (1 : Matrix D D ℝ) := by rfl
@[simp, grind =] theorem gtdsHarmonicProjector_apply [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) (p q : SpinorIdx V₀ V₁ V₂ × D) :
    gtdsHarmonicProjector (D := D) B₁ B₂ p q =
      harmonicProjector B₁ B₂ p.1 q.1 * (1 : Matrix D D ℝ) p.2 q.2 := by rfl

/-- Truncated `[1]`-sector block Jacobian `diag(I_{N₀} ⊗ J, I_{N₁} ⊗ J, 0)`. -/
def gtdsJacobianOne [DecidableEq V₀] [DecidableEq V₁] (J : Matrix D D ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  spinorFromBlocks (1 : Matrix V₀ V₀ ℝ) 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 0 ⊗ₖ J
/-- Definitional equation for `gtdsJacobianOne`. -/
theorem gtdsJacobianOne_def [DecidableEq V₀] [DecidableEq V₁] (J : Matrix D D ℝ) :
    gtdsJacobianOne (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) J = spinorFromBlocks
      (1 : Matrix V₀ V₀ ℝ) 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 0 ⊗ₖ J := by rfl
@[simp, grind =] theorem gtdsJacobianOne_apply₀₀ [DecidableEq V₀] [DecidableEq V₁]
    (J : Matrix D D ℝ) (i j : V₀) (a b : D) :
    gtdsJacobianOne (V₁ := V₁) (V₂ := V₂) J (Sum.inl i, a) (Sum.inl j, b) =
      ((1 : Matrix V₀ V₀ ℝ) ⊗ₖ J) (i, a) (j, b) := by simp [gtdsJacobianOne_def]
@[simp, grind =] theorem gtdsJacobianOne_apply₁₁ [DecidableEq V₀] [DecidableEq V₁]
    (J : Matrix D D ℝ) (i j : V₁) (a b : D) : gtdsJacobianOne (V₀ := V₀) (V₂ := V₂) J
      (Sum.inr (Sum.inl i), a) (Sum.inr (Sum.inl j), b) =
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ J) (i, a) (j, b) := by simp [gtdsJacobianOne_def]
@[simp, grind =] theorem gtdsJacobianOne_apply₂₂ [DecidableEq V₀] [DecidableEq V₁]
    (J : Matrix D D ℝ) (i j : V₂) (a b : D) : gtdsJacobianOne (V₀ := V₀) (V₁ := V₁) J
      (Sum.inr (Sum.inr i), a) (Sum.inr (Sum.inr j), b) = 0 := by simp [gtdsJacobianOne_def]

/-- Truncated `[2]`-sector block Jacobian `diag(0, I_{N₁} ⊗ J, I_{N₂} ⊗ J)`. -/
def gtdsJacobianTwo [DecidableEq V₁] [DecidableEq V₂] (J : Matrix D D ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  spinorFromBlocks 0 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 (1 : Matrix V₂ V₂ ℝ) ⊗ₖ J
/-- Definitional equation for `gtdsJacobianTwo`. -/
theorem gtdsJacobianTwo_def [DecidableEq V₁] [DecidableEq V₂] (J : Matrix D D ℝ) :
    gtdsJacobianTwo (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) J = spinorFromBlocks 0 0 0 0
      (1 : Matrix V₁ V₁ ℝ) 0 0 0 (1 : Matrix V₂ V₂ ℝ) ⊗ₖ J := by rfl
@[simp, grind =] theorem gtdsJacobianTwo_apply₀₀ [DecidableEq V₁] [DecidableEq V₂]
    (J : Matrix D D ℝ) (i j : V₀) (a b : D) : gtdsJacobianTwo (V₁ := V₁) (V₂ := V₂) J
      (Sum.inl i, a) (Sum.inl j, b) = 0 := by simp [gtdsJacobianTwo_def]
@[simp, grind =] theorem gtdsJacobianTwo_apply₁₁ [DecidableEq V₁] [DecidableEq V₂]
    (J : Matrix D D ℝ) (i j : V₁) (a b : D) : gtdsJacobianTwo (V₀ := V₀) (V₂ := V₂) J
      (Sum.inr (Sum.inl i), a) (Sum.inr (Sum.inl j), b) =
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ J) (i, a) (j, b) := by simp [gtdsJacobianTwo_def]
@[simp, grind =] theorem gtdsJacobianTwo_apply₂₂ [DecidableEq V₁] [DecidableEq V₂]
    (J : Matrix D D ℝ) (i j : V₂) (a b : D) : gtdsJacobianTwo (V₀ := V₀) (V₁ := V₁) J
      (Sum.inr (Sum.inr i), a) (Sum.inr (Sum.inr j), b) =
      ((1 : Matrix V₂ V₂ ℝ) ⊗ₖ J) (i, a) (j, b) := by simp [gtdsJacobianTwo_def]

/-- Partition of unity `Π_{[1]} + Π_{[2]} + Π_{harm} = 1`. -/
theorem gtdsProjector_sum_eq_one [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    gtdsProjectorOne (V₂ := V₂) (D := D) B₁ +
        gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ +
        gtdsHarmonicProjector (D := D) B₁ B₂ = 1 := by
  have hsum : diracProjectorOne (V₂ := V₂) B₁ + diracProjectorTwo (V₀ := V₀) B₂ +
      harmonicProjector B₁ B₂ = 1 := by rw [harmonicProjector_def]; abel
  rw [gtdsProjectorOne_def, gtdsProjectorTwo_def, gtdsHarmonicProjector_def,
    ← Matrix.add_kronecker, ← Matrix.add_kronecker, hsum, Matrix.one_kronecker_one]

section FiniteDecoupling

variable [Fintype V₀] [Fintype V₁] [Fintype V₂]
  [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [Fintype D] [DecidableEq D]

private abbrev spinorId : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ := 1

/-- Fréchet derivative `[I ⊗ J_f - 𝒟 (I ⊗ J_h)]` of `gtdsRHS` at a GTDS state
`Φ = \hat{U} ⊗ s`. -/
theorem gtdsHasFDerivAt_gtdsRHS (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    {f h : (D → ℝ) → (D → ℝ)} (hf : Function.Odd f) (hh : Function.Odd h)
    {Jf Jh : Matrix D D ℝ} {s : D → ℝ}
    (hJf : HasFDerivAt f Jf.mulVecLin.toContinuousLinearMap s)
    (hJh : HasFDerivAt h Jh.mulVecLin.toContinuousLinearMap s)
    {u₀ : V₀ → ℝ} {u₁ : V₁ → ℝ} {u₂ : V₂ → ℝ} (hu : IsGTDSSignVec u₀ u₁ u₂) :
    HasFDerivAt (gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h)
      (((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ Jf -
          coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *
            ((1 : Matrix (SpinorIdx V₀ V₁ V₂)
              (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ Jh)).mulVecLin.toContinuousLinearMap)
      (gtdsTensorVec (spinorVec u₀ u₁ u₂) s) := by
  let Φ := gtdsTensorVec (spinorVec u₀ u₁ u₂) s
  let Dcop := coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂
  have hF := gtdsHasFDerivAt_liftMap_tensorVec hf hJf hu.spinorVec_sign
  have hDH := Dcop.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp Φ
    (gtdsHasFDerivAt_liftMap_tensorVec hh hJh hu.spinorVec_sign)
  have hfn : (fun X ↦ gtdsLiftMap f X - Dcop *ᵥ gtdsLiftMap h X) =
      gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h := by ext X p; rw [gtdsRHS_apply]; rfl
  have hclm : (spinorId ⊗ₖ Jf).mulVecLin.toContinuousLinearMap -
      Dcop.mulVecLin.toContinuousLinearMap.comp (spinorId ⊗ₖ Jh).mulVecLin.toContinuousLinearMap =
      (spinorId ⊗ₖ Jf - Dcop * (spinorId ⊗ₖ Jh)).mulVecLin.toContinuousLinearMap := by
    ext δX p; change ((spinorId ⊗ₖ Jf) *ᵥ δX) p - (Dcop *ᵥ ((spinorId ⊗ₖ Jh) *ᵥ δX)) p =
      ((spinorId ⊗ₖ Jf - Dcop * (spinorId ⊗ₖ Jh)) *ᵥ δX) p
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]; rfl
  have hsub := hF.fun_sub hDH
  change HasFDerivAt (fun X ↦ gtdsLiftMap f X - Dcop *ᵥ gtdsLiftMap h X)
    ((spinorId ⊗ₖ Jf).mulVecLin.toContinuousLinearMap - Dcop.mulVecLin.toContinuousLinearMap.comp
      (spinorId ⊗ₖ Jh).mulVecLin.toContinuousLinearMap) Φ at hsub
  rwa [hfn, hclm] at hsub

private theorem diagSpinor_kronecker_one_comm
    (A₀ : Matrix V₀ V₀ ℝ) (A₁ : Matrix V₁ V₁ ℝ) (A₂ : Matrix V₂ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    (spinorFromBlocks A₀ 0 0 0 A₁ 0 0 0 A₂ ⊗ₖ (1 : Matrix D D ℝ)) *
        gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ = gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ *
        (spinorFromBlocks A₀ 0 0 0 A₁ 0 0 0 A₂ ⊗ₖ (1 : Matrix D D ℝ)) ∧
    (spinorFromBlocks A₀ 0 0 0 A₁ 0 0 0 A₂ ⊗ₖ (1 : Matrix D D ℝ)) *
        gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ = gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ *
        (spinorFromBlocks A₀ 0 0 0 A₁ 0 0 0 A₂ ⊗ₖ (1 : Matrix D D ℝ)) :=
  ⟨by rw [gammaMatrixOne_def, Matrix.mul_add, Matrix.add_mul]
      simp only [← Matrix.mul_kronecker_mul, spinorFromBlocks_mul]; simp,
   by rw [gammaMatrixTwo_def, Matrix.mul_add, Matrix.add_mul]
      simp only [← Matrix.mul_kronecker_mul, spinorFromBlocks_mul]; simp⟩

/-- Appendix A intertwining `Π_{[1]} 𝒟 = γ_{[1]} (D_{[1]} ⊗ I_d)` when `B₁ * B₂ = 0`. -/
theorem gtdsProjectorOne_mul_coupledDiracOp
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    gtdsProjectorOne (V₂ := V₂) (D := D) B₁ * coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ =
      gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ * (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) := by
  have hc := diagSpinor_kronecker_one_comm (hodgeLaplacian₀ B₁ * (hodgeLaplacian₀ B₁).pinv)
    (hodgeLaplacian₁Down B₁ * (hodgeLaplacian₁Down B₁).pinv) (0 : Matrix V₂ V₂ ℝ) γ₀₁ γ₁₁ γ₁₂ γ₂₂
  rw [← diracProjectorOne_eq_block, ← gtdsProjectorOne_def] at hc
  rw [coupledDiracOp_def, Matrix.mul_add, ← Matrix.mul_assoc, hc.1, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (gammaMatrixTwo _ _), hc.2, Matrix.mul_assoc, gtdsProjectorOne_def,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, diracProjectorOne_mul_diracOne,
    diracProjectorOne_mul_diracTwo hcomp]; simp

/-- Appendix A intertwining `𝒟 Π_{[1]} = γ_{[1]} (D_{[1]} ⊗ I_d)` when `B₁ * B₂ = 0`. -/
theorem coupledDiracOp_mul_gtdsProjectorOne
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * gtdsProjectorOne (V₂ := V₂) (D := D) B₁ =
      gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ * (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) := by
  rw [coupledDiracOp_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    gtdsProjectorOne_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    diracOne_mul_diracProjectorOne, diracTwo_mul_diracProjectorOne hcomp]; simp

/-- Appendix A intertwining `Π_{[2]} 𝒟 = γ_{[2]} (D_{[2]} ⊗ I_d)` when `B₁ * B₂ = 0`. -/
theorem gtdsProjectorTwo_mul_coupledDiracOp
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ * coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ =
      gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ * (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) := by
  have hc := diagSpinor_kronecker_one_comm (0 : Matrix V₀ V₀ ℝ)
    (hodgeLaplacian₁Up B₂ * (hodgeLaplacian₁Up B₂).pinv)
    (hodgeLaplacian₂ B₂ * (hodgeLaplacian₂ B₂).pinv) γ₀₁ γ₁₁ γ₁₂ γ₂₂
  rw [← diracProjectorTwo_eq_block, ← gtdsProjectorTwo_def] at hc
  rw [coupledDiracOp_def, Matrix.mul_add, ← Matrix.mul_assoc, hc.1, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (gammaMatrixTwo _ _), hc.2, Matrix.mul_assoc, gtdsProjectorTwo_def,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, diracProjectorTwo_mul_diracOne hcomp,
    diracProjectorTwo_mul_diracTwo]; simp

/-- Appendix A intertwining `𝒟 Π_{[2]} = γ_{[2]} (D_{[2]} ⊗ I_d)` when `B₁ * B₂ = 0`. -/
theorem coupledDiracOp_mul_gtdsProjectorTwo
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ =
      gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ * (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) := by
  rw [coupledDiracOp_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    gtdsProjectorTwo_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    diracOne_mul_diracProjectorTwo hcomp, diracTwo_mul_diracProjectorTwo]; simp

omit [Fintype D] in
private theorem gtdsHarmonicProjector_eq_sub
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    gtdsHarmonicProjector (D := D) B₁ B₂ = 1 - gtdsProjectorOne B₁ - gtdsProjectorTwo B₂ := by
  ext ⟨c₁, a₁⟩ ⟨c₂, a₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hc : c₁ = c₂ <;>
    simp [gtdsHarmonicProjector_apply, harmonicProjector_def, ha, hc]

/-- Appendix A harmonic annihilation `Π_{harm} 𝒟 = 0` when `B₁ * B₂ = 0`. -/
theorem gtdsHarmonicProjector_mul_coupledDiracOp
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    gtdsHarmonicProjector (D := D) B₁ B₂ * coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ = 0 := by
  rw [gtdsHarmonicProjector_eq_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    gtdsProjectorOne_mul_coupledDiracOp hcomp, gtdsProjectorTwo_mul_coupledDiracOp hcomp,
    coupledDiracOp_def]; abel

/-- Appendix A harmonic annihilation `𝒟 Π_{harm} = 0` when `B₁ * B₂ = 0`. -/
theorem coupledDiracOp_mul_gtdsHarmonicProjector
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * gtdsHarmonicProjector (D := D) B₁ B₂ = 0 := by
  rw [gtdsHarmonicProjector_eq_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    coupledDiracOp_mul_gtdsProjectorOne hcomp, coupledDiracOp_mul_gtdsProjectorTwo hcomp,
    coupledDiracOp_def]; abel

/-- Commutation `Π_{[1]} (I ⊗ J) = (I ⊗ J) Π_{[1]}`. -/
theorem gtdsProjectorOne_commute_one_kronecker (B₁ : Matrix V₀ V₁ ℝ) (J : Matrix D D ℝ) :
    gtdsProjectorOne (V₂ := V₂) (D := D) B₁ *
        ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) =
      ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) *
        gtdsProjectorOne (V₂ := V₂) (D := D) B₁ := by
  rw [gtdsProjectorOne_def]
  exact (Matrix.commute_kronecker_one_one_kronecker (diracProjectorOne B₁) J).eq

/-- Commutation `Π_{[2]} (I ⊗ J) = (I ⊗ J) Π_{[2]}`. -/
theorem gtdsProjectorTwo_commute_one_kronecker (B₂ : Matrix V₁ V₂ ℝ) (J : Matrix D D ℝ) :
    gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ *
        ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) =
      ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) *
        gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ := by
  rw [gtdsProjectorTwo_def]
  exact (Matrix.commute_kronecker_one_one_kronecker (diracProjectorTwo B₂) J).eq

/-- Commutation `Π_{harm} (I ⊗ J) = (I ⊗ J) Π_{harm}`. -/
theorem gtdsHarmonicProjector_commute_one_kronecker
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) (J : Matrix D D ℝ) :
    gtdsHarmonicProjector (D := D) B₁ B₂ *
        ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) =
      ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) *
        gtdsHarmonicProjector (D := D) B₁ B₂ := by
  rw [gtdsHarmonicProjector_def]
  exact (Matrix.commute_kronecker_one_one_kronecker (harmonicProjector B₁ B₂) J).eq

/-- Jacobian block truncation `(I ⊗ J) Π_{[1]} = J^{[1]} Π_{[1]}`. -/
theorem gtdsJacobianOne_mul_gtdsProjectorOne (B₁ : Matrix V₀ V₁ ℝ) (J : Matrix D D ℝ) :
    gtdsJacobianOne (V₂ := V₂) J * gtdsProjectorOne (V₂ := V₂) (D := D) B₁ =
      ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) *
        gtdsProjectorOne (V₂ := V₂) (D := D) B₁ := by
  rw [gtdsJacobianOne_def, gtdsProjectorOne_def, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, diracProjectorOne_eq_block, Matrix.one_mul,
    spinorFromBlocks_mul]; simp

/-- Jacobian block truncation `(I ⊗ J) Π_{[2]} = J^{[2]} Π_{[2]}`. -/
theorem gtdsJacobianTwo_mul_gtdsProjectorTwo (B₂ : Matrix V₁ V₂ ℝ) (J : Matrix D D ℝ) :
    gtdsJacobianTwo (V₀ := V₀) J * gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ =
      ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ J) *
        gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ := by
  rw [gtdsJacobianTwo_def, gtdsProjectorTwo_def, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, diracProjectorTwo_eq_block, Matrix.one_mul,
    spinorFromBlocks_mul]; simp

private theorem gtdsProjectorOne_intertwine_linOp
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ Jf Jh : Matrix D D ℝ) :
    gtdsProjectorOne (V₂ := V₂) (D := D) B₁ *
        ((spinorId ⊗ₖ Jf) - coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * (spinorId ⊗ₖ Jh)) =
      (gtdsJacobianOne (V₂ := V₂) Jf - gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ *
          (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) * gtdsJacobianOne (V₂ := V₂) Jh) *
        gtdsProjectorOne (V₂ := V₂) (D := D) B₁ := by
  have hD1 : (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) =
      (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) * gtdsProjectorOne B₁ := by
    rw [gtdsProjectorOne_def, ← Matrix.mul_kronecker_mul, diracOne_mul_diracProjectorOne,
      Matrix.mul_one]
  rw [Matrix.mul_sub, gtdsProjectorOne_commute_one_kronecker,
    ← gtdsJacobianOne_mul_gtdsProjectorOne, ← Matrix.mul_assoc (gtdsProjectorOne B₁),
    gtdsProjectorOne_mul_coupledDiracOp hcomp, Matrix.sub_mul]
  congr 1
  rw [Matrix.mul_assoc (gammaMatrixOne _ _ * _), gtdsJacobianOne_mul_gtdsProjectorOne,
    ← gtdsProjectorOne_commute_one_kronecker, ← Matrix.mul_assoc]
  conv_rhs => lhs; rw [Matrix.mul_assoc, ← hD1]

private theorem gtdsProjectorTwo_intertwine_linOp
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ Jf Jh : Matrix D D ℝ) :
    gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ *
        ((spinorId ⊗ₖ Jf) - coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * (spinorId ⊗ₖ Jh)) =
      (gtdsJacobianTwo (V₀ := V₀) Jf - gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ *
          (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) * gtdsJacobianTwo (V₀ := V₀) Jh) *
        gtdsProjectorTwo (V₀ := V₀) (D := D) B₂ := by
  have hD2 : (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) =
      (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) * gtdsProjectorTwo B₂ := by
    rw [gtdsProjectorTwo_def, ← Matrix.mul_kronecker_mul, diracTwo_mul_diracProjectorTwo,
      Matrix.mul_one]
  rw [Matrix.mul_sub, gtdsProjectorTwo_commute_one_kronecker,
    ← gtdsJacobianTwo_mul_gtdsProjectorTwo, ← Matrix.mul_assoc (gtdsProjectorTwo B₂),
    gtdsProjectorTwo_mul_coupledDiracOp hcomp, Matrix.sub_mul]
  congr 1
  rw [Matrix.mul_assoc (gammaMatrixTwo _ _ * _), gtdsJacobianTwo_mul_gtdsProjectorTwo,
    ← gtdsProjectorTwo_commute_one_kronecker, ← Matrix.mul_assoc]
  conv_rhs => lhs; rw [Matrix.mul_assoc, ← hD2]

private theorem gtdsHarmonicProjector_intertwine_linOp
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ Jf Jh : Matrix D D ℝ) :
    gtdsHarmonicProjector (D := D) B₁ B₂ *
        ((spinorId ⊗ₖ Jf) - coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * (spinorId ⊗ₖ Jh)) =
      (spinorId ⊗ₖ Jf) * gtdsHarmonicProjector (D := D) B₁ B₂ := by
  rw [Matrix.mul_sub, gtdsHarmonicProjector_commute_one_kronecker, ← Matrix.mul_assoc,
    gtdsHarmonicProjector_mul_coupledDiracOp hcomp, Matrix.zero_mul, sub_zero]

/-- **Full linearized MSF ODE decoupling equivalence:** when `B₁ * B₂ = 0`, a perturbation spinor
trajectory `δX` satisfies the coupled linearized GTDS equation if and only if its three Dirac
projections `δX_{[1]} = Π_{[1]} δX`, `δX_{[2]} = Π_{[2]} δX`, and `δX^{harm} = Π_{harm} δX`
satisfy their independent `[1]`-sector, `[2]`-sector, and harmonic ODEs. -/
theorem gtdsLinearizedODE_decoupling_iff
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (Jf Jh : ℝ → Matrix D D ℝ)
    (δX : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    (∀ t, HasDerivAt δX
      ((((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ Jf t) -
          coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *
            ((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ Jh t)) *ᵥ
        δX t) t) ↔
      (∀ t, HasDerivAt (fun s ↦ gtdsProjectorOne B₁ *ᵥ δX s)
        ((gtdsJacobianOne (Jf t) -
            gammaMatrixOne γ₀₁ γ₁₁ * (diracOne B₁ ⊗ₖ (1 : Matrix D D ℝ)) *
              gtdsJacobianOne (Jh t)) *ᵥ (gtdsProjectorOne B₁ *ᵥ δX t)) t) ∧
      (∀ t, HasDerivAt (fun s ↦ gtdsProjectorTwo B₂ *ᵥ δX s)
        ((gtdsJacobianTwo (Jf t) -
            gammaMatrixTwo γ₁₂ γ₂₂ * (diracTwo B₂ ⊗ₖ (1 : Matrix D D ℝ)) *
              gtdsJacobianTwo (Jh t)) *ᵥ (gtdsProjectorTwo B₂ *ᵥ δX t)) t) ∧
      (∀ t, HasDerivAt (fun s ↦ gtdsHarmonicProjector B₁ B₂ *ᵥ δX s)
        (((1 : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ⊗ₖ Jf t) *ᵥ
          (gtdsHarmonicProjector B₁ B₂ *ᵥ δX t)) t) := by
  refine ⟨fun hfull ↦ ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩, fun ⟨h1, h2, hh⟩ t ↦ ?_⟩
  · simpa only [Matrix.mulVec_mulVec, gtdsProjectorOne_intertwine_linOp hcomp] using
      hasDerivAt_mulVec (gtdsProjectorOne B₁) (hfull t)
  · simpa only [Matrix.mulVec_mulVec, gtdsProjectorTwo_intertwine_linOp hcomp] using
      hasDerivAt_mulVec (gtdsProjectorTwo B₂) (hfull t)
  · simpa only [Matrix.mulVec_mulVec, gtdsHarmonicProjector_intertwine_linOp hcomp] using
      hasDerivAt_mulVec (gtdsHarmonicProjector B₁ B₂) (hfull t)
  · have hsum := ((h1 t).add (h2 t)).add (hh t)
    have hfun : (((fun s ↦ gtdsProjectorOne B₁ *ᵥ δX s) +
        fun s ↦ gtdsProjectorTwo B₂ *ᵥ δX s) +
        fun s ↦ gtdsHarmonicProjector B₁ B₂ *ᵥ δX s) = δX := by
      ext s p
      have hp : (gtdsProjectorOne B₁ + gtdsProjectorTwo B₂ +
          gtdsHarmonicProjector B₁ B₂) *ᵥ δX s = δX s := by
        rw [gtdsProjector_sum_eq_one B₁ B₂, Matrix.one_mulVec]
      simpa [Matrix.add_mulVec] using congrFun hp p
    have hrhs : ((gtdsJacobianOne (Jf t) - gammaMatrixOne γ₀₁ γ₁₁ *
            (diracOne B₁ ⊗ₖ (1 : Matrix D D ℝ)) * gtdsJacobianOne (Jh t)) *ᵥ
          (gtdsProjectorOne B₁ *ᵥ δX t) +
        (gtdsJacobianTwo (Jf t) - gammaMatrixTwo γ₁₂ γ₂₂ *
            (diracTwo B₂ ⊗ₖ (1 : Matrix D D ℝ)) * gtdsJacobianTwo (Jh t)) *ᵥ
          (gtdsProjectorTwo B₂ *ᵥ δX t)) +
        ((spinorId ⊗ₖ Jf t) *ᵥ (gtdsHarmonicProjector B₁ B₂ *ᵥ δX t)) =
      ((spinorId ⊗ₖ Jf t) -
          coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ * (spinorId ⊗ₖ Jh t)) *ᵥ δX t := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← gtdsProjectorOne_intertwine_linOp hcomp, ← gtdsProjectorTwo_intertwine_linOp hcomp,
        ← gtdsHarmonicProjector_intertwine_linOp hcomp, ← Matrix.add_mulVec, ← Matrix.add_mulVec,
        ← Matrix.add_mul, ← Matrix.add_mul, gtdsProjector_sum_eq_one B₁ B₂, Matrix.one_mul]
    rwa [hfun, hrhs] at hsum

end FiniteDecoupling

end LinearizationAndDecoupling

/-! ### 2. Singular-mode MSF projection, `K = 1` Eulerian theorem, and `K ≥ 2` impossibility -/

section SingularModeAndSimplicialCriteria

/-- A singular pair `(ψ₀, ψ₁)` of `B₁` with singular value `b` (`B₁ ψ₁ = b ψ₀`, `B₁ᵀ ψ₀ = b ψ₁`)
is a Hodge Laplacian eigenvector pair for `L₀` and `L₁^{down}` with eigenvalue `b ^ 2`. -/
theorem gtdsSingularPair_hodgeLaplacian {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {B₁ : Matrix V₀ V₁ ℝ} {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (h₁ : B₁ *ᵥ ψ₁ = b • ψ₀) (h₀ : B₁ᵀ *ᵥ ψ₀ = b • ψ₁) :
    hodgeLaplacian₀ B₁ *ᵥ ψ₀ = b ^ 2 • ψ₀ ∧
      hodgeLaplacian₁Down B₁ *ᵥ ψ₁ = b ^ 2 • ψ₁ :=
  ⟨by rw [hodgeLaplacian₀_def, ← Matrix.mulVec_mulVec, h₀, Matrix.mulVec_smul, h₁, smul_smul,
      ← pow_two],
   by rw [hodgeLaplacian₁Down_def, ← Matrix.mulVec_mulVec, h₁, Matrix.mulVec_smul, h₀,
      smul_smul, ← pow_two]⟩

/-- Scalar-product projection `\langle ψ, δw \rangle` of a cellwise state field
`δw : V → D → ℝ` onto a spatial mode `ψ : V → ℝ`. -/
def gtdsModeProj {V D : Type*} [Fintype V] (ψ : V → ℝ) (δw : V → D → ℝ) : D → ℝ :=
  fun a ↦ dotProduct ψ (fun i ↦ δw i a)
/-- Definitional equation for `gtdsModeProj`. -/
theorem gtdsModeProj_def {V D : Type*} [Fintype V] (ψ : V → ℝ) (δw : V → D → ℝ) :
    gtdsModeProj ψ δw = fun a ↦ dotProduct ψ (fun i ↦ δw i a) := by rfl
@[simp, grind =] theorem gtdsModeProj_apply {V D : Type*} [Fintype V] (ψ : V → ℝ)
    (δw : V → D → ℝ) (a : D) : gtdsModeProj ψ δw a = dotProduct ψ (fun i ↦ δw i a) := by rfl
theorem gtdsModeProj_eq_sum_smul {V D : Type*} [Fintype V] (ψ : V → ℝ) (δw : V → D → ℝ) :
    gtdsModeProj ψ δw = ∑ i : V, ψ i • δw i := by ext a; simp [gtdsModeProj_apply, dotProduct]

/-- Singular-mode projection of `B₁ δv` onto `ψ₀`:
`\langle ψ₀, B₁ δv \rangle = b \langle ψ₁, δv \rangle`. -/
theorem gtdsModeProj_boundary_mulVec {V₀ V₁ D : Type*} [Fintype V₀] [Fintype V₁]
    {B₁ : Matrix V₀ V₁ ℝ} {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (h₀ : B₁ᵀ *ᵥ ψ₀ = b • ψ₁) (δv : V₁ → D → ℝ) :
    gtdsModeProj ψ₀ (fun i ↦ ∑ q : V₁, B₁ i q • δv q) = b • gtdsModeProj ψ₁ δv := by
  ext a
  calc gtdsModeProj ψ₀ (fun i ↦ ∑ q : V₁, B₁ i q • δv q) a
      = ∑ i : V₀, ψ₀ i * ∑ q : V₁, B₁ i q * δv q a := by simp [gtdsModeProj_apply, dotProduct]
    _ = ∑ q : V₁, (∑ i : V₀, B₁ᵀ q i * ψ₀ i) * δv q a := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (b • gtdsModeProj ψ₁ δv) a := by
          change ∑ q : V₁, (B₁ᵀ *ᵥ ψ₀) q * δv q a = _
          rw [h₀]; simp [gtdsModeProj_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- Singular-mode projection of `B₁ᵀ δu` onto `ψ₁`:
`\langle ψ₁, B₁ᵀ δu \rangle = b \langle ψ₀, δu \rangle`. -/
theorem gtdsModeProj_transpose_boundary_mulVec {V₀ V₁ D : Type*} [Fintype V₀] [Fintype V₁]
    {B₁ : Matrix V₀ V₁ ℝ} {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (h₁ : B₁ *ᵥ ψ₁ = b • ψ₀) (δu : V₀ → D → ℝ) :
    gtdsModeProj ψ₁ (fun ℓ ↦ ∑ j : V₀, B₁ᵀ ℓ j • δu j) = b • gtdsModeProj ψ₀ δu :=
  gtdsModeProj_boundary_mulVec (by simpa using h₁ : (B₁ᵀ)ᵀ *ᵥ ψ₁ = b • ψ₀) δu

private theorem hasDerivAt_gtdsModeProj {V D : Type*} [Fintype V] (ψ : V → ℝ)
    {w : ℝ → V → D → ℝ} {w' : V → D → ℝ} {t : ℝ}
    (hw : ∀ i : V, HasDerivAt (fun s ↦ w s i) (w' i) t) :
    HasDerivAt (fun s ↦ gtdsModeProj ψ (w s)) (gtdsModeProj ψ w') t := by
  rw [hasDerivAt_pi]; intro a; simp only [gtdsModeProj_apply, dotProduct]
  simpa only [Finset.sum_apply] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.const_mul (ψ i) ((hasDerivAt_pi.mp (hw i)) a)

private theorem gtdsModeProj_mulVec_comm {V D : Type*} [Fintype V] [Fintype D]
    (ψ : V → ℝ) (M : Matrix D D ℝ) (w : V → D → ℝ) :
    gtdsModeProj ψ (fun i ↦ M *ᵥ w i) = M *ᵥ gtdsModeProj ψ w := by
  ext a; simp only [gtdsModeProj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem gtdsModeProj_sub {V D : Type*} [Fintype V] (ψ : V → ℝ) (f₁ f₂ : V → D → ℝ) :
    gtdsModeProj ψ (fun i ↦ f₁ i - f₂ i) = gtdsModeProj ψ f₁ - gtdsModeProj ψ f₂ := by
  ext a; simp [gtdsModeProj_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- **Singular-mode MSF ODE reduction:** projecting a `k = 1` linearized Dirac perturbation
`(δu, δv)` onto singular vectors `(ψ₀, ψ₁)` (`B₁ ψ₁ = b ψ₀`, `B₁ᵀ ψ₀ = b ψ₁`) yields the
`2d`-dimensional non-autonomous linear ODE governed by
`blockPerturbMatrix (Jf t) (-(γ₀₁ * Jh t)) (-(γ₁₁ * Jh t)) (Jf t) b`. -/
theorem gtdsSingularMode_linearizedODE {V₀ V₁ D : Type*} [Fintype V₀] [Fintype V₁] [Fintype D]
    {B₁ : Matrix V₀ V₁ ℝ} {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (h₁ : B₁ *ᵥ ψ₁ = b • ψ₀) (h₀ : B₁ᵀ *ᵥ ψ₀ = b • ψ₁)
    (γ₀₁ γ₁₁ : Matrix D D ℝ) (Jf Jh : ℝ → Matrix D D ℝ)
    {δu : ℝ → V₀ → D → ℝ} {δv : ℝ → V₁ → D → ℝ}
    (hδu : ∀ t i, HasDerivAt (fun s ↦ δu s i)
      (Jf t *ᵥ δu t i - γ₀₁ *ᵥ ∑ q : V₁, B₁ i q • (Jh t *ᵥ δv t q)) t)
    (hδv : ∀ t ℓ, HasDerivAt (fun s ↦ δv s ℓ)
      (Jf t *ᵥ δv t ℓ - γ₁₁ *ᵥ ∑ j : V₀, B₁ᵀ ℓ j • (Jh t *ᵥ δu t j)) t) :
    ∀ t, HasDerivAt
      (fun s ↦ Sum.elim (gtdsModeProj ψ₀ (δu s)) (gtdsModeProj ψ₁ (δv s)))
      (blockPerturbMatrix (Jf t) (-(γ₀₁ * Jh t)) (-(γ₁₁ * Jh t)) (Jf t) b *ᵥ
        Sum.elim (gtdsModeProj ψ₀ (δu t)) (gtdsModeProj ψ₁ (δv t))) t := by
  intro t
  have hu_proj := hasDerivAt_gtdsModeProj ψ₀ (hδu t)
  have hv_proj := hasDerivAt_gtdsModeProj ψ₁ (hδv t)
  rw [gtdsModeProj_sub, gtdsModeProj_mulVec_comm, gtdsModeProj_mulVec_comm,
    gtdsModeProj_boundary_mulVec h₀, Matrix.mulVec_smul, gtdsModeProj_mulVec_comm,
    Matrix.mulVec_mulVec, sub_eq_add_neg, ← smul_neg, ← Matrix.neg_mulVec,
    ← Matrix.smul_mulVec] at hu_proj
  rw [gtdsModeProj_sub, gtdsModeProj_mulVec_comm, gtdsModeProj_mulVec_comm,
    gtdsModeProj_transpose_boundary_mulVec h₁, Matrix.mulVec_smul, gtdsModeProj_mulVec_comm,
    Matrix.mulVec_mulVec, sub_eq_add_neg, ← smul_neg, ← Matrix.neg_mulVec,
    ← Matrix.smul_mulVec, add_comm] at hv_proj
  rw [hasDerivAt_pi, Sum.forall]
  exact ⟨fun a ↦ by simpa [blockPerturbMatrix_def, Matrix.fromBlocks_mulVec] using
      (hasDerivAt_pi.mp hu_proj) a,
    fun a ↦ by simpa [blockPerturbMatrix_def, Matrix.fromBlocks_mulVec] using
      (hasDerivAt_pi.mp hv_proj) a⟩

/-- The characteristic polynomial of the singular-mode MSF matrix
`blockPerturbMatrix Jf (-(γ₀₁ * Jh)) (-(γ₁₁ * Jh)) Jf b` depends polynomially on `b ^ 2`. -/
theorem gtdsSingularMode_charpoly_eq_map_eval_sq {D : Type*} [Fintype D] [DecidableEq D]
    (Jf γ₀₁ γ₁₁ Jh : Matrix D D ℝ) :
    ∃ Q : Polynomial ℝ[X],
      ∀ b : ℝ,
        (blockPerturbMatrix Jf (-(γ₀₁ * Jh)) (-(γ₁₁ * Jh)) Jf b).charpoly =
          Q.map (evalRingHom (b ^ 2)) :=
  exists_charpoly_blockPerturbMatrix_eq_map_eval_sq Jf (-(γ₀₁ * Jh)) (-(γ₁₁ * Jh)) Jf

/-- Canonical unweighted oriented vertex-edge boundary matrix `B₁ : Matrix V G.edgeSet ℝ` of a
`SimpleGraph V` induced by a linear order on `V` (`-1` at `e.inf` and `+1` at `e.sup`). -/
def simpleGraph1ComplexBoundary {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e ↦ if v = e.1.sup then 1 else if v = e.1.inf then -1 else 0
/-- Definitional equation for `simpleGraph1ComplexBoundary`. -/
theorem simpleGraph1ComplexBoundary_def {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    simpleGraph1ComplexBoundary G =
      Matrix.of fun v e ↦ if v = e.1.sup then 1 else if v = e.1.inf then -1 else 0 := by rfl
@[simp, grind =] theorem simpleGraph1ComplexBoundary_apply {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    simpleGraph1ComplexBoundary G v e =
      if v = e.1.sup then 1 else if v = e.1.inf then -1 else 0 := by rfl

private theorem simpleGraph_edge_inf_lt_sup {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (e : G.edgeSet) : e.1.inf < e.1.sup ∧ e.1 = s(e.1.inf, e.1.sup) := by
  have hz := G.not_isDiag_of_mem_edgeSet e.2
  induction he : e.1 using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by rwa [he, Sym2.mk_isDiag_iff] at hz
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · simp [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_left hlt.le, sup_of_le_right hlt.le, hlt]
    · simp [Sym2.inf_mk, Sym2.sup_mk, inf_of_le_right hgt.le, sup_of_le_left hgt.le, hgt,
        Sym2.eq_swap]

private theorem simpleGraph1ComplexBoundary_apply_eq_sub {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    simpleGraph1ComplexBoundary G v e =
      (if v = e.1.sup then (1 : ℝ) else 0) - (if v = e.1.inf then 1 else 0) := by
  have hne : e.1.inf ≠ e.1.sup := (simpleGraph_edge_inf_lt_sup e).1.ne
  rw [simpleGraph1ComplexBoundary_apply]
  split_ifs with h1 h2 <;> first | exact absurd (h2.symm.trans h1) hne | ring

/-- Unconditional node-coboundary identity `B₁ᵀ *ᵥ 1 = 0` on any finite `SimpleGraph`. -/
theorem simpleGraph1ComplexBoundary_transpose_mulVec_one {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    (simpleGraph1ComplexBoundary G)ᵀ *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    simpleGraph1ComplexBoundary_apply_eq_sub, mul_one, Pi.zero_apply, Finset.sum_sub_distrib]
  simp

/-- **`K = 1` Eulerian `SimpleGraph` GTDS characterization:** a finite simple graph `G` admits a
`{1, -1}`-valued edge sign vector `u₁` in the kernel of `simpleGraph1ComplexBoundary G` if and
only if every vertex of `G` has even degree. -/
theorem simpleGraph1Complex_exists_sign_ker_iff_even_degree {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ u₁ : G.edgeSet → ℝ,
      (∀ e, u₁ e = 1 ∨ u₁ e = -1) ∧ simpleGraph1ComplexBoundary G *ᵥ u₁ = 0) ↔
      ∀ v : V, Even (G.degree v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, hu₁, hker⟩ v
    let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1
    have hcard : S.card = G.degree v := by
      rw [← G.card_incidenceFinset_eq_degree v]
      refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ e.1)
        (fun e he ↦ G.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ ⟨⟨z, (G.mem_incidenceFinset.mp hz).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_incidenceFinset.mp hz).2⟩, rfl⟩
    let z : G.edgeSet → ℤ := fun e ↦
      if simpleGraph1ComplexBoundary G v e * u₁ e = 1 then 1 else -1
    have hz_mem : ∀ e ∈ S,
        ((z e : ℤ) : ℝ) = simpleGraph1ComplexBoundary G v e * u₁ e ∧ Even (z e + 1) := by
      intro e he
      have hv_mem : v ∈ e.1 := (Finset.mem_filter.mp he).2
      have hne : e.1.inf ≠ e.1.sup := (simpleGraph_edge_inf_lt_sup e).1.ne
      rw [(simpleGraph_edge_inf_lt_sup e).2, Sym2.mem_iff] at hv_mem
      have hb_sign : simpleGraph1ComplexBoundary G v e = 1 ∨
          simpleGraph1ComplexBoundary G v e = -1 := by
        rcases hv_mem with rfl | rfl <;> simp [simpleGraph1ComplexBoundary_apply, hne]
      have hprod : simpleGraph1ComplexBoundary G v e * u₁ e = 1 ∨
          simpleGraph1ComplexBoundary G v e * u₁ e = -1 := by
        rcases hb_sign with hb | hb <;> rcases hu₁ e with hu | hu <;> rw [hb, hu] <;> norm_num
      rcases hprod with hp | hp
      · have hz1 : z e = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hp h
        exact ⟨by rw [hz1, hp]; norm_num, ⟨1, by omega⟩⟩
      · have hz1 : z e = -1 := ite_eq_right_iff.mpr fun h ↦ by linarith
        exact ⟨by rw [hz1, hp]; norm_num, ⟨0, by omega⟩⟩
    have hz_notMem : ∀ e ∉ S, simpleGraph1ComplexBoundary G v e * u₁ e = 0 := by
      intro e he
      have hv_not : v ∉ e.1 := fun hv ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      rw [(simpleGraph_edge_inf_lt_sup e).2, Sym2.mem_iff, not_or] at hv_not
      simp [simpleGraph1ComplexBoundary_apply, hv_not.1, hv_not.2]
    have hsumR : ∑ e ∈ S, ((z e : ℤ) : ℝ) = 0 := by
      have hv0 : ∑ e : G.edgeSet, simpleGraph1ComplexBoundary G v e * u₁ e = 0 := congrFun hker v
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he ↦ hz_notMem e he)] at hv0
      exact (Finset.sum_congr rfl fun e he ↦ (hz_mem e he).1).trans hv0
    have hsumZ : ∑ e ∈ S, z e = 0 := by exact_mod_cast hsumR
    have hevenZ : Even (∑ e ∈ S, (z e + 1)) :=
      even_iff_two_dvd.mpr (Finset.dvd_sum fun e he ↦ even_iff_two_dvd.mp (hz_mem e he).2)
    rw [Finset.sum_add_distrib, hsumZ, zero_add, Finset.sum_const, nsmul_one] at hevenZ
    rcases hevenZ with ⟨k, hk⟩; exact ⟨k.toNat, by omega⟩
  · intro hdeg; classical
    let H := Graph.ofSimpleGraph G
    have hV : ∀ x ∈ H.vertexSet, Even (H.degree x) := fun x _ ↦ by
      rw [Graph.degree_ofSimpleGraph G x]; exact hdeg x
    obtain ⟨o, ho⟩ :=
      ((Graph.isEven_iff_forall_even_degree (G := H)).mpr hV).exists_eulerian_orientation
    have hflow : ∀ w : H.vertexSet, o.boundary (fun _ ↦ (1 : ℤ)) w = 0 :=
      (Graph.Orientation.isFlow_def o _).mp ((Graph.Orientation.isEulerian_def o).mp ho)
    let ev : H.edgeSet ≃ G.edgeSet := Graph.ofSimpleGraphEdgeSetEquiv G
    let u₁ : G.edgeSet → ℝ := fun e ↦ if (o.head (ev.symm e)).1 = e.1.sup then 1 else -1
    refine ⟨u₁, fun e ↦ by simp only [u₁]; split_ifs <;> simp, ?_⟩
    ext v; let vH : H.vertexSet := ⟨v, by simp [H]⟩
    have hterm : ∀ eH : H.edgeSet,
        simpleGraph1ComplexBoundary G v (ev eH) * u₁ (ev eH) =
          (if o.head eH = vH then (1 : ℝ) else 0) - (if o.tail eH = vH then 1 else 0) := by
      intro eH
      obtain ⟨he_eq0, he_mem⟩ := (Graph.ofSimpleGraph_isLink G _ _ _).mp (o.isLink eH)
      have hne_th : (o.tail eH).1 ≠ (o.head eH).1 :=
        G.ne_of_adj (by rwa [he_eq0, G.mem_edgeSet] at he_mem)
      have he_eq : (ev eH).1 = s((o.tail eH).1, (o.head eH).1) :=
        (Graph.coe_ofSimpleGraphEdgeSetEquiv_apply G eH).trans he_eq0
      have hhead_iff : o.head eH = vH ↔ v = (o.head eH).1 :=
        ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
      have htail_iff : o.tail eH = vH ↔ v = (o.tail eH).1 :=
        ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
      rw [simpleGraph1ComplexBoundary_apply_eq_sub, show u₁ (ev eH) =
        if (o.head eH).1 = (ev eH).1.sup then 1 else -1 by simp [u₁]]
      rcases lt_or_gt_of_ne hne_th with hlt | hgt
      · simp [he_eq, Sym2.inf_mk, Sym2.sup_mk, hlt.le, hhead_iff, htail_iff]
      · rw [show (ev eH).1.inf = (o.head eH).1 by rw [he_eq, Sym2.inf_mk, inf_of_le_right hgt.le],
          show (ev eH).1.sup = (o.tail eH).1 by rw [he_eq, Sym2.sup_mk, sup_of_le_left hgt.le],
          ite_eq_right_iff.mpr fun h ↦ absurd h hne_th.symm]
        simp only [hhead_iff, htail_iff]; ring
    change ∑ e : G.edgeSet, simpleGraph1ComplexBoundary G v e * u₁ e = 0
    rw [← ev.sum_comp (fun e ↦ simpleGraph1ComplexBoundary G v e * u₁ e)]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hb := Graph.Orientation.boundary_eq_sum o (fun _ : H.edgeSet ↦ (1 : ℤ)) vH
    rw [hflow vH, Finset.sum_filter, Finset.sum_filter] at hb
    have hbR := congrArg (Int.cast (R := ℝ)) hb
    push_cast at hbR; exact hbR.symm

/-- Full `K = 1` Dirac GTDS existence equivalence on `G : SimpleGraph V`: a GTDS sign spinor
`\hat{U}` in `ker(diracOp (simpleGraph1ComplexBoundary G) 0)` exists if and only if every vertex
of `G` has even degree. -/
theorem simpleGraph1Complex_exists_gtdsSignVec_iff_even_degree {V V₂ : Type*}
    [Fintype V] [LinearOrder V] [Fintype V₂] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ (u₀ : V → ℝ) (u₁ : G.edgeSet → ℝ) (u₂ : V₂ → ℝ),
      IsGTDSSignVec u₀ u₁ u₂ ∧
        diracOp (simpleGraph1ComplexBoundary G) (0 : Matrix G.edgeSet V₂ ℝ) *ᵥ
          spinorVec u₀ u₁ u₂ = 0) ↔
      ∀ v : V, Even (G.degree v) := by
  have hcomp : simpleGraph1ComplexBoundary G * (0 : Matrix G.edgeSet V₂ ℝ) = 0 :=
    Matrix.mul_zero _
  rw [← simpleGraph1Complex_exists_sign_ker_iff_even_degree G]
  refine ⟨?_, ?_⟩
  · rintro ⟨u₀, u₁, u₂, hu, hker⟩
    rw [gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions hcomp] at hker
    exact ⟨u₁, ((isGTDSSignVec_iff _ _ _).mp hu).2.1, hker.1⟩
  · rintro ⟨u₁, hu₁, hker₁⟩
    refine ⟨fun _ ↦ 1, u₁, fun _ ↦ 1,
      (isGTDSSignVec_iff _ _ _).mpr ⟨fun _ ↦ rfl, hu₁, fun _ ↦ Or.inl rfl⟩, ?_⟩
    rw [gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions hcomp]
    exact ⟨hker₁, simpleGraph1ComplexBoundary_transpose_mulVec_one G,
      Matrix.zero_mulVec _, by simp⟩

/-- **Unweighted `K ≥ 2` simplicial coboundary impossibility:** on any `AbstractSimplicialComplex`
containing at least one `2`-simplex, no `{1, -1}`-valued `1`-cochain `u₁` can lie in the kernel
of `(simplicialUnweightedBoundary K 1)ᵀ`. -/
theorem unweightedSimplicial_transpose_boundary_one_mulVec_ne_zero {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Fintype (K.RealizationCell 1)]
    [h₂ : Nonempty (K.RealizationCell 2)] {u₁ : K.RealizationCell 1 → ℝ}
    (hu₁ : ∀ e, u₁ e = 1 ∨ u₁ e = -1) :
    (simplicialUnweightedBoundary K 1)ᵀ *ᵥ u₁ ≠ 0 := by
  obtain ⟨σ⟩ := h₂
  intro hzero
  have hσ : ((simplicialUnweightedBoundary K 1)ᵀ *ᵥ u₁) σ = 0 := congrFun hzero σ
  have hexpand : ((simplicialUnweightedBoundary K 1)ᵀ *ᵥ u₁) σ =
      u₁ (σ.face 0) - u₁ (σ.face 1) + u₁ (σ.face 2) := by
    classical
    change ∑ e : K.RealizationCell 1,
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ σ e * u₁ e = _
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_def]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hface : ∀ j : Fin 3, (∑ e : K.RealizationCell 1,
        (-1 : ℝ) ^ (j : ℕ) * Finsupp.single (σ.face j) (1 : ℝ) e * u₁ e) =
        (-1 : ℝ) ^ (j : ℕ) * u₁ (σ.face j) := fun j ↦ by
      rw [Finset.sum_eq_single (σ.face j)] <;>
        simp +contextual [eq_comm]
    simp only [hface]; rw [Fin.sum_univ_three]; norm_num; ring
  rw [hexpand] at hσ
  rcases hu₁ (σ.face 0) with h0 | h0 <;> rcases hu₁ (σ.face 1) with h1 | h1 <;>
    rcases hu₁ (σ.face 2) with h2 | h2 <;> norm_num [h0, h1, h2] at hσ

/-- **Unweighted `K ≥ 2` simplicial Dirac GTDS impossibility:** on any finite
`AbstractSimplicialComplex` with `Nonempty (K.RealizationCell 2)`, `diracOp` for the unweighted
simplicial boundaries never annihilates `spinorVec u₀ u₁ u₂` when `u₁` takes values in
`{1, -1}`. -/
theorem unweightedSimplicial_diracOp_spinorVec_ne_zero {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι)
    [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
    [Fintype (K.RealizationCell 2)] [Nonempty (K.RealizationCell 2)]
    (u₀ : K.RealizationCell 0 → ℝ) {u₁ : K.RealizationCell 1 → ℝ}
    (hu₁ : ∀ e, u₁ e = 1 ∨ u₁ e = -1) (u₂ : K.RealizationCell 2 → ℝ) :
    diracOp (simplicialUnweightedBoundary K 0) (simplicialUnweightedBoundary K 1) *ᵥ
      spinorVec u₀ u₁ u₂ ≠ 0 := by
  intro hker
  rw [gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions
    (simplicialUnweightedBoundary_comp_eq_zero K 0)] at hker
  exact unweightedSimplicial_transpose_boundary_one_mulVec_ne_zero K hu₁ hker.2.2.2

/-- Corollary: no `IsGTDSSignVec` spinor can lie in the unweighted Dirac kernel of a simplicial
complex containing at least one `2`-simplex. -/
theorem unweightedSimplicial_not_exists_gtds {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι)
    [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
    [Fintype (K.RealizationCell 2)] [Nonempty (K.RealizationCell 2)] :
    ¬ ∃ (u₀ : K.RealizationCell 0 → ℝ) (u₁ : K.RealizationCell 1 → ℝ)
        (u₂ : K.RealizationCell 2 → ℝ),
      IsGTDSSignVec u₀ u₁ u₂ ∧
        diracOp (simplicialUnweightedBoundary K 0) (simplicialUnweightedBoundary K 1) *ᵥ
          spinorVec u₀ u₁ u₂ = 0 := by
  rintro ⟨u₀, u₁, u₂, hu, hker⟩
  exact unweightedSimplicial_diracOp_spinorVec_ne_zero K u₀
    ((isGTDSSignVec_iff _ _ _).mp hu).2.1 u₂ hker

end SingularModeAndSimplicialCriteria

end Papers.arxiv_2410_15338
