module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S Feinler, Bernadette N Hahn,
   "Learned RESESOP for solving inverse problems with inexact forward operator",
   arXiv:2410.23061, https://arxiv.org/abs/2410.23061, DOI:
   https://doi.org/10.1088/1361-6420/adef73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2410_23061.HyperplaneStripe

/-!
# Learned ReSeSOp, Augmented Regularization, and Unrolled Algorithm

Formalization of Sections 3, 3.1, 3.2, and 3.3 (`lines 371–514`) and Figure 1
(`\label{fig:learned_ReSeSOp}`, `lines 487–492`) of Mathias S. Feinler and Bernadette N. Hahn,
*Learned RESESOP for solving inverse problems with inexact forward operator*
(`templateArxiv.tex`), establishing:
- Exact reference inexactnesses
  `\mathcal{E}_i = \|\mathcal{A}_i^\eta s^{\mathrm{ref}} - y_i^\delta\|`
  (`\eqref{eq:inexactnesses}`) and associated stripes.
- Simultaneous multi-direction updates (`\eqref{eq:all_projection}`) and equivalence of matching
  target inexactnesses to the quadratic optimality system (`\eqref{eq:quadratic_optimality_form}`).
- The ReSeSOp consistency manifold `\mathcal{D}` (`lines 406, 510`) and the augmented regularized
  system (`\eqref{eq_augmentedsystem}`, `lines 408–417`).
- The unrolled Learned ReSeSOp algorithm (Algorithm 2,
  `lines 447–474`, and Figure 1).
- The inexactness consistency training loss `\mathcal{L}_{\mathcal{E}}` (`\eqref{eq:LossE}`,
  `line 508`) and a joint non-vacuity witness on every nontrivial real Hilbert space.

## Main declarations

- **Reference inexactnesses (`\eqref{eq:inexactnesses}`)**:
  - `ReSeSOp.refInexactness`, `ReSeSOp.refInexactness_nonneg`,
    `ReSeSOp.refInexactness_le_of_mem_bddSolutionSet`, `ReSeSOp.mem_stripe_refInexactness`.
- **Simultaneous multi-direction step & quadratic optimality (`\eqref{eq:all_projection}`,
  `\eqref{eq:quadratic_optimality_form}`)**:
  - `ReSeSOp.subResidual`, `ReSeSOp.subSearchDir`, `ReSeSOp.multiDirStep`,
    `ReSeSOp.quadConstTerm`, `ReSeSOp.quadLinearCoeff`, `ReSeSOp.quadMatrixCoeff`,
    `ReSeSOp.quadSystemEval`, `ReSeSOp.norm_subResidual_multiDirStep_sq_eq`,
    `ReSeSOp.norm_subResidual_multiDirStep_eq_iff_quadSystemEval_eq_zero`.
- **Consistency manifold & augmented system (`\eqref{eq_augmentedsystem}`)**:
  - `ReSeSOp.consistencyManifold`, `ReSeSOp.bddConsistencyManifold`,
    `ReSeSOp.ref_mem_consistencyManifold`, `ReSeSOp.ref_mem_bddConsistencyManifold`,
    `ReSeSOp.augmentedForwardOp`, `ReSeSOp.augmentedData`,
    `ReSeSOp.augmentedForwardOp_adjoint_apply`, `ReSeSOp.mem_regularizedConsistencySet_iff`.
- **Learned ReSeSOp (Algorithm 2 & Figure 1)**:
  - `ReSeSOp.learnedReSeSOpStep`, `ReSeSOp.learnedReSeSOpTrace`, `ReSeSOp.learnedReSeSOpPred`,
    `ReSeSOp.learnedReSeSOpOutInexactness`, `ReSeSOp.learnedReSeSOpStep_eq_multiDirStep_sub`.
- **Training consistency loss (`\eqref{eq:LossE}`) & non-vacuity witness**:
  - `ReSeSOp.inexactnessConsistencyLoss`, `ReSeSOp.inexactnessConsistencyLoss_nonneg`,
    `ReSeSOp.inexactnessConsistencyLoss_eq_zero_iff`,
    `ReSeSOp.exists_nontrivial_learnedReSeSOp_witness`.

## Source correspondence

Formalizes `templateArxiv.tex`, Section 3 (`lines 371–514`):
- Exact reference inexactnesses `\mathcal{E}_i` (`\eqref{eq:inexactnesses}`, `lines 374–380`):
  `ReSeSOp.refInexactness`, `ReSeSOp.mem_stripe_refInexactness`.
- Simultaneous multi-direction step (`\eqref{eq:all_projection}`, `lines 384–390`):
  `ReSeSOp.multiDirStep`.
- Quadratic optimality system (`\eqref{eq:quadratic_optimality_form}`, `lines 394–399`):
  `ReSeSOp.quadConstTerm`, `ReSeSOp.quadLinearCoeff`, `ReSeSOp.quadMatrixCoeff`,
  `ReSeSOp.quadSystemEval`, `ReSeSOp.norm_subResidual_multiDirStep_sq_eq`,
  `ReSeSOp.norm_subResidual_multiDirStep_eq_iff_quadSystemEval_eq_zero`.
- Consistency manifold `\mathcal{D}` and augmented system
  (`\label{subsec:ReSeSOp_with_additional_reg}`, `\eqref{eq_augmentedsystem}`, `lines 404–427`):
  `ReSeSOp.consistencyManifold`, `ReSeSOp.bddConsistencyManifold`,
  `ReSeSOp.augmentedForwardOp`, `ReSeSOp.augmentedData`,
  `ReSeSOp.augmentedForwardOp_adjoint_apply`, `ReSeSOp.mem_regularizedConsistencySet_iff`.
- Unrolled Learned ReSeSOp algorithm and network architecture (`\label{alg:learned ReSeSOp}`,
  `lines 435–492`): `ReSeSOp.learnedReSeSOpStep`,
  `ReSeSOp.learnedReSeSOpTrace`, `ReSeSOp.learnedReSeSOpPred`,
  `ReSeSOp.learnedReSeSOpOutInexactness`.
- Inexactness consistency loss `\mathcal{L}_{\mathcal{E}}` (`\eqref{eq:LossE}`, `lines 496–514`):
  `ReSeSOp.inexactnessConsistencyLoss`, `ReSeSOp.inexactnessConsistencyLoss_nonneg`,
  `ReSeSOp.inexactnessConsistencyLoss_eq_zero_iff`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2410_23061

namespace ReSeSOp

/-! ### Exact reference inexactnesses (`\eqref{eq:inexactnesses}`) -/

section ReferenceInexactness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Exact reference inexactness `\mathcal{E}_i = ‖A_eta s_ref - y_delta‖`
(`\eqref{eq:inexactnesses}`) measuring the discrepancy at a reference solution `s_ref`. -/
def refInexactness (A_eta : X →L[ℝ] Y) (y_delta : Y) (s_ref : X) : ℝ :=
  ‖A_eta s_ref - y_delta‖

/-- Definitional characterization of `ReSeSOp.refInexactness`. -/
theorem refInexactness_def (A_eta : X →L[ℝ] Y) (y_delta : Y) (s_ref : X) :
    refInexactness A_eta y_delta s_ref = ‖A_eta s_ref - y_delta‖ := rfl

@[simp, grind =]
theorem refInexactness_apply (A_eta : X →L[ℝ] Y) (y_delta : Y) (s_ref : X) :
    refInexactness A_eta y_delta s_ref = ‖A_eta s_ref - y_delta‖ := rfl

/-- Every reference inexactness is nonnegative. -/
theorem refInexactness_nonneg (A_eta : X →L[ℝ] Y) (y_delta : Y) (s_ref : X) :
    0 ≤ refInexactness A_eta y_delta s_ref := norm_nonneg _

/-- Upper bound `refInexactness A_eta y_delta s_ref ≤ η * ρ + δ` when
`s_ref ∈ bddSolutionSet A y ρ`, `‖A - A_eta‖ ≤ η` (`0 ≤ η`), and `‖y - y_delta‖ ≤ δ`. -/
theorem refInexactness_le_of_mem_bddSolutionSet {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hη : 0 ≤ η) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s_ref : X} (hs_ref : s_ref ∈ bddSolutionSet A y ρ) :
    refInexactness A_eta y_delta s_ref ≤ η * ρ + δ :=
  norm_inexact_apply_sub_le hη hA hy hs_ref

/-- For every `w ∈ Y`, `s_ref` belongs to the stripe
`H((A_eta)^* w, ⟪w, y_delta⟫_ℝ, refInexactness A_eta y_delta s_ref * ‖w‖)` (`line 379`). -/
theorem mem_stripe_refInexactness [CompleteSpace X] [CompleteSpace Y]
    (A_eta : X →L[ℝ] Y) (y_delta : Y) (s_ref : X) (w : Y) :
    s_ref ∈ stripe (A_eta.adjoint w) ⟪w, y_delta⟫_ℝ
      (refInexactness A_eta y_delta s_ref * ‖w‖) := by
  rw [mem_stripe_iff, ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right,
    refInexactness_apply, mul_comm]
  exact abs_real_inner_le_norm w (A_eta s_ref - y_delta)

end ReferenceInexactness

/-! ### Simultaneous multi-direction step and quadratic optimality system -/

section MultiDirectionStep

variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Residual vector `w_i(s) = A_eta i s - y_delta i` for subproblem `i`. -/
def subResidual (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i : ι) : Y :=
  A_eta i s - y_delta i

/-- Definitional characterization of `ReSeSOp.subResidual`. -/
theorem subResidual_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i : ι) :
    subResidual A_eta y_delta s i = A_eta i s - y_delta i := rfl

@[simp, grind =]
theorem subResidual_apply (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i : ι) :
    subResidual A_eta y_delta s i = A_eta i s - y_delta i := rfl

/-- Constant term `a_i = ‖w_i(s)‖^2 - E_i^2` in `\eqref{eq:quadratic_optimality_form}`
(`line 398`). -/
def quadConstTerm (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ) (s : X) (i : ι) : ℝ :=
  ‖subResidual A_eta y_delta s i‖ ^ 2 - (E i) ^ 2

/-- Definitional characterization of `ReSeSOp.quadConstTerm`. -/
theorem quadConstTerm_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ) (s : X)
    (i : ι) :
    quadConstTerm A_eta y_delta E s i = ‖subResidual A_eta y_delta s i‖ ^ 2 - (E i) ^ 2 := rfl

@[simp, grind =]
theorem quadConstTerm_apply (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ) (s : X)
    (i : ι) :
    quadConstTerm A_eta y_delta E s i = ‖subResidual A_eta y_delta s i‖ ^ 2 - (E i) ^ 2 := rfl

variable [CompleteSpace X] [CompleteSpace Y]

/-- Search direction `u_i(s) = (A_eta i)^* (A_eta i s - y_delta i)` for subproblem `i`. -/
def subSearchDir (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i : ι) : X :=
  (A_eta i).adjoint (subResidual A_eta y_delta s i)

/-- Definitional characterization of `ReSeSOp.subSearchDir`. -/
theorem subSearchDir_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i : ι) :
    subSearchDir A_eta y_delta s i = (A_eta i).adjoint (subResidual A_eta y_delta s i) := rfl

@[simp, grind =]
theorem subSearchDir_apply (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i : ι) :
    subSearchDir A_eta y_delta s i = (A_eta i).adjoint (subResidual A_eta y_delta s i) := rfl

/-- Simultaneous multi-direction update (`\eqref{eq:all_projection}`, `line 386`):
`s - ∑ i, κ i • u_i(s)`. -/
def multiDirStep [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X)
    (κ : ι → ℝ) : X :=
  s - ∑ i, κ i • subSearchDir A_eta y_delta s i

/-- Definitional characterization of `ReSeSOp.multiDirStep`. -/
theorem multiDirStep_def [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X)
    (κ : ι → ℝ) :
    multiDirStep A_eta y_delta s κ = s - ∑ i, κ i • subSearchDir A_eta y_delta s i := rfl

@[simp, grind =]
theorem multiDirStep_apply [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X)
    (κ : ι → ℝ) :
    multiDirStep A_eta y_delta s κ = s - ∑ i, κ i • subSearchDir A_eta y_delta s i := rfl

/-- Linear coefficient `(b_i)_j = -2 ⟪w_i(s), A_eta i (u_j(s))⟫_ℝ` in
`\eqref{eq:quadratic_optimality_form}` (`line 398`). -/
def quadLinearCoeff (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j : ι) : ℝ :=
  -2 * ⟪subResidual A_eta y_delta s i, A_eta i (subSearchDir A_eta y_delta s j)⟫_ℝ

/-- Definitional characterization of `ReSeSOp.quadLinearCoeff`. -/
theorem quadLinearCoeff_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j : ι) :
    quadLinearCoeff A_eta y_delta s i j =
      -2 * ⟪subResidual A_eta y_delta s i, A_eta i (subSearchDir A_eta y_delta s j)⟫_ℝ := rfl

@[simp, grind =]
theorem quadLinearCoeff_apply (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j : ι) :
    quadLinearCoeff A_eta y_delta s i j =
      -2 * ⟪subResidual A_eta y_delta s i, A_eta i (subSearchDir A_eta y_delta s j)⟫_ℝ := rfl

/-- Quadratic matrix entry `(C_i)_{j,l} = ⟪A_eta i (u_j(s)), A_eta i (u_l(s))⟫_ℝ` in
`\eqref{eq:quadratic_optimality_form}` (`line 398`). -/
def quadMatrixCoeff (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j l : ι) : ℝ :=
  ⟪A_eta i (subSearchDir A_eta y_delta s j), A_eta i (subSearchDir A_eta y_delta s l)⟫_ℝ

/-- Definitional characterization of `ReSeSOp.quadMatrixCoeff`. -/
theorem quadMatrixCoeff_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j l : ι) :
    quadMatrixCoeff A_eta y_delta s i j l =
      ⟪A_eta i (subSearchDir A_eta y_delta s j), A_eta i (subSearchDir A_eta y_delta s l)⟫_ℝ := rfl

@[simp, grind =]
theorem quadMatrixCoeff_apply (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j l : ι) :
    quadMatrixCoeff A_eta y_delta s i j l =
      ⟪A_eta i (subSearchDir A_eta y_delta s j), A_eta i (subSearchDir A_eta y_delta s l)⟫_ℝ := rfl

/-- The quadratic Gram matrix `C_i` is symmetric in `(j, l)`. -/
theorem quadMatrixCoeff_symm (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s : X) (i j l : ι) :
    quadMatrixCoeff A_eta y_delta s i j l = quadMatrixCoeff A_eta y_delta s i l j :=
  real_inner_comm _ _

/-- Quadratic optimality form `a_i + κᵀ b_i + κᵀ C_i κ` (`\eqref{eq:quadratic_optimality_form}`,
`line 396`) for subproblem `i`. -/
def quadSystemEval [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ)
    (s : X) (κ : ι → ℝ) (i : ι) : ℝ :=
  quadConstTerm A_eta y_delta E s i +
    ∑ j, κ j * quadLinearCoeff A_eta y_delta s i j +
    ∑ j, ∑ l, κ j * quadMatrixCoeff A_eta y_delta s i j l * κ l

/-- Definitional characterization of `ReSeSOp.quadSystemEval`. -/
theorem quadSystemEval_def [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ)
    (s : X) (κ : ι → ℝ) (i : ι) :
    quadSystemEval A_eta y_delta E s κ i =
      quadConstTerm A_eta y_delta E s i +
        ∑ j, κ j * quadLinearCoeff A_eta y_delta s i j +
        ∑ j, ∑ l, κ j * quadMatrixCoeff A_eta y_delta s i j l * κ l := rfl

@[simp, grind =]
theorem quadSystemEval_apply [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ)
    (s : X) (κ : ι → ℝ) (i : ι) :
    quadSystemEval A_eta y_delta E s κ i =
      quadConstTerm A_eta y_delta E s i +
        ∑ j, κ j * quadLinearCoeff A_eta y_delta s i j +
        ∑ j, ∑ l, κ j * quadMatrixCoeff A_eta y_delta s i j l * κ l := rfl

/-- Exact quadratic expansion of `‖subResidual A_eta y_delta (multiDirStep ...) i‖^2 - (E i)^2`
(`\eqref{eq:quadratic_optimality_form}`). -/
theorem norm_subResidual_multiDirStep_sq_eq [Fintype ι] (A_eta : ι → X →L[ℝ] Y)
    (y_delta : ι → Y) (E : ι → ℝ) (s : X) (κ : ι → ℝ) (i : ι) :
    ‖subResidual A_eta y_delta (multiDirStep A_eta y_delta s κ) i‖ ^ 2 - (E i) ^ 2 =
      quadSystemEval A_eta y_delta E s κ i := by
  set w := subResidual A_eta y_delta s i
  set v : Finset ι → Y := fun t ↦ ∑ j ∈ t, κ j • A_eta i (subSearchDir A_eta y_delta s j)
  have hres : subResidual A_eta y_delta (multiDirStep A_eta y_delta s κ) i = w - v Finset.univ := by
    simp only [subResidual_apply, multiDirStep_apply, map_sub, map_sum, map_smul, w, v]
    abel
  have hlin : -2 * ⟪w, v Finset.univ⟫_ℝ = ∑ j, κ j * quadLinearCoeff A_eta y_delta s i j := by
    dsimp only [v]
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, quadLinearCoeff_apply]
    ring
  have hquad : ‖v Finset.univ‖ ^ 2 =
      ∑ j, ∑ l, κ j * quadMatrixCoeff A_eta y_delta s i j l * κ l := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, quadMatrixCoeff_apply]
    ring
  rw [hres, norm_sub_sq_real, quadSystemEval_apply, quadConstTerm_apply]
  linarith

/-- Equivalence between `‖w_i(s_next)‖ = E_i` (for `0 ≤ E_i`) and solving the `i`-th quadratic
optimality equation `quadSystemEval A_eta y_delta E s κ i = 0`
(`\eqref{eq:quadratic_optimality_form}`). -/
theorem norm_subResidual_multiDirStep_eq_iff_quadSystemEval_eq_zero [Fintype ι]
    (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) {E : ι → ℝ} (s : X) (κ : ι → ℝ) {i : ι}
    (hEi : 0 ≤ E i) :
    ‖subResidual A_eta y_delta (multiDirStep A_eta y_delta s κ) i‖ = E i ↔
      quadSystemEval A_eta y_delta E s κ i = 0 := by
  rw [← norm_subResidual_multiDirStep_sq_eq, sub_eq_zero]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hnonneg : 0 ≤ ‖subResidual A_eta y_delta (multiDirStep A_eta y_delta s κ) i‖ :=
    norm_nonneg _
  nlinarith

end MultiDirectionStep

/-! ### Consistency manifold `\mathcal{D}` and augmented regularized system -/

section ConsistencyAndAugmentedSystem

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The ReSeSOp consistency manifold `{s ∈ X | ∀ i, ‖A_eta i s - y_delta i‖ = E i}`
(`line 510`). -/
def consistencyManifold (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ) : Set X :=
  {s | ∀ i, ‖A_eta i s - y_delta i‖ = E i}

/-- Definitional characterization of `ReSeSOp.consistencyManifold`. -/
theorem consistencyManifold_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ) :
    consistencyManifold A_eta y_delta E = {s | ∀ i, ‖A_eta i s - y_delta i‖ = E i} := rfl

@[simp, grind =]
theorem mem_consistencyManifold_iff {A_eta : ι → X →L[ℝ] Y} {y_delta : ι → Y} {E : ι → ℝ}
    {s : X} :
    s ∈ consistencyManifold A_eta y_delta E ↔ ∀ i, ‖A_eta i s - y_delta i‖ = E i := Iff.rfl

/-- The bounded ReSeSOp solution space
`\mathcal{D} = {s ∈ X ∩ B_ρ(0) | ∀ i, ‖A_eta i s - y_delta i‖ = E i}` (`line 406`). -/
def bddConsistencyManifold (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ)
    (ρ : ℝ) : Set X :=
  consistencyManifold A_eta y_delta E ∩ Metric.ball 0 ρ

/-- Definitional characterization of `ReSeSOp.bddConsistencyManifold`. -/
theorem bddConsistencyManifold_def (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (E : ι → ℝ)
    (ρ : ℝ) :
    bddConsistencyManifold A_eta y_delta E ρ =
      consistencyManifold A_eta y_delta E ∩ Metric.ball 0 ρ := rfl

@[simp, grind =]
theorem mem_bddConsistencyManifold_iff {A_eta : ι → X →L[ℝ] Y} {y_delta : ι → Y} {E : ι → ℝ}
    {ρ : ℝ} {s : X} :
    s ∈ bddConsistencyManifold A_eta y_delta E ρ ↔
      (∀ i, ‖A_eta i s - y_delta i‖ = E i) ∧ ‖s‖ < ρ := by
  simp [bddConsistencyManifold_def, Metric.mem_ball, dist_zero_right]

/-- Any reference element `s_ref` belongs to `consistencyManifold` for its own exact reference
inexactnesses `refInexactness (A_eta i) (y_delta i) s_ref`. -/
theorem ref_mem_consistencyManifold (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) (s_ref : X) :
    s_ref ∈ consistencyManifold A_eta y_delta
      (fun i ↦ refInexactness (A_eta i) (y_delta i) s_ref) :=
  fun _ ↦ rfl

/-- When `‖s_ref‖ < ρ`, `s_ref` belongs to `bddConsistencyManifold` for its exact reference
inexactnesses. -/
theorem ref_mem_bddConsistencyManifold (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y) {s_ref : X}
    {ρ : ℝ} (hρ : ‖s_ref‖ < ρ) :
    s_ref ∈ bddConsistencyManifold A_eta y_delta
      (fun i ↦ refInexactness (A_eta i) (y_delta i) s_ref) ρ :=
  mem_bddConsistencyManifold_iff.mpr ⟨fun _ ↦ rfl, hρ⟩

/-- Augmented forward operator `\tilde{\mathcal{A}} = (\mathcal{A}^\eta, R)^T`
(`\eqref{eq_augmentedsystem}`, `lines 408–411`) in the Hilbert direct sum `WithLp 2 (Y × Z)`. -/
def augmentedForwardOp (A_eta : X →L[ℝ] Y) (R : X →L[ℝ] Z) : X →L[ℝ] WithLp 2 (Y × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm ∘L A_eta.prod R

/-- Definitional characterization of `ReSeSOp.augmentedForwardOp`. -/
theorem augmentedForwardOp_def (A_eta : X →L[ℝ] Y) (R : X →L[ℝ] Z) :
    augmentedForwardOp A_eta R =
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm ∘L A_eta.prod R := rfl

@[simp, grind =]
theorem augmentedForwardOp_apply (A_eta : X →L[ℝ] Y) (R : X →L[ℝ] Z) (s : X) :
    augmentedForwardOp A_eta R s = WithLp.toLp 2 (A_eta s, R s) := rfl

/-- Augmented data vector `\tilde{y} = (y^\delta, 0)^T` (`\eqref{eq_augmentedsystem}`,
`lines 412–415`) in `WithLp 2 (Y × Z)`. -/
def augmentedData (y_delta : Y) : WithLp 2 (Y × Z) :=
  WithLp.toLp 2 (y_delta, 0)

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [InnerProductSpace ℝ Z] in
/-- Definitional characterization of `ReSeSOp.augmentedData`. -/
theorem augmentedData_def (y_delta : Y) :
    (augmentedData y_delta : WithLp 2 (Y × Z)) = WithLp.toLp 2 (y_delta, 0) := rfl

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [InnerProductSpace ℝ Z] in
@[simp, grind =]
theorem augmentedData_apply (y_delta : Y) :
    (augmentedData y_delta : WithLp 2 (Y × Z)) = WithLp.toLp 2 (y_delta, 0) := rfl

/-- Residual of the augmented system `\tilde{\mathcal{A}} s - \tilde{y}`. -/
theorem augmentedForwardOp_sub_augmentedData (A_eta : X →L[ℝ] Y) (R : X →L[ℝ] Z) (y_delta : Y)
    (s : X) :
    augmentedForwardOp A_eta R s - augmentedData y_delta =
      WithLp.toLp 2 (A_eta s - y_delta, R s) := by
  apply (WithLp.equiv 2 (Y × Z)).injective
  simp [augmentedForwardOp_apply, augmentedData_apply]

/-- Adjoint of `augmentedForwardOp A_eta R` on `WithLp 2 (Y × Z)`:
`\tilde{\mathcal{A}}^* (w, w_R) = (\mathcal{A}^\eta)^* w + R^* w_R`. -/
theorem augmentedForwardOp_adjoint_apply [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (A_eta : X →L[ℝ] Y) (R : X →L[ℝ] Z) (w : Y) (w_R : Z) :
    (augmentedForwardOp A_eta R).adjoint (WithLp.toLp 2 (w, w_R)) =
      A_eta.adjoint w + R.adjoint w_R := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, augmentedForwardOp_apply, WithLp.prod_inner_apply,
    inner_add_left, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left]

/-- Characterization of an `R`-regularized solution in `\mathcal{D}` with regularization
inexactness bound `‖R s‖ ≤ E_R` (`line 417`). -/
theorem mem_regularizedConsistencySet_iff (A_eta : ι → X →L[ℝ] Y) (R : X →L[ℝ] Z)
    (y_delta : ι → Y) (E : ι → ℝ) (ρ E_R : ℝ) (s : X) :
    s ∈ bddConsistencyManifold A_eta y_delta E ρ ∧ ‖R s‖ ≤ E_R ↔
      s ∈ Metric.ball 0 ρ ∧ (∀ i, ‖A_eta i s - y_delta i‖ = E i) ∧ ‖R s - 0‖ ≤ E_R := by
  simp only [mem_bddConsistencyManifold_iff, Metric.mem_ball, dist_zero_right, sub_zero]
  tauto

end ConsistencyAndAugmentedSystem

/-! ### Learned ReSeSOp algorithm (Algorithm 2 and Figure 1) -/

section LearnedAlgorithm

variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single unrolled iteration of Learned ReSeSOp: computes residuals `w_i^{(k)}`, search
directions `u_i^{(k)}`, current inexactnesses `\mathcal{E}_i^{(k)}`, evaluates `net` on
`(s^{(k)}, \kappa^{(k-1)}, \mathcal{E}^{(k)}, u^{(k)})` returning `(R^{(k)}, \kappa^{(k)})`, and
updates `s^{(k+1)} = s^{(k)} - R^{(k)} - \sum_i \kappa_i^{(k)} u_i^{(k)}`. -/
def learnedReSeSOpStep [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (net : X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (state : X × (ι → ℝ)) : X × (ι → ℝ) :=
  let w := subResidual A_eta y state.1
  let u := subSearchDir A_eta y state.1
  let out := net state.1 state.2 (fun i ↦ ‖w i‖) u
  (state.1 - out.1 - ∑ i, out.2 i • u i, out.2)

/-- Definitional characterization of `ReSeSOp.learnedReSeSOpStep`. -/
theorem learnedReSeSOpStep_def [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (net : X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (state : X × (ι → ℝ)) :
    learnedReSeSOpStep A_eta y net state =
      let w := subResidual A_eta y state.1
      let u := subSearchDir A_eta y state.1
      let out := net state.1 state.2 (fun i ↦ ‖w i‖) u
      (state.1 - out.1 - ∑ i, out.2 i • u i, out.2) := rfl

@[simp, grind =]
theorem learnedReSeSOpStep_apply [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (net : X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (state : X × (ι → ℝ)) :
    learnedReSeSOpStep A_eta y net state =
      let w := subResidual A_eta y state.1
      let u := subSearchDir A_eta y state.1
      let out := net state.1 state.2 (fun i ↦ ‖w i‖) u
      (state.1 - out.1 - ∑ i, out.2 i • u i, out.2) := rfl

/-- The primal iterate update in `learnedReSeSOpStep` equals the simultaneous multi-direction step
`multiDirStep` minus the learned regularization term `R^{(k)}`. -/
theorem learnedReSeSOpStep_eq_multiDirStep_sub [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (net : X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (state : X × (ι → ℝ)) :
    (learnedReSeSOpStep A_eta y net state).1 =
      multiDirStep A_eta y state.1
          (net state.1 state.2 (fun i ↦ ‖subResidual A_eta y state.1 i‖)
            (subSearchDir A_eta y state.1)).2 -
        (net state.1 state.2 (fun i ↦ ‖subResidual A_eta y state.1 i‖)
          (subSearchDir A_eta y state.1)).1 := by
  simp only [learnedReSeSOpStep_apply, multiDirStep_apply]
  abel

/-- When `R^{(k)} = 0`, `learnedReSeSOpStep` reduces to `multiDirStep`
(`\eqref{eq:all_projection}`). -/
theorem learnedReSeSOpStep_eq_multiDirStep_of_regTerm_eq_zero [Fintype ι]
    (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (net : X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (state : X × (ι → ℝ))
    (hreg : (net state.1 state.2 (fun i ↦ ‖subResidual A_eta y state.1 i‖)
      (subSearchDir A_eta y state.1)).1 = 0) :
    (learnedReSeSOpStep A_eta y net state).1 =
      multiDirStep A_eta y state.1
        (net state.1 state.2 (fun i ↦ ‖subResidual A_eta y state.1 i‖)
          (subSearchDir A_eta y state.1)).2 := by
  rw [learnedReSeSOpStep_eq_multiDirStep_sub, hreg, sub_zero]

/-- Unrolled `k`-step state trace of Learned ReSeSOp, initialized at `(s_init, fun _ ↦ 1)`. -/
def learnedReSeSOpTrace [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) : ℕ → X × (ι → ℝ)
  | 0 => (s_init, fun _ ↦ 1)
  | k + 1 => learnedReSeSOpStep A_eta y (nets k) (learnedReSeSOpTrace A_eta y nets s_init k)

@[simp, grind =]
theorem learnedReSeSOpTrace_zero [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) :
    learnedReSeSOpTrace A_eta y nets s_init 0 = (s_init, fun _ ↦ 1) := rfl

@[simp, grind =]
theorem learnedReSeSOpTrace_succ [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (k : ℕ) :
    learnedReSeSOpTrace A_eta y nets s_init (k + 1) =
      learnedReSeSOpStep A_eta y (nets k) (learnedReSeSOpTrace A_eta y nets s_init k) := rfl

/-- Predicted reconstruction `s^{\mathrm{pred}} = s^{(N^{\mathrm{iter}}+1)}` returned after
`N_iter` unrolled Learned ReSeSOp steps. -/
def learnedReSeSOpPred [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (N_iter : ℕ) : X :=
  (learnedReSeSOpTrace A_eta y nets s_init N_iter).1

/-- Definitional characterization of `ReSeSOp.learnedReSeSOpPred`. -/
theorem learnedReSeSOpPred_def [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (N_iter : ℕ) :
    learnedReSeSOpPred A_eta y nets s_init N_iter =
      (learnedReSeSOpTrace A_eta y nets s_init N_iter).1 := rfl

@[simp, grind =]
theorem learnedReSeSOpPred_apply [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (N_iter : ℕ) :
    learnedReSeSOpPred A_eta y nets s_init N_iter =
      (learnedReSeSOpTrace A_eta y nets s_init N_iter).1 := rfl

/-- Predicted output inexactnesses `\mathcal{E}_i^{(N^{\mathrm{iter}}+1)} =
\|\mathcal{A}_i^\eta s^{\mathrm{pred}} - y_i\|` evaluated at the final reconstruction. -/
def learnedReSeSOpOutInexactness [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (N_iter : ℕ) (i : ι) : ℝ :=
  refInexactness (A_eta i) (y i) (learnedReSeSOpPred A_eta y nets s_init N_iter)

/-- Definitional characterization of `ReSeSOp.learnedReSeSOpOutInexactness`. -/
theorem learnedReSeSOpOutInexactness_def [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (N_iter : ℕ) (i : ι) :
    learnedReSeSOpOutInexactness A_eta y nets s_init N_iter i =
      refInexactness (A_eta i) (y i) (learnedReSeSOpPred A_eta y nets s_init N_iter) := rfl

@[simp, grind =]
theorem learnedReSeSOpOutInexactness_apply [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y : ι → Y)
    (nets : ℕ → X → (ι → ℝ) → (ι → ℝ) → (ι → X) → X × (ι → ℝ))
    (s_init : X) (N_iter : ℕ) (i : ι) :
    learnedReSeSOpOutInexactness A_eta y nets s_init N_iter i =
      ‖A_eta i (learnedReSeSOpPred A_eta y nets s_init N_iter) - y i‖ := rfl

end LearnedAlgorithm

/-! ### Inexactness consistency training loss (`\eqref{eq:LossE}`) -/

section TrainingLoss

variable {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Training consistency loss `\mathcal{L}_{\mathcal{E}} = \sum_i (\mathcal{E}_i -
\|y_i^\delta - \mathcal{A}_i^\eta s^{\mathrm{pred}}\|)^2` (`\eqref{eq:LossE}`, `line 508`). -/
def inexactnessConsistencyLoss [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y)
    (E : ι → ℝ) (s_pred : X) : ℝ :=
  ∑ i, (E i - ‖y_delta i - A_eta i s_pred‖) ^ 2

/-- Definitional characterization of `ReSeSOp.inexactnessConsistencyLoss`. -/
theorem inexactnessConsistencyLoss_def [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y)
    (E : ι → ℝ) (s_pred : X) :
    inexactnessConsistencyLoss A_eta y_delta E s_pred =
      ∑ i, (E i - ‖y_delta i - A_eta i s_pred‖) ^ 2 := rfl

@[simp, grind =]
theorem inexactnessConsistencyLoss_apply [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y)
    (E : ι → ℝ) (s_pred : X) :
    inexactnessConsistencyLoss A_eta y_delta E s_pred =
      ∑ i, (E i - ‖y_delta i - A_eta i s_pred‖) ^ 2 := rfl

/-- The inexactness consistency loss `\mathcal{L}_{\mathcal{E}}` is always nonnegative. -/
theorem inexactnessConsistencyLoss_nonneg [Fintype ι] (A_eta : ι → X →L[ℝ] Y) (y_delta : ι → Y)
    (E : ι → ℝ) (s_pred : X) :
    0 ≤ inexactnessConsistencyLoss A_eta y_delta E s_pred :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero consistency loss `\mathcal{L}_{\mathcal{E}}(s^{\mathrm{pred}}) = 0` characterizes
membership of `s^{\mathrm{pred}}` in `consistencyManifold` (`lines 508–510`). -/
theorem inexactnessConsistencyLoss_eq_zero_iff [Fintype ι] (A_eta : ι → X →L[ℝ] Y)
    (y_delta : ι → Y) (E : ι → ℝ) (s_pred : X) :
    inexactnessConsistencyLoss A_eta y_delta E s_pred = 0 ↔
      s_pred ∈ consistencyManifold A_eta y_delta E := by
  rw [inexactnessConsistencyLoss_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), mem_consistencyManifold_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    rw [sub_eq_zero, norm_sub_rev] at hi
    exact hi.symm
  · rw [norm_sub_rev, h i, sub_self, sq, mul_zero]

end TrainingLoss

/-! ### Non-vacuity witness -/

section Witnesses

/-- Joint non-vacuity witness on any nontrivial real Hilbert space `X`: constructs a two-subproblem
system (`ι = Fin 2`) with distinct forward operators `A_eta 0 ≠ A_eta 1`, ground-truth `s_ref`,
initial iterate `s_init`, and optimal step sizes `κ` solving `quadSystemEval = 0` so that the
one-step Learned ReSeSOp prediction `s_pred` lies in `bddConsistencyManifold` and achieves
`inexactnessConsistencyLoss = 0`. -/
theorem exists_nontrivial_learnedReSeSOp_witness (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (A_eta : Fin 2 → X →L[ℝ] X) (y_delta : Fin 2 → X) (E κ : Fin 2 → ℝ)
      (s_ref s_init : X),
      A_eta 0 ≠ A_eta 1 ∧
      (∀ i, 0 < E i) ∧
      (∀ i, E i = refInexactness (A_eta i) (y_delta i) s_ref) ∧
      (∀ i, quadSystemEval A_eta y_delta E s_init κ i = 0) ∧
      let nets : ℕ → X → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → X) → X × (Fin 2 → ℝ) :=
        fun _ _ _ _ _ ↦ (0, κ)
      let s_pred := learnedReSeSOpPred A_eta y_delta nets s_init 1
      s_pred ∈ bddConsistencyManifold A_eta y_delta E 2 ∧
      inexactnessConsistencyLoss A_eta y_delta E s_pred = 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u : X := (‖x₀‖⁻¹ : ℝ) • x₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx₀_pos.ne']
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  let A_eta : Fin 2 → X →L[ℝ] X :=
    ![(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X, (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ X]
  let y_delta : Fin 2 → X := ![(1 / 4 : ℝ) • u, (1 / 2 : ℝ) • u]
  let s_ref : X := (1 : ℝ) • u
  let s_init : X := (2 : ℝ) • u
  let E : Fin 2 → ℝ := fun i ↦ refInexactness (A_eta i) (y_delta i) s_ref
  let κ : Fin 2 → ℝ := ![(4 / 3 : ℝ), (2 / 3 : ℝ)]
  have hA_ne : A_eta 0 ≠ A_eta 1 := by
    intro h
    have h_apply : A_eta 0 u = A_eta 1 u := congrArg (fun f ↦ f u) h
    simp only [A_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_apply, ContinuousLinearMap.id_apply] at h_apply
    have hsub : (3 / 4 : ℝ) • u - (1 / 2 : ℝ) • u = 0 := sub_eq_zero.mpr h_apply.symm
    rw [← sub_smul] at hsub
    norm_num at hsub
    exact hu_ne hsub
  have hE0 : E 0 = 1 / 4 := by
    have hval : A_eta 0 s_ref - y_delta 0 = (1 / 4 : ℝ) • u := by
      simp only [A_eta, s_ref, y_delta, Matrix.cons_val_zero,
        smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← sub_smul]
      norm_num
    simp only [E, refInexactness_apply, hval, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hE1 : E 1 = 1 / 4 := by
    have hval : A_eta 1 s_ref - y_delta 1 = (1 / 4 : ℝ) • u := by
      simp only [A_eta, s_ref, y_delta, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← sub_smul]
      norm_num
    simp only [E, refInexactness_apply, hval, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hE_pos : ∀ i, 0 < E i := by
    intro i
    fin_cases i <;> simp [hE0, hE1]
  have hadj_smul : ∀ (c : ℝ) (v : X),
      ((c : ℝ) • ContinuousLinearMap.id ℝ X).adjoint v = c • v := by
    intro c v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right]
  have hstep_eq : multiDirStep A_eta y_delta s_init κ = s_ref := by
    have hw0 : subResidual A_eta y_delta s_init 0 = (3 / 4 : ℝ) • u := by
      simp only [subResidual_apply, A_eta, s_init, y_delta, Matrix.cons_val_zero,
        smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← sub_smul]
      norm_num
    have hw1 : subResidual A_eta y_delta s_init 1 = (1 : ℝ) • u := by
      simp only [subResidual_apply, A_eta, s_init, y_delta, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, ← sub_smul]
      norm_num
    have hu0 : subSearchDir A_eta y_delta s_init 0 = (3 / 8 : ℝ) • u := by
      simp only [subSearchDir_apply, hw0, A_eta, Matrix.cons_val_zero, hadj_smul, smul_smul]
      norm_num
    have hu1 : subSearchDir A_eta y_delta s_init 1 = (3 / 4 : ℝ) • u := by
      simp only [subSearchDir_apply, hw1, A_eta, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hadj_smul, smul_smul]
      norm_num
    rw [multiDirStep_apply, Fin.sum_univ_two, hu0, hu1]
    simp only [s_init, s_ref, κ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_smul, ← add_smul, ← sub_smul]
    norm_num
  have hquad : ∀ i, quadSystemEval A_eta y_delta E s_init κ i = 0 := by
    intro i
    rw [← norm_subResidual_multiDirStep_eq_iff_quadSystemEval_eq_zero A_eta y_delta s_init κ
      (hE_pos i).le, hstep_eq]
    rfl
  let nets : ℕ → X → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → X) → X × (Fin 2 → ℝ) :=
    fun _ _ _ _ _ ↦ (0, κ)
  have hpred : learnedReSeSOpPred A_eta y_delta nets s_init 1 = s_ref := by
    rw [learnedReSeSOpPred_apply, learnedReSeSOpTrace_succ, learnedReSeSOpTrace_zero,
      learnedReSeSOpStep_eq_multiDirStep_of_regTerm_eq_zero A_eta y_delta (nets 0)
        (s_init, fun _ ↦ 1) rfl]
    exact hstep_eq
  have hmem : learnedReSeSOpPred A_eta y_delta nets s_init 1 ∈
      bddConsistencyManifold A_eta y_delta E 2 := by
    rw [hpred]
    refine ref_mem_bddConsistencyManifold A_eta y_delta ?_
    simp only [s_ref, norm_smul, hu, mul_one, Real.norm_of_nonneg zero_le_one]
    norm_num
  have hloss : inexactnessConsistencyLoss A_eta y_delta E
      (learnedReSeSOpPred A_eta y_delta nets s_init 1) = 0 :=
    (inexactnessConsistencyLoss_eq_zero_iff A_eta y_delta E _).mpr
      (mem_bddConsistencyManifold_iff.mp hmem).1
  exact ⟨A_eta, y_delta, E, κ, s_ref, s_init, hA_ne, hE_pos, fun _ ↦ rfl, hquad, hmem, hloss⟩

end Witnesses

end ReSeSOp

end Papers.arxiv_2410_23061
