module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu,
   and Chaoyue Zhao, "A Distributionally Robust Optimization Framework for Stochastic Assessment
   of Power System Flexibility in Economic Dispatch", arXiv:2407.14947 (v1),
   https://arxiv.org/abs/2407.14947v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2407_14947.StochasticDuality

import PaperLib.Optimization.Benders.IntegerLShaped
import Mathlib.Analysis.Convex.KreinMilman

/-!
# McCormick Master Reformulation, Extreme Cut Pools, and Finite Cutting-Plane Convergence

Formalization under standard Lean axioms of dual box-bound sufficiency, McCormick master
projection, extreme-point MILP cut generation, and finite cutting-plane convergence for the
distributionally robust power system flexibility framework of Zhao, Fan, Ding, Liu, and Zhao
(`arXiv:2407.14947v1`, Section II-C, lines 186–226):

1. **Dual box-bound sufficiency (`-K ≤ γ ≤ K`)**: `Papers.arxiv_2407_14947.sumCoordLipBound` and
   exactness of restricting moment multipliers `γ` to `[-K, K]^B` whenever
   `∀ b, coordLipBound M b ≤ K` (`0 ≤ K`), for both `phi` and `phiNonneg`.
2. **McCormick envelope zero-gap projection and master attainment**: perspective recovery
   `Optimization.vecPerspectiveRecover lam w` from
   `Papers.arxiv_2407_14947.IsMcCormickMasterFeasible` to
   `Papers.arxiv_2407_14947.IsBilinearMasterFeasible`, zero-gap identity
   `mcCormickMasterOpt = bilinearMasterOpt`, `IsGreatest` attainment for arbitrary cut sets,
   cut-accumulation antitonicity, empty-cut initialization `mcCormickMasterOpt ... ∅ = 1`, and
   interior fiber mismatch witnesses.
3. **Extreme-point MILP cut pool and finite cutting-plane convergence**: canonical Glover split
   constructors `Papers.arxiv_2407_14947.mkMilpVarsFromSplit` and
   `Papers.arxiv_2407_14947.mkMilpVarsFromSplitVec`, lifted split dual polytopes
   `Papers.arxiv_2407_14947.splitDualPolytopeEq` and
   `Papers.arxiv_2407_14947.splitDualPolytopeLiteral` presented as `Matrix.halfspacePolyhedron`s
   with finite extreme points, Krein–Milman attainment, finite cut pools
   `Papers.arxiv_2407_14947.extremeMilpCutPoolEq` and
   `Papers.arxiv_2407_14947.extremeMilpCutPoolLiteral`, stopping-check optimality, strict cut
   separation, and finite cutting-plane termination.

## Main declarations

- `Papers.arxiv_2407_14947.sumCoordLipBound`,
  `Papers.arxiv_2407_14947.coordLipBound_le_sumCoordLipBound`,
  `Papers.arxiv_2407_14947.sumCoordLipBound_nonneg`,
  `Papers.arxiv_2407_14947.exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolation`,
  `Papers.arxiv_2407_14947.exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolationNonneg`,
  `Papers.arxiv_2407_14947.isStoFlexFeasible_iff_exists_mem_Icc_meanDualObj_le`,
  `Papers.arxiv_2407_14947.isStoFlexFeasibleNonneg_iff_exists_mem_Icc_meanDualObj_le`,
  `Papers.arxiv_2407_14947.isStoFlexFeasible_iff_exists_mem_Icc_of_sumCoordLipBound_le`,
  `Papers.arxiv_2407_14947.isStoFlexFeasibleNonneg_iff_exists_mem_Icc_of_sumCoordLipBound_le`.
- `Papers.arxiv_2407_14947.isBilinearMasterFeasible_vecPerspectiveRecover`,
  `Papers.arxiv_2407_14947.exists_isMcCormickMasterFeasible_iff_exists_isBilinearMasterFeasible`,
  `Papers.arxiv_2407_14947.bilinearMasterOpt`, `Papers.arxiv_2407_14947.mcCormickMasterOpt`,
  `Papers.arxiv_2407_14947.mcCormickMasterOpt_eq_bilinearMasterOpt`,
  `Papers.arxiv_2407_14947.exists_isGreatest_bilinearMaster`,
  `Papers.arxiv_2407_14947.exists_isGreatest_mcCormickMaster`,
  `Papers.arxiv_2407_14947.mcCormickMasterOpt_anti_cuts`,
  `Papers.arxiv_2407_14947.bilinearMasterOpt_anti_cuts`,
  `Papers.arxiv_2407_14947.isMcCormickMasterFeasible_empty_one`,
  `Papers.arxiv_2407_14947.mcCormickMasterOpt_empty`,
  `Papers.arxiv_2407_14947.bilinearMasterOpt_empty`,
  `Papers.arxiv_2407_14947.exists_mcCormickMasterFeasible_smul_ne`.
- `Papers.arxiv_2407_14947.mkMilpVarsFromSplit`,
  `Papers.arxiv_2407_14947.mkMilpVarsFromSplitVec`,
  `Papers.arxiv_2407_14947.isMilpLinearCons_mkMilpVarsFromSplit`,
  `Papers.arxiv_2407_14947.eq_mkMilpVarsFromSplit_of_isMilpLinearCons`,
  `Papers.arxiv_2407_14947.milpSubproblemObj_mkMilpVarsFromSplit`,
  `Papers.arxiv_2407_14947.splitDualPolytopeEq`,
  `Papers.arxiv_2407_14947.splitDualPolytopeLiteral`,
  `Papers.arxiv_2407_14947.splitDualPolytopeEq_eq_halfspacePolyhedron`,
  `Papers.arxiv_2407_14947.splitDualPolytopeLiteral_eq_halfspacePolyhedron`,
  `Papers.arxiv_2407_14947.finite_extremePoints_splitDualPolytopeEq`,
  `Papers.arxiv_2407_14947.finite_extremePoints_splitDualPolytopeLiteral`,
  `Papers.arxiv_2407_14947.extremeMilpCutPoolEq`,
  `Papers.arxiv_2407_14947.extremeMilpCutPoolLiteral`,
  `Papers.arxiv_2407_14947.finite_extremeMilpCutPoolEq`,
  `Papers.arxiv_2407_14947.finite_extremeMilpCutPoolLiteral`,
  `Papers.arxiv_2407_14947.exists_mem_extremeMilpCutPoolEq_ge`,
  `Papers.arxiv_2407_14947.sSup_milpSubproblemObj_extremeMilpCutPoolEq_eq`,
  `Papers.arxiv_2407_14947.exists_mem_extremeMilpCutPoolLiteral_ge`,
  `Papers.arxiv_2407_14947.sSup_milpSubproblemObj_extremeMilpCutPoolLiteral_eq`,
  `Papers.arxiv_2407_14947.fullMasterFeasible_of_stopping_check`,
  `Papers.arxiv_2407_14947.exists_new_extreme_cut_of_not_stopping_check`,
  `Papers.arxiv_2407_14947.cuttingPlane_mcCormick_finite_termination`,
  `Papers.arxiv_2407_14947.exists_cuttingPlane_mcCormick_trajectory`.

## Source correspondence

- `arXiv:2407.14947v1`, Section II-C:
  - `\label{minmax}` and line 212: `sumCoordLipBound`,
    `exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolation`,
    `isStoFlexFeasible_iff_exists_mem_Icc_meanDualObj_le`.
  - `\label{finalmas}`, `\label{step1}`:
    `isBilinearMasterFeasible_vecPerspectiveRecover`, `bilinearMasterOpt`, `mcCormickMasterOpt`,
    `mcCormickMasterOpt_eq_bilinearMasterOpt`, `exists_isGreatest_mcCormickMaster`,
    `mcCormickMasterOpt_anti_cuts`, `mcCormickMasterOpt_empty`.
  - `\label{RDFEA}`, lines 216–225:
    `mkMilpVarsFromSplit`, `splitDualPolytopeEq`, `splitDualPolytopeLiteral`,
    `extremeMilpCutPoolEq`, `extremeMilpCutPoolLiteral`, `fullMasterFeasible_of_stopping_check`,
    `exists_new_extreme_cut_of_not_stopping_check`, `cuttingPlane_mcCormick_finite_termination`,
    `exists_cuttingPlane_mcCormick_trajectory`.

## Formalization Notes

- In line 212, restricting unrestricted `γ` to `-K ≤ γ ≤ K` is described as
  a relaxation; whenever `∀ b, coordLipBound M b ≤ K` with `0 ≤ K` (in particular
  `sumCoordLipBound M ≤ K`), coordinatewise clamping onto `[-K, K]` preserves the exact minimax
  dual optimum with zero relaxation gap.
- In `(13)–(14)`, `γ` enters the McCormick master LP only
  through `(14a)–(14b)` and need not equal `w / λ` along interior fibers `0 < λ < 1`
  (`exists_mcCormickMasterFeasible_smul_ne`); evaluating `(12)` at
  `γ̂ = Optimization.vecPerspectiveRecover λ w` satisfies `λ • γ̂ = w` and yields zero gap between
  the McCormick and bilinear master problems.
- As recorded in `Defs.lean`, `(9b)` writes `A₁ᵀ μ + A₂ᵀ ν ≤ 0` (`x ≥ 0`) whereas `(3)` has
  unrestricted `x` (`A₁ᵀ μ + A₂ᵀ ν = 0`); both `extremeMilpCutPoolEq` and
  `extremeMilpCutPoolLiteral` are formalized.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2407_14947

/-! ### 1. Dual Box-Bound Sufficiency (`-K ≤ γ ≤ K`) -/

section DualBoxBoundSum

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]

/-- Aggregate coordinatewise Lipschitz constant `∑ b, coordLipBound M b` across all buses. -/
def sumCoordLipBound (M : ConstraintMatrices B Kx M₁ M₂) : ℝ := ∑ b, coordLipBound M b

lemma sumCoordLipBound_def (M : ConstraintMatrices B Kx M₁ M₂) :
    sumCoordLipBound M = ∑ b, coordLipBound M b := rfl

@[simp, grind =] lemma sumCoordLipBound_apply (M : ConstraintMatrices B Kx M₁ M₂) :
    sumCoordLipBound M = ∑ b, coordLipBound M b := rfl

/-- Nonnegativity `0 ≤ sumCoordLipBound M`. -/
theorem sumCoordLipBound_nonneg (M : ConstraintMatrices B Kx M₁ M₂) :
    0 ≤ sumCoordLipBound M :=
  Finset.sum_nonneg fun b _ ↦ coordLipBound_nonneg M b

/-- Every single-bus Lipschitz constant `coordLipBound M b` is at most `sumCoordLipBound M`. -/
theorem coordLipBound_le_sumCoordLipBound (M : ConstraintMatrices B Kx M₁ M₂) (b : B) :
    coordLipBound M b ≤ sumCoordLipBound M :=
  Finset.single_le_sum (fun b' _ ↦ coordLipBound_nonneg M b') (Finset.mem_univ b)

end DualBoxBoundSum

section DualBoxSufficiency

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx] [Fintype M₁] [Fintype M₂]

private lemma exists_upper_phi_symBox (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), phi M ξ ≤ C :=
  ⟨phi M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|, fun _ hξ ↦
    phi_le_of_mem_netLoadHyperbox M ((netLoadHyperbox_eq_symBox dBar deltaD lam).symm ▸ hξ)⟩

private lemma exists_upper_phiNonneg_symBox (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), phiNonneg M ξ ≤ C :=
  ⟨phiNonneg M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|, fun _ hξ ↦
    phiNonneg_le_of_mem_netLoadHyperbox M
      ((netLoadHyperbox_eq_symBox dBar deltaD lam).symm ▸ hξ)⟩

private lemma sSup_integral_le_meanDualObj_netLoadHyperbox {φ : (B → ℝ) → ℝ}
    {dBar deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b)
    (hint : ∀ P ∈ Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar,
      Integrable φ P)
    (hbdd : ∃ C, ∀ ξ ∈ Optimization.symBox dBar (lam • deltaD), φ ξ ≤ C) (γ : B → ℝ) :
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' droAmbiguitySet dBar deltaD lam) ≤
      Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar φ γ := by
  have hP₀ : Measure.dirac dBar ∈ droAmbiguitySet dBar deltaD lam :=
    dirac_mem_droAmbiguitySet hlam hdelta
  have hbddDual : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' netLoadHyperbox dBar deltaD lam) :=
    netLoadHyperbox_eq_symBox dBar deltaD lam ▸ Optimization.bddAbove_sub_dotProduct_symBox hbdd γ
  refine csSup_le ⟨_, Measure.dirac dBar, hP₀, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [droAmbiguitySet_def] at hP
  exact Optimization.integral_le_meanDualObj hP (hint P hP) hbddDual

/-- **Dual box-bound sufficiency (`-K ≤ γ ≤ K`)**: for `0 ≤ K`, `∀ b, coordLipBound M b ≤ K`,
`0 ≤ lam`, and `∀ b, 0 ≤ deltaD b`, there exists `γ ∈ [-K, K]^B` attaining
`worstCaseExpectedViolation M dBar deltaD lam`. -/
theorem exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolation
    (M : ConstraintMatrices B Kx M₁ M₂) {dBar deltaD : B → ℝ} {lam K : ℝ}
    (hK : 0 ≤ K) (hLK : ∀ b, coordLipBound M b ≤ K) (hlam : 0 ≤ lam)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
      Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phi M) γ =
        worstCaseExpectedViolation M dBar deltaD lam := by
  rw [worstCaseExpectedViolation_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact Optimization.exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun P hP ↦ integrable_phi_of_mem_meanAmbiguitySet M
      ((netLoadHyperbox_eq_symBox dBar deltaD lam).symm ▸ hP))
    (fun ξ _ η _ ↦ abs_phi_sub_le M ξ η) (exists_upper_phi_symBox M dBar deltaD lam) hLK hK

/-- **Dual box-bound sufficiency for `phiNonneg`**: for `0 ≤ K`, `∀ b, coordLipBound M b ≤ K`,
`0 ≤ lam`, and `∀ b, 0 ≤ deltaD b`, there exists `γ ∈ [-K, K]^B` attaining
`worstCaseExpectedViolationNonneg M dBar deltaD lam`. -/
theorem exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolationNonneg
    (M : ConstraintMatrices B Kx M₁ M₂) {dBar deltaD : B → ℝ} {lam K : ℝ}
    (hK : 0 ≤ K) (hLK : ∀ b, coordLipBound M b ≤ K) (hlam : 0 ≤ lam)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
      Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phiNonneg M) γ =
        worstCaseExpectedViolationNonneg M dBar deltaD lam := by
  rw [worstCaseExpectedViolationNonneg_def, droAmbiguitySet_def, netLoadHyperbox_eq_symBox]
  exact Optimization.exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox
    (fun b ↦ mul_nonneg hlam (hdelta b))
    (fun P hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M
      ((netLoadHyperbox_eq_symBox dBar deltaD lam).symm ▸ hP))
    (fun ξ _ η _ ↦ abs_phiNonneg_sub_le M ξ η)
    (exists_upper_phiNonneg_symBox M dBar deltaD lam) hLK hK

/-- **Bounded-multiplier characterization of `IsStoFlexFeasible`**: for `0 ≤ K`,
`∀ b, coordLipBound M b ≤ K`, and `∀ b, 0 ≤ deltaD b`, `IsStoFlexFeasible M dBar deltaD beta lam`
holds iff `lam ∈ [0, 1]` and some `γ ∈ [-K, K]^B` satisfies `meanDualObj ... γ ≤ beta`. -/
theorem isStoFlexFeasible_iff_exists_mem_Icc_meanDualObj_le
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta lam K : ℝ}
    (hK : 0 ≤ K) (hLK : ∀ b, coordLipBound M b ≤ K) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasible M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phi M) γ ≤ beta := by
  rw [isStoFlexFeasible_iff]
  refine and_congr_right fun hlam ↦ ⟨fun hle ↦ ?_, fun ⟨γ, _, hγle⟩ ↦ ?_⟩
  · obtain ⟨γ, hγMem, hγEq⟩ :=
      exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolation M hK hLK hlam.1 hdelta
    exact ⟨γ, hγMem, hγEq.trans_le hle⟩
  · rw [worstCaseExpectedViolation_def]
    exact (sSup_integral_le_meanDualObj_netLoadHyperbox hlam.1 hdelta
      (fun _ hP ↦ integrable_phi_of_mem_meanAmbiguitySet M hP)
      (exists_upper_phi_symBox M dBar deltaD lam) γ).trans hγle

/-- **Bounded-multiplier characterization of `IsStoFlexFeasibleNonneg`**: for `0 ≤ K`,
`∀ b, coordLipBound M b ≤ K`, and `∀ b, 0 ≤ deltaD b`,
`IsStoFlexFeasibleNonneg M dBar deltaD beta lam` holds iff `lam ∈ [0, 1]` and some
`γ ∈ [-K, K]^B` satisfies `meanDualObj ... (phiNonneg M) γ ≤ beta`. -/
theorem isStoFlexFeasibleNonneg_iff_exists_mem_Icc_meanDualObj_le
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta lam K : ℝ}
    (hK : 0 ≤ K) (hLK : ∀ b, coordLipBound M b ≤ K) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasibleNonneg M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phiNonneg M) γ ≤ beta := by
  rw [isStoFlexFeasibleNonneg_iff]
  refine and_congr_right fun hlam ↦ ⟨fun hle ↦ ?_, fun ⟨γ, _, hγle⟩ ↦ ?_⟩
  · obtain ⟨γ, hγMem, hγEq⟩ :=
      exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolationNonneg M hK hLK hlam.1 hdelta
    exact ⟨γ, hγMem, hγEq.trans_le hle⟩
  · rw [worstCaseExpectedViolationNonneg_def]
    exact (sSup_integral_le_meanDualObj_netLoadHyperbox hlam.1 hdelta
      (fun _ hP ↦ integrable_phiNonneg_of_mem_meanAmbiguitySet M hP)
      (exists_upper_phiNonneg_symBox M dBar deltaD lam) γ).trans hγle

/-- Specialization of `isStoFlexFeasible_iff_exists_mem_Icc_meanDualObj_le` to `sumCoordLipBound M
≤ K`. -/
theorem isStoFlexFeasible_iff_exists_mem_Icc_of_sumCoordLipBound_le
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta lam K : ℝ}
    (hsum : sumCoordLipBound M ≤ K) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasible M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phi M) γ ≤ beta :=
  isStoFlexFeasible_iff_exists_mem_Icc_meanDualObj_le ((sumCoordLipBound_nonneg M).trans hsum)
    (fun b ↦ (coordLipBound_le_sumCoordLipBound M b).trans hsum) hdelta

/-- Specialization of `isStoFlexFeasibleNonneg_iff_exists_mem_Icc_meanDualObj_le` to
`sumCoordLipBound M ≤ K`. -/
theorem isStoFlexFeasibleNonneg_iff_exists_mem_Icc_of_sumCoordLipBound_le
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta lam K : ℝ}
    (hsum : sumCoordLipBound M ≤ K) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsStoFlexFeasibleNonneg M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ γ : B → ℝ, (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        Optimization.meanDualObj (netLoadHyperbox dBar deltaD lam) dBar (phiNonneg M) γ ≤ beta :=
  isStoFlexFeasibleNonneg_iff_exists_mem_Icc_meanDualObj_le
    ((sumCoordLipBound_nonneg M).trans hsum)
    (fun b ↦ (coordLipBound_le_sumCoordLipBound M b).trans hsum) hdelta

end DualBoxSufficiency

/-! ### 2. McCormick Envelope Zero-Gap Projection and Master Attainment -/

section McCormickMasterProjection

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]

private lemma wedge_of_isMcCormickMasterFeasible
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ}
    {cuts : Set (MilpSubproblemVars B M₁ M₂)} {lam : ℝ} {γ w : B → ℝ}
    (h : IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w) :
    ∀ b, -lam * K ≤ w b ∧ w b ≤ lam * K := fun b ↦ by
  have hb := Optimization.isUnitSymMcCormick_iff.mp
    (Optimization.isVecUnitSymMcCormick_iff.mp (isMcCormickMasterFeasible_iff.mp h).2.2.1 b)
  exact ⟨hb.1, hb.2.2.2⟩

/-- **Perspective recovery from the McCormick master LP to the bilinear master problem**: whenever
`0 ≤ K` and `(lam, γ, w)` satisfies `IsMcCormickMasterFeasible`, the recovered multiplier
`γ̂ = Optimization.vecPerspectiveRecover lam w` satisfies `IsBilinearMasterFeasible`, recovers
`lam • γ̂ = w`, and equates `mcCormickCutLhs` with `feasibilityCutLhs` on every `v`. -/
theorem isBilinearMasterFeasible_vecPerspectiveRecover
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ}
    {cuts : Set (MilpSubproblemVars B M₁ M₂)} {lam : ℝ} {γ w : B → ℝ}
    (hK : 0 ≤ K) (h : IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w) :
    IsBilinearMasterFeasible M dBar deltaD beta K cuts lam
        (Optimization.vecPerspectiveRecover lam w) ∧
      lam • Optimization.vecPerspectiveRecover lam w = w ∧
      ∀ v, mcCormickCutLhs M dBar deltaD lam w v =
        feasibilityCutLhs M dBar deltaD lam (Optimization.vecPerspectiveRecover lam w) v := by
  have hw := wedge_of_isMcCormickMasterFeasible h
  rw [isMcCormickMasterFeasible_iff] at h
  have hsmul : lam • Optimization.vecPerspectiveRecover lam w = w :=
    Optimization.smul_vecPerspectiveRecover hw
  have hcut : ∀ v, mcCormickCutLhs M dBar deltaD lam w v =
      feasibilityCutLhs M dBar deltaD lam (Optimization.vecPerspectiveRecover lam w) v := fun v ↦
    calc mcCormickCutLhs M dBar deltaD lam w v
        = mcCormickCutLhs M dBar deltaD lam (lam • Optimization.vecPerspectiveRecover lam w) v := by
            rw [hsmul]
      _ = feasibilityCutLhs M dBar deltaD lam (Optimization.vecPerspectiveRecover lam w) v :=
            mcCormickCutLhs_smul M dBar deltaD lam _ v
  exact ⟨isBilinearMasterFeasible_iff.mpr ⟨h.1,
    Optimization.vecPerspectiveRecover_mem_Icc hK h.1.1 hw,
    fun v hv ↦ (hcut v) ▸ h.2.2.2 v hv⟩, hsmul, hcut⟩

/-- **Exact feasible-`lam` projection equivalence**: for `0 ≤ K` and any `cuts`, `lam` is feasible
in the McCormick master LP `(13)–(14)` iff `lam` is feasible in the bilinear master `(13)`. -/
theorem exists_isMcCormickMasterFeasible_iff_exists_isBilinearMasterFeasible
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ}
    {cuts : Set (MilpSubproblemVars B M₁ M₂)} {lam : ℝ} (hK : 0 ≤ K) :
    (∃ γ w : B → ℝ, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w) ↔
      ∃ γ : B → ℝ, IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ :=
  ⟨fun ⟨_, w, h⟩ ↦ ⟨Optimization.vecPerspectiveRecover lam w,
      (isBilinearMasterFeasible_vecPerspectiveRecover hK h).1⟩,
    fun ⟨γ, h⟩ ↦ ⟨γ, lam • γ, h.isMcCormickMasterFeasible⟩⟩

/-- Optimal flexibility value `sup {lam | ∃ γ, IsBilinearMasterFeasible ...}` of `(13)`. -/
noncomputable def bilinearMasterOpt (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) : ℝ :=
  sSup {lam : ℝ | ∃ γ, IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ}

lemma bilinearMasterOpt_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) :
    bilinearMasterOpt M dBar deltaD beta K cuts =
      sSup {lam : ℝ | ∃ γ, IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ} := rfl

/-- Optimal flexibility value `sup {lam | ∃ γ w, IsMcCormickMasterFeasible ...}` of `(13)–(14)`. -/
noncomputable def mcCormickMasterOpt (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) : ℝ :=
  sSup {lam : ℝ | ∃ γ w, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w}

lemma mcCormickMasterOpt_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) :
    mcCormickMasterOpt M dBar deltaD beta K cuts =
      sSup {lam : ℝ | ∃ γ w, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w} := rfl

/-- **McCormick master zero-gap theorem**: for `0 ≤ K` and any `cuts`, `mcCormickMasterOpt` equals
`bilinearMasterOpt`. -/
theorem mcCormickMasterOpt_eq_bilinearMasterOpt (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta : ℝ) {K : ℝ} (cuts : Set (MilpSubproblemVars B M₁ M₂))
    (hK : 0 ≤ K) :
    mcCormickMasterOpt M dBar deltaD beta K cuts =
      bilinearMasterOpt M dBar deltaD beta K cuts := by
  rw [mcCormickMasterOpt_def, bilinearMasterOpt_def]; congr 1; ext lam
  exact exists_isMcCormickMasterFeasible_iff_exists_isBilinearMasterFeasible hK

private lemma bddAbove_bilinearMasterFeasible (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) :
    BddAbove {lam : ℝ | ∃ γ, IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ} :=
  ⟨1, fun _ ⟨_, h⟩ ↦ (isBilinearMasterFeasible_iff.mp h).1.2⟩

private lemma bddAbove_mcCormickMasterFeasible (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) :
    BddAbove {lam : ℝ | ∃ γ w, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w} :=
  ⟨1, fun _ ⟨_, _, h⟩ ↦ (isMcCormickMasterFeasible_iff.mp h).1.2⟩

private lemma isCompact_bilinearMasterFeasible (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) :
    IsCompact {p : ℝ × (B → ℝ) | IsBilinearMasterFeasible M dBar deltaD beta K cuts p.1 p.2} := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : B ↦ Set.Icc (-K) K) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hcl : IsClosed {p : ℝ × (B → ℝ) |
      IsBilinearMasterFeasible M dBar deltaD beta K cuts p.1 p.2} := by
    have hEq : {p : ℝ × (B → ℝ) | IsBilinearMasterFeasible M dBar deltaD beta K cuts p.1 p.2} =
        {p | 0 ≤ p.1 ∧ p.1 ≤ 1} ∩
          (⋂ b : B, {p : ℝ × (B → ℝ) | -K ≤ p.2 b ∧ p.2 b ≤ K}) ∩
          ⋂ v : MilpSubproblemVars B M₁ M₂, ⋂ (_ : v ∈ cuts),
            {p : ℝ × (B → ℝ) | feasibilityCutLhs M dBar deltaD p.1 p.2 v ≤ beta} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isBilinearMasterFeasible_iff, Set.mem_Icc, and_assoc]
    rw [hEq]
    refine ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter ?_ |>.inter ?_
    · exact isClosed_iInter fun b ↦
        (isClosed_le continuous_const ((continuous_apply b).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply b).comp continuous_snd) continuous_const)
    · refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
      have hcont : Continuous (fun p : ℝ × (B → ℝ) ↦
          feasibilityCutLhs M dBar deltaD p.1 p.2 v) := by
        simp_rw [feasibilityCutLhs_apply]; fun_prop
      exact isClosed_le hcont continuous_const
  refine hbox.of_isClosed_subset hcl ?_
  rintro ⟨lam, γ⟩ h
  rw [Set.mem_ofPred_eq, isBilinearMasterFeasible_iff] at h
  exact ⟨h.1, fun b _ ↦ h.2.1 b⟩

private lemma isCompact_mcCormickMasterFeasible (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) :
    IsCompact {p : ℝ × (B → ℝ) × (B → ℝ) |
      IsMcCormickMasterFeasible M dBar deltaD beta K cuts p.1 p.2.1 p.2.2} := by
  have cp1 : Continuous fun p : ℝ × (B → ℝ) × (B → ℝ) ↦ p.1 := continuous_fst
  have cγ (b : B) : Continuous fun p : ℝ × (B → ℝ) × (B → ℝ) ↦ p.2.1 b :=
    (continuous_apply b).comp (continuous_fst.comp continuous_snd)
  have cw (b : B) : Continuous fun p : ℝ × (B → ℝ) × (B → ℝ) ↦ p.2.2 b :=
    (continuous_apply b).comp (continuous_snd.comp continuous_snd)
  have hcl : IsClosed {p : ℝ × (B → ℝ) × (B → ℝ) |
      IsMcCormickMasterFeasible M dBar deltaD beta K cuts p.1 p.2.1 p.2.2} := by
    have hEq : {p : ℝ × (B → ℝ) × (B → ℝ) |
        IsMcCormickMasterFeasible M dBar deltaD beta K cuts p.1 p.2.1 p.2.2} =
        {p | 0 ≤ p.1 ∧ p.1 ≤ 1} ∩
          (⋂ b : B, {p : ℝ × (B → ℝ) × (B → ℝ) | -K ≤ p.2.1 b ∧ p.2.1 b ≤ K}) ∩
          (⋂ b : B, {p : ℝ × (B → ℝ) × (B → ℝ) |
            (-p.1 * K ≤ p.2.2 b ∧ p.2.1 b + p.1 * K - K ≤ p.2.2 b) ∧
              p.2.2 b ≤ p.2.1 b - p.1 * K + K ∧ p.2.2 b ≤ p.1 * K}) ∩
          ⋂ v : MilpSubproblemVars B M₁ M₂, ⋂ (_ : v ∈ cuts),
            {p : ℝ × (B → ℝ) × (B → ℝ) | mcCormickCutLhs M dBar deltaD p.1 p.2.2 v ≤ beta} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isMcCormickMasterFeasible_iff, Optimization.isVecUnitSymMcCormick_iff,
        Optimization.isUnitSymMcCormick_iff, Set.mem_Icc, and_assoc]
    rw [hEq]
    refine (((isClosed_le continuous_const cp1).inter
        (isClosed_le cp1 continuous_const)).inter ?_ |>.inter ?_).inter ?_
    · exact isClosed_iInter fun b ↦
        (isClosed_le continuous_const (cγ b)).inter (isClosed_le (cγ b) continuous_const)
    · refine isClosed_iInter fun b ↦ ?_
      have cK : Continuous fun _ : ℝ × (B → ℝ) × (B → ℝ) ↦ K := continuous_const
      have hL2 := isClosed_le (((cγ b).add (cp1.mul cK)).sub cK) (cw b)
      have hU1 := isClosed_le (cw b) (((cγ b).sub (cp1.mul cK)).add cK)
      exact ((isClosed_le (cp1.neg.mul cK) (cw b)).inter hL2).inter
        (hU1.inter (isClosed_le (cw b) (cp1.mul cK)))
    · refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
      have hcont : Continuous (fun p : ℝ × (B → ℝ) × (B → ℝ) ↦
          mcCormickCutLhs M dBar deltaD p.1 p.2.2 v) := by
        simp_rw [mcCormickCutLhs_apply]; fun_prop
      exact isClosed_le hcont continuous_const
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ
      ((Set.univ.pi fun _ : B ↦ Set.Icc (-K) K) ×ˢ
        Set.univ.pi fun _ : B ↦ Set.Icc (-|K|) |K|)) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  refine hbox.of_isClosed_subset hcl ?_
  rintro ⟨lam, γ, w⟩ h
  rw [Set.mem_ofPred_eq] at h
  have hw := wedge_of_isMcCormickMasterFeasible h
  rw [isMcCormickMasterFeasible_iff] at h
  refine ⟨h.1, fun b _ ↦ h.2.1 b, fun b _ ↦ ?_⟩
  rcases h.1 with ⟨hlam0, hlam1⟩; rcases hw b with ⟨hwL, hwU⟩
  exact ⟨by nlinarith [le_abs_self K, neg_abs_le K], by nlinarith [le_abs_self K, neg_abs_le K]⟩

/-- **Attainment of `mcCormickMasterOpt` (`IsGreatest`)**: whenever the McCormick master LP is
feasible, there exists an optimal triple `(lam, γ, w)` attaining `mcCormickMasterOpt`. -/
theorem exists_isGreatest_mcCormickMaster {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts : Set (MilpSubproblemVars B M₁ M₂)}
    (hne : ∃ lam γ w, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w) :
    ∃ lam γ w, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w ∧
      lam = mcCormickMasterOpt M dBar deltaD beta K cuts ∧
      IsGreatest {lam' : ℝ | ∃ γ' w',
        IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam' γ' w'} lam := by
  obtain ⟨lam₀, γ₀, w₀, h₀⟩ := hne
  obtain ⟨⟨lam, γ, w⟩, hmem, hmax⟩ :=
    (isCompact_mcCormickMasterFeasible M dBar deltaD beta K cuts).exists_isMaxOn
      ⟨(lam₀, γ₀, w₀), h₀⟩ continuous_fst.continuousOn
  have hgreat : IsGreatest {lam' : ℝ | ∃ γ' w',
      IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam' γ' w'} lam :=
    ⟨⟨γ, w, hmem⟩, fun lam' ⟨γ', w', h'⟩ ↦ @hmax (lam', γ', w') h'⟩
  exact ⟨lam, γ, w, hmem, by rw [mcCormickMasterOpt_def, hgreat.csSup_eq], hgreat⟩

/-- **Attainment of `bilinearMasterOpt` (`IsGreatest`)**: whenever the bilinear master problem is
feasible, there exists an optimal pair `(lam, γ)` attaining `bilinearMasterOpt`. -/
theorem exists_isGreatest_bilinearMaster {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts : Set (MilpSubproblemVars B M₁ M₂)}
    (hne : ∃ lam γ, IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ) :
    ∃ lam γ, IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ ∧
      lam = bilinearMasterOpt M dBar deltaD beta K cuts ∧
      IsGreatest {lam' : ℝ | ∃ γ',
        IsBilinearMasterFeasible M dBar deltaD beta K cuts lam' γ'} lam := by
  obtain ⟨lam₀, γ₀, h₀⟩ := hne
  obtain ⟨⟨lam, γ⟩, hmem, hmax⟩ :=
    (isCompact_bilinearMasterFeasible M dBar deltaD beta K cuts).exists_isMaxOn
      ⟨(lam₀, γ₀), h₀⟩ continuous_fst.continuousOn
  have hgreat : IsGreatest {lam' : ℝ | ∃ γ',
      IsBilinearMasterFeasible M dBar deltaD beta K cuts lam' γ'} lam :=
    ⟨⟨γ, hmem⟩, fun lam' ⟨γ', h'⟩ ↦ @hmax (lam', γ') h'⟩
  exact ⟨lam, γ, hmem, by rw [bilinearMasterOpt_def, hgreat.csSup_eq], hgreat⟩

/-- **Cut-accumulation antitonicity for `mcCormickMasterOpt`**: adding cuts never increases
`mcCormickMasterOpt` whenever the larger cut set remains feasible. -/
theorem mcCormickMasterOpt_anti_cuts {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts₁ cuts₂ : Set (MilpSubproblemVars B M₁ M₂)}
    (hsub : cuts₁ ⊆ cuts₂)
    (hne₂ : ∃ lam γ w, IsMcCormickMasterFeasible M dBar deltaD beta K cuts₂ lam γ w) :
    mcCormickMasterOpt M dBar deltaD beta K cuts₂ ≤
      mcCormickMasterOpt M dBar deltaD beta K cuts₁ := by
  obtain ⟨lam, γ, w, h₂⟩ := hne₂
  refine csSup_le_csSup (bddAbove_mcCormickMasterFeasible M dBar deltaD beta K cuts₁)
    ⟨lam, γ, w, h₂⟩ fun lam' ⟨γ', w', h⟩ ↦ ?_
  rw [isMcCormickMasterFeasible_iff] at h
  exact ⟨γ', w', isMcCormickMasterFeasible_iff.mpr ⟨h.1, h.2.1, h.2.2.1,
    fun v hv ↦ h.2.2.2 v (hsub hv)⟩⟩

/-- **Cut-accumulation antitonicity for `bilinearMasterOpt`**: adding cuts never increases
`bilinearMasterOpt` whenever the larger cut set remains feasible. -/
theorem bilinearMasterOpt_anti_cuts {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts₁ cuts₂ : Set (MilpSubproblemVars B M₁ M₂)}
    (hsub : cuts₁ ⊆ cuts₂)
    (hne₂ : ∃ lam γ, IsBilinearMasterFeasible M dBar deltaD beta K cuts₂ lam γ) :
    bilinearMasterOpt M dBar deltaD beta K cuts₂ ≤
      bilinearMasterOpt M dBar deltaD beta K cuts₁ := by
  obtain ⟨lam, γ, h₂⟩ := hne₂
  refine csSup_le_csSup (bddAbove_bilinearMasterFeasible M dBar deltaD beta K cuts₁)
    ⟨lam, γ, h₂⟩ fun lam' ⟨γ', h⟩ ↦ ?_
  rw [isBilinearMasterFeasible_iff] at h
  exact ⟨γ', isBilinearMasterFeasible_iff.mpr ⟨h.1, h.2.1, fun v hv ↦ h.2.2 v (hsub hv)⟩⟩

/-- At `cuts = ∅` with `0 ≤ K`, `(1, 0, 0)` satisfies `IsMcCormickMasterFeasible`. -/
theorem isMcCormickMasterFeasible_empty_one (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    IsMcCormickMasterFeasible M dBar deltaD beta K ∅ 1 0 0 := by
  have hbil : IsBilinearMasterFeasible M dBar deltaD beta K ∅ 1 0 :=
    isBilinearMasterFeasible_iff.mpr ⟨⟨zero_le_one, le_rfl⟩,
      fun _ ↦ ⟨neg_nonpos.mpr hK, hK⟩, fun _ hv ↦ hv.elim⟩
  simpa using hbil.isMcCormickMasterFeasible

/-- **Empty-cut initialization (`cuts = ∅`)**: when `0 ≤ K`, `mcCormickMasterOpt ... ∅ = 1`. -/
@[simp] theorem mcCormickMasterOpt_empty (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    mcCormickMasterOpt M dBar deltaD beta K ∅ = 1 := by
  have h1 := isMcCormickMasterFeasible_empty_one M dBar deltaD beta hK
  rw [mcCormickMasterOpt_def]
  exact le_antisymm (csSup_le ⟨1, 0, 0, h1⟩ fun _ ⟨_, _, h⟩ ↦
    (isMcCormickMasterFeasible_iff.mp h).1.2)
    (le_csSup (bddAbove_mcCormickMasterFeasible M dBar deltaD beta K ∅) ⟨0, 0, h1⟩)

/-- **Empty-cut initialization (`cuts = ∅`)**: when `0 ≤ K`, `bilinearMasterOpt ... ∅ = 1`. -/
@[simp] theorem bilinearMasterOpt_empty (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    bilinearMasterOpt M dBar deltaD beta K ∅ = 1 := by
  rw [← mcCormickMasterOpt_eq_bilinearMasterOpt M dBar deltaD beta ∅ hK,
    mcCormickMasterOpt_empty M dBar deltaD beta hK]

/-- **Interior McCormick fiber mismatch witness**: whenever `[Nonempty B]`, `0 < K`,
`lam ∈ Set.Ioo 0 1`, and `(lam, γ, 0)` is McCormick-master-feasible, there exists `γ' : B → ℝ`
satisfying `IsMcCormickMasterFeasible ... lam γ' 0` with `lam • γ' ≠ 0`. -/
theorem exists_mcCormickMasterFeasible_smul_ne [Nonempty B]
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ}
    {cuts : Set (MilpSubproblemVars B M₁ M₂)} {lam : ℝ} {γ : B → ℝ}
    (hK : 0 < K) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (h : IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ 0) :
    ∃ γ' : B → ℝ, IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ' 0 ∧
      lam • γ' ≠ 0 := by
  obtain ⟨y, hyIcc, hyMc, _, hyNe⟩ := Optimization.exists_isUnitSymMcCormick_mul_ne hK hlam
  refine ⟨fun _ ↦ y, isMcCormickMasterFeasible_iff.mpr ⟨⟨hlam.1.le, hlam.2.le⟩,
    fun _ ↦ hyIcc, Optimization.isVecUnitSymMcCormick_iff.mpr fun _ ↦ hyMc,
    (isMcCormickMasterFeasible_iff.mp h).2.2.2⟩, ?_⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  exact fun hEq ↦ hyNe (congrFun hEq b₀)

end McCormickMasterProjection

/-! ### 3. Extreme-Point MILP Cut Pool and Finite Cutting-Plane Convergence -/

section SplitMilpVars

variable {B M₁ M₂ : Type*}

/-- Constructs a `MilpSubproblemVars` vector from binary directions `(zPos, zNeg)` and nonpositive
split dual multipliers `(μ, νa, νb)` via exact Glover bilinear products. -/
def mkMilpVarsFromSplit (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    MilpSubproblemVars B M₁ M₂ where
  zPos := zPos
  zNeg := zNeg
  μ := μ
  νa := νa
  νb := νb
  μHatPos b m := zPos b * μ m
  μHatNeg b m := zNeg b * μ m
  νHatAPos b m := zPos b * νa m
  νHatANeg b m := zNeg b * νa m
  νHatBPos b m := zPos b * νb m
  νHatBNeg b m := zNeg b * νb m

lemma mkMilpVarsFromSplit_def (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    mkMilpVarsFromSplit zPos zNeg μ νa νb =
      { zPos := zPos, zNeg := zNeg, μ := μ, νa := νa, νb := νb,
        μHatPos := fun b m ↦ zPos b * μ m, μHatNeg := fun b m ↦ zNeg b * μ m,
        νHatAPos := fun b m ↦ zPos b * νa m, νHatANeg := fun b m ↦ zNeg b * νa m,
        νHatBPos := fun b m ↦ zPos b * νb m, νHatBNeg := fun b m ↦ zNeg b * νb m } := rfl

@[simp] lemma mkMilpVarsFromSplit_zPos (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (mkMilpVarsFromSplit zPos zNeg μ νa νb).zPos = zPos := rfl
@[simp] lemma mkMilpVarsFromSplit_zNeg (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (mkMilpVarsFromSplit zPos zNeg μ νa νb).zNeg = zNeg := rfl
@[simp] lemma mkMilpVarsFromSplit_μ (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (mkMilpVarsFromSplit zPos zNeg μ νa νb).μ = μ := rfl
@[simp] lemma mkMilpVarsFromSplit_νa (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (mkMilpVarsFromSplit zPos zNeg μ νa νb).νa = νa := rfl
@[simp] lemma mkMilpVarsFromSplit_νb (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (mkMilpVarsFromSplit zPos zNeg μ νa νb).νb = νb := rfl
@[simp] lemma mkMilpVarsFromSplit_ν (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    (mkMilpVarsFromSplit zPos zNeg μ νa νb).ν = νa - νb := rfl
@[simp] lemma mkMilpVarsFromSplit_μHatPos (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ)
    (b : B) (m : M₁) : (mkMilpVarsFromSplit zPos zNeg μ νa νb).μHatPos b m = zPos b * μ m := rfl
@[simp] lemma mkMilpVarsFromSplit_μHatNeg (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ)
    (b : B) (m : M₁) : (mkMilpVarsFromSplit zPos zNeg μ νa νb).μHatNeg b m = zNeg b * μ m := rfl
@[simp] lemma mkMilpVarsFromSplit_νHatAPos (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ)
    (b : B) (m : M₂) : (mkMilpVarsFromSplit zPos zNeg μ νa νb).νHatAPos b m = zPos b * νa m := rfl
@[simp] lemma mkMilpVarsFromSplit_νHatANeg (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ)
    (b : B) (m : M₂) : (mkMilpVarsFromSplit zPos zNeg μ νa νb).νHatANeg b m = zNeg b * νa m := rfl
@[simp] lemma mkMilpVarsFromSplit_νHatBPos (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ)
    (b : B) (m : M₂) : (mkMilpVarsFromSplit zPos zNeg μ νa νb).νHatBPos b m = zPos b * νb m := rfl
@[simp] lemma mkMilpVarsFromSplit_νHatBNeg (zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ)
    (b : B) (m : M₂) : (mkMilpVarsFromSplit zPos zNeg μ νa νb).νHatBNeg b m = zNeg b * νb m := rfl

/-- Packs a lifted vector `u : M₁ ⊕ M₂ ⊕ M₂ → ℝ` and binary directions `(zPos, zNeg)` into
`MilpSubproblemVars B M₁ M₂` via `mkMilpVarsFromSplit`. -/
def mkMilpVarsFromSplitVec (zPos zNeg : B → ℝ) (u : M₁ ⊕ M₂ ⊕ M₂ → ℝ) :
    MilpSubproblemVars B M₁ M₂ :=
  mkMilpVarsFromSplit zPos zNeg (fun m ↦ u (Sum.inl m))
    (fun m ↦ u (Sum.inr (Sum.inl m))) (fun m ↦ u (Sum.inr (Sum.inr m)))

lemma mkMilpVarsFromSplitVec_def (zPos zNeg : B → ℝ) (u : M₁ ⊕ M₂ ⊕ M₂ → ℝ) :
    mkMilpVarsFromSplitVec zPos zNeg u = mkMilpVarsFromSplit zPos zNeg (fun m ↦ u (Sum.inl m))
      (fun m ↦ u (Sum.inr (Sum.inl m))) (fun m ↦ u (Sum.inr (Sum.inr m))) := rfl

/-- When `(zPos, zNeg)` is a complementary binary direction pair and `μ, νa, νb ∈ [-1, 0]`,
`mkMilpVarsFromSplit zPos zNeg μ νa νb` satisfies `IsMilpLinearCons`. -/
theorem isMilpLinearCons_mkMilpVarsFromSplit {zPos zNeg : B → ℝ} {μ : M₁ → ℝ} {νa νb : M₂ → ℝ}
    (hz : Optimization.IsBinaryDirPair zPos zNeg) (hμ : ∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0)
    (hνa : ∀ m, νa m ∈ Set.Icc (-1 : ℝ) 0) (hνb : ∀ m, νb m ∈ Set.Icc (-1 : ℝ) 0) :
    IsMilpLinearCons (mkMilpVarsFromSplit zPos zNeg μ νa νb) := by
  have hzIcc := Optimization.isBinaryDirPair_iff.mp hz
  exact isMilpLinearCons_iff.mpr ⟨hμ, hνa, hνb,
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hzIcc.1 b) (hμ m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hzIcc.2.1 b) (hμ m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hzIcc.1 b) (hνa m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hzIcc.2.1 b) (hνa m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hzIcc.1 b) (hνb m),
    fun b m ↦ Optimization.isBinaryNonposProd_mul (hzIcc.2.1 b) (hνb m), hz⟩

/-- **Exact Glover reconstruction**: every `v` satisfying `IsMilpLinearCons v` equals
`mkMilpVarsFromSplit v.zPos v.zNeg v.μ v.νa v.νb`. -/
theorem eq_mkMilpVarsFromSplit_of_isMilpLinearCons {v : MilpSubproblemVars B M₁ M₂}
    (hv : IsMilpLinearCons v) : v = mkMilpVarsFromSplit v.zPos v.zNeg v.μ v.νa v.νb := by
  obtain ⟨_, _, _, hμP, hμN, hνaP, hνaN, hνbP, hνbN, hz⟩ := isMilpLinearCons_iff.mp hv
  obtain ⟨hzP, hzN, _⟩ := Optimization.isBinaryDirPair_iff.mp hz
  ext b m <;> first
    | rfl
    | exact (hμP b m).eq_mul (hzP b) | exact (hμN b m).eq_mul (hzN b)
    | exact (hνaP b m).eq_mul (hzP b) | exact (hνaN b m).eq_mul (hzN b)
    | exact (hνbP b m).eq_mul (hzP b) | exact (hνbN b m).eq_mul (hzN b)

end SplitMilpVars

section SplitMilpObj

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]

/-- Evaluating `milpSubproblemObj` on `mkMilpVarsFromSplit zPos zNeg μ νa νb` recovers
`dualMasObj M ξ μ (νa - νb) - ξ ⬝ᵥ γ` at `ξ = Optimization.hyperboxVertex dBar deltaD lam zPos
zNeg`. -/
theorem milpSubproblemObj_mkMilpVarsFromSplit (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ zPos zNeg : B → ℝ) (μ : M₁ → ℝ) (νa νb : M₂ → ℝ) :
    milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplit zPos zNeg μ νa νb) =
      dualMasObj M (Optimization.hyperboxVertex dBar deltaD lam zPos zNeg) μ (νa - νb) -
        Optimization.hyperboxVertex dBar deltaD lam zPos zNeg ⬝ᵥ γ := by
  let ξ := Optimization.hyperboxVertex dBar deltaD lam zPos zNeg
  have hH₁ : (∑ b, ∑ m, (dBar b * M.H₁ m b * μ m + lam * deltaD b * M.H₁ m b * (zPos b * μ m) -
      lam * deltaD b * M.H₁ m b * (zNeg b * μ m))) = (M.H₁ *ᵥ ξ) ⬝ᵥ μ := by
    rw [Finset.sum_comm]; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [ξ, Optimization.hyperboxVertex_apply]; ring
  have hH₂ : (∑ b, ∑ m, (dBar b * M.H₂ m b * (νa m - νb m) +
      lam * deltaD b * M.H₂ m b * (zPos b * νa m - zPos b * νb m) -
      lam * deltaD b * M.H₂ m b * (zNeg b * νa m - zNeg b * νb m))) =
      (M.H₂ *ᵥ ξ) ⬝ᵥ (νa - νb) := by
    rw [Finset.sum_comm]; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [ξ, Optimization.hyperboxVertex_apply]; ring
  have hγ : (∑ b, (dBar b * γ b + lam * deltaD b * γ b * zPos b -
      lam * deltaD b * γ b * zNeg b)) = ξ ⬝ᵥ γ :=
    Finset.sum_congr rfl fun b _ ↦ by simp only [ξ, Optimization.hyperboxVertex_apply]; ring
  simp only [milpSubproblemObj_apply, mkMilpVarsFromSplit_zPos, mkMilpVarsFromSplit_zNeg,
    mkMilpVarsFromSplit_μ, mkMilpVarsFromSplit_ν, mkMilpVarsFromSplit_νa, mkMilpVarsFromSplit_νb,
    mkMilpVarsFromSplit_μHatPos, mkMilpVarsFromSplit_μHatNeg, mkMilpVarsFromSplit_νHatAPos,
    mkMilpVarsFromSplit_νHatANeg, mkMilpVarsFromSplit_νHatBPos, mkMilpVarsFromSplit_νHatBNeg,
    dualMasObj_apply, add_dotProduct]
  rw [hH₁, hH₂, hγ]; ring

end SplitMilpObj

section SplitDualPolytopes

variable {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]

/-- Lifted nonpositive-split dual polytope `{u : M₁ ⊕ M₂ ⊕ M₂ → ℝ | A₁ᵀ μ + A₂ᵀ (νa - νb) = 0 ∧
μ, νa, νb ∈ [-1, 0]}` for unrestricted primal variables `x`. -/
def splitDualPolytopeEq (M : ConstraintMatrices B Kx M₁ M₂) : Set (M₁ ⊕ M₂ ⊕ M₂ → ℝ) :=
  {u | (∀ k, (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
        (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k = 0) ∧
      ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0}

lemma splitDualPolytopeEq_def (M : ConstraintMatrices B Kx M₁ M₂) :
    splitDualPolytopeEq M =
      {u | (∀ k, (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
            (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k = 0) ∧
          ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0} := rfl

@[simp, grind =] lemma mem_splitDualPolytopeEq_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {u : M₁ ⊕ M₂ ⊕ M₂ → ℝ} :
    u ∈ splitDualPolytopeEq M ↔
      (∀ k, (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
        (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k = 0) ∧
      ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0 := Iff.rfl

/-- Lifted nonpositive-split dual polytope `{u : M₁ ⊕ M₂ ⊕ M₂ → ℝ | A₁ᵀ μ + A₂ᵀ (νa - νb) ≤ 0 ∧
μ, νa, νb ∈ [-1, 0]}` for literal dual feasibility `(9b)`. -/
def splitDualPolytopeLiteral (M : ConstraintMatrices B Kx M₁ M₂) : Set (M₁ ⊕ M₂ ⊕ M₂ → ℝ) :=
  {u | (∀ k, (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
        (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k ≤ 0) ∧
      ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0}

lemma splitDualPolytopeLiteral_def (M : ConstraintMatrices B Kx M₁ M₂) :
    splitDualPolytopeLiteral M =
      {u | (∀ k, (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
            (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k ≤ 0) ∧
          ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0} := rfl

@[simp, grind =] lemma mem_splitDualPolytopeLiteral_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {u : M₁ ⊕ M₂ ⊕ M₂ → ℝ} :
    u ∈ splitDualPolytopeLiteral M ↔
      (∀ k, (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
        (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k ≤ 0) ∧
      ∀ j, u j ∈ Set.Icc (-1 : ℝ) 0 := Iff.rfl

omit [Fintype M₁] [Fintype M₂] in
/-- Constraint matrix presenting `splitDualPolytopeLiteral M` as a `Matrix.halfspacePolyhedron`. -/
noncomputable def splitDualLiteralMatrix (M : ConstraintMatrices B Kx M₁ M₂) :
    Matrix (Kx ⊕ (M₁ ⊕ M₂ ⊕ M₂) ⊕ (M₁ ⊕ M₂ ⊕ M₂)) (M₁ ⊕ M₂ ⊕ M₂) ℝ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl k => match col with
      | Sum.inl m₁ => M.A₁ m₁ k
      | Sum.inr (Sum.inl m₂) => M.A₂ m₂ k
      | Sum.inr (Sum.inr m₂) => -M.A₂ m₂ k
    | Sum.inr (Sum.inl j) => @ite ℝ (col = j) (Classical.propDecidable _) (-1) 0
    | Sum.inr (Sum.inr j) => @ite ℝ (col = j) (Classical.propDecidable _) 1 0

omit [Fintype M₁] [Fintype M₂] in
lemma splitDualLiteralMatrix_def (M : ConstraintMatrices B Kx M₁ M₂) :
    splitDualLiteralMatrix M = Matrix.of fun row col ↦ match row with
      | Sum.inl k => match col with
        | Sum.inl m₁ => M.A₁ m₁ k
        | Sum.inr (Sum.inl m₂) => M.A₂ m₂ k
        | Sum.inr (Sum.inr m₂) => -M.A₂ m₂ k
      | Sum.inr (Sum.inl j) => @ite ℝ (col = j) (Classical.propDecidable _) (-1) 0
      | Sum.inr (Sum.inr j) => @ite ℝ (col = j) (Classical.propDecidable _) 1 0 := rfl

omit [Fintype M₁] [Fintype M₂] in
/-- Right-hand side vector for half-space presentations of `splitDualPolytopeLiteral` and
`splitDualPolytopeEq`. -/
def splitDualHalfspaceRhs {R : Type*} : R ⊕ (M₁ ⊕ M₂ ⊕ M₂) ⊕ (M₁ ⊕ M₂ ⊕ M₂) → ℝ
  | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 0

omit [Fintype M₁] [Fintype M₂] in
lemma splitDualHalfspaceRhs_def {R : Type*} :
    (splitDualHalfspaceRhs : R ⊕ (M₁ ⊕ M₂ ⊕ M₂) ⊕ (M₁ ⊕ M₂ ⊕ M₂) → ℝ) = fun
      | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 0 := rfl

omit [Fintype M₁] [Fintype M₂] in
/-- Constraint matrix presenting `splitDualPolytopeEq M` as a `Matrix.halfspacePolyhedron`. -/
noncomputable def splitDualEqMatrix (M : ConstraintMatrices B Kx M₁ M₂) :
    Matrix ((Kx ⊕ Kx) ⊕ (M₁ ⊕ M₂ ⊕ M₂) ⊕ (M₁ ⊕ M₂ ⊕ M₂)) (M₁ ⊕ M₂ ⊕ M₂) ℝ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl (Sum.inl k) => splitDualLiteralMatrix M (Sum.inl k) col
    | Sum.inl (Sum.inr k) => -splitDualLiteralMatrix M (Sum.inl k) col
    | Sum.inr bnd => splitDualLiteralMatrix M (Sum.inr bnd) col

omit [Fintype M₁] [Fintype M₂] in
lemma splitDualEqMatrix_def (M : ConstraintMatrices B Kx M₁ M₂) :
    splitDualEqMatrix M = Matrix.of fun row col ↦ match row with
      | Sum.inl (Sum.inl k) => splitDualLiteralMatrix M (Sum.inl k) col
      | Sum.inl (Sum.inr k) => -splitDualLiteralMatrix M (Sum.inl k) col
      | Sum.inr bnd => splitDualLiteralMatrix M (Sum.inr bnd) col := rfl

private lemma splitDualLiteralMatrix_mulVec_inl (M : ConstraintMatrices B Kx M₁ M₂)
    (u : M₁ ⊕ M₂ ⊕ M₂ → ℝ) (k : Kx) :
    (splitDualLiteralMatrix M *ᵥ u) (Sum.inl k) =
      (M.A₁ᵀ *ᵥ fun m ↦ u (Sum.inl m)) k +
        (M.A₂ᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inl m)) - u (Sum.inr (Sum.inr m))) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitDualLiteralMatrix_def,
    Matrix.of_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
  congr 1; rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma splitDualLiteralMatrix_mulVec_inr (M : ConstraintMatrices B Kx M₁ M₂)
    (u : M₁ ⊕ M₂ ⊕ M₂ → ℝ) (j : M₁ ⊕ M₂ ⊕ M₂) :
    (splitDualLiteralMatrix M *ᵥ u) (Sum.inr (Sum.inl j)) = -u j ∧
      (splitDualLiteralMatrix M *ᵥ u) (Sum.inr (Sum.inr j)) = u j := by
  classical
  constructor
  · simp only [Matrix.mulVec, dotProduct, splitDualLiteralMatrix_def, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro _ _ hne; simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · simp only [Matrix.mulVec, dotProduct, splitDualLiteralMatrix_def, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro _ _ hne; simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Presentation of `splitDualPolytopeLiteral M` as a `Matrix.halfspacePolyhedron`. -/
theorem splitDualPolytopeLiteral_eq_halfspacePolyhedron (M : ConstraintMatrices B Kx M₁ M₂) :
    splitDualPolytopeLiteral M =
      (splitDualLiteralMatrix M).halfspacePolyhedron splitDualHalfspaceRhs := by
  ext u
  rw [mem_splitDualPolytopeLiteral_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  refine ⟨?_, fun h ↦ ⟨fun k ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨hle, hbox⟩ (k | (j | j))
    · simpa only [splitDualLiteralMatrix_mulVec_inl, splitDualHalfspaceRhs_def] using hle k
    · rw [(splitDualLiteralMatrix_mulVec_inr M u j).1, splitDualHalfspaceRhs_def]
      linarith [(hbox j).1]
    · rw [(splitDualLiteralMatrix_mulVec_inr M u j).2, splitDualHalfspaceRhs_def]; exact (hbox j).2
  · simpa only [splitDualLiteralMatrix_mulVec_inl, splitDualHalfspaceRhs_def] using h (Sum.inl k)
  · have hj := h (Sum.inr (Sum.inl j))
    rw [(splitDualLiteralMatrix_mulVec_inr M u j).1, splitDualHalfspaceRhs_def] at hj; linarith
  · have hj := h (Sum.inr (Sum.inr j))
    rwa [(splitDualLiteralMatrix_mulVec_inr M u j).2, splitDualHalfspaceRhs_def] at hj

/-- Presentation of `splitDualPolytopeEq M` as a `Matrix.halfspacePolyhedron`. -/
theorem splitDualPolytopeEq_eq_halfspacePolyhedron (M : ConstraintMatrices B Kx M₁ M₂) :
    splitDualPolytopeEq M =
      (splitDualEqMatrix M).halfspacePolyhedron splitDualHalfspaceRhs := by
  ext u
  have hneg (k : Kx) : (splitDualEqMatrix M *ᵥ u) (Sum.inl (Sum.inr k)) =
      -(splitDualLiteralMatrix M *ᵥ u) (Sum.inl k) := by
    simp only [Matrix.mulVec, dotProduct, splitDualEqMatrix_def, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib]
  rw [mem_splitDualPolytopeEq_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  refine ⟨?_, fun h ↦ ⟨fun k ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨heq, hbox⟩ ((k | k) | (j | j))
    · change (splitDualLiteralMatrix M *ᵥ u) (Sum.inl k) ≤ 0
      rw [splitDualLiteralMatrix_mulVec_inl]; exact (heq k).le
    · rw [hneg, splitDualLiteralMatrix_mulVec_inl, splitDualHalfspaceRhs_def]; linarith [heq k]
    · change (splitDualLiteralMatrix M *ᵥ u) (Sum.inr (Sum.inl j)) ≤ 1
      rw [(splitDualLiteralMatrix_mulVec_inr M u j).1]; linarith [(hbox j).1]
    · change (splitDualLiteralMatrix M *ᵥ u) (Sum.inr (Sum.inr j)) ≤ 0
      rw [(splitDualLiteralMatrix_mulVec_inr M u j).2]; exact (hbox j).2
  · have h1 : (splitDualLiteralMatrix M *ᵥ u) (Sum.inl k) ≤ 0 := h (Sum.inl (Sum.inl k))
    have h2 := h (Sum.inl (Sum.inr k))
    rw [hneg, splitDualHalfspaceRhs_def] at h2
    rw [← splitDualLiteralMatrix_mulVec_inl]; linarith
  · have hj : (splitDualLiteralMatrix M *ᵥ u) (Sum.inr (Sum.inl j)) ≤ 1 := h (Sum.inr (Sum.inl j))
    rw [(splitDualLiteralMatrix_mulVec_inr M u j).1] at hj; linarith
  · have hj : (splitDualLiteralMatrix M *ᵥ u) (Sum.inr (Sum.inr j)) ≤ 0 := h (Sum.inr (Sum.inr j))
    rwa [(splitDualLiteralMatrix_mulVec_inr M u j).2] at hj

/-- Zero vector `0` belongs to `splitDualPolytopeEq M`. -/
theorem zero_mem_splitDualPolytopeEq (M : ConstraintMatrices B Kx M₁ M₂) :
    (0 : M₁ ⊕ M₂ ⊕ M₂ → ℝ) ∈ splitDualPolytopeEq M := by
  rw [mem_splitDualPolytopeEq_iff]
  refine ⟨fun k ↦ ?_, fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
  rw [show (fun m : M₁ ↦ (0 : M₁ ⊕ M₂ ⊕ M₂ → ℝ) (Sum.inl m)) = 0 from rfl,
    show (fun m : M₂ ↦ (0 : M₁ ⊕ M₂ ⊕ M₂ → ℝ) (Sum.inr (Sum.inl m)) -
      (0 : M₁ ⊕ M₂ ⊕ M₂ → ℝ) (Sum.inr (Sum.inr m))) = 0 by ext; simp]
  simp

/-- Zero vector `0` belongs to `splitDualPolytopeLiteral M`. -/
theorem zero_mem_splitDualPolytopeLiteral (M : ConstraintMatrices B Kx M₁ M₂) :
    (0 : M₁ ⊕ M₂ ⊕ M₂ → ℝ) ∈ splitDualPolytopeLiteral M :=
  have hu := zero_mem_splitDualPolytopeEq M; ⟨fun k ↦ (hu.1 k).le, hu.2⟩

/-- Convexity of `splitDualPolytopeEq M`. -/
theorem convex_splitDualPolytopeEq (M : ConstraintMatrices B Kx M₁ M₂) :
    Convex ℝ (splitDualPolytopeEq M) :=
  splitDualPolytopeEq_eq_halfspacePolyhedron M ▸ Matrix.convex_halfspacePolyhedron _ _

/-- Closedness of `splitDualPolytopeEq M`. -/
theorem isClosed_splitDualPolytopeEq (M : ConstraintMatrices B Kx M₁ M₂) :
    IsClosed (splitDualPolytopeEq M) :=
  splitDualPolytopeEq_eq_halfspacePolyhedron M ▸ Matrix.isClosed_halfspacePolyhedron _ _

/-- Compactness of `splitDualPolytopeLiteral M` in `M₁ ⊕ M₂ ⊕ M₂ → ℝ`. -/
theorem isCompact_splitDualPolytopeLiteral (M : ConstraintMatrices B Kx M₁ M₂) :
    IsCompact (splitDualPolytopeLiteral M) := by
  have hbox : IsCompact (Set.univ.pi fun _ : M₁ ⊕ M₂ ⊕ M₂ ↦ Set.Icc (-1 : ℝ) 0) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset
    (splitDualPolytopeLiteral_eq_halfspacePolyhedron M ▸ Matrix.isClosed_halfspacePolyhedron _ _)
    fun _ hu j _ ↦ hu.2 j

/-- Compactness of `splitDualPolytopeEq M` in `M₁ ⊕ M₂ ⊕ M₂ → ℝ`. -/
theorem isCompact_splitDualPolytopeEq (M : ConstraintMatrices B Kx M₁ M₂) :
    IsCompact (splitDualPolytopeEq M) :=
  (isCompact_splitDualPolytopeLiteral M).of_isClosed_subset
    (isClosed_splitDualPolytopeEq M) fun _ hu ↦ ⟨fun k ↦ (hu.1 k).le, hu.2⟩

/-- Finiteness of `(splitDualPolytopeEq M).extremePoints ℝ` when `[Finite Kx]`. -/
theorem finite_extremePoints_splitDualPolytopeEq [Finite Kx]
    (M : ConstraintMatrices B Kx M₁ M₂) :
    ((splitDualPolytopeEq M).extremePoints ℝ).Finite := by
  rw [splitDualPolytopeEq_eq_halfspacePolyhedron]
  exact Optimization.finite_extremePoints_halfspacePolyhedron _ _

/-- Finiteness of `(splitDualPolytopeLiteral M).extremePoints ℝ` when `[Finite Kx]`. -/
theorem finite_extremePoints_splitDualPolytopeLiteral [Finite Kx]
    (M : ConstraintMatrices B Kx M₁ M₂) :
    ((splitDualPolytopeLiteral M).extremePoints ℝ).Finite := by
  rw [splitDualPolytopeLiteral_eq_halfspacePolyhedron]
  exact Optimization.finite_extremePoints_halfspacePolyhedron _ _

private lemma exists_mem_extremePoints_isMaxOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hcomp : IsCompact P) (hne : P.Nonempty) (l : E →L[ℝ] ℝ) :
    ∃ uStar ∈ P.extremePoints ℝ, ∀ u ∈ P, l u ≤ l uStar := by
  obtain ⟨z, hzP, hzMax⟩ := hcomp.exists_isMaxOn hne l.continuous.continuousOn
  have hexp : IsExposed ℝ P {u ∈ P | ∀ w ∈ P, l w ≤ l u} := fun _ ↦ ⟨l, rfl⟩
  obtain ⟨uStar, huStar⟩ := (hexp.isCompact hcomp).extremePoints_nonempty ⟨z, hzP, hzMax⟩
  exact ⟨uStar, hexp.isExtreme.extremePoints_subset_extremePoints huStar, huStar.1.2⟩

private lemma exists_mem_extremePoints_splitPolytope_ge [Fintype B]
    (M : ConstraintMatrices B Kx M₁ M₂) {P : Set (M₁ ⊕ M₂ ⊕ M₂ → ℝ)} (hcomp : IsCompact P)
    (hne : P.Nonempty) (dBar deltaD : B → ℝ) (lam : ℝ) (γ zPos zNeg : B → ℝ) :
    ∃ uStar ∈ P.extremePoints ℝ, ∀ u ∈ P,
      milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg u) ≤
        milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg uStar) := by
  let ξ := Optimization.hyperboxVertex dBar deltaD lam zPos zNeg
  let l : (M₁ ⊕ M₂ ⊕ M₂ → ℝ) →L[ℝ] ℝ :=
    (∑ m₁ : M₁, (M.h₁ m₁ + (M.H₁ *ᵥ ξ) m₁) •
        ContinuousLinearMap.proj (R := ℝ) (Sum.inl m₁)) +
      (∑ m₂ : M₂, (M.h₂ m₂ + (M.H₂ *ᵥ ξ) m₂) •
        ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inl m₂))) -
      ∑ m₂ : M₂, (M.h₂ m₂ + (M.H₂ *ᵥ ξ) m₂) •
        ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inr m₂))
  have hl_eq (u : M₁ ⊕ M₂ ⊕ M₂ → ℝ) :
      milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg u) =
        l u - ξ ⬝ᵥ γ := by
    rw [mkMilpVarsFromSplitVec_def, milpSubproblemObj_mkMilpVarsFromSplit, dualMasObj_apply]
    simp only [l, sub_apply, add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dotProduct, Pi.add_apply, Pi.sub_apply]
    congr 1; rw [add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  obtain ⟨uStar, huExt, huMax⟩ := exists_mem_extremePoints_isMaxOn hcomp hne l
  exact ⟨uStar, huExt, fun u hu ↦ by rw [hl_eq u, hl_eq uStar]; linarith [huMax u hu]⟩

/-- For any `[Fintype B]`, `(zPos, zNeg)`, and `(lam, γ)`, `milpSubproblemObj` over
`splitDualPolytopeEq M` attains its maximum at an extreme point of `splitDualPolytopeEq M`. -/
theorem exists_mem_extremePoints_splitDualPolytopeEq_ge [Fintype B]
    (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ) (γ zPos zNeg : B → ℝ) :
    ∃ uStar ∈ (splitDualPolytopeEq M).extremePoints ℝ, ∀ u ∈ splitDualPolytopeEq M,
      milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg u) ≤
        milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg uStar) :=
  exists_mem_extremePoints_splitPolytope_ge M (isCompact_splitDualPolytopeEq M)
    ⟨0, zero_mem_splitDualPolytopeEq M⟩ dBar deltaD lam γ zPos zNeg

/-- For any `[Fintype B]`, `(zPos, zNeg)`, and `(lam, γ)`, `milpSubproblemObj` over
`splitDualPolytopeLiteral M` attains its maximum at an extreme point of
`splitDualPolytopeLiteral M`. -/
theorem exists_mem_extremePoints_splitDualPolytopeLiteral_ge [Fintype B]
    (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ) (γ zPos zNeg : B → ℝ) :
    ∃ uStar ∈ (splitDualPolytopeLiteral M).extremePoints ℝ, ∀ u ∈ splitDualPolytopeLiteral M,
      milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg u) ≤
        milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec zPos zNeg uStar) :=
  exists_mem_extremePoints_splitPolytope_ge M (isCompact_splitDualPolytopeLiteral M)
    ⟨0, zero_mem_splitDualPolytopeLiteral M⟩ dBar deltaD lam γ zPos zNeg

end SplitDualPolytopes

section ExtremeCutPool

variable {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]

/-- Finite pool of extreme-point MILP subproblem variables for unrestricted primal `x`
(`A₁ᵀ μ + A₂ᵀ ν = 0`). -/
def extremeMilpCutPoolEq (M : ConstraintMatrices B Kx M₁ M₂) :
    Set (MilpSubproblemVars B M₁ M₂) :=
  {v | ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
    ∃ u ∈ (splitDualPolytopeEq M).extremePoints ℝ, v = mkMilpVarsFromSplitVec zPos zNeg u}

lemma extremeMilpCutPoolEq_def (M : ConstraintMatrices B Kx M₁ M₂) :
    extremeMilpCutPoolEq M = {v | ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
      ∃ u ∈ (splitDualPolytopeEq M).extremePoints ℝ, v = mkMilpVarsFromSplitVec zPos zNeg u} := rfl

@[simp, grind =] lemma mem_extremeMilpCutPoolEq_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {v : MilpSubproblemVars B M₁ M₂} :
    v ∈ extremeMilpCutPoolEq M ↔ ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
      ∃ u ∈ (splitDualPolytopeEq M).extremePoints ℝ, v = mkMilpVarsFromSplitVec zPos zNeg u :=
  Iff.rfl

/-- Finite pool of extreme-point MILP subproblem variables for literal dual feasibility `(9b)`
(`A₁ᵀ μ + A₂ᵀ ν ≤ 0`). -/
def extremeMilpCutPoolLiteral (M : ConstraintMatrices B Kx M₁ M₂) :
    Set (MilpSubproblemVars B M₁ M₂) :=
  {v | ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
    ∃ u ∈ (splitDualPolytopeLiteral M).extremePoints ℝ, v = mkMilpVarsFromSplitVec zPos zNeg u}

lemma extremeMilpCutPoolLiteral_def (M : ConstraintMatrices B Kx M₁ M₂) :
    extremeMilpCutPoolLiteral M =
      {v | ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
        ∃ u ∈ (splitDualPolytopeLiteral M).extremePoints ℝ,
          v = mkMilpVarsFromSplitVec zPos zNeg u} := rfl

@[simp, grind =] lemma mem_extremeMilpCutPoolLiteral_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {v : MilpSubproblemVars B M₁ M₂} :
    v ∈ extremeMilpCutPoolLiteral M ↔
      ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
        ∃ u ∈ (splitDualPolytopeLiteral M).extremePoints ℝ,
          v = mkMilpVarsFromSplitVec zPos zNeg u := Iff.rfl

/-- Nonemptiness of `extremeMilpCutPoolEq M`. -/
theorem extremeMilpCutPoolEq_nonempty (M : ConstraintMatrices B Kx M₁ M₂) :
    (extremeMilpCutPoolEq M).Nonempty := by
  obtain ⟨u, hu⟩ := (isCompact_splitDualPolytopeEq M).extremePoints_nonempty
    ⟨0, zero_mem_splitDualPolytopeEq M⟩
  exact ⟨_, (fun _ ↦ 1), (fun _ ↦ 0), Optimization.isBinaryDirPair_const_one_zero, u, hu, rfl⟩

/-- Nonemptiness of `extremeMilpCutPoolLiteral M`. -/
theorem extremeMilpCutPoolLiteral_nonempty (M : ConstraintMatrices B Kx M₁ M₂) :
    (extremeMilpCutPoolLiteral M).Nonempty := by
  obtain ⟨u, hu⟩ := (isCompact_splitDualPolytopeLiteral M).extremePoints_nonempty
    ⟨0, zero_mem_splitDualPolytopeLiteral M⟩
  exact ⟨_, (fun _ ↦ 1), (fun _ ↦ 0), Optimization.isBinaryDirPair_const_one_zero, u, hu, rfl⟩

/-- Every element of `extremeMilpCutPoolEq M` satisfies `IsMilpSubproblemFeasibleEq M`. -/
theorem extremeMilpCutPoolEq_subset (M : ConstraintMatrices B Kx M₁ M₂) :
    extremeMilpCutPoolEq M ⊆ {v | IsMilpSubproblemFeasibleEq M v} := by
  rintro _ ⟨zPos, zNeg, hz, u, huExt, rfl⟩
  obtain ⟨heq, hbox⟩ := mem_splitDualPolytopeEq_iff.mp (extremePoints_subset huExt)
  rw [Set.mem_ofPred_eq, mkMilpVarsFromSplitVec_def]
  exact isMilpSubproblemFeasibleEq_iff.mpr ⟨heq, isMilpLinearCons_mkMilpVarsFromSplit hz
    (fun m ↦ hbox (Sum.inl m)) (fun m ↦ hbox (Sum.inr (Sum.inl m)))
    (fun m ↦ hbox (Sum.inr (Sum.inr m)))⟩

/-- Every element of `extremeMilpCutPoolLiteral M` satisfies
`IsMilpSubproblemFeasibleLiteral M`. -/
theorem extremeMilpCutPoolLiteral_subset (M : ConstraintMatrices B Kx M₁ M₂) :
    extremeMilpCutPoolLiteral M ⊆ {v | IsMilpSubproblemFeasibleLiteral M v} := by
  rintro _ ⟨zPos, zNeg, hz, u, huExt, rfl⟩
  obtain ⟨hle, hbox⟩ := mem_splitDualPolytopeLiteral_iff.mp (extremePoints_subset huExt)
  rw [Set.mem_ofPred_eq, mkMilpVarsFromSplitVec_def]
  exact isMilpSubproblemFeasibleLiteral_iff.mpr ⟨hle, isMilpLinearCons_mkMilpVarsFromSplit hz
    (fun m ↦ hbox (Sum.inl m)) (fun m ↦ hbox (Sum.inr (Sum.inl m)))
    (fun m ↦ hbox (Sum.inr (Sum.inr m)))⟩

/-- **Finiteness of `extremeMilpCutPoolEq M`** over finite bus and primal-variable index sets. -/
theorem finite_extremeMilpCutPoolEq [Finite B] [Finite Kx]
    (M : ConstraintMatrices B Kx M₁ M₂) : (extremeMilpCutPoolEq M).Finite := by
  refine ((Optimization.finite_isBinaryDirPair (ι := B)).prod
    (finite_extremePoints_splitDualPolytopeEq M) |>.image fun q ↦
      mkMilpVarsFromSplitVec q.1.1 q.1.2 q.2).subset ?_
  rintro _ ⟨zPos, zNeg, hz, u, hu, rfl⟩; exact ⟨((zPos, zNeg), u), ⟨hz, hu⟩, rfl⟩

/-- **Finiteness of `extremeMilpCutPoolLiteral M`** over finite bus and primal-variable index
sets. -/
theorem finite_extremeMilpCutPoolLiteral [Finite B] [Finite Kx]
    (M : ConstraintMatrices B Kx M₁ M₂) : (extremeMilpCutPoolLiteral M).Finite := by
  refine ((Optimization.finite_isBinaryDirPair (ι := B)).prod
    (finite_extremePoints_splitDualPolytopeLiteral M) |>.image fun q ↦
      mkMilpVarsFromSplitVec q.1.1 q.1.2 q.2).subset ?_
  rintro _ ⟨zPos, zNeg, hz, u, hu, rfl⟩; exact ⟨((zPos, zNeg), u), ⟨hz, hu⟩, rfl⟩

end ExtremeCutPool

section ExtremePoolExactnessAndConvergence

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]

private lemma exists_mem_extremePool_of_polytope (M : ConstraintMatrices B Kx M₁ M₂)
    {P : Set (M₁ ⊕ M₂ ⊕ M₂ → ℝ)} {Feas : MilpSubproblemVars B M₁ M₂ → Prop}
    (hcomp : IsCompact P) (hne : P.Nonempty)
    (hDecomp : ∀ v, Feas v → IsMilpLinearCons v ∧ Sum.elim v.μ (Sum.elim v.νa v.νb) ∈ P)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) :
    ∃ vStar ∈ {v | ∃ zPos zNeg : B → ℝ, Optimization.IsBinaryDirPair zPos zNeg ∧
        ∃ u ∈ P.extremePoints ℝ, v = mkMilpVarsFromSplitVec zPos zNeg u},
      ∀ v, Feas v →
        milpSubproblemObj M dBar deltaD lam γ v ≤ milpSubproblemObj M dBar deltaD lam γ vStar := by
  classical
  let DirSet := {p : (B → ℝ) × (B → ℝ) | Optimization.IsBinaryDirPair p.1 p.2}
  let _ : Fintype DirSet := (Optimization.finite_isBinaryDirPair (ι := B)).fintype
  have hDirNe : (Finset.univ : Finset DirSet).Nonempty :=
    ⟨⟨((fun _ ↦ 1), (fun _ ↦ 0)), Optimization.isBinaryDirPair_const_one_zero⟩, Finset.mem_univ _⟩
  choose uFn huExt huMax using fun p : DirSet ↦
    exists_mem_extremePoints_splitPolytope_ge M hcomp hne dBar deltaD lam γ p.1.1 p.1.2
  let vFn (p : DirSet) := mkMilpVarsFromSplitVec p.1.1 p.1.2 (uFn p)
  obtain ⟨pStar, _, hpStar⟩ := Finset.exists_max_image Finset.univ
    (fun p ↦ milpSubproblemObj M dBar deltaD lam γ (vFn p)) hDirNe
  refine ⟨vFn pStar, ⟨pStar.1.1, pStar.1.2, pStar.2, uFn pStar, huExt pStar, rfl⟩, fun v hv ↦ ?_⟩
  obtain ⟨hlin, huMem⟩ := hDecomp v hv
  let p : DirSet := ⟨(v.zPos, v.zNeg), (isMilpLinearCons_iff.mp hlin).2.2.2.2.2.2.2.2.2⟩
  let u : M₁ ⊕ M₂ ⊕ M₂ → ℝ := Sum.elim v.μ (Sum.elim v.νa v.νb)
  calc milpSubproblemObj M dBar deltaD lam γ v
      = milpSubproblemObj M dBar deltaD lam γ (mkMilpVarsFromSplitVec p.1.1 p.1.2 u) :=
        congrArg _ (eq_mkMilpVarsFromSplit_of_isMilpLinearCons hlin)
    _ ≤ milpSubproblemObj M dBar deltaD lam γ (vFn p) := huMax p u huMem
    _ ≤ milpSubproblemObj M dBar deltaD lam γ (vFn pStar) := hpStar p (Finset.mem_univ p)

/-- **Extreme-pool attainment for `IsMilpSubproblemFeasibleEq`**: for every `lam` and `γ`, some
`vStar ∈ extremeMilpCutPoolEq M` maximizes `milpSubproblemObj` over all `IsMilpSubproblemFeasibleEq
M`. -/
theorem exists_mem_extremeMilpCutPoolEq_ge (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) :
    ∃ vStar ∈ extremeMilpCutPoolEq M, ∀ v, IsMilpSubproblemFeasibleEq M v →
      milpSubproblemObj M dBar deltaD lam γ v ≤
        milpSubproblemObj M dBar deltaD lam γ vStar :=
  exists_mem_extremePool_of_polytope M (isCompact_splitDualPolytopeEq M)
    ⟨0, zero_mem_splitDualPolytopeEq M⟩
    (fun v hv ↦ by
      obtain ⟨heq, hlin⟩ := isMilpSubproblemFeasibleEq_iff.mp hv
      obtain ⟨hμ, hνa, hνb, _⟩ := isMilpLinearCons_iff.mp hlin
      refine ⟨hlin, mem_splitDualPolytopeEq_iff.mpr ⟨heq, ?_⟩⟩
      rintro (m | (m | m)); exacts [hμ m, hνa m, hνb m]) dBar deltaD lam γ

/-- **Extreme-pool `sSup` exactness (`Eq`)**: maximizing `milpSubproblemObj` over
`extremeMilpCutPoolEq M` equals maximizing over `{v | IsMilpSubproblemFeasibleEq M v}`. -/
theorem sSup_milpSubproblemObj_extremeMilpCutPoolEq_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) :
    sSup (milpSubproblemObj M dBar deltaD lam γ '' extremeMilpCutPoolEq M) =
      sSup (milpSubproblemObj M dBar deltaD lam γ '' {v | IsMilpSubproblemFeasibleEq M v}) := by
  obtain ⟨vStar, hvPool, hvMax⟩ := exists_mem_extremeMilpCutPoolEq_ge M dBar deltaD lam γ
  have h1 : IsGreatest (milpSubproblemObj M dBar deltaD lam γ '' extremeMilpCutPoolEq M)
      (milpSubproblemObj M dBar deltaD lam γ vStar) :=
    ⟨⟨vStar, hvPool, rfl⟩, Set.forall_mem_image.mpr fun v hv ↦
      hvMax v (extremeMilpCutPoolEq_subset M hv)⟩
  have h2 : IsGreatest (milpSubproblemObj M dBar deltaD lam γ ''
      {v | IsMilpSubproblemFeasibleEq M v}) (milpSubproblemObj M dBar deltaD lam γ vStar) :=
    ⟨⟨vStar, extremeMilpCutPoolEq_subset M hvPool, rfl⟩, Set.forall_mem_image.mpr hvMax⟩
  rw [h1.csSup_eq, h2.csSup_eq]

/-- **Extreme-pool attainment for `IsMilpSubproblemFeasibleLiteral`**: for every `lam` and `γ`,
some `vStar ∈ extremeMilpCutPoolLiteral M` maximizes `milpSubproblemObj` over all
`IsMilpSubproblemFeasibleLiteral M`. -/
theorem exists_mem_extremeMilpCutPoolLiteral_ge (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) :
    ∃ vStar ∈ extremeMilpCutPoolLiteral M, ∀ v, IsMilpSubproblemFeasibleLiteral M v →
      milpSubproblemObj M dBar deltaD lam γ v ≤
        milpSubproblemObj M dBar deltaD lam γ vStar :=
  exists_mem_extremePool_of_polytope M (isCompact_splitDualPolytopeLiteral M)
    ⟨0, zero_mem_splitDualPolytopeLiteral M⟩
    (fun v hv ↦ by
      obtain ⟨hle, hlin⟩ := isMilpSubproblemFeasibleLiteral_iff.mp hv
      obtain ⟨hμ, hνa, hνb, _⟩ := isMilpLinearCons_iff.mp hlin
      refine ⟨hlin, mem_splitDualPolytopeLiteral_iff.mpr ⟨hle, ?_⟩⟩
      rintro (m | (m | m)); exacts [hμ m, hνa m, hνb m]) dBar deltaD lam γ

/-- **Extreme-pool `sSup` exactness (`Literal`)**: maximizing `milpSubproblemObj` over
`extremeMilpCutPoolLiteral M` equals maximizing over `{v | IsMilpSubproblemFeasibleLiteral M v}`. -/
theorem sSup_milpSubproblemObj_extremeMilpCutPoolLiteral_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) :
    sSup (milpSubproblemObj M dBar deltaD lam γ '' extremeMilpCutPoolLiteral M) =
      sSup (milpSubproblemObj M dBar deltaD lam γ ''
        {v | IsMilpSubproblemFeasibleLiteral M v}) := by
  obtain ⟨vStar, hvPool, hvMax⟩ := exists_mem_extremeMilpCutPoolLiteral_ge M dBar deltaD lam γ
  have h1 : IsGreatest (milpSubproblemObj M dBar deltaD lam γ '' extremeMilpCutPoolLiteral M)
      (milpSubproblemObj M dBar deltaD lam γ vStar) :=
    ⟨⟨vStar, hvPool, rfl⟩, Set.forall_mem_image.mpr fun v hv ↦
      hvMax v (extremeMilpCutPoolLiteral_subset M hv)⟩
  have h2 : IsGreatest (milpSubproblemObj M dBar deltaD lam γ ''
      {v | IsMilpSubproblemFeasibleLiteral M v}) (milpSubproblemObj M dBar deltaD lam γ vStar) :=
    ⟨⟨vStar, extremeMilpCutPoolLiteral_subset M hvPool, rfl⟩, Set.forall_mem_image.mpr hvMax⟩
  rw [h1.csSup_eq, h2.csSup_eq]

/-- **Stopping-check feasibility and global optimality (`Eq`)**: if `(lam, γ, w)` is feasible for
the McCormick master LP on `cuts`, `0 ≤ K`, and `γHat = Optimization.vecPerspectiveRecover lam w`
satisfies `(12)` on `extremeMilpCutPoolEq M`, then `(lam, γHat)` is feasible for the full bilinear
master problem over `{v | IsMilpSubproblemFeasibleEq M v}`, and if `lam` attains
`mcCormickMasterOpt` on `cuts ⊆ {v | IsMilpSubproblemFeasibleEq M v}`, then `lam` equals both full
master optima. -/
theorem fullMasterFeasible_of_stopping_check {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts : Set (MilpSubproblemVars B M₁ M₂)}
    {lam : ℝ} {γ w : B → ℝ} (hK : 0 ≤ K)
    (hmc : IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w)
    (hcheck : ∀ v ∈ extremeMilpCutPoolEq M,
      dBar ⬝ᵥ Optimization.vecPerspectiveRecover lam w +
        milpSubproblemObj M dBar deltaD lam (Optimization.vecPerspectiveRecover lam w) v ≤ beta) :
    let γHat := Optimization.vecPerspectiveRecover lam w
    IsBilinearMasterFeasible M dBar deltaD beta K {v | IsMilpSubproblemFeasibleEq M v} lam γHat ∧
      (cuts ⊆ {v | IsMilpSubproblemFeasibleEq M v} →
        lam = mcCormickMasterOpt M dBar deltaD beta K cuts →
        lam = bilinearMasterOpt M dBar deltaD beta K {v | IsMilpSubproblemFeasibleEq M v} ∧
          lam = mcCormickMasterOpt M dBar deltaD beta K
            {v | IsMilpSubproblemFeasibleEq M v}) := by
  intro γHat
  obtain ⟨hbilCuts, _, _⟩ := isBilinearMasterFeasible_vecPerspectiveRecover hK hmc
  obtain ⟨vMax, hvMaxPool, hvMaxLe⟩ := exists_mem_extremeMilpCutPoolEq_ge M dBar deltaD lam γHat
  have hFull : IsBilinearMasterFeasible M dBar deltaD beta K
      {v | IsMilpSubproblemFeasibleEq M v} lam γHat :=
    isBilinearMasterFeasible_iff.mpr ⟨(isBilinearMasterFeasible_iff.mp hbilCuts).1,
      (isBilinearMasterFeasible_iff.mp hbilCuts).2.1, fun v hv ↦ by
        rw [feasibilityCutLhs_eq_dotProduct_add_milpSubproblemObj]
        linarith [hvMaxLe v hv, hcheck vMax hvMaxPool]⟩
  refine ⟨hFull, fun hSub hOpt ↦ ?_⟩
  have hEqBil : lam = bilinearMasterOpt M dBar deltaD beta K
      {v | IsMilpSubproblemFeasibleEq M v} :=
    le_antisymm
      (le_csSup (bddAbove_bilinearMasterFeasible M dBar deltaD beta K _) ⟨γHat, hFull⟩)
      ((bilinearMasterOpt_anti_cuts hSub ⟨lam, γHat, hFull⟩).trans_eq
        ((mcCormickMasterOpt_eq_bilinearMasterOpt M dBar deltaD beta cuts hK).symm.trans hOpt.symm))
  exact ⟨hEqBil, hEqBil.trans
    (mcCormickMasterOpt_eq_bilinearMasterOpt M dBar deltaD beta _ hK).symm⟩

/-- **Strict extreme cut separation**: if `(lam, γ, w)` is McCormick-master-feasible on `cuts`,
`0 ≤ K`, and `γHat = Optimization.vecPerspectiveRecover lam w` violates `(12)` on
`extremeMilpCutPoolEq M`, then there exists `vStar ∈ extremeMilpCutPoolEq M` with `vStar ∉ cuts`
strictly violating `(12)` and cutting off `(lam, γ', w)` for every `γ' : B → ℝ`. -/
theorem exists_new_extreme_cut_of_not_stopping_check {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts : Set (MilpSubproblemVars B M₁ M₂)}
    {lam : ℝ} {γ w : B → ℝ} (hK : 0 ≤ K)
    (hmc : IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w)
    (hnot : ¬ ∀ v ∈ extremeMilpCutPoolEq M,
      dBar ⬝ᵥ Optimization.vecPerspectiveRecover lam w +
        milpSubproblemObj M dBar deltaD lam (Optimization.vecPerspectiveRecover lam w) v ≤ beta) :
    let γHat := Optimization.vecPerspectiveRecover lam w
    ∃ vStar ∈ extremeMilpCutPoolEq M, vStar ∉ cuts ∧
      beta < dBar ⬝ᵥ γHat + milpSubproblemObj M dBar deltaD lam γHat vStar ∧
      beta < mcCormickCutLhs M dBar deltaD lam w vStar ∧
      ∀ γ', ¬ IsMcCormickMasterFeasible M dBar deltaD beta K (insert vStar cuts) lam γ' w := by
  intro γHat
  push Not at hnot
  obtain ⟨vStar, hvPool, hvLt⟩ := hnot
  obtain ⟨_, _, hcutEq⟩ := isBilinearMasterFeasible_vecPerspectiveRecover hK hmc
  have hmcLt : beta < mcCormickCutLhs M dBar deltaD lam w vStar := by
    rwa [hcutEq vStar, feasibilityCutLhs_eq_dotProduct_add_milpSubproblemObj]
  exact ⟨vStar, hvPool, fun hvMem ↦
      hmcLt.not_ge ((isMcCormickMasterFeasible_iff.mp hmc).2.2.2 vStar hvMem),
    hvLt, hmcLt, fun γ' hmc' ↦
      hmcLt.not_ge ((isMcCormickMasterFeasible_iff.mp hmc').2.2.2 vStar (Set.mem_insert _ _))⟩

/-- **Finite cutting-plane termination (`Eq`)**: over `[Finite Kx]`, active non-terminated McCormick
cutting-plane steps never repeat an extreme cut in `extremeMilpCutPoolEq M`, have cardinality at
most `(extremeMilpCutPoolEq M).ncard`, and terminate by step `T ≤ (extremeMilpCutPoolEq M).ncard`.
-/
theorem cuttingPlane_mcCormick_finite_termination [Finite Kx]
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ}
    {cuts : ℕ → Set (MilpSubproblemVars B M₁ M₂)} {lam : ℕ → ℝ} {γ w : ℕ → B → ℝ}
    {vStar : ℕ → MilpSubproblemVars B M₁ M₂} (hK : 0 ≤ K)
    (hMono : ∀ k, cuts k ⊆ cuts (k + 1))
    (hStep : ∀ k,
      IsMcCormickMasterFeasible M dBar deltaD beta K (cuts k) (lam k) (γ k) (w k) →
      (¬ ∀ v ∈ extremeMilpCutPoolEq M,
        dBar ⬝ᵥ Optimization.vecPerspectiveRecover (lam k) (w k) +
          milpSubproblemObj M dBar deltaD (lam k)
            (Optimization.vecPerspectiveRecover (lam k) (w k)) v ≤ beta) →
      vStar k ∈ extremeMilpCutPoolEq M ∧ vStar k ∈ cuts (k + 1) ∧
        beta < dBar ⬝ᵥ Optimization.vecPerspectiveRecover (lam k) (w k) +
          milpSubproblemObj M dBar deltaD (lam k)
            (Optimization.vecPerspectiveRecover (lam k) (w k)) (vStar k)) :
    let γHat : ℕ → B → ℝ := fun k ↦ Optimization.vecPerspectiveRecover (lam k) (w k)
    let active : Set ℕ :=
      {k | IsMcCormickMasterFeasible M dBar deltaD beta K (cuts k) (lam k) (γ k) (w k) ∧
        ¬ ∀ v ∈ extremeMilpCutPoolEq M,
          dBar ⬝ᵥ γHat k + milpSubproblemObj M dBar deltaD (lam k) (γHat k) v ≤ beta}
    Set.InjOn vStar active ∧ active.Finite ∧ active.ncard ≤ (extremeMilpCutPoolEq M).ncard ∧
      ∃ T ≤ (extremeMilpCutPoolEq M).ncard, T ∉ active := by
  intro γHat active
  classical
  let done (k : ℕ) : Prop := k ∉ active
  let eval (v : MilpSubproblemVars B M₁ M₂) (k : ℕ) : ℝ :=
    if done k then beta else mcCormickCutLhs M dBar deltaD (lam k) (w k) v
  have hSubMono : ∀ s t, s ≤ t → cuts s ⊆ cuts t := fun s t hle ↦ by
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (hMono m)
  have hCut : ∀ s t, s < t → ¬ done s → eval (vStar s) t ≤ beta := fun s t hst hs ↦ by
    have hsAct : s ∈ active := not_not.mp hs
    by_cases ht : done t
    · simp [eval, ht]
    · have htAct : t ∈ active := not_not.mp ht
      simp only [eval, ht, ↓reduceIte]
      exact (isMcCormickMasterFeasible_iff.mp htAct.1).2.2.2 (vStar s)
        (hSubMono (s + 1) t (Nat.succ_le_of_lt hst) (hStep s hsAct.1 hsAct.2).2.1)
  have hViol : ∀ t, ¬ done t → vStar t ∈ extremeMilpCutPoolEq M ∧ beta < eval (vStar t) t :=
    fun t ht ↦ by
      have htAct : t ∈ active := not_not.mp ht
      obtain ⟨hvPool, _, hvLt⟩ := hStep t htAct.1 htAct.2
      obtain ⟨_, _, hcutEq⟩ := isBilinearMasterFeasible_vecPerspectiveRecover hK htAct.1
      refine ⟨hvPool, ?_⟩
      simpa only [eval, ht, ↓reduceIte, hcutEq (vStar t),
        feasibilityCutLhs_eq_dotProduct_add_milpSubproblemObj] using hvLt
  have hTerm := Optimization.cuttingPlane_finite_termination (finite_extremeMilpCutPoolEq M)
    eval id (fun _ ↦ beta) vStar done hCut hViol
  have hSetEq : {t | ¬ done t} = active := by ext t; simp [done]
  simpa only [hSetEq, done] using hTerm

/-- **Existence and exact convergence of the McCormick cutting-plane algorithm**: whenever `0 ≤ K`
and the full semi-infinite master problem is feasible, there exists a cutting-plane trajectory
`(cuts, lam, γ, w)` initialized at `cuts 0 = ∅` (`lam 0 = 1`) solving the McCormick master LP to
global optimality at every step and terminating at some `T ≤ (extremeMilpCutPoolEq M).ncard` with
`(lam T, Optimization.vecPerspectiveRecover (lam T) (w T))` globally optimal for the full bilinear
master problem over `{v | IsMilpSubproblemFeasibleEq M v}`. -/
theorem exists_cuttingPlane_mcCormick_trajectory [Finite Kx]
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ} (hK : 0 ≤ K)
    (hFeas : ∃ lam₀ γ₀, IsBilinearMasterFeasible M dBar deltaD beta K
      {v | IsMilpSubproblemFeasibleEq M v} lam₀ γ₀) :
    ∃ (cuts : ℕ → Set (MilpSubproblemVars B M₁ M₂)) (lam : ℕ → ℝ) (γ w : ℕ → B → ℝ),
      cuts 0 = ∅ ∧ lam 0 = 1 ∧
      (∀ k, cuts k ⊆ {v | IsMilpSubproblemFeasibleEq M v} ∧ cuts k ⊆ cuts (k + 1) ∧
        IsMcCormickMasterFeasible M dBar deltaD beta K (cuts k) (lam k) (γ k) (w k) ∧
        lam k = mcCormickMasterOpt M dBar deltaD beta K (cuts k)) ∧
      ∃ T ≤ (extremeMilpCutPoolEq M).ncard,
        let γHat := Optimization.vecPerspectiveRecover (lam T) (w T)
        (∀ v ∈ extremeMilpCutPoolEq M,
          dBar ⬝ᵥ γHat + milpSubproblemObj M dBar deltaD (lam T) γHat v ≤ beta) ∧
        IsBilinearMasterFeasible M dBar deltaD beta K
          {v | IsMilpSubproblemFeasibleEq M v} (lam T) γHat ∧
        lam T = bilinearMasterOpt M dBar deltaD beta K {v | IsMilpSubproblemFeasibleEq M v} ∧
        lam T = mcCormickMasterOpt M dBar deltaD beta K {v | IsMilpSubproblemFeasibleEq M v} := by
  classical
  obtain ⟨lam₀, γ₀, h₀⟩ := hFeas
  let SubPool := {C : Set (MilpSubproblemVars B M₁ M₂) // C ⊆ {v | IsMilpSubproblemFeasibleEq M v}}
  have hSubFeas (C : SubPool) :
      ∃ lam' γ' w', IsMcCormickMasterFeasible M dBar deltaD beta K C.1 lam' γ' w' :=
    ⟨lam₀, γ₀, lam₀ • γ₀, (isBilinearMasterFeasible_iff.mpr ⟨(isBilinearMasterFeasible_iff.mp h₀).1,
      (isBilinearMasterFeasible_iff.mp h₀).2.1,
      fun v hv ↦ (isBilinearMasterFeasible_iff.mp h₀).2.2 v (C.2 hv)⟩).isMcCormickMasterFeasible⟩
  choose lamFn γFn wFn hMcFn hOptFn _ using fun C : SubPool ↦
    exists_isGreatest_mcCormickMaster (hSubFeas C)
  obtain ⟨vDef, _⟩ := extremeMilpCutPoolEq_nonempty M
  let checkProp (C : SubPool) : Prop :=
    ∀ v ∈ extremeMilpCutPoolEq M,
      dBar ⬝ᵥ Optimization.vecPerspectiveRecover (lamFn C) (wFn C) +
        milpSubproblemObj M dBar deltaD (lamFn C)
          (Optimization.vecPerspectiveRecover (lamFn C) (wFn C)) v ≤ beta
  let nextCut (C : SubPool) : MilpSubproblemVars B M₁ M₂ :=
    if h : checkProp C then vDef
    else (exists_new_extreme_cut_of_not_stopping_check hK (hMcFn C) h).choose
  have hNextEq (C : SubPool) (hnot : ¬ checkProp C) :
      nextCut C = (exists_new_extreme_cut_of_not_stopping_check hK (hMcFn C) hnot).choose :=
    dite_eq_right_of_eq_false (eq_false hnot)
  let stepC : ℕ → SubPool :=
    Nat.rec ⟨∅, Set.empty_subset _⟩ fun _ C ↦
      if h : checkProp C then C
      else ⟨insert (nextCut C) C.1, Set.insert_subset_iff.mpr
        ⟨extremeMilpCutPoolEq_subset M ((hNextEq C h).symm ▸
          (exists_new_extreme_cut_of_not_stopping_check hK (hMcFn C) h).choose_spec.1), C.2⟩⟩
  let cuts (k : ℕ) := (stepC k).1
  let lam (k : ℕ) := lamFn (stepC k)
  let γ (k : ℕ) := γFn (stepC k)
  let w (k : ℕ) := wFn (stepC k)
  let vStar (k : ℕ) := nextCut (stepC k)
  have hMono : ∀ k, cuts k ⊆ cuts (k + 1) := fun k ↦ by
    dsimp only [cuts, stepC]; split_ifs
    · exact Set.Subset.rfl
    · exact Set.subset_insert _ _
  have hStep : ∀ k,
      IsMcCormickMasterFeasible M dBar deltaD beta K (cuts k) (lam k) (γ k) (w k) →
      ¬ checkProp (stepC k) →
      vStar k ∈ extremeMilpCutPoolEq M ∧ vStar k ∈ cuts (k + 1) ∧
        beta < dBar ⬝ᵥ Optimization.vecPerspectiveRecover (lam k) (w k) +
          milpSubproblemObj M dBar deltaD (lam k)
            (Optimization.vecPerspectiveRecover (lam k) (w k)) (vStar k) := by
    intro k _ hnot
    have hspec :=
      (exists_new_extreme_cut_of_not_stopping_check hK (hMcFn (stepC k)) hnot).choose_spec
    have hvEq : vStar k = _ := hNextEq (stepC k) hnot
    have hCutsNext : cuts (k + 1) = insert (vStar k) (cuts k) :=
      congrArg Subtype.val (dite_eq_right_of_eq_false (eq_false hnot))
    exact ⟨hvEq ▸ hspec.1, hCutsNext ▸ Set.mem_insert _ _, hvEq ▸ hspec.2.2.1⟩
  obtain ⟨_, _, _, T, hTle, hTnotAct⟩ :=
    cuttingPlane_mcCormick_finite_termination hK hMono hStep
  have hCheckT : checkProp (stepC T) := by
    by_contra hnot; exact hTnotAct ⟨hMcFn (stepC T), hnot⟩
  obtain ⟨hFullT, hOptT⟩ := fullMasterFeasible_of_stopping_check hK (hMcFn (stepC T)) hCheckT
  obtain ⟨hOptBilT, hOptMcT⟩ := hOptT (stepC T).2 (hOptFn (stepC T))
  refine ⟨cuts, lam, γ, w, rfl, ?_, fun k ↦
    ⟨(stepC k).2, hMono k, hMcFn (stepC k), hOptFn (stepC k)⟩,
    T, hTle, hCheckT, hFullT, hOptBilT, hOptMcT⟩
  change lamFn (stepC 0) = 1
  rw [hOptFn (stepC 0)]
  exact mcCormickMasterOpt_empty M dBar deltaD beta hK

end ExtremePoolExactnessAndConvergence

end Papers.arxiv_2407_14947
