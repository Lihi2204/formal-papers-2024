module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.SuperclosenessM2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Section 5 Main DDG Supercloseness Theorems and End-to-End Solvability

This module formalizes left-subtraction linearity of `ddgBilin` for `C²([a, b])` functions,
the Section 5 error-equation identity `B(π w - w, ξ) = B(π w - w_h, ξ)`, the main DDG energy-norm
supercloseness bounds of orders `(N⁻¹ ln N)^{k + 1/2}` and `(N⁻¹ ln N)^{k + 1}` (including
Shishkin penalty-schedule specializations, admissible penalty-window remarks, the `k = 1`,
`β_1 = 0` threshold `64`, and end-to-end BVP-to-DDG solvability with `ε`-uniform and
`N`-uniform constants) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08912.ddgBilin_sub_left_contDiffOn_dgSpace`,
  `Papers.arxiv_2402_08912.ddgBilin_eta_eq_self_of_bvp`: left linearity on
  `dgSpace - C²([a, b])` and the DDG error-equation identity.
- `Papers.arxiv_2402_08912.superclosenessConstThm3`, `thm3SuperclosenessConst`,
  `ddgEnergyNorm_compositeInterp_sub_ddgSol_le_thm3`, `ddg_supercloseness_thm3`,
  `ddg_supercloseness_penaltyScheduleThm3`, `existsUnique_ddg_supercloseness_thm3`:
  order-`(k + 1/2)` supercloseness and end-to-end solvability.
- `Papers.arxiv_2402_08912.superclosenessConstThm4`, `thm4SuperclosenessConst`,
  `ddgEnergyNorm_compositeInterp_sub_ddgSol_le_thm4`, `ddg_supercloseness_thm4`,
  `ddg_supercloseness_penaltyScheduleThm4`, `existsUnique_ddg_supercloseness_thm4`:
  order-`(k + 1)` supercloseness and end-to-end solvability.
- `Papers.arxiv_2402_08912.four_mul_ddgFluxBoundConst_one_zero`,
  `ddg_supercloseness_thm3_remark2`, `ddg_supercloseness_thm4_remark2`,
  `ddg_supercloseness_thm3_remark3`, `ddg_supercloseness_thm4_remark3`:
  general admissible penalty-window theorems and `k = 1`, `β_1 = 0` (`64`) specializations.

## Source correspondence

Section 5 (`lines 1105–1320` of `main.tex`).

## Formalization Notes

Consistent with `DDGScheme.lean` and `FluxAdmissibility.lean`, coercivity requires
`4 * ddgFluxBoundConst k β1 ≤ β0 j` at every node `0 ≤ j ≤ N`, so `penaltyScheduleThm4` keeps
`β_{0, N/2} = κ_0` uniformly positive (instead of decaying as `N⁻¹`) and `k = 1, β_1 = 0` uses the
admissibility threshold `64 = 4 * ddgFluxBoundConst 1 0`. -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Left Linearity of `ddgBilin`, Error Equation Identity, and Norm Helpers -/

section ErrorEquationHelpers

private lemma rightLim_congr_eqOn_cell {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {u v : ℝ → ℝ}
    (h : ∀ j : Fin N, Set.EqOn u v (P.cell j)) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim u (P.node j) = rightLim v (P.node j) := by
  let iR : Fin N := ⟨j.val, hj⟩
  rw [← (show iR.castSucc = j by ext; simp [iR])]
  exact rightLim_congr_Ioo (P.node_castSucc_lt_succ iR)
    (by rw [← Partition1D.cell_def]; exact h iR)

private lemma leftLim_congr_eqOn_cell {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {u v : ℝ → ℝ}
    (h : ∀ j : Fin N, Set.EqOn u v (P.cell j)) {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim u (P.node j) = leftLim v (P.node j) := by
  let iL : Fin N := ⟨j.val - 1, by omega⟩
  rw [← (show iL.succ = j by ext; simp [iL]; omega)]
  exact leftLim_congr_Ioo (P.node_castSucc_lt_succ iL)
    (by rw [← Partition1D.cell_def]; exact h iL)

private lemma nodeAvg_congr_eqOn_cell {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {u v : ℝ → ℝ}
    (h : ∀ j : Fin N, Set.EqOn u v (P.cell j)) (j : Fin (N + 1)) :
    nodeAvg P u j = nodeAvg P v j := by
  have hN := P.hN; have := j.isLt
  rw [nodeAvg_def, nodeAvg_def]; split_ifs with hj0 hjN
  · exact rightLim_congr_eqOn_cell P h (by omega)
  · exact leftLim_congr_eqOn_cell P h (by omega)
  · rw [rightLim_congr_eqOn_cell P h (by omega), leftLim_congr_eqOn_cell P h (by omega)]

private lemma nodeJump_congr_eqOn_cell {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {u v : ℝ → ℝ}
    (h : ∀ j : Fin N, Set.EqOn u v (P.cell j)) (j : Fin (N + 1)) :
    nodeJump P u j = nodeJump P v j := by
  have hN := P.hN; have := j.isLt
  rw [nodeJump_def, nodeJump_def]; split_ifs with hj0 hjN
  · exact rightLim_congr_eqOn_cell P h (by omega)
  · exact congrArg Neg.neg (leftLim_congr_eqOn_cell P h (by omega))
  · rw [rightLim_congr_eqOn_cell P h (by omega), leftLim_congr_eqOn_cell P h (by omega)]

private lemma hasCellTraces_deriv_contDiffOn {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) : HasCellTraces P (deriv w) := by
  have hw1 : ContDiffOn ℝ 1 (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    (hw : ContDiffOn ℝ ((1 : ℕ) + 1) w (Set.Icc a b)).derivWithin
      (uniqueDiffOn_Icc P.lt_endpoints) le_rfl
  exact fun j ↦ ⟨derivWithin w (Set.Icc a b), hw1.continuousOn.mono (P.closedCell_subset_Icc j),
    fun _ hx ↦ (derivWithin_of_mem_nhds
      (Icc_mem_nhds (P.cell_subset_Ioo j hx).1 (P.cell_subset_Ioo j hx).2)).symm⟩

private lemma hasCellTraces_deriv_deriv_contDiffOn {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) :
    HasCellTraces P (deriv (deriv w)) := by
  have hlt := P.lt_endpoints
  have hw1 : ContDiffOn ℝ 1 (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    (hw : ContDiffOn ℝ ((1 : ℕ) + 1) w (Set.Icc a b)).derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hw2 : ContDiffOn ℝ 0 (derivWithin (derivWithin w (Set.Icc a b)) (Set.Icc a b))
      (Set.Icc a b) :=
    (hw1 : ContDiffOn ℝ ((0 : ℕ) + 1) _ (Set.Icc a b)).derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hdw_eq : Set.EqOn (deriv w) (derivWithin w (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  exact fun j ↦ ⟨derivWithin (derivWithin w (Set.Icc a b)) (Set.Icc a b),
    hw2.continuousOn.mono (P.closedCell_subset_Icc j), fun _ hx ↦
    (eqOn_deriv_of_eqOn_Ioo hdw_eq (P.cell_subset_Ioo j hx)).trans
      (derivWithin_of_mem_nhds
        (Icc_mem_nhds (P.cell_subset_Ioo j hx).1 (P.cell_subset_Ioo j hx).2)).symm⟩

private lemma upwindFlux_sub {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (θ : ℝ)
    {u w : ℝ → ℝ} (hu : HasCellTraces P u) (hw : HasCellTraces P w) (j : Fin (N + 1)) :
    upwindFlux P θ (u - w) j = upwindFlux P θ u j - upwindFlux P θ w j := by
  have hnw : HasCellTraces P (-w) := hw.neg
  have hsub : u - w = u + (-w) := sub_eq_add_neg u w
  have hl : ∀ {i : Fin (N + 1)}, 0 < i.val →
      leftLim (u - w) (P.node i) = leftLim u (P.node i) - leftLim w (P.node i) := fun hi ↦ by
    rw [hsub, hu.leftLim_add hnw hi, show -w = (-1 : ℝ) • w by ext x; simp,
      hw.leftLim_smul (-1 : ℝ) hi]; ring
  have hr : ∀ {i : Fin (N + 1)}, i.val < N →
      rightLim (u - w) (P.node i) = rightLim u (P.node i) - rightLim w (P.node i) :=
    fun hi ↦ by
      rw [hsub, hu.rightLim_add hnw hi, show -w = (-1 : ℝ) • w by ext x; simp,
        hw.rightLim_smul (-1 : ℝ) hi]; ring
  have hN := P.hN; have hj := j.isLt
  rw [upwindFlux_def, upwindFlux_def, upwindFlux_def]
  split_ifs with hj0 hjN
  · ring
  · exact hl (by omega)
  · rw [upwindTrace_def, upwindTrace_def, upwindTrace_def, hl (by omega), hr (by omega)]; ring

private lemma integrableOn_cont_mul_dgSpace {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    (j : Fin N) {g : ℝ → ℝ} (hg : ContinuousOn g (P.closedCell j)) (vh : dgSpace P k) :
    IntegrableOn (fun x ↦ g x * vh.1 x) (P.cell j) :=
  (((hg.mul (dgCellPoly P vh j).continuous.continuousOn).integrableOn_compact
    (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)).congr_fun
    (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [eqOn_dgCellPoly_cell P vh j hx])
    (P.measurableSet_cell j)

private lemma integrableOn_cont_mul_deriv_dgSpace {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    (j : Fin N) {g : ℝ → ℝ} (hg : ContinuousOn g (P.closedCell j)) (vh : dgSpace P k) :
    IntegrableOn (fun x ↦ g x * deriv vh.1 x) (P.cell j) := by
  have hd : Set.EqOn (deriv vh.1) (fun x ↦ (dgCellPoly P vh j).derivative.eval x) (P.cell j) := by
    rw [← piecewisePoly_dgCellPoly P vh]; exact eqOn_deriv_piecewisePoly_cell P _ j
  exact (((hg.mul (dgCellPoly P vh j).derivative.continuous.continuousOn).integrableOn_compact
    (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)).congr_fun
    (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hd hx]) (P.measurableSet_cell j)

/-- Left subtraction linearity of the DDG bilinear form `ddgBilin` when subtracting a `C²([a, b])`
function `w` from a discrete finite element `u : dgSpace P k` against a test function
`ξ : dgSpace P k`. -/
theorem ddgBilin_sub_left_contDiffOn_dgSpace {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    (ε : ℝ) {aFn bFn : ℝ → ℝ} (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b))
    (hb : ContinuousOn bFn (Set.Icc a b)) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (u : dgSpace P k) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) (ξ : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ (u.1 - w) ξ.1 =
      ddgBilin P ε aFn bFn β0 β1 θ u.1 ξ.1 - ddgBilin P ε aFn bFn β0 β1 θ w ξ.1 := by
  have hlt := P.lt_endpoints
  have hw1 : ContDiffOn ℝ 1 (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    (hw : ContDiffOn ℝ ((1 : ℕ) + 1) w (Set.Icc a b)).derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hda_c := ha.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have htr_u := hasCellTraces_dgSpace P u
  have htr_w := hasCellTraces_of_continuousOn_Icc P hw.continuousOn
  have htr_du := hasCellTraces_deriv_dgSpace P u
  have htr_dw := hasCellTraces_deriv_contDiffOn P hw
  have htr_d2u := hasCellTraces_deriv_deriv_dgSpace P u
  have htr_d2w := hasCellTraces_deriv_deriv_contDiffOn P hw
  have hdw_eq : Set.EqOn (deriv w) (derivWithin w (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hdiff_u : ∀ j : Fin N, ∀ x ∈ P.cell j, DifferentiableAt ℝ u.1 x := fun j x hx ↦
    ((Filter.eventuallyEq_of_mem ((P.isOpen_cell j).mem_nhds hx)
      (eqOn_dgCellPoly_cell P u j)).differentiableAt_iff.mpr (dgCellPoly P u j).differentiableAt)
  have hdiff_w : ∀ j : Fin N, ∀ x ∈ P.cell j, DifferentiableAt ℝ w x := fun j x hx ↦
    (hw.differentiableOn (by norm_num) x
      (Set.Ioo_subset_Icc_self (P.cell_subset_Ioo j hx))).differentiableAt
      (Icc_mem_nhds (P.cell_subset_Ioo j hx).1 (P.cell_subset_Ioo j hx).2)
  have hdu_eq : ∀ j : Fin N, Set.EqOn (deriv (u.1 - w)) (deriv u.1 - deriv w) (P.cell j) :=
    fun j x hx ↦ deriv_sub (hdiff_u j x hx) (hdiff_w j x hx)
  have hdiff_du : ∀ j : Fin N, ∀ x ∈ P.cell j, DifferentiableAt ℝ (deriv u.1) x := fun j x hx ↦
    have hd : Set.EqOn (deriv u.1) (fun y ↦ (dgCellPoly P u j).derivative.eval y) (P.cell j) := by
      rw [← piecewisePoly_dgCellPoly P u]; exact eqOn_deriv_piecewisePoly_cell P _ j
    ((Filter.eventuallyEq_of_mem ((P.isOpen_cell j).mem_nhds hx) hd).differentiableAt_iff.mpr
      (dgCellPoly P u j).derivative.differentiableAt)
  have hdiff_dw : ∀ j : Fin N, ∀ x ∈ P.cell j, DifferentiableAt ℝ (deriv w) x := fun j x hx ↦ by
    have hdw_within : DifferentiableAt ℝ (derivWithin w (Set.Icc a b)) x :=
      (hw1.differentiableOn one_ne_zero x
        (Set.Ioo_subset_Icc_self (P.cell_subset_Ioo j hx))).differentiableAt
        (Icc_mem_nhds (P.cell_subset_Ioo j hx).1 (P.cell_subset_Ioo j hx).2)
    exact ((Filter.eventuallyEq_of_mem ((P.isOpen_cell j).mem_nhds hx)
      (fun y hy ↦ hdw_eq (P.cell_subset_Ioo j hy))).differentiableAt_iff.mpr hdw_within)
  have hd2u_eq : ∀ j : Fin N,
      Set.EqOn (deriv (deriv (u.1 - w))) (deriv (deriv u.1) - deriv (deriv w)) (P.cell j) :=
    fun j x hx ↦ by
      have hc := eqOn_deriv_of_eqOn_Ioo (by rw [← Partition1D.cell_def]; exact hdu_eq j)
        (by rwa [← Partition1D.cell_def])
      exact hc.trans (deriv_sub (hdiff_du j x hx) (hdiff_dw j x hx))
  have hc0 : (∑ j : Fin N, ε * cellInner P j (deriv (u.1 - w)) (deriv ξ.1)) =
      (∑ j : Fin N, ε * cellInner P j (deriv u.1) (deriv ξ.1)) -
        ∑ j : Fin N, ε * cellInner P j (deriv w) (deriv ξ.1) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi_u := integrableOn_cont_mul_deriv_dgSpace P j
      (dgCellPoly P u j).derivative.continuous.continuousOn ξ
    have hi_u' : IntegrableOn (fun x ↦ deriv u.1 x * deriv ξ.1 x) (P.cell j) :=
      hi_u.congr_fun (fun x hx ↦ by
        dsimp only [Pi.mul_apply]; rw [← piecewisePoly_dgCellPoly P u,
          eqOn_deriv_piecewisePoly_cell P _ j hx]) (P.measurableSet_cell j)
    have hi_w := integrableOn_cont_mul_deriv_dgSpace P j
      (hw1.continuousOn.mono (P.closedCell_subset_Icc j)) ξ
    have hi_w' : IntegrableOn (fun x ↦ deriv w x * deriv ξ.1 x) (P.cell j) :=
      hi_w.congr_fun (fun x hx ↦ by
        dsimp only [Pi.mul_apply]; rw [hdw_eq (P.cell_subset_Ioo j hx)]) (P.measurableSet_cell j)
    rw [cellInner_congr_eqOn P j (hdu_eq j) (fun _ _ ↦ rfl),
      cellInner_sub_left P j hi_u' hi_w']; ring
  have hn1 : (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 (u.1 - w) j * nodeJump P ξ.1 j +
        nodeJump P (u.1 - w) j * nodeAvg P (deriv ξ.1) j)) =
      (∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 u.1 j * nodeJump P ξ.1 j +
        nodeJump P u.1 j * nodeAvg P (deriv ξ.1) j)) -
      ∑ j : Fin (N + 1), (ddgDiffusiveFlux P β0 β1 w j * nodeJump P ξ.1 j +
        nodeJump P w j * nodeAvg P (deriv ξ.1) j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hflux : ddgDiffusiveFlux P β0 β1 (u.1 - w) j =
        ddgDiffusiveFlux P β0 β1 u.1 j - ddgDiffusiveFlux P β0 β1 w j := by
      rw [ddgDiffusiveFlux_def, ddgDiffusiveFlux_def, ddgDiffusiveFlux_def,
        nodeJump_sub P htr_u htr_w j, nodeAvg_congr_eqOn_cell P hdu_eq j,
        nodeAvg_sub P htr_du htr_dw j, nodeJump_congr_eqOn_cell P hd2u_eq j,
        nodeJump_sub P htr_d2u htr_d2w j]
      split_ifs <;> ring
    rw [hflux, nodeJump_sub P htr_u htr_w j]; ring
  have hc1 : (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * (u.1 - w) x) (deriv ξ.1)) =
      (∑ j : Fin N, cellInner P j (fun x ↦ aFn x * u.1 x) (deriv ξ.1)) -
        ∑ j : Fin N, cellInner P j (fun x ↦ aFn x * w x) (deriv ξ.1) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi_u : IntegrableOn (fun x ↦ aFn x * u.1 x * deriv ξ.1 x) (P.cell j) :=
      (integrableOn_cont_mul_deriv_dgSpace P j
        ((ha.continuousOn.mono (P.closedCell_subset_Icc j)).mul
          (dgCellPoly P u j).continuous.continuousOn) ξ).congr_fun
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [eqOn_dgCellPoly_cell P u j hx])
        (P.measurableSet_cell j)
    have hi_w : IntegrableOn (fun x ↦ aFn x * w x * deriv ξ.1 x) (P.cell j) :=
      integrableOn_cont_mul_deriv_dgSpace P j
        ((ha.continuousOn.mono (P.closedCell_subset_Icc j)).mul
          (hw.continuousOn.mono (P.closedCell_subset_Icc j))) ξ
    rw [show (fun x ↦ aFn x * (u.1 - w) x) =
      (fun x ↦ aFn x * u.1 x) - (fun x ↦ aFn x * w x) by ext x; simp [mul_sub],
      cellInner_sub_left P j hi_u hi_w]
  have hc2 : (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * (u.1 - w) x) ξ.1) =
      (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * u.1 x) ξ.1) -
        ∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * w x) ξ.1 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hda_eq : ∀ x ∈ P.cell j, deriv aFn x = derivWithin aFn (Set.Icc a b) x := fun x hx ↦
      (derivWithin_of_mem_nhds
        (Icc_mem_nhds (P.cell_subset_Ioo j hx).1 (P.cell_subset_Ioo j hx).2)).symm
    have hi_u : IntegrableOn (fun x ↦ deriv aFn x * u.1 x * ξ.1 x) (P.cell j) :=
      (integrableOn_cont_mul_dgSpace P j
        ((hda_c.mono (P.closedCell_subset_Icc j)).mul
          (dgCellPoly P u j).continuous.continuousOn) ξ).congr_fun
        (fun x hx ↦ by
          dsimp only [Pi.mul_apply]; rw [← hda_eq x hx, eqOn_dgCellPoly_cell P u j hx])
        (P.measurableSet_cell j)
    have hi_w : IntegrableOn (fun x ↦ deriv aFn x * w x * ξ.1 x) (P.cell j) :=
      (integrableOn_cont_mul_dgSpace P j
        ((hda_c.mono (P.closedCell_subset_Icc j)).mul
          (hw.continuousOn.mono (P.closedCell_subset_Icc j))) ξ).congr_fun
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [← hda_eq x hx]) (P.measurableSet_cell j)
    rw [show (fun x ↦ deriv aFn x * (u.1 - w) x) =
      (fun x ↦ deriv aFn x * u.1 x) - (fun x ↦ deriv aFn x * w x) by ext x; simp [mul_sub],
      cellInner_sub_left P j hi_u hi_w]
  have hn2 : (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ (u.1 - w) j * nodeJump P ξ.1 j) =
      (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ u.1 j * nodeJump P ξ.1 j) -
        ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P ξ.1 j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [upwindFlux_sub P θ htr_u htr_w j]; ring
  have hB3 : (∑ j : Fin N, cellInner P j (fun x ↦ bFn x * (u.1 - w) x) ξ.1) =
      (∑ j : Fin N, cellInner P j (fun x ↦ bFn x * u.1 x) ξ.1) -
        ∑ j : Fin N, cellInner P j (fun x ↦ bFn x * w x) ξ.1 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi_u : IntegrableOn (fun x ↦ bFn x * u.1 x * ξ.1 x) (P.cell j) :=
      (integrableOn_cont_mul_dgSpace P j
        ((hb.mono (P.closedCell_subset_Icc j)).mul
          (dgCellPoly P u j).continuous.continuousOn) ξ).congr_fun
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [eqOn_dgCellPoly_cell P u j hx])
        (P.measurableSet_cell j)
    have hi_w : IntegrableOn (fun x ↦ bFn x * w x * ξ.1 x) (P.cell j) :=
      integrableOn_cont_mul_dgSpace P j
        ((hb.mono (P.closedCell_subset_Icc j)).mul
          (hw.continuousOn.mono (P.closedCell_subset_Icc j))) ξ
    rw [show (fun x ↦ bFn x * (u.1 - w) x) =
      (fun x ↦ bFn x * u.1 x) - (fun x ↦ bFn x * w x) by ext x; simp [mul_sub],
      cellInner_sub_left P j hi_u hi_w]
  simp only [ddgBilin_def, ddgB1_def, ddgB2_def, ddgB3_def, hc0, hn1, hc1, hc2, hn2, hB3]; ring

/-- Fundamental DDG error-equation identity: for any classical `C²([a, b])` solution `w` of the
homogeneous Dirichlet convection-diffusion BVP and discrete DDG solution `wh : dgSpace P k`,
`B(πw - w, ξ) = B(πw - w_h, ξ)` for all `πw, ξ : dgSpace P k`. -/
theorem ddgBilin_eta_eq_self_of_bvp {a b : ℝ} {N k : ℕ} (P : Partition1D a b N) (ε : ℝ)
    {aFn bFn f : ℝ → ℝ} (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b))
    (hb : ContinuousOn bFn (Set.Icc a b)) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (hpde : ∀ x ∈ Set.Ioo a b, -ε * deriv (deriv w) x + aFn x * deriv w x + bFn x * w x = f x)
    {wh : dgSpace P k} (hwh : IsDDGSolution P k ε aFn bFn f β0 β1 θ wh) (πw ξ : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ (πw.1 - w) ξ.1 =
      ddgBilin P ε aFn bFn β0 β1 θ (πw.1 - wh.1) ξ.1 := by
  rw [ddgBilin_sub_left_contDiffOn_dgSpace P ε ha hb β0 β1 θ πw hw ξ,
    ddgBilin_sub_left_dgSpace P ε ha hb β0 β1 θ πw wh ξ,
    ddgBilin_eq_ddgRhs_of_bvp P ε ha hb β0 β1 θ hw hwa hwb hpde ξ,
    (isDDGSolution_def P k ε aFn bFn f β0 β1 θ wh).mp hwh ξ]

private lemma ddgEnergyNorm_sub_le_dgSpace {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (u v z : dgSpace P k) :
    ddgEnergyNorm P ε γ β0 (u.1 - z.1) ≤
      ddgEnergyNorm P ε γ β0 (u.1 - v.1) + ddgEnergyNorm P ε γ β0 (v.1 - z.1) := by
  let p : dgSpace P k := u - v
  let q : dgSpace P k := v - z
  have hdiff : ∀ (s : dgSpace P k) (j : Fin N), DifferentiableOn ℝ s.1 (P.cell j) :=
    fun s j x hx ↦
      (((Filter.eventuallyEq_of_mem ((P.isOpen_cell j).mem_nhds hx)
        (eqOn_dgCellPoly_cell P s j)).differentiableAt_iff.mpr
        (dgCellPoly P s j).differentiableAt).differentiableWithinAt)
  have hd_lp : ∀ s : dgSpace P k, MemLp (deriv s.1) 2 (volume.restrict (Set.Ioo a b)) :=
    fun s ↦ (memLp_Ioo_iff_forall_cell P).mpr fun j ↦
      ((dgCellPoly P s j).derivative.continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (P.isCompact_closedCell j) (P.measurableSet_cell j) (P.cell_subset_closedCell j) 2).ae_eq
        (ae_restrict_of_forall_mem (P.measurableSet_cell j) fun x hx ↦ by
          rw [← piecewisePoly_dgCellPoly P s]
          exact (eqOn_deriv_piecewisePoly_cell P _ j hx).symm)
  have hadd := ddgEnergyNorm_add_le P hε hγ hβ0 (hasCellTraces_dgSpace P p)
    (hasCellTraces_dgSpace P q) (hdiff p) (hdiff q) (memLp_dgSpace P p) (memLp_dgSpace P q)
    (hd_lp p) (hd_lp q)
  have hpq : p.1 + q.1 = u.1 - z.1 := by ext x; dsimp [p, q]; simp
  rwa [hpq] at hadd

private lemma le_two_mul_of_half_sq_le_mul {y B : ℝ} (hy : 0 ≤ y) (hB : 0 ≤ B)
    (h : (1 / 2 : ℝ) * y ^ 2 ≤ B * y) : y ≤ 2 * B := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · linarith
  · have h1 : ((1 / 2 : ℝ) * y) * y ≤ B * y := by linarith
    have h2 : (1 / 2 : ℝ) * y ≤ B := le_of_mul_le_mul_right h1 hy_pos
    linarith

private lemma contDiffOn_w_of_decomp {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ}
    {C_reg : ℝ} (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) :
    ContDiffOn ℝ 2 w (Set.Icc 0 1) :=
  ((hdecomp.contDiff_smooth.add hdecomp.contDiff_layer).of_le (by simp)).contDiffOn.congr
    fun _ hx ↦ hdecomp.eq_add_on_Icc hx

private lemma pde_on_Ioo_of_decomp {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      -ε * deriv (deriv w) x + aFn x * deriv w x + bFn x * w x = f x := by
  intro x hx
  have hSE : w =ᶠ[𝓝 x] S + E := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    fun _ hy ↦ hdecomp.eq_add_on_Icc (Set.Ioo_subset_Icc_self hy)
  have hdSE : deriv w =ᶠ[𝓝 x] deriv (S + E) := hSE.deriv
  have hd1 : deriv w x = deriv S x + deriv E x := by
    rw [hdSE.eq_of_nhds]
    exact deriv_add (hdecomp.contDiff_smooth.differentiable (by simp) x)
      (hdecomp.contDiff_layer.differentiable (by simp) x)
  have hd2 : deriv (deriv w) x = deriv (deriv S) x + deriv (deriv E) x := by
    rw [hdSE.deriv_eq]
    have hfn : deriv (S + E) = deriv S + deriv E := by
      ext y; exact deriv_add (hdecomp.contDiff_smooth.differentiable (by simp) y)
        (hdecomp.contDiff_layer.differentiable (by simp) y)
    rw [hfn]
    exact deriv_add
      (ContDiff.differentiable_deriv_two (hdecomp.contDiff_smooth.of_le (by simp)) x)
      (ContDiff.differentiable_deriv_two (hdecomp.contDiff_layer.of_le (by simp)) x)
  have hxIcc := Set.Ioo_subset_Icc_self hx
  have hS := hdecomp.convDiffOp_smooth hxIcc
  have hE := hdecomp.convDiffOp_layer hxIcc
  rw [convDiffOp_apply] at hS hE
  rw [hd1, hd2, hdecomp.eq_add_on_Icc hxIcc]
  linarith

private lemma memLp_eta_of_contDiffOn {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    (πw : dgSpace P k) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) :
    MemLp (πw.1 - w) 2 (volume.restrict (Set.Ioo a b)) :=
  (memLp_dgSpace P πw).sub (hw.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Set.Ioo_subset_Icc_self 2)

private lemma decomp_C_nonneg_mr {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) : 0 ≤ C_reg :=
  (abs_nonneg _).trans (h.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)

private lemma aesm_b_sub_deriv_a {aFn bFn : ℝ → ℝ} (ha_cd : ContDiff ℝ 1 aFn)
    (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1)) :
    AEStronglyMeasurable (fun x ↦ bFn x - deriv aFn x) (volume.restrict (Set.Ioo 0 1)) :=
  ((hb_cont.sub (ha_cd.continuous_deriv le_rfl).continuousOn).mono
    Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo

private lemma exists_coeff_bounds_Icc {aFn bFn : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1)) :
    ∃ M_a M_a' M_ba : ℝ, (0 ≤ M_a ∧ 0 ≤ M_a' ∧ 0 ≤ M_ba) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a') ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba) := by
  have ha'_cont : ContinuousOn (deriv aFn) (Set.Icc (0 : ℝ) 1) :=
    (ha_cd.continuous_deriv le_rfl).continuousOn
  obtain ⟨M_a, hMa_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ha_cd.continuous.continuousOn
  obtain ⟨M_a', hMa'_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn ha'_cont
  obtain ⟨M_ba, hMba_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb_cont.sub ha'_cont)
  have ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hMa_raw x hx
  have ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a' := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hMa'_raw x hx
  have hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hMba_raw x hx
  exact ⟨M_a, M_a', M_ba, ⟨(abs_nonneg _).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩),
    (abs_nonneg _).trans (ha'_bd 0 ⟨le_rfl, zero_le_one⟩),
    (abs_nonneg _).trans (hba_bd 0 ⟨le_rfl, zero_le_one⟩)⟩, ha_bd, ha'_bd, hba_bd⟩

private lemma superM1Const_nonneg {k : ℕ} {α σ θ C_reg C_ε : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) :
    0 ≤ superM1Const k α σ θ C_reg C_ε := by
  rw [superM1Const_def, shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
    shishkinCoarseUpwindLayerDerivConst_def, shishkinFineDiffSuperConst_def]
  have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have := (gaussLobattoErrL2Const1_pos hk).le; have := (gaussLobattoSuperConst_pos hk).le
  positivity

private lemma superM1Const_pos {k : ℕ} {α σ θ C_reg C_ε : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hC : 0 < C_reg) (hCε : 0 ≤ C_ε) :
    0 < superM1Const k α σ θ C_reg C_ε := by
  rw [superM1Const_def, shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
    shishkinCoarseUpwindLayerDerivConst_def]
  have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have := shishkinFineDiffSuperConst_pos hk hα hσ hC hCε; positivity

private lemma superM2ConstThm3_nonneg {k : ℕ} {α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) (hc_c : 0 < c_lo_c)
    (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f) :
    0 ≤ superM2ConstThm3 k α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f := by
  rw [superM2ConstThm3_def, superM2JmpConst_def, superM2AvgConstThm3_def,
    superM2Jmp2ConstThm3_def, shishkinCoarseUpwindInfConst_def,
    shishkinCoarseUpwindDerivConst_def, shishkinCoarseUpwindSmoothDerivConst_def,
    shishkinCoarseUpwindLayerDerivConst_def, shishkinCoarseUpwindSmoothDeriv2Const_def,
    shishkinCoarseUpwindLayerDeriv2Const_def, shishkinTransDerivInfConst_def,
    shishkinTransDeriv2InfConst_def, shishkinFineDerivInfConst_def,
    shishkinFineDeriv2InfConst_def]
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
  have := (upwindBiasedErrInfConst2_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have := (gaussLobattoErrInfConst1_pos hk).le; have := (gaussLobattoErrInfConst2_pos hk).le
  have := (gaussLobattoStabConst_pos hk).le; positivity

private lemma superM2ConstThm4_nonneg {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f) :
    0 ≤ superM2ConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f := by
  rw [superM2ConstThm4_def, superM2JmpConst_def, superM2AvgConstThm4_def,
    superM2Jmp2ConstThm4_def, shishkinCoarseUpwindInfConst_def,
    shishkinCoarseUpwindDerivConst_def, shishkinCoarseUpwindSmoothDerivConst_def,
    shishkinCoarseUpwindLayerDerivConst_def, shishkinCoarseUpwindSmoothDeriv2Const_def,
    shishkinCoarseUpwindLayerDeriv2Const_def, shishkinTransDerivInfConst_def,
    shishkinTransDeriv2InfConst_def, shishkinFineDerivInfConst_def,
    shishkinFineDeriv2InfConst_def]
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
  have := (upwindBiasedErrInfConst2_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have := (gaussLobattoErrInfConst1_pos hk).le; have := (gaussLobattoErrInfConst2_pos hk).le
  have := (gaussLobattoStabConst_pos hk).le; positivity

private lemma superM3Const_nonneg {k : ℕ} {θ C_reg : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) : 0 ≤ superM3Const k θ C_reg := by
  rw [superM3Const_def, shishkinCoarseUpwindInfConst_def]
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity

private lemma superM4Const_nonneg {k : ℕ} {α γ σ θ C_reg M_a M_a' : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hC : 0 ≤ C_reg)
    (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') : 0 ≤ superM4Const k α γ σ θ C_reg M_a M_a' := by
  rw [superM4Const_def, shishkinCoarseUpwindInfConst_def, shishkinFineConvConst_def,
    shishkinFineL2Const_def]
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; have := (polyDerivInvConst_pos k).le
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoErrL2Const0_pos hk).le
  positivity

private lemma superM6Const_nonneg {k : ℕ} {α γ σ θ C_reg M_ba : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hC : 0 ≤ C_reg)
    (hMba : 0 ≤ M_ba) : 0 ≤ superM6Const k α γ σ θ C_reg M_ba := by
  rw [superM6Const_def, shishkinCoarseUpwindInfConst_def, shishkinFineL2Const_def]
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoErrL2Const0_pos hk).le
  positivity

private lemma shishkinGLSubCompositeConst_nonneg {k : ℕ} {α γ θ C_reg C_ε c_hi : ℝ} (hk : 1 ≤ k)
    (hα : 0 < α) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hC : 0 ≤ C_reg) :
    0 ≤ shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi := by
  rw [shishkinGLSubCompositeConst_def, shishkinCoarseEnergyRegimeConst_def,
    shishkinCoarseEnergyConst_def, shishkinCoarseInfConst_def,
    shishkinCoarseUpwindEnergyRegimeConst_def, shishkinCoarseUpwindEnergyConst_def,
    shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
    shishkinCoarseUpwindLayerDerivConst_def, shishkinCoarseUpwindInfConst_def]
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoErrL2Const1_pos hk).le
  have := (gaussLobattoStabConst_pos hk).le; have := (polyDerivInvConst_pos k).le
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity

end ErrorEquationHelpers

/-! ### 2. Order-`(k + 1/2)` DDG Supercloseness and End-to-End Solvability -/

section Theorem3Supercloseness

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Explicit constant for the order-`(k + 1/2)` composite-interpolation supercloseness bound
`‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1/2}`. -/
noncomputable def superclosenessConstThm3
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ) : ℝ :=
  2 * (superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2) +
    superM2ConstThm3 k α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f +
    superM3Const k θ C_reg * Real.sqrt C_ε +
    superM4Const k α γ σ θ C_reg M_a M_a' +
    superM6Const k α γ σ θ C_reg M_ba)

/-- Unfolded definition of `superclosenessConstThm3`. -/
theorem superclosenessConstThm3_def
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ) :
    superclosenessConstThm3 k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba =
      2 * (superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2) +
        superM2ConstThm3 k α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f +
        superM3Const k θ C_reg * Real.sqrt C_ε +
        superM4Const k α γ σ θ C_reg M_a M_a' +
        superM6Const k α γ σ θ C_reg M_ba) := by rfl

/-- Nonnegativity of `superclosenessConstThm3`. -/
theorem superclosenessConstThm3_nonneg
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m)
    (hc_f : 0 < c_lo_f) (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 ≤ superclosenessConstThm3 k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba :=
  have := superM1Const_nonneg hk hα hσ hθ₁ hθ₂ hC hCε
  have := superM2ConstThm3_nonneg (β1 := β1) (c_hi := c_hi) hk hα hσ hθ₁ hθ₂ hC hCε hc_c hc_m
    hc_f
  have := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC
  have := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC hMa hMa'
  have := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC hMba
  superclosenessConstThm3_def .. ▸ by positivity

/-- Strict positivity of `superclosenessConstThm3` when `0 < C_reg`. -/
theorem superclosenessConstThm3_pos
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 < C_reg) (hCε : 0 ≤ C_ε) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m)
    (hc_f : 0 < c_lo_f) (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 < superclosenessConstThm3 k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba :=
  have := superM1Const_pos (C_ε := C_ε) hk hα hσ hθ₁ hθ₂ hC hCε
  have := superM2ConstThm3_nonneg (β1 := β1) (c_hi := c_hi) hk hα hσ hθ₁ hθ₂ hC.le hCε hc_c hc_m
    hc_f
  have := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC.le
  have := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC.le hMa hMa'
  have := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC.le hMba
  superclosenessConstThm3_def .. ▸ by positivity

/-- Order-`(k + 1/2)` supercloseness estimate `‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1/2}` between
the composite Shishkin interpolation and the discrete DDG solution under `ε N ≤ C_ε` and
`k + 1 ≤ σ`. -/
theorem ddgEnergyNorm_compositeInterp_sub_ddgSol_le_thm3
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    (hβ0_adm : ∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hβ0_coarse : ∀ j : Fin (N / 2), c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ ≤ β0 ⟨j.val, by omega⟩)
    (hβ0_mid : c_lo_m ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ≤ β0 j)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f β0 β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ β0 (πw.1 - wh.1) ≤
      superclosenessConstThm3 k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  intro P πw
  let η : ℝ → ℝ := πw.1 - w
  let ξ : dgSpace P k := πw - wh
  have hC0 : 0 ≤ C_reg := decomp_C_nonneg_mr hdecomp
  have hMa : 0 ≤ M_a := (abs_nonneg _).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hMa' : 0 ≤ M_a' := (abs_nonneg _).trans (ha'_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hMba : 0 ≤ M_ba := (abs_nonneg _).trans (hba_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hβ0_nn : ∀ j, 0 ≤ β0 j := fun j ↦
    le_trans (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) (hβ0_adm j)
  have hdec1 : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg :=
    hdecomp.mono hε (Nat.le_succ (k + 1)) le_rfl
  have hw_cd := contDiffOn_w_of_decomp hdecomp
  have hpde := pde_on_Ioo_of_decomp hdecomp
  have hcoer_ξ : (1 / 2 : ℝ) * (ddgEnergyNorm P ε γ β0 ξ.1) ^ 2 ≤
      ddgBilin P ε aFn bFn β0 β1 θ ξ.1 ξ.1 := by
    rw [ddgEnergyNorm_sq P hε.le hγ.le hβ0_nn ξ.1]
    exact ddgBilin_half_energyNormSq_le P hε hγ (by linarith) ha_cd.contDiffOn hb_cont ha_nn
      hcoer hβ0_adm ξ
  have herr_eq : ddgBilin P ε aFn bFn β0 β1 θ ξ.1 ξ.1 =
      ddgBilin P ε aFn bFn β0 β1 θ η ξ.1 :=
    (ddgBilin_eta_eq_self_of_bvp P ε ha_cd.contDiffOn hb_cont β0 β1 θ hw_cd hw0 hw1 hpde hwh
      πw ξ).symm
  have hsplit := ddgBilin_eta_eq_M1_to_M6 P ε ha_cd.contDiffOn hb_cont β0 β1 θ
    (memLp_eta_of_contDiffOn P πw hw_cd) ξ
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos := inv_mul_log_pos_of_four_le hN
  have hLle := inv_mul_log_le_one_of_four_le hN
  let L : ℝ := (N : ℝ)⁻¹ * Real.log (N : ℝ)
  have hL_rpow_nn : 0 ≤ L ^ ((k : ℝ) + 1 / 2) := Real.rpow_nonneg hLpos.le _
  have hE_nn := ddgEnergyNorm_nonneg P ε γ β0 ξ.1
  have hpow_half : L ^ (k + 1) ≤ L ^ ((k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast L (k + 1)]
    exact Real.rpow_le_rpow_of_exponent_ge hLpos hLle (by push_cast; linarith)
  have hN_rate := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1 / 2) (by positivity)
  have hrt_eps : Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) ≤
      Real.sqrt C_ε * L ^ ((k : ℝ) + 1 / 2) := by
    have hε_le : Real.sqrt ε ≤ Real.sqrt C_ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simpa [Real.sqrt_mul hCε, Real.sqrt_eq_rpow (N : ℝ)⁻¹, Real.inv_rpow hp.le,
        ← Real.rpow_neg hp.le] using Real.sqrt_le_sqrt (((le_div_iff₀ hp).mpr hεN).trans_eq
          (div_eq_mul_inv _ _))
    have hcomb : Real.sqrt C_ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) =
        Real.sqrt C_ε * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by
      rw [mul_assoc, ← Real.rpow_add hp,
        show -(1 / 2 : ℝ) + -(k : ℝ) = -((k : ℝ) + 1 / 2) by ring]
    exact (mul_le_mul_of_nonneg_right hε_le (by positivity)).trans
      (hcomb.le.trans (mul_le_mul_of_nonneg_left hN_rate (Real.sqrt_nonneg _)))
  have hN_sig : (N : ℝ) ^ (-σ) ≤ L ^ ((k : ℝ) + 1 / 2) :=
    (Real.rpow_le_rpow_of_exponent_le h1N (by linarith)).trans hN_rate
  have hrt_sig : Real.sqrt ε * (N : ℝ) ^ (1 - σ) ≤ Real.sqrt C_ε * L ^ ((k : ℝ) + 1 / 2) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1N (by linarith))
      (Real.sqrt_nonneg _)).trans hrt_eps
  have hM1_base := abs_M1_le hN hEven hε hα hγ.le hσ hτ hk hθ₁ hθ₂ hCε hεN β0 hβ0_nn hdecomp ξ
  have hM1 : |∑ j : Fin N, ε * cellInner P j (deriv η) (deriv ξ.1)| ≤
      (superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2)) *
        L ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hM1_nn := superM1Const_nonneg hk hα hσ hθ₁ hθ₂ hC0 hCε
    have hsum : Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
          Real.sqrt ε * (N : ℝ) ^ (1 - σ) + L ^ (k + 1) ≤
        (2 * Real.sqrt C_ε + 2) * L ^ ((k : ℝ) + 1 / 2) := by linarith
    exact hM1_base.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsum hM1_nn).trans_eq (by ring)) hE_nn)
  have hM2 := abs_M2_le_thm3 hN hEven hε hα hγ.le hσ hτ hk hσk hθ₁ hθ₂ hCε hεN hc_hi hc_c hc_m
    hc_f β0 hβ0_nn hβ0_hi hβ0_coarse hβ0_mid hβ0_fine β1 hdec1 ξ.1
  have hM3_base := abs_M3_le hN hEven hε hα hγ.le hσ hτ hk hσk hθ₁ hθ₂ β0 hβ0_nn hdec1 ξ
  have hM3 : |ε * ∑ j : Fin (N + 1), nodeJump P η j * nodeAvg P (deriv ξ.1) j| ≤
      (superM3Const k θ C_reg * Real.sqrt C_ε) *
        L ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hM3_nn := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC0
    have hM3_coeff : superM3Const k θ C_reg * Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) ≤
        superM3Const k θ C_reg * Real.sqrt C_ε * L ^ ((k : ℝ) + 1 / 2) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrt_eps hM3_nn
    exact hM3_base.trans (mul_le_mul_of_nonneg_right hM3_coeff hE_nn)
  have hM4_base := abs_M4_le hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hMa hMa' ha_cd ha_bd
    ha'_bd β0 hβ0_nn hdec1 ξ
  have hM4 : |-(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * η x) (deriv ξ.1))| ≤
      superM4Const k α γ σ θ C_reg M_a M_a' * L ^ ((k : ℝ) + 1 / 2) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hM4_nn := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC0 hMa hMa'
    exact hM4_base.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_half hM4_nn) hE_nn)
  have hM5 : |-(∑ j : Fin (N + 1),
      aFn (P.node j) * upwindFlux P θ η j * nodeJump P ξ.1 j)| = 0 := by
    rw [M5_eq_zero (aFn := aFn) (w := w) hN hEven hε hα hσ hτ hk (by linarith)
      hw_cd.continuousOn ξ.1, abs_zero]
  have hM6_base := abs_M6_le hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hMba
    (aesm_b_sub_deriv_a ha_cd hb_cont) hba_bd β0 hβ0_nn hdec1 ξ
  have hM6 : |∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1| ≤
      superM6Const k α γ σ θ C_reg M_ba * L ^ ((k : ℝ) + 1 / 2) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hM6_nn := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC0 hMba
    exact hM6_base.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_half hM6_nn) hE_nn)
  let B : ℝ := superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2) +
    superM2ConstThm3 k α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f +
    superM3Const k θ C_reg * Real.sqrt C_ε +
    superM4Const k α γ σ θ C_reg M_a M_a' +
    superM6Const k α γ σ θ C_reg M_ba
  have hB_nn : 0 ≤ B :=
    have := superM1Const_nonneg hk hα hσ hθ₁ hθ₂ hC0 hCε
    have := superM2ConstThm3_nonneg (β1 := β1) (c_hi := c_hi) hk hα hσ hθ₁ hθ₂ hC0 hCε hc_c hc_m
      hc_f
    have := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC0
    have := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC0 hMa hMa'
    have := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC0 hMba
    by dsimp [B]; positivity
  have hbilin_bd : ddgBilin P ε aFn bFn β0 β1 θ η ξ.1 ≤
      (B * L ^ ((k : ℝ) + 1 / 2)) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have htri : |ddgBilin P ε aFn bFn β0 β1 θ η ξ.1| ≤
        B * L ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ.1 := by
      rw [hsplit]
      have h6 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hM1 hM2)) hM3)) hM4)) (le_of_eq hM5))) hM6)
      exact h6.trans_eq (by dsimp [B]; ring)
    exact (le_abs_self _).trans htri
  have hfinal := le_two_mul_of_half_sq_le_mul hE_nn (mul_nonneg hB_nn hL_rpow_nn)
    (hcoer_ξ.trans (herr_eq.le.trans hbilin_bd))
  exact hfinal.trans_eq (by rw [superclosenessConstThm3_def]; dsimp [B]; ring)

/-- Explicit combined constant for the order-`(k + 1/2)` DDG supercloseness theorem
`‖G_k w - w_h‖_E + ‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1/2}`. -/
noncomputable def thm3SuperclosenessConst
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ) : ℝ :=
  shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi +
    2 * superclosenessConstThm3 k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba

/-- Unfolded definition of `thm3SuperclosenessConst`. -/
theorem thm3SuperclosenessConst_def
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ) :
    thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba =
      shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi +
        2 * superclosenessConstThm3 k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a'
          M_ba := by rfl

/-- Nonnegativity of `thm3SuperclosenessConst`. -/
theorem thm3SuperclosenessConst_nonneg
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m)
    (hc_f : 0 < c_lo_f) (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 ≤ thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba :=
  have := shishkinGLSubCompositeConst_nonneg (γ := γ) (C_ε := C_ε) (c_hi := c_hi) hk hα hθ₁ hθ₂
    hC
  have := superclosenessConstThm3_nonneg (β1 := β1) (c_hi := c_hi) hk hα hγ hσ hθ₁ hθ₂ hC hCε hc_c
    hc_m hc_f hMa hMa' hMba
  thm3SuperclosenessConst_def .. ▸ by positivity

/-- Strict positivity of `thm3SuperclosenessConst` when `0 < C_reg`. -/
theorem thm3SuperclosenessConst_pos
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 < C_reg) (hCε : 0 ≤ C_ε) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m)
    (hc_f : 0 < c_lo_f) (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 < thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba :=
  have := shishkinGLSubCompositeConst_nonneg (γ := γ) (C_ε := C_ε) (c_hi := c_hi) hk hα hθ₁ hθ₂
    hC.le
  have := superclosenessConstThm3_pos (β1 := β1) (c_hi := c_hi) hk hα hγ hσ hθ₁ hθ₂ hC hCε hc_c
    hc_m hc_f hMa hMa' hMba
  thm3SuperclosenessConst_def .. ▸ by positivity

/-- Main order-`(k + 1/2)` DDG supercloseness bound
`‖G_k w - w_h‖_E + ‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1/2}` under `ε N ≤ C_ε` and `k + 1 ≤ σ`. -/
theorem ddg_supercloseness_thm3
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    (hβ0_adm : ∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hβ0_coarse : ∀ j : Fin (N / 2), c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ ≤ β0 ⟨j.val, by omega⟩)
    (hβ0_mid : c_lo_m ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ≤ β0 j)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f β0 β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - wh.1) +
        ddgEnergyNorm P ε γ β0 (πw.1 - wh.1) ≤
      thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  intro P πw
  have hβ0_nn : ∀ j, 0 ≤ β0 j := fun j ↦
    le_trans (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) (hβ0_adm j)
  have hdec1 : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg :=
    hdecomp.mono hε (Nat.le_succ (k + 1)) le_rfl
  have hbridge := ddgEnergyNorm_gaussLobattoProj_sub_compositeInterp_le_thm3 hN hEven hε hα hγ.le
    hσ hτ hk hσk hθ₁ hθ₂ hCε hεN hc_hi β0 hβ0_nn hβ0_hi hdec1
  have hcomp := ddgEnergyNorm_compositeInterp_sub_ddgSol_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk
    hθ₁ hθ₂ hCε hεN hc_hi hc_c hc_m hc_f ha_cd hb_cont ha_nn hcoer ha_bd ha'_bd hba_bd β0 β1
    hβ0_adm hβ0_hi hβ0_coarse hβ0_mid hβ0_fine hw0 hw1 hdecomp hwh
  have htri := ddgEnergyNorm_sub_le_dgSpace P hε.le hγ.le hβ0_nn (gaussLobattoProj P k w) πw wh
  rw [thm3SuperclosenessConst_def]
  linarith

/-- Specialization of the order-`(k + 1/2)` DDG supercloseness bound to the Shishkin penalty
schedule `penaltyScheduleThm3 ε κ₀ N` under `max 1 C_ε * (4 * ddgFluxBoundConst k β1) ≤ κ₀`. -/
theorem ddg_supercloseness_penaltyScheduleThm3
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε κ₀ : ℝ} (hCε : 0 < C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (β1 : ℝ)
    (hκ : max 1 C_ε * (4 * ddgFluxBoundConst k β1) ≤ κ₀)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f
      (penaltyScheduleThm3 ε κ₀ N) β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ (penaltyScheduleThm3 ε κ₀ N) ((gaussLobattoProj P k w).1 - wh.1) +
        ddgEnergyNorm P ε γ (penaltyScheduleThm3 ε κ₀ N) (πw.1 - wh.1) ≤
      thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε κ₀ κ₀ κ₀ κ₀ M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  have hκ_pos : 0 < κ₀ := lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_ε))
      (mul_pos (by norm_num) (ddgFluxBoundConst_pos k β1))) hκ
  refine ddg_supercloseness_thm3 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε.le hεN hκ_pos.le
    hκ_pos hκ_pos hκ_pos ha_cd hb_cont ha_nn hcoer ha_bd ha'_bd hba_bd
    (penaltyScheduleThm3 ε κ₀ N) β1 ?_ ?_ ?_ ?_ ?_ hw0 hw1 hdecomp hwh
  · exact fun j ↦ le_penaltyScheduleThm3 hε (by omega) hCε hεN
      (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) hκ j
  · intro j; simp [penaltyScheduleThm3_def, j.isLt]
  · intro j; simp [penaltyScheduleThm3_def, j.isLt]
  · simp [penaltyScheduleThm3_def]
  · intro j hj
    simp [penaltyScheduleThm3_def, show ¬ j.val < N / 2 by omega, show j.val ≠ N / 2 by omega]

/-- End-to-end BVP-to-DDG solvability and order-`(k + 1/2)` supercloseness theorem: from smooth
coercive problem data `IsCoerciveConvDiffData α γ aFn bFn` and smooth right-hand side `f`, there
exists a uniform constant `C > 0` independent of `ε`, `N`, `β0`, `w`, and `wh` such that both the
continuous BVP and the discrete DDG scheme admit solutions (with discrete uniqueness) and satisfy
`‖G_k w - w_h‖_E + ‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1/2}`. -/
theorem existsUnique_ddg_supercloseness_thm3
    {α γ σ θ : ℝ} {k : ℕ} {aFn bFn f : ℝ → ℝ}
    (hdata : IsCoerciveConvDiffData α γ aFn bFn) (hf : ContDiff ℝ ∞ f)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ} (hCε : 0 < C_ε) (hc_hi : 0 ≤ c_hi)
    (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f) (β1 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ≤ C_ε → ∀ (hτ : shishkinTau ε α σ N ≤ 1 / 2)
      (β0 : Fin (N + 1) → ℝ),
      (∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j) →
      (∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹) →
      (∀ j : Fin (N / 2), c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ ≤ β0 ⟨j.val, by omega⟩) →
      c_lo_m ≤ β0 ⟨N / 2, by omega⟩ →
      (∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ≤ β0 j) →
      let P := shishkinMesh ε α σ N hN hEven hε hdata.alpha_pos
        (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]) hτ
      (∃ w : ℝ → ℝ, IsClassicalBVPSolution ε aFn bFn f w) ∧
      (∃! wh : dgSpace P k, IsDDGSolution P k ε aFn bFn f β0 β1 θ wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P k},
        IsClassicalBVPSolution ε aFn bFn f w → IsDDGSolution P k ε aFn bFn f β0 β1 θ wh →
        ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - wh.1) +
          ddgEnergyNorm P ε γ β0
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) k θ w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  have hσ_pos : 0 < σ := by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
  have ha := hdata.contDiff_a; have hb := hdata.contDiff_b
  have ha_cd1 : ContDiff ℝ 1 aFn := ha.of_le (by simp)
  have hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1) := hb.continuous.continuousOn
  obtain ⟨M_a, M_a', M_ba, ⟨hMa, hMa', hMba⟩, ha_bd, ha'_bd, hba_bd⟩ :=
    exists_coeff_bounds_Icc ha_cd1 hb_cont
  obtain ⟨C_reg, hC_pos, hdecomp_all⟩ := exists_shishkinDecomposition_add_two hdata hf k
  refine ⟨thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f M_a M_a' M_ba,
    thm3SuperclosenessConst_pos hk hdata.alpha_pos hdata.gamma_pos hσ_pos hθ₁ hθ₂ hC_pos hCε.le
      hc_c hc_m hc_f hMa hMa' hMba, ?_⟩
  intro ε N hN hEven hε hεN hτ β0 hβ0_adm hβ0_hi hβ0_coarse hβ0_mid hβ0_fine P
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w₀, _, hw₀_sol, _⟩ := exists_smooth_classicalBVPSolution hε hdata.gamma_pos ha hb hf
      (fun x hx ↦ hdata.le_coercive hx)
    exact ⟨w₀, hw₀_sol⟩
  · exact existsUnique_isDDGSolution P hε hdata.gamma_pos (by linarith) ha_cd1.contDiffOn hb_cont
      (fun x hx ↦ hdata.alpha_pos.le.trans (hdata.le_convection hx))
      (fun x hx ↦ hdata.le_coercive hx)
      (hf.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (isAdmissibleDDGFlux_of_four_mul_bound P hβ0_adm)
  · intro w wh hw_sol hwh_sol
    obtain ⟨S, E, hdecomp⟩ := hdecomp_all hε hw_sol
    exact ddg_supercloseness_thm3 hN hEven hε hdata.alpha_pos hdata.gamma_pos hσ_pos hτ hk hσk
      hθ₁ hθ₂ hCε.le hεN hc_hi hc_c hc_m hc_f ha_cd1 hb_cont
      (fun x hx ↦ hdata.alpha_pos.le.trans (hdata.le_convection hx))
      (fun x hx ↦ hdata.le_coercive hx) ha_bd ha'_bd hba_bd β0 β1 hβ0_adm hβ0_hi
      hβ0_coarse hβ0_mid hβ0_fine hw_sol.eval_zero hw_sol.eval_one hdecomp hwh_sol

end Theorem3Supercloseness

/-! ### 3. Order-`(k + 1)` DDG Supercloseness and End-to-End Solvability -/

section Theorem4Supercloseness

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Explicit constant for the order-`(k + 1)` composite-interpolation supercloseness bound
`‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1}`. -/
noncomputable def superclosenessConstThm4
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ) : ℝ :=
  2 * (superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2) +
    superM2ConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f +
    superM3Const k θ C_reg * Real.sqrt C_ε +
    superM4Const k α γ σ θ C_reg M_a M_a' +
    superM6Const k α γ σ θ C_reg M_ba)

/-- Unfolded definition of `superclosenessConstThm4`. -/
theorem superclosenessConstThm4_def
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ) :
    superclosenessConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba =
      2 * (superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2) +
        superM2ConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f +
        superM3Const k θ C_reg * Real.sqrt C_ε +
        superM4Const k α γ σ θ C_reg M_a M_a' +
        superM6Const k α γ σ θ C_reg M_ba) := by rfl

/-- Nonnegativity of `superclosenessConstThm4`. -/
theorem superclosenessConstThm4_nonneg
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 ≤ superclosenessConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba :=
  have := superM1Const_nonneg hk hα hσ hθ₁ hθ₂ hC hCε
  have := superM2ConstThm4_nonneg (γ := γ) (β1 := β1) (c_hi := c_hi) hk hα hσ hθ₁ hθ₂ hC hCε
    hc_m hc_f
  have := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC
  have := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC hMa hMa'
  have := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC hMba
  superclosenessConstThm4_def .. ▸ by positivity

/-- Strict positivity of `superclosenessConstThm4` when `0 < C_reg`. -/
theorem superclosenessConstThm4_pos
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 < C_reg) (hCε : 0 ≤ C_ε) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 < superclosenessConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba :=
  have := superM1Const_pos (C_ε := C_ε) hk hα hσ hθ₁ hθ₂ hC hCε
  have := superM2ConstThm4_nonneg (γ := γ) (β1 := β1) (c_hi := c_hi) hk hα hσ hθ₁ hθ₂ hC.le hCε
    hc_m hc_f
  have := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC.le
  have := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC.le hMa hMa'
  have := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC.le hMba
  superclosenessConstThm4_def .. ▸ by positivity

/-- Order-`(k + 1)` supercloseness estimate `‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1}` between
the composite Shishkin interpolation and the discrete DDG solution under `ε N^2 ≤ C_ε` and
`k + 2 ≤ σ`. -/
theorem ddgEnergyNorm_compositeInterp_sub_ddgSol_le_thm4
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    (hβ0_adm : ∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹)
    (hβ0_mid : c_lo_m * (N : ℝ)⁻¹ ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ 2 ≤ β0 j)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f β0 β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ β0 (πw.1 - wh.1) ≤
      superclosenessConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  intro P πw
  let η : ℝ → ℝ := πw.1 - w
  let ξ : dgSpace P k := πw - wh
  have hC0 : 0 ≤ C_reg := decomp_C_nonneg_mr hdecomp
  have hMa : 0 ≤ M_a := (abs_nonneg _).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hMa' : 0 ≤ M_a' := (abs_nonneg _).trans (ha'_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hMba : 0 ≤ M_ba := (abs_nonneg _).trans (hba_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hβ0_nn : ∀ j, 0 ≤ β0 j := fun j ↦
    le_trans (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) (hβ0_adm j)
  have hdec1 : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg :=
    hdecomp.mono hε (Nat.le_succ (k + 1)) le_rfl
  have hσk1 : (k + 1 : ℝ) ≤ σ := by linarith
  have hw_cd := contDiffOn_w_of_decomp hdecomp
  have hpde := pde_on_Ioo_of_decomp hdecomp
  have hcoer_ξ : (1 / 2 : ℝ) * (ddgEnergyNorm P ε γ β0 ξ.1) ^ 2 ≤
      ddgBilin P ε aFn bFn β0 β1 θ ξ.1 ξ.1 := by
    rw [ddgEnergyNorm_sq P hε.le hγ.le hβ0_nn ξ.1]
    exact ddgBilin_half_energyNormSq_le P hε hγ (by linarith) ha_cd.contDiffOn hb_cont ha_nn
      hcoer hβ0_adm ξ
  have herr_eq : ddgBilin P ε aFn bFn β0 β1 θ ξ.1 ξ.1 =
      ddgBilin P ε aFn bFn β0 β1 θ η ξ.1 :=
    (ddgBilin_eta_eq_self_of_bvp P ε ha_cd.contDiffOn hb_cont β0 β1 θ hw_cd hw0 hw1 hpde hwh
      πw ξ).symm
  have hsplit := ddgBilin_eta_eq_M1_to_M6 P ε ha_cd.contDiffOn hb_cont β0 β1 θ
    (memLp_eta_of_contDiffOn P πw hw_cd) ξ
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos := inv_mul_log_pos_of_four_le hN
  let L : ℝ := (N : ℝ)⁻¹ * Real.log (N : ℝ)
  have hL_nn : 0 ≤ L ^ (k + 1) := pow_nonneg hLpos.le (k + 1)
  have hE_nn := ddgEnergyNorm_nonneg P ε γ β0 ξ.1
  have hεN : ε * (N : ℝ) ≤ C_ε := by
    calc
      ε * (N : ℝ) ≤ ε * ((N : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le h1N) hε.le
      _ = ε * (N : ℝ) ^ 2 := by ring
      _ ≤ C_ε := hεN2
  have hN_rate : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ L ^ (k + 1) := by
    have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
    rwa [show L ^ ((k : ℝ) + 1) = L ^ (k + 1) by norm_cast] at this
  have hrt_eps : Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) ≤ Real.sqrt C_ε * L ^ (k + 1) := by
    have hε_le : Real.sqrt ε ≤ Real.sqrt C_ε * (N : ℝ)⁻¹ :=
      (Real.sqrt_le_sqrt (((le_div_iff₀ (sq_pos_of_pos hp)).mpr hεN2).trans_eq
        (by rw [div_eq_mul_inv, ← inv_pow]))).trans_eq
        (by rw [Real.sqrt_mul hCε, Real.sqrt_sq (inv_nonneg.mpr hp.le)])
    have hcomb : Real.sqrt C_ε * (N : ℝ)⁻¹ * (N : ℝ) ^ (-(k : ℝ)) =
        Real.sqrt C_ε * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
      rw [mul_assoc, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hp,
        show (-1 : ℝ) + -(k : ℝ) = -((k : ℝ) + 1) by ring]
    exact (mul_le_mul_of_nonneg_right hε_le (by positivity)).trans
      (hcomb.le.trans (mul_le_mul_of_nonneg_left hN_rate (Real.sqrt_nonneg _)))
  have hN_sig : (N : ℝ) ^ (-σ) ≤ L ^ (k + 1) :=
    (Real.rpow_le_rpow_of_exponent_le h1N (by linarith)).trans hN_rate
  have hrt_sig : Real.sqrt ε * (N : ℝ) ^ (1 - σ) ≤ Real.sqrt C_ε * L ^ (k + 1) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1N (by linarith))
      (Real.sqrt_nonneg _)).trans hrt_eps
  have hM1_base := abs_M1_le hN hEven hε hα hγ.le hσ hτ hk hθ₁ hθ₂ hCε hεN β0 hβ0_nn hdecomp ξ
  have hM1 : |∑ j : Fin N, ε * cellInner P j (deriv η) (deriv ξ.1)| ≤
      (superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2)) *
        L ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hM1_nn := superM1Const_nonneg hk hα hσ hθ₁ hθ₂ hC0 hCε
    have hsum : Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
          Real.sqrt ε * (N : ℝ) ^ (1 - σ) + L ^ (k + 1) ≤
        (2 * Real.sqrt C_ε + 2) * L ^ (k + 1) := by linarith
    exact hM1_base.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsum hM1_nn).trans_eq (by ring)) hE_nn)
  have hM2 := abs_M2_le_thm4 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN2 hc_hi hc_m hc_f
    β0 hβ0_nn hβ0_hi hβ0_mid hβ0_fine β1 hdec1 ξ
  have hM3_base := abs_M3_le hN hEven hε hα hγ.le hσ hτ hk hσk1 hθ₁ hθ₂ β0 hβ0_nn hdec1 ξ
  have hM3 : |ε * ∑ j : Fin (N + 1), nodeJump P η j * nodeAvg P (deriv ξ.1) j| ≤
      (superM3Const k θ C_reg * Real.sqrt C_ε) * L ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hM3_nn := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC0
    have hM3_coeff : superM3Const k θ C_reg * Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) ≤
        superM3Const k θ C_reg * Real.sqrt C_ε * L ^ (k + 1) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrt_eps hM3_nn
    exact hM3_base.trans (mul_le_mul_of_nonneg_right hM3_coeff hE_nn)
  have hM4 := abs_M4_le hN hEven hε hα hγ hσ hτ hk hσk1 hθ₁ hθ₂ hMa hMa' ha_cd ha_bd
    ha'_bd β0 hβ0_nn hdec1 ξ
  have hM5 : |-(∑ j : Fin (N + 1),
      aFn (P.node j) * upwindFlux P θ η j * nodeJump P ξ.1 j)| = 0 := by
    rw [M5_eq_zero (aFn := aFn) (w := w) hN hEven hε hα hσ hτ hk (by linarith)
      hw_cd.continuousOn ξ.1, abs_zero]
  have hM6 := abs_M6_le hN hEven hε hα hγ hσ hτ hk hσk1 hθ₁ hθ₂ hMba
    (aesm_b_sub_deriv_a ha_cd hb_cont) hba_bd β0 hβ0_nn hdec1 ξ
  let B : ℝ := superM1Const k α σ θ C_reg C_ε * (2 * Real.sqrt C_ε + 2) +
    superM2ConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f +
    superM3Const k θ C_reg * Real.sqrt C_ε +
    superM4Const k α γ σ θ C_reg M_a M_a' +
    superM6Const k α γ σ θ C_reg M_ba
  have hB_nn : 0 ≤ B :=
    have := superM1Const_nonneg hk hα hσ hθ₁ hθ₂ hC0 hCε
    have := superM2ConstThm4_nonneg (γ := γ) (β1 := β1) (c_hi := c_hi) hk hα hσ hθ₁ hθ₂ hC0 hCε
      hc_m hc_f
    have := superM3Const_nonneg (k := k) hθ₁ hθ₂ hC0
    have := superM4Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC0 hMa hMa'
    have := superM6Const_nonneg hk hα hγ hσ hθ₁ hθ₂ hC0 hMba
    by dsimp [B]; positivity
  have hbilin_bd : ddgBilin P ε aFn bFn β0 β1 θ η ξ.1 ≤
      (B * L ^ (k + 1)) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have htri : |ddgBilin P ε aFn bFn β0 β1 θ η ξ.1| ≤
        B * L ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
      rw [hsplit]
      have h6 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hM1 hM2)) hM3)) hM4)) (le_of_eq hM5))) hM6)
      exact h6.trans_eq (by dsimp [B]; ring)
    exact (le_abs_self _).trans htri
  have hfinal := le_two_mul_of_half_sq_le_mul hE_nn (mul_nonneg hB_nn hL_nn)
    (hcoer_ξ.trans (herr_eq.le.trans hbilin_bd))
  exact hfinal.trans_eq (by rw [superclosenessConstThm4_def]; dsimp [B]; ring)

/-- Explicit combined constant for the order-`(k + 1)` DDG supercloseness theorem
`‖G_k w - w_h‖_E + ‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1}`. -/
noncomputable def thm4SuperclosenessConst
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ) : ℝ :=
  shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi +
    2 * superclosenessConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba

/-- Unfolded definition of `thm4SuperclosenessConst`. -/
theorem thm4SuperclosenessConst_def
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ) :
    thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba =
      shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi +
        2 * superclosenessConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba := by
  rfl

/-- Nonnegativity of `thm4SuperclosenessConst`. -/
theorem thm4SuperclosenessConst_nonneg
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 ≤ C_reg) (hCε : 0 ≤ C_ε) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 ≤ thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba :=
  have := shishkinGLSubCompositeConst_nonneg (γ := γ) (C_ε := C_ε) (c_hi := c_hi) hk hα hθ₁ hθ₂
    hC
  have := superclosenessConstThm4_nonneg (β1 := β1) (c_hi := c_hi) hk hα hγ hσ hθ₁ hθ₂ hC hCε hc_m
    hc_f hMa hMa' hMba
  thm4SuperclosenessConst_def .. ▸ by positivity

/-- Strict positivity of `thm4SuperclosenessConst` when `0 < C_reg`. -/
theorem thm4SuperclosenessConst_pos
    {k : ℕ} {α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 < C_reg) (hCε : 0 ≤ C_ε) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a') (hMba : 0 ≤ M_ba) :
    0 < thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba :=
  have := shishkinGLSubCompositeConst_nonneg (γ := γ) (C_ε := C_ε) (c_hi := c_hi) hk hα hθ₁ hθ₂
    hC.le
  have := superclosenessConstThm4_pos (β1 := β1) (c_hi := c_hi) hk hα hγ hσ hθ₁ hθ₂ hC hCε hc_m
    hc_f hMa hMa' hMba
  thm4SuperclosenessConst_def .. ▸ by positivity

/-- Main order-`(k + 1)` DDG supercloseness bound
`‖G_k w - w_h‖_E + ‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1}` under `ε N^2 ≤ C_ε` and `k + 2 ≤ σ`. -/
theorem ddg_supercloseness_thm4
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    (hβ0_adm : ∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹)
    (hβ0_mid : c_lo_m * (N : ℝ)⁻¹ ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ 2 ≤ β0 j)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f β0 β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - wh.1) +
        ddgEnergyNorm P ε γ β0 (πw.1 - wh.1) ≤
      thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  intro P πw
  have hC0 : 0 ≤ C_reg := decomp_C_nonneg_mr hdecomp
  have hβ0_nn : ∀ j, 0 ≤ β0 j := fun j ↦
    le_trans (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) (hβ0_adm j)
  have hdec1 : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg :=
    hdecomp.mono hε (Nat.le_succ (k + 1)) le_rfl
  have hN_rate : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
    have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
    rwa [show ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1) =
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) by norm_cast] at this
  have hbridge_base := ddgEnergyNorm_gaussLobattoProj_sub_compositeInterp_le_thm4 hN hEven hε hα
    hγ.le hσ hτ hk (by linarith) hθ₁ hθ₂ hCε hεN2 hc_hi β0 hβ0_nn hβ0_hi hdec1
  have hbridge : ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - πw.1) ≤
      shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
    hbridge_base.trans (mul_le_mul_of_nonneg_left hN_rate
      (shishkinGLSubCompositeConst_nonneg (γ := γ) (C_ε := C_ε) (c_hi := c_hi) hk hα hθ₁ hθ₂ hC0))
  have hcomp := ddgEnergyNorm_compositeInterp_sub_ddgSol_le_thm4 hN hEven hε hα hγ hσ hτ hk hσk
    hθ₁ hθ₂ hCε hεN2 hc_hi hc_m hc_f ha_cd hb_cont ha_nn hcoer ha_bd ha'_bd hba_bd β0 β1
    hβ0_adm hβ0_hi hβ0_mid hβ0_fine hw0 hw1 hdecomp hwh
  have htri := ddgEnergyNorm_sub_le_dgSpace P hε.le hγ.le hβ0_nn (gaussLobattoProj P k w) πw wh
  rw [thm4SuperclosenessConst_def]
  linarith

/-- Specialization of the order-`(k + 1)` DDG supercloseness bound to the coercivity-preserving
penalty schedule `penaltyScheduleThm4 κ₀ N` under `4 * ddgFluxBoundConst k β1 ≤ κ₀`, taking
`c_hi = κ₀ * C_ε` and `c_lo_m = c_lo_f = κ₀`. -/
theorem ddg_supercloseness_penaltyScheduleThm4
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε κ₀ : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε) (β1 : ℝ)
    (hκ : 4 * ddgFluxBoundConst k β1 ≤ κ₀)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f
      (penaltyScheduleThm4 κ₀ N) β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ (penaltyScheduleThm4 κ₀ N) ((gaussLobattoProj P k w).1 - wh.1) +
        ddgEnergyNorm P ε γ (penaltyScheduleThm4 κ₀ N) (πw.1 - wh.1) ≤
      thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε (κ₀ * C_ε) κ₀ κ₀ M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  have hκ_pos : 0 < κ₀ := lt_of_lt_of_le (mul_pos (by norm_num) (ddgFluxBoundConst_pos k β1)) hκ
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine ddg_supercloseness_thm4 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN2
    (mul_nonneg hκ_pos.le hCε) hκ_pos hκ_pos ha_cd hb_cont ha_nn hcoer ha_bd ha'_bd hba_bd
    (penaltyScheduleThm4 κ₀ N) β1 ?_ ?_ ?_ ?_ hw0 hw1 hdecomp hwh
  · exact fun j ↦ le_penaltyScheduleThm4 (by omega)
      (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le) hκ j
  · intro j
    rw [penaltyScheduleThm4_def]
    simp only [show j.val ≤ N / 2 by omega, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ C_ε * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
      have hpos : 0 < ε * (N : ℝ) ^ 2 := mul_pos hε (sq_pos_of_pos hp)
      calc
        (1 : ℝ) = (ε * (N : ℝ) ^ 2) * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
            field_simp [hε.ne', hp.ne']
        _ ≤ C_ε * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by gcongr
    calc
      κ₀ = κ₀ * 1 := (mul_one κ₀).symm
      _ ≤ κ₀ * (C_ε * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      _ = (κ₀ * C_ε) * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by ring
  · rw [penaltyScheduleThm4_def]
    simp only [le_rfl, ↓reduceIte]
    exact mul_le_of_le_one_right hκ_pos.le (inv_le_one_of_one_le₀ h1N)
  · intro j hj
    rw [penaltyScheduleThm4_def]
    simp only [show ¬ j.val ≤ N / 2 by omega, ↓reduceIte, le_rfl]

/-- End-to-end BVP-to-DDG solvability and order-`(k + 1)` supercloseness theorem: from smooth
coercive problem data `IsCoerciveConvDiffData α γ aFn bFn` and smooth right-hand side `f`, there
exists a uniform constant `C > 0` independent of `ε`, `N`, `β0`, `w`, and `wh` such that both the
continuous BVP and the discrete DDG scheme admit solutions (with discrete uniqueness) and satisfy
`‖G_k w - w_h‖_E + ‖π w - w_h‖_E ≤ C (N⁻¹ ln N)^{k + 1}` under `ε N^2 ≤ C_ε` and `k + 2 ≤ σ`. -/
theorem existsUnique_ddg_supercloseness_thm4
    {α γ σ θ : ℝ} {k : ℕ} {aFn bFn f : ℝ → ℝ}
    (hdata : IsCoerciveConvDiffData α γ aFn bFn) (hf : ContDiff ℝ ∞ f)
    (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hc_hi : 0 ≤ c_hi)
    (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f) (β1 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε),
      ε * (N : ℝ) ^ 2 ≤ C_ε → ∀ (hτ : shishkinTau ε α σ N ≤ 1 / 2)
      (β0 : Fin (N + 1) → ℝ),
      (∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j) →
      (∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹) →
      c_lo_m * (N : ℝ)⁻¹ ≤ β0 ⟨N / 2, by omega⟩ →
      (∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ 2 ≤ β0 j) →
      let P := shishkinMesh ε α σ N hN hEven hε hdata.alpha_pos
        (by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]) hτ
      (∃ w : ℝ → ℝ, IsClassicalBVPSolution ε aFn bFn f w) ∧
      (∃! wh : dgSpace P k, IsDDGSolution P k ε aFn bFn f β0 β1 θ wh) ∧
      ∀ {w : ℝ → ℝ} {wh : dgSpace P k},
        IsClassicalBVPSolution ε aFn bFn f w → IsDDGSolution P k ε aFn bFn f β0 β1 θ wh →
        ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - wh.1) +
          ddgEnergyNorm P ε γ β0
            ((compositeInterp P (N / 2) (one_le_half_of_four_le hN)
              (half_lt_of_four_le hN) k θ w).1 - wh.1) ≤
          C * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  have hσ_pos : 0 < σ := by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
  have ha := hdata.contDiff_a; have hb := hdata.contDiff_b
  have ha_cd1 : ContDiff ℝ 1 aFn := ha.of_le (by simp)
  have hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1) := hb.continuous.continuousOn
  obtain ⟨M_a, M_a', M_ba, ⟨hMa, hMa', hMba⟩, ha_bd, ha'_bd, hba_bd⟩ :=
    exists_coeff_bounds_Icc ha_cd1 hb_cont
  obtain ⟨C_reg, hC_pos, hdecomp_all⟩ := exists_shishkinDecomposition_add_two hdata hf k
  refine ⟨thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f M_a M_a' M_ba,
    thm4SuperclosenessConst_pos hk hdata.alpha_pos hdata.gamma_pos hσ_pos hθ₁ hθ₂ hC_pos hCε
      hc_m hc_f hMa hMa' hMba, ?_⟩
  intro ε N hN hEven hε hεN2 hτ β0 hβ0_adm hβ0_hi hβ0_mid hβ0_fine P
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w₀, _, hw₀_sol, _⟩ := exists_smooth_classicalBVPSolution hε hdata.gamma_pos ha hb hf
      (fun x hx ↦ hdata.le_coercive hx)
    exact ⟨w₀, hw₀_sol⟩
  · exact existsUnique_isDDGSolution P hε hdata.gamma_pos (by linarith) ha_cd1.contDiffOn hb_cont
      (fun x hx ↦ hdata.alpha_pos.le.trans (hdata.le_convection hx))
      (fun x hx ↦ hdata.le_coercive hx)
      (hf.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (isAdmissibleDDGFlux_of_four_mul_bound P hβ0_adm)
  · intro w wh hw_sol hwh_sol
    obtain ⟨S, E, hdecomp⟩ := hdecomp_all hε hw_sol
    exact ddg_supercloseness_thm4 hN hEven hε hdata.alpha_pos hdata.gamma_pos hσ_pos hτ hk hσk
      hθ₁ hθ₂ hCε hεN2 hc_hi hc_m hc_f ha_cd1 hb_cont
      (fun x hx ↦ hdata.alpha_pos.le.trans (hdata.le_convection hx))
      (fun x hx ↦ hdata.le_coercive hx) ha_bd ha'_bd hba_bd β0 β1 hβ0_adm hβ0_hi
      hβ0_mid hβ0_fine hw_sol.eval_zero hw_sol.eval_one hdecomp hwh_sol

end Theorem4Supercloseness

/-! ### 4. Penalty-Window Bounds and Linear `β_1 = 0` (`64`) Specializations -/

section PenaltyWindowsAndLinear

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Exact linear-element (`k = 1`, `β_1 = 0`) coercivity penalty threshold:
`4 * ddgFluxBoundConst 1 0 = 64`. -/
theorem four_mul_ddgFluxBoundConst_one_zero : 4 * ddgFluxBoundConst 1 0 = 64 := by
  rw [ddgFluxBoundConst_def]; norm_num

/-- Order-`(k + 1/2)` DDG supercloseness under the general admissible penalty-window conditions
(with `4 * ddgFluxBoundConst k β1 ≤ β0 j` supplying the uniform transition-node lower bound). -/
theorem ddg_supercloseness_thm3_remark2
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_c c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_c : 0 < c_lo_c) (hc_f : 0 < c_lo_f)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    (hβ0_adm : ∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hβ0_coarse : ∀ j : Fin (N / 2),
      c_lo_c * max (ε⁻¹ * (N : ℝ)⁻¹)
        (max (β1 ^ 2 * ε * (N : ℝ))
          (max (β1 ^ 2 * ε * (N : ℝ) ^ (2 * (k : ℝ) + 3 - 2 * σ))
            (max (ε * (N : ℝ)) (ε⁻¹ * (N : ℝ) ^ (2 * (k : ℝ) + 1 - 2 * σ))))) ≤
        β0 ⟨j.val, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val →
      c_lo_f * max (max 1 (N : ℝ)) (max (β1 ^ 2 * (N : ℝ)) (N : ℝ)⁻¹) ≤ β0 j)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f β0 β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - wh.1) +
        ddgEnergyNorm P ε γ β0 (πw.1 - wh.1) ≤
      thm3SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi c_lo_c
          (4 * ddgFluxBoundConst k β1) c_lo_f M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  refine ddg_supercloseness_thm3 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN hc_hi hc_c
    (mul_pos (by norm_num) (ddgFluxBoundConst_pos k β1)) hc_f ha_cd hb_cont ha_nn hcoer
    ha_bd ha'_bd hba_bd β0 β1 hβ0_adm hβ0_hi ?_ (hβ0_adm ⟨N / 2, by omega⟩) ?_ hw0 hw1
    hdecomp hwh
  · intro j
    refine le_trans ?_ (hβ0_coarse j)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hc_c.le
  · intro j hj
    exact (mul_le_mul_of_nonneg_left ((le_max_right 1 (N : ℝ)).trans (le_max_left _ _))
      hc_f.le).trans (hβ0_fine j hj)

/-- Order-`(k + 1)` DDG supercloseness under the general admissible penalty-window conditions
(with `4 * ddgFluxBoundConst k β1 ≤ β0 j` supplying the transition-node lower bound). -/
theorem ddg_supercloseness_thm4_remark2
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_f : 0 < c_lo_f)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    (hβ0_adm : ∀ j : Fin (N + 1), 4 * ddgFluxBoundConst k β1 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val →
      c_lo_f * max ((N : ℝ) ^ 2) (β1 ^ 2 * (N : ℝ) ^ 2) ≤ β0 j)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k ε aFn bFn f β0 β1 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w
    ddgEnergyNorm P ε γ β0 ((gaussLobattoProj P k w).1 - wh.1) +
        ddgEnergyNorm P ε γ β0 (πw.1 - wh.1) ≤
      thm4SuperclosenessConst k α γ σ θ β1 C_reg C_ε c_hi
          (4 * ddgFluxBoundConst k β1) c_lo_f M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine ddg_supercloseness_thm4 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN2 hc_hi
    (mul_pos (by norm_num) (ddgFluxBoundConst_pos k β1)) hc_f ha_cd hb_cont ha_nn hcoer
    ha_bd ha'_bd hba_bd β0 β1 hβ0_adm hβ0_hi ?_ ?_ hw0 hw1 hdecomp hwh
  · exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) (ddgFluxBoundConst_pos k β1).le)
      (inv_le_one_of_one_le₀ h1N)).trans (hβ0_adm ⟨N / 2, by omega⟩)
  · intro j hj
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_f.le).trans (hβ0_fine j hj)

/-- Linear-element (`k = 1`, `β_1 = 0`) order-`3/2` DDG supercloseness bound for
`penaltyScheduleThm3 ε κ₀ N` under `max 1 C_ε * 64 ≤ κ₀`. -/
theorem ddg_supercloseness_thm3_remark3
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hσk : (2 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε κ₀ : ℝ} (hCε : 0 < C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (hκ : max 1 C_ε * 64 ≤ κ₀)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E 3 C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) 1}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) 1 ε aFn bFn f
      (penaltyScheduleThm3 ε κ₀ N) 0 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) 1 θ w
    ddgEnergyNorm P ε γ (penaltyScheduleThm3 ε κ₀ N) ((gaussLobattoProj P 1 w).1 - wh.1) +
        ddgEnergyNorm P ε γ (penaltyScheduleThm3 ε κ₀ N) (πw.1 - wh.1) ≤
      thm3SuperclosenessConst 1 α γ σ θ 0 C_reg C_ε κ₀ κ₀ κ₀ κ₀ M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
  have hκ' : max 1 C_ε * (4 * ddgFluxBoundConst 1 0) ≤ κ₀ := by
    rwa [four_mul_ddgFluxBoundConst_one_zero]
  simpa only [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
    ddg_supercloseness_penaltyScheduleThm3 hN hEven hε hα hγ hσ hτ le_rfl
      (by norm_num; exact hσk) hθ₁ hθ₂ hCε hεN 0 hκ' ha_cd hb_cont ha_nn hcoer ha_bd ha'_bd
      hba_bd hw0 hw1 hdecomp hwh

/-- Linear-element (`k = 1`, `β_1 = 0`) order-`2` DDG supercloseness bound for
`penaltyScheduleThm4 κ₀ N` under `64 ≤ κ₀`. -/
theorem ddg_supercloseness_thm4_remark3
    (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hσk : (3 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε κ₀ : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε) (hκ : (64 : ℝ) ≤ κ₀)
    (ha_cd : ContDiff ℝ 1 aFn) (hb_cont : ContinuousOn bFn (Set.Icc (0 : ℝ) 1))
    (ha_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aFn x)
    (hcoer : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ ≤ bFn x - (1 / 2 : ℝ) * deriv aFn x)
    {M_a M_a' M_ba : ℝ} (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E 3 C_reg)
    {wh : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) 1}
    (hwh : IsDDGSolution (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) 1 ε aFn bFn f
      (penaltyScheduleThm4 κ₀ N) 0 θ wh) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let πw := compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) 1 θ w
    ddgEnergyNorm P ε γ (penaltyScheduleThm4 κ₀ N) ((gaussLobattoProj P 1 w).1 - wh.1) +
        ddgEnergyNorm P ε γ (penaltyScheduleThm4 κ₀ N) (πw.1 - wh.1) ≤
      thm4SuperclosenessConst 1 α γ σ θ 0 C_reg C_ε (κ₀ * C_ε) κ₀ κ₀ M_a M_a' M_ba *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ 2 := by
  have hκ' : 4 * ddgFluxBoundConst 1 0 ≤ κ₀ := by
    rwa [four_mul_ddgFluxBoundConst_one_zero]
  simpa only using ddg_supercloseness_penaltyScheduleThm4 hN hEven hε hα hγ hσ hτ le_rfl
    (by norm_num; exact hσk) hθ₁ hθ₂ hCε hεN2 0 hκ' ha_cd hb_cont ha_nn hcoer ha_bd ha'_bd
    hba_bd hw0 hw1 hdecomp hwh

end PenaltyWindowsAndLinear

end Papers.arxiv_2402_08912
