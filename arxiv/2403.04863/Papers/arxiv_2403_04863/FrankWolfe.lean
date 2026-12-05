module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin, Demyan V. Yarmoshik,
   "Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium
   distribution of traffic flows", arXiv:2403.04863, https://arxiv.org/abs/2403.04863v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin and Demyan V. Yarmoshik,
"Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium distribution
of traffic flows", arXiv:2403.04863 (v1), https://arxiv.org/abs/2403.04863v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2403_04863/README.md.
-/

public import Papers.arxiv_2403_04863.NConjugate
public import Papers.arxiv_2403_04863.RelativeGap

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Extrema

/-!
# Classical Frank-Wolfe Algorithm, Sublinear Convergence Rates, and Beckmann Traffic Specialization

Formalization of the classical Frank-Wolfe (conditional gradient) algorithm, first-order Taylor
linearization, linear subproblem equivalence, exact one-dimensional line search, running minimum
Frank-Wolfe duality gap, `O(1 / \sqrt{k + 1})` duality-gap and `O(1 / (k + 1))` primal sublinear
convergence bounds on bounded convex domains with Lipschitz gradient, and Beckmann traffic
assignment specializations from Ignashin and Yarmoshik, *Modifications of the Frank-Wolfe algorithm
in the problem of finding an equilibrium distribution of traffic flows* (`arXiv:2403.04863v1`).

## Main declarations

* **First-order Taylor linearization and linear subproblem equivalence**:
  `Papers.arxiv_2403_04863.fwLinearApprox`, `Papers.arxiv_2403_04863.fwLinearApprox_self`,
  `Papers.arxiv_2403_04863.fwLinearApprox_eq_sub_linearizationFWGap`,
  `Papers.arxiv_2403_04863.sInf_image_fwLinearApprox_eq_linearizationLowerBound`,
  `Papers.arxiv_2403_04863.isMinOn_fwLinearApprox_iff`,
  `Papers.arxiv_2403_04863.isMinOn_fwLinearApprox_beckmannPotential_iff`,
  `Papers.arxiv_2403_04863.exists_shortestPath_isMinOn_fwLinearApprox_beckmann`.
* **Frank-Wolfe step direction, convex-combination equivalence, and exact line search**:
  `Papers.arxiv_2403_04863.fwStepDirection`, `Papers.arxiv_2403_04863.fwStepDirection_self`,
  `Papers.arxiv_2403_04863.convexStep_eq_add_smul_fwStepDirection`,
  `Papers.arxiv_2403_04863.add_smul_fwStepDirection_mem`,
  `Papers.arxiv_2403_04863.fwStepDirection_eq_nfwDirection_zero`,
  `Papers.arxiv_2403_04863.target_sub_fwStep_eq_residualDir`,
  `Papers.arxiv_2403_04863.IsExactLineSearchStep` ,
  `Papers.arxiv_2403_04863.isExactLineSearchStep_iff` ,
  `Papers.arxiv_2403_04863.isExactLineSearchStep_fwStepDirection_iff`,
  `Papers.arxiv_2403_04863.exists_isExactLineSearchStep_of_continuousOn`,
  `Papers.arxiv_2403_04863.exists_isExactLineSearchStep_of_continuousOn_convex`.
* **Running minimum Frank-Wolfe gap and sublinear convergence bounds**:
  `Papers.arxiv_2403_04863.minFWGapZero`, `Papers.arxiv_2403_04863.minFWGapZero_zero`,
  `Papers.arxiv_2403_04863.minFWGapZero_le_of_mem` ,
  `Papers.arxiv_2403_04863.le_minFWGapZero_iff` ,
  `Papers.arxiv_2403_04863.minFWGapZero_anti`, `Papers.arxiv_2403_04863.minFWGapZero_succ`,
  `Papers.arxiv_2403_04863.minFWGapOne`, `Papers.arxiv_2403_04863.minFWGapOne_one`,
  `Papers.arxiv_2403_04863.minFWGapZero_le_minFWGapOne`,
  `Papers.arxiv_2403_04863.minFWGapOne_succ_eq_minFWGapZero_shift`,
  `Papers.arxiv_2403_04863.frankWolfeGap_innerSL_eq_linearizationFWGap`,
  `Papers.arxiv_2403_04863.quad_upper_bound_of_lipschitzOnWith_grad`,
  `Papers.arxiv_2403_04863.hasJaggiCurvatureOn_of_lipschitzOnWith_grad`,
  `Papers.arxiv_2403_04863.IsExactLineSearchFWSeqOn` ,
  `Papers.arxiv_2403_04863.IsOpenLoopFWSeqOn` ,
  `Papers.arxiv_2403_04863.minFWGapZero_le_of_quad_upper_bound`,
  `Papers.arxiv_2403_04863.minFWGapZero_le_of_lipschitzOnWith_grad`,
  `Papers.arxiv_2403_04863.minFWGapOne_le_of_lipschitzOnWith_grad`,
  `Papers.arxiv_2403_04863.minFWGapOne_le_geom_mean_of_convex_lipschitzOnWith_grad`,
  `Papers.arxiv_2403_04863.primal_sub_le_of_isExactLineSearchFWSeqOn_jaggi`,
  `Papers.arxiv_2403_04863.primal_sub_le_of_lipschitzOnWith_grad_exactLineSearch`,
  `Papers.arxiv_2403_04863.primal_sub_le_of_lipschitzOnWith_grad_openLoop`.
* **Beckmann traffic assignment trajectories, convergence, and road-network witnesses**:
  `Papers.arxiv_2403_04863.exists_beckmann_exactLineSearch_fw_trajectory`,
  `Papers.arxiv_2403_04863.exists_beckmann_openLoop_fw_trajectory`,
  `Papers.arxiv_2403_04863.beckmann_exactLineSearch_convergence_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.beckmann_openLoop_primal_convergence_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.alg1_open_loop_step_zero_leaves_polytope_witness`,
  `Papers.arxiv_2403_04863.fw_gap_min_numerator_discrepancy_beckmann_witness`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2403.04863v1`), paragraph
"Алгоритмы" and subparagraph "Frank-Wolfe", lines 217--277:
* General direction framework (`\paragraph{Алгоритмы}`, lines 217--220):
  `fwStepDirection_eq_nfwDirection_zero`, `target_sub_fwStep_eq_residualDir`.
* Linear approximation and linear subproblem (`\tag{linear approx}`, `\tag{linear problem (LP)}`,
  `\tag{solve LP}`, lines 225--238): `fwLinearApprox`,
  `sInf_image_fwLinearApprox_eq_linearizationLowerBound`, `isMinOn_fwLinearApprox_iff`,
  `isMinOn_fwLinearApprox_beckmannPotential_iff`,
  `exists_shortestPath_isMinOn_fwLinearApprox_beckmann`.
* Directional step and line search (`\tag{directional}`, `\tag{linesearch}`, lines 239--243, and
  Algorithm 1 `\label{alg::frank-wolfe}`, lines 263--276): `fwStepDirection`,
  `convexStep_eq_add_smul_fwStepDirection`, `IsExactLineSearchStep`,
  `isExactLineSearchStep_fwStepDirection_iff`, `exists_isExactLineSearchStep_of_continuousOn`
  (supplying the scalar objective symbol `\Psi` omitted inside `\arg\min_{\gamma \in [0, 1]}` in
  line 242 and Algorithm 1 line 269).
* Frank-Wolfe gap and sublinear convergence (`\tag{frank-wolfe gap}`, `\tag{min FW gap}`,
  `\tag{FW gap convergence}`, `\tag{primal convergence}`, lines 252--262):
  `minFWGapZero`, `minFWGapOne`, `frankWolfeGap_innerSL_eq_linearizationFWGap`,
  `minFWGapZero_le_of_lipschitzOnWith_grad`, `minFWGapOne_le_of_lipschitzOnWith_grad`,
  `minFWGapOne_le_geom_mean_of_convex_lipschitzOnWith_grad`,
  `primal_sub_le_of_lipschitzOnWith_grad_exactLineSearch`,
  `primal_sub_le_of_lipschitzOnWith_grad_openLoop`,
  `beckmann_exactLineSearch_convergence_edgeFlowPolytope`,
  `beckmann_openLoop_primal_convergence_edgeFlowPolytope`.

## Formalization Notes

* **Numerator in `\tag{FW gap convergence}` (`arXiv:2403.04863v1`, line 257)**:
  Line 257 writes `g^*_k \le \min\{2 h_0, L \mathrm{diam}(C)^2\} / \sqrt{k + 1}` citing Pedregosa et
  al. (2020). In Pedregosa et al. (2020, Theorem 2, `arXiv:1806.05123`), the numerator is
  `\max\{2 h_0, L \mathrm{diam}(C)^2\}` (`minFWGapZero_le_of_lipschitzOnWith_grad`, with convex
  `k \ge 1` geometric-mean bound `minFWGapOne_le_geom_mean_of_convex_lipschitzOnWith_grad`).
  `fw_gap_min_numerator_discrepancy_beckmann_witness` constructs a three-link BPR road network on
  which Algorithm 1 with exact line search initialized at the unique free-flow shortest-path flow
  `f^0` satisfies `\min\{2 (\Psi(f^0) - \Psi(f^*)), L \mathrm{diam}(C)^2\} / \sqrt{1 + 1} <
  \min(g_0, g_1) \le g_1` for every real scalar `L`.
* **Open-loop step size `2 / (k + 1)` with `k := 0` in Algorithm 1 (`\label{alg::frank-wolfe}`,
  `arXiv:2403.04863v1`, lines 266 and 269)**:
  With `k := 0` (line 266), `2 / (k + 1) = 2 \notin [0, 1]` at `k = 0`, so `f^1 = 2 s^0 - f^0`
  extrapolates beyond `s^0`. `alg1_open_loop_step_zero_leaves_polytope_witness` exhibits a two-link
  quartic-BPR road network where `f^1` leaves both `edgeFlowPolytope` and `nonnegOrthant`, whereas
  `\gamma_k = 2 / (k + 2)` (`TauCeti.frankWolfeStepSize k`) preserves feasibility and achieves the
  `2 L \mathrm{diam}(C)^2 / (k + 1)` primal rate (`exists_beckmann_openLoop_fw_trajectory`,
  `beckmann_openLoop_primal_convergence_edgeFlowPolytope`).
-/

@[expose] public section

namespace Papers.arxiv_2403_04863

open Finset Filter Set
open scoped InnerProductSpace Topology NNReal

/-! ### First-order Taylor linearization and linear subproblem equivalence -/

section LinearApprox
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- First-order Taylor linear approximation $\Psi_k(y) = \Psi(f^k) + \langle g, y - f^k \rangle$ of
$\Psi$ around `fCurr` with gradient vector `g`. -/
def fwLinearApprox (Ψ : V → ℝ) (g fCurr y : V) : ℝ := Ψ fCurr + ⟪g, y - fCurr⟫_ℝ
theorem fwLinearApprox_def (Ψ : V → ℝ) (g fCurr y : V) :
    fwLinearApprox Ψ g fCurr y = Ψ fCurr + ⟪g, y - fCurr⟫_ℝ := rfl
@[simp, grind =] theorem fwLinearApprox_self (Ψ : V → ℝ) (g fCurr : V) :
    fwLinearApprox Ψ g fCurr fCurr = Ψ fCurr := by simp [fwLinearApprox_def]

/-- Evaluating `fwLinearApprox` at `sFW` equals `Ψ fCurr - linearizationFWGap g fCurr sFW`. -/
theorem fwLinearApprox_eq_sub_linearizationFWGap (Ψ : V → ℝ) (g fCurr sFW : V) :
    fwLinearApprox Ψ g fCurr sFW = Ψ fCurr - linearizationFWGap g fCurr sFW := by
  rw [fwLinearApprox_def, linearizationFWGap_def, inner_sub_right, inner_sub_right]; ring

/-- Infimum of `fwLinearApprox Ψ g fCurr` on `C` equals `linearizationLowerBound C Ψ g fCurr`. -/
theorem sInf_image_fwLinearApprox_eq_linearizationLowerBound (C : Set V) (Ψ : V → ℝ)
    (g fCurr : V) :
    sInf (fwLinearApprox Ψ g fCurr '' C) = linearizationLowerBound C Ψ g fCurr := by
  rw [linearizationLowerBound_def]; rfl

/-- **Equivalence of the Frank-Wolfe linear subproblem.** Minimizing `fwLinearApprox Ψ g fCurr` on
`C` is equivalent to minimizing `y ↦ ⟪g, y⟫_ℝ` on `C`. -/
@[simp, grind =]
theorem isMinOn_fwLinearApprox_iff (C : Set V) (Ψ : V → ℝ) (g fCurr s : V) :
    IsMinOn (fwLinearApprox Ψ g fCurr) C s ↔ IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C s := by
  simp only [isMinOn_iff, fwLinearApprox_def, inner_sub_right]
  exact ⟨fun h y hy ↦ by linarith [h y hy], fun h y hy ↦ by linarith [h y hy]⟩

end LinearApprox

section BeckmannLinearSubproblem
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- **Beckmann linear subproblem equivalence on `edgeFlowPolytope`.** Minimizing `fwLinearApprox` of
`beckmannPotential` at `fCurr` on `edgeFlowPolytope Q O D d` is equivalent to minimizing total edge
travel cost `y ↦ ⟪bprTravelTime tBar fBar ρ μ fCurr, y⟫_ℝ`. -/
theorem isMinOn_fwLinearApprox_beckmannPotential_iff (O D : Finset V) (d : V × V → ℝ)
    (tBar fBar : RoadEdge Q → ℝ) (ρ μ : ℝ) (fCurr s : EuclideanSpace ℝ (RoadEdge Q)) :
    IsMinOn (fwLinearApprox (beckmannPotential tBar fBar ρ μ)
        (bprTravelTime tBar fBar ρ μ fCurr) fCurr) (edgeFlowPolytope Q O D d) s ↔
      IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ fCurr, y⟫_ℝ) (edgeFlowPolytope Q O D d) s :=
  isMinOn_fwLinearApprox_iff _ _ _ _ _

/-- **Shortest-path solution of the linearized Beckmann subproblem.** At any nonnegative flow
`fCurr ∈ nonnegOrthant (RoadEdge Q)`, routing demands along shortest simple paths under
`bprTravelTime tBar fBar ρ μ fCurr` minimizes both linear travel cost and `fwLinearApprox` on
`edgeFlowPolytope Q O D d`. -/
theorem exists_shortestPath_isMinOn_fwLinearApprox_beckmann {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ : ℝ} (μ : ℝ)
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ)
    (hd : ∀ w ∈ originDestPairs O D, 0 ≤ d w ∧ Nonempty (TauCeti.ArrowWalk Q w.1 w.2))
    {fCurr : EuclideanSpace ℝ (RoadEdge Q)} (hfCurr : fCurr ∈ nonnegOrthant (RoadEdge Q)) :
    ∃ xMin ∈ pathFlowPolytope Q O D d,
      edgeFlowMap Q O D xMin ∈ edgeFlowPolytope Q O D d ∧
      IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ fCurr, y⟫_ℝ)
        (edgeFlowPolytope Q O D d) (edgeFlowMap Q O D xMin) ∧
      IsMinOn (fwLinearApprox (beckmannPotential tBar fBar ρ μ)
        (bprTravelTime tBar fBar ρ μ fCurr) fCurr)
        (edgeFlowPolytope Q O D d) (edgeFlowMap Q O D xMin) := by
  have ht_nn : ∀ e, 0 ≤ bprTravelTime tBar fBar ρ μ fCurr e :=
    mem_nonnegOrthant.mp (bprTravelTime_mem_nonnegOrthant htBar hfBar hρ hfCurr)
  obtain ⟨xMin, hxMin, hsMem, hminInner, -⟩ :=
    exists_shortestPath_isMinOn_edgeFlowPolytope (d := d) ht_nn hd
  exact ⟨xMin, hxMin, hsMem, hminInner, (isMinOn_fwLinearApprox_iff _ _ _ _ _).mpr hminInner⟩

end BeckmannLinearSubproblem

/-! ### Frank-Wolfe step direction, convex-combination update, and exact line search -/

section AddGroupStep
variable {V : Type*} [AddCommGroup V]

/-- Frank-Wolfe search direction $d_k^{FW} = s_k^{FW} - f^k$ from `fCurr` toward `sFW`. -/
def fwStepDirection (fCurr sFW : V) : V := sFW - fCurr
theorem fwStepDirection_def (fCurr sFW : V) : fwStepDirection fCurr sFW = sFW - fCurr := rfl
@[simp, grind =] theorem fwStepDirection_self (fCurr : V) : fwStepDirection fCurr fCurr = 0 := by
  simp [fwStepDirection_def]

end AddGroupStep

section StepDirection
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Equivalence of convex-combination and directional Frank-Wolfe updates.** -/
theorem convexStep_eq_add_smul_fwStepDirection (fCurr sFW : V) (γ : ℝ) :
    (1 - γ) • fCurr + γ • sFW = fCurr + γ • fwStepDirection fCurr sFW := by
  rw [fwStepDirection_def, sub_smul, smul_sub, one_smul]; abel

/-- Feasibility of `fCurr + γ • fwStepDirection fCurr sFW` in a convex set `C` for `γ ∈ [0, 1]`. -/
theorem add_smul_fwStepDirection_mem {C : Set V} (hC : Convex ℝ C) {fCurr sFW : V}
    (hfCurr : fCurr ∈ C) (hsFW : sFW ∈ C) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    fCurr + γ • fwStepDirection fCurr sFW ∈ C := by
  rw [← convexStep_eq_add_smul_fwStepDirection]
  exact hC hfCurr hsFW (sub_nonneg.mpr hγ.2) hγ.1 (sub_add_cancel 1 γ)

/-- Classical `fwStepDirection` agrees with the zero-history (`Ncurr = 0`, `α₀ = 1`) `nfwDirection`.
-/
theorem fwStepDirection_eq_nfwDirection_zero (fCurr sFW : V) (sHist : ℕ → V) (α : ℕ → ℝ) :
    fwStepDirection fCurr sFW = nfwDirection fCurr sFW sHist 0 1 α := by
  rw [nfwDirection_zero, one_smul, fwStepDirection_def]

/-- Remaining displacement `sFW - (fCurr + γ • fwStepDirection fCurr sFW)` equals `residualDir`. -/
theorem target_sub_fwStep_eq_residualDir (fCurr sFW : V) (γ : ℝ) :
    sFW - (fCurr + γ • fwStepDirection fCurr sFW) = residualDir γ (fwStepDirection fCurr sFW) := by
  rw [fwStepDirection_def, target_sub_add_smul_eq_residualDir]

/-- Exact one-dimensional line-search optimality of `γ ∈ [0, 1]` for `t ↦ Ψ (fCurr + t • d)`. -/
def IsExactLineSearchStep (Ψ : V → ℝ) (fCurr d : V) (γ : ℝ) : Prop :=
  γ ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (fun t : ℝ ↦ Ψ (fCurr + t • d)) (Set.Icc (0 : ℝ) 1) γ
theorem isExactLineSearchStep_def (Ψ : V → ℝ) (fCurr d : V) (γ : ℝ) :
    IsExactLineSearchStep Ψ fCurr d γ =
      (γ ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (fun t : ℝ ↦ Ψ (fCurr + t • d)) (Set.Icc (0 : ℝ) 1) γ) := rfl
@[simp, grind =] theorem isExactLineSearchStep_iff {Ψ : V → ℝ} {fCurr d : V} {γ : ℝ} :
    IsExactLineSearchStep Ψ fCurr d γ ↔
      γ ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (fun t : ℝ ↦ Ψ (fCurr + t • d)) (Set.Icc (0 : ℝ) 1) γ :=
  Iff.rfl

/-- Membership `γ ∈ [0, 1]` of an exact line-search step size. -/
theorem IsExactLineSearchStep.mem_Icc {Ψ : V → ℝ} {fCurr d : V} {γ : ℝ}
    (h : IsExactLineSearchStep Ψ fCurr d γ) : γ ∈ Set.Icc (0 : ℝ) 1 := h.1

/-- Optimality against any competitor `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem IsExactLineSearchStep.apply_le {Ψ : V → ℝ} {fCurr d : V} {γ t : ℝ}
    (h : IsExactLineSearchStep Ψ fCurr d γ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Ψ (fCurr + γ • d) ≤ Ψ (fCurr + t • d) := h.2 ht

/-- Monotone objective non-increase `Ψ (fCurr + γ • d) ≤ Ψ fCurr` under exact line search. -/
theorem IsExactLineSearchStep.apply_le_self {Ψ : V → ℝ} {fCurr d : V} {γ : ℝ}
    (h : IsExactLineSearchStep Ψ fCurr d γ) : Ψ (fCurr + γ • d) ≤ Ψ fCurr := by
  simpa using h.apply_le (Set.left_mem_Icc.mpr zero_le_one)

/-- Full-step comparison `Ψ (fCurr + γ • d) ≤ Ψ (fCurr + d)` under exact line search. -/
theorem IsExactLineSearchStep.apply_le_end {Ψ : V → ℝ} {fCurr d : V} {γ : ℝ}
    (h : IsExactLineSearchStep Ψ fCurr d γ) : Ψ (fCurr + γ • d) ≤ Ψ (fCurr + d) := by
  simpa using h.apply_le (Set.right_mem_Icc.mpr zero_le_one)

/-- Equivalence between directional and convex-combination exact line search on `[0, 1]`. -/
theorem isExactLineSearchStep_fwStepDirection_iff (Ψ : V → ℝ) (fCurr sFW : V) (γ : ℝ) :
    IsExactLineSearchStep Ψ fCurr (fwStepDirection fCurr sFW) γ ↔
      γ ∈ Set.Icc (0 : ℝ) 1 ∧
        IsMinOn (fun t : ℝ ↦ Ψ ((1 - t) • fCurr + t • sFW)) (Set.Icc (0 : ℝ) 1) γ := by
  rw [isExactLineSearchStep_iff, show (fun t : ℝ ↦ Ψ (fCurr + t • fwStepDirection fCurr sFW)) =
    fun t : ℝ ↦ Ψ ((1 - t) • fCurr + t • sFW) from
    funext fun t ↦ congrArg Ψ (convexStep_eq_add_smul_fwStepDirection fCurr sFW t).symm]

/-- **Existence of an exact line-search step size** when `t ↦ Ψ (fCurr + t • d)` is continuous on
`[0, 1]`. -/
theorem exists_isExactLineSearchStep_of_continuousOn {Ψ : V → ℝ} {fCurr d : V}
    (hcont : ContinuousOn (fun t : ℝ ↦ Ψ (fCurr + t • d)) (Set.Icc (0 : ℝ) 1)) :
    ∃ γ : ℝ, IsExactLineSearchStep Ψ fCurr d γ := by
  obtain ⟨γ, hγ_mem, hγ_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  exact ⟨γ, hγ_mem, hγ_min⟩

end StepDirection

section TopologicalLineSearch
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V]

/-- **Existence of an exact line-search step on a convex domain** when `Ψ` is continuous on `C` and
`fCurr, fCurr + d ∈ C`. -/
theorem exists_isExactLineSearchStep_of_continuousOn_convex {C : Set V} (hC : Convex ℝ C)
    {Ψ : V → ℝ} (hΨ : ContinuousOn Ψ C) {fCurr d : V} (hfCurr : fCurr ∈ C)
    (hEnd : fCurr + d ∈ C) : ∃ γ : ℝ, IsExactLineSearchStep Ψ fCurr d γ := by
  have hseg_cont : Continuous (fun t : ℝ ↦ fCurr + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine exists_isExactLineSearchStep_of_continuousOn (hΨ.comp hseg_cont.continuousOn fun t ht ↦ ?_)
  rw [show fCurr + t • d = (1 - t) • fCurr + t • (fCurr + d) by
    rw [sub_smul, one_smul, smul_add]; abel]
  exact hC hfCurr hEnd (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end TopologicalLineSearch

/-! ### Running minimum Frank-Wolfe duality gap (`0`-indexed and `1`-indexed) -/

section MinFWGap

/-- Zero-indexed running minimum Frank-Wolfe gap $g^*_k = \min_{m \in \{0, \dots, k\}} g_m$. -/
noncomputable def minFWGapZero (gSeq : ℕ → ℝ) (k : ℕ) : ℝ := (Finset.Icc 0 k).inf' (by simp) gSeq
theorem minFWGapZero_def (gSeq : ℕ → ℝ) (k : ℕ) :
    minFWGapZero gSeq k = (Finset.Icc 0 k).inf' (by simp) gSeq := rfl
@[simp, grind =] theorem minFWGapZero_zero (gSeq : ℕ → ℝ) : minFWGapZero gSeq 0 = gSeq 0 := by
  simp [minFWGapZero_def]

/-- Every gap `gSeq m` for `m ∈ Finset.Icc 0 k` upper-bounds `minFWGapZero gSeq k`. -/
theorem minFWGapZero_le_of_mem {gSeq : ℕ → ℝ} {k m : ℕ} (hm : m ∈ Finset.Icc 0 k) :
    minFWGapZero gSeq k ≤ gSeq m := Finset.inf'_le gSeq hm

/-- At iteration `k`, `minFWGapZero gSeq k ≤ gSeq k`. -/
theorem minFWGapZero_le_self (gSeq : ℕ → ℝ) (k : ℕ) : minFWGapZero gSeq k ≤ gSeq k :=
  minFWGapZero_le_of_mem (Finset.mem_Icc.mpr ⟨Nat.zero_le k, le_rfl⟩)

/-- Lower-bound characterization of `minFWGapZero gSeq k`. -/
theorem le_minFWGapZero_iff {gSeq : ℕ → ℝ} {k : ℕ} {c : ℝ} :
    c ≤ minFWGapZero gSeq k ↔ ∀ m ∈ Finset.Icc 0 k, c ≤ gSeq m := by
  rw [minFWGapZero_def, Finset.le_inf'_iff]

/-- Nonnegativity of `minFWGapZero gSeq k` when all `gSeq m` (`0 ≤ m ≤ k`) are nonnegative. -/
theorem minFWGapZero_nonneg {gSeq : ℕ → ℝ} {k : ℕ} (hg : ∀ m ∈ Finset.Icc 0 k, 0 ≤ gSeq m) :
    0 ≤ minFWGapZero gSeq k := le_minFWGapZero_iff.mpr hg

/-- Antitonicity of `minFWGapZero gSeq` in `k`. -/
theorem minFWGapZero_anti (gSeq : ℕ → ℝ) : Antitone (minFWGapZero gSeq) := fun _ _ hkk' ↦
  le_minFWGapZero_iff.mpr fun _ hm ↦
    minFWGapZero_le_of_mem (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2.trans hkk'⟩)

/-- One-step recurrence `minFWGapZero gSeq (k + 1) = min (minFWGapZero gSeq k) (gSeq (k + 1))`. -/
theorem minFWGapZero_succ (gSeq : ℕ → ℝ) (k : ℕ) :
    minFWGapZero gSeq (k + 1) = min (minFWGapZero gSeq k) (gSeq (k + 1)) := by
  refine le_antisymm
    (le_min (minFWGapZero_anti gSeq (Nat.le_succ k)) (minFWGapZero_le_self gSeq (k + 1)))
    (le_minFWGapZero_iff.mpr fun m hm ↦ ?_)
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | hlt
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans
      (minFWGapZero_le_of_mem (Finset.mem_Icc.mpr ⟨Nat.zero_le m, Nat.lt_succ_iff.mp hlt⟩))

/-- Attainment of `minFWGapZero gSeq k` at some iterate `m ∈ Finset.Icc 0 k`. -/
theorem exists_mem_eq_minFWGapZero (gSeq : ℕ → ℝ) (k : ℕ) :
    ∃ m ∈ Finset.Icc 0 k, gSeq m = minFWGapZero gSeq k := by
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' (s := Finset.Icc 0 k)
    (Finset.nonempty_Icc.mpr (Nat.zero_le k)) gSeq
  exact ⟨m, hm, heq.symm⟩

/-- One-indexed running minimum Frank-Wolfe gap $g^*_k = \min_{m \in \{1, \dots, k\}} g_m$ for
`1 ≤ k`, defaulting to `gSeq 0` at `k = 0`. -/
noncomputable def minFWGapOne (gSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) gSeq else gSeq 0
theorem minFWGapOne_def (gSeq : ℕ → ℝ) (k : ℕ) :
    minFWGapOne gSeq k =
      if hk : 1 ≤ k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) gSeq else gSeq 0 := rfl
@[simp, grind =] theorem minFWGapOne_zero (gSeq : ℕ → ℝ) : minFWGapOne gSeq 0 = gSeq 0 := by
  simp [minFWGapOne_def]
@[simp, grind =] theorem minFWGapOne_one (gSeq : ℕ → ℝ) : minFWGapOne gSeq 1 = gSeq 1 := by
  simp [minFWGapOne_def]

/-- Every gap `gSeq m` for `m ∈ Finset.Icc 1 k` upper-bounds `minFWGapOne gSeq k`. -/
theorem minFWGapOne_le_of_mem {gSeq : ℕ → ℝ} {k m : ℕ} (hm : m ∈ Finset.Icc 1 k) :
    minFWGapOne gSeq k ≤ gSeq m := by
  have hk : 1 ≤ k := (Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hm).2
  simp only [minFWGapOne_def, hk, ↓reduceDIte]; exact Finset.inf'_le gSeq hm

/-- Lower-bound characterization of `minFWGapOne gSeq k` for `1 ≤ k`. -/
theorem le_minFWGapOne_iff {gSeq : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    c ≤ minFWGapOne gSeq k ↔ ∀ m ∈ Finset.Icc 1 k, c ≤ gSeq m := by
  simp only [minFWGapOne_def, hk, ↓reduceDIte, Finset.le_inf'_iff]

/-- Antitonicity of `minFWGapOne gSeq` for `1 ≤ k ≤ k'`. -/
theorem minFWGapOne_anti (gSeq : ℕ → ℝ) {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') :
    minFWGapOne gSeq k' ≤ minFWGapOne gSeq k :=
  (le_minFWGapOne_iff hk).mpr fun _ hm ↦ minFWGapOne_le_of_mem
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hkk'⟩)

/-- For every `k : ℕ`, `minFWGapZero gSeq k ≤ minFWGapOne gSeq k`. -/
theorem minFWGapZero_le_minFWGapOne (gSeq : ℕ → ℝ) (k : ℕ) :
    minFWGapZero gSeq k ≤ minFWGapOne gSeq k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (le_minFWGapOne_iff hk).mpr fun m hm ↦
      minFWGapZero_le_of_mem (Finset.mem_Icc.mpr ⟨Nat.zero_le m, (Finset.mem_Icc.mp hm).2⟩)

/-- Shift identity `minFWGapOne gSeq (k + 1) = minFWGapZero (fun m ↦ gSeq (m + 1)) k`. -/
theorem minFWGapOne_succ_eq_minFWGapZero_shift (gSeq : ℕ → ℝ) (k : ℕ) :
    minFWGapOne gSeq (k + 1) = minFWGapZero (fun m ↦ gSeq (m + 1)) k := by
  refine le_antisymm (le_minFWGapZero_iff.mpr fun m hm ↦ minFWGapOne_le_of_mem
    (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m),
      Nat.succ_le_succ (Finset.mem_Icc.mp hm).2⟩)) ((le_minFWGapOne_iff (Nat.succ_pos k)).mpr ?_)
  intro m hm
  obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  exact minFWGapZero_le_of_mem (gSeq := fun n ↦ gSeq (n + 1))
    (Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩)

end MinFWGap

/-! ### Smoothness bridge, Frank-Wolfe trajectories, and sublinear convergence bounds -/

section ConvergenceTheory
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Duality-gap evaluation for state-dependent inner-product differentials.** When `sFW ∈ C`
minimizes `y ↦ ⟪grad fCurr, y⟫_ℝ` on `C`, `TauCeti.frankWolfeGap` with differential field
`y ↦ (innerSL ℝ (grad y)).toLinearMap` at `fCurr` equals
`linearizationFWGap (grad fCurr) fCurr sFW`. -/
theorem frankWolfeGap_innerSL_eq_linearizationFWGap {C : Set V} (grad : V → V) {fCurr sFW : V}
    (hsFW : sFW ∈ C) (hmin : IsMinOn (fun y ↦ ⟪grad fCurr, y⟫_ℝ) C sFW) :
    TauCeti.frankWolfeGap C (fun y ↦ (innerSL ℝ (grad y)).toLinearMap) fCurr =
      linearizationFWGap (grad fCurr) fCurr sFW := by
  rw [linearizationFWGap_eq_frankWolfeGap hsFW hmin, TauCeti.frankWolfeGap_def,
    TauCeti.frankWolfeGap_def]

/-- **Quadratic smoothness upper bound on a convex set (`Descent Lemma`).** If `Ψ` has Fréchet
derivative `innerSL ℝ (grad x)` within `C` on `C` and `grad` is `L`-Lipschitz on `C` (`0 ≤ L`),
then `Ψ y ≤ Ψ x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ C`. -/
theorem quad_upper_bound_of_lipschitzOnWith_grad {C : Set V} (hC : Convex ℝ C) {Ψ : V → ℝ}
    {grad : V → V} {L : ℝ} (hL : 0 ≤ L)
    (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    Ψ y ≤ Ψ x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → V := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ hC.add_smul_sub_mem hx hy ht
  have hΨ_der : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Ψ ∘ γ) ⟪grad (γ t), y - x⟫_ℝ (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hγ_d : HasDerivWithinAt γ (y - x) (Set.Icc (0 : ℝ) 1) t :=
      (((hasDerivAt_id t).smul_const (y - x)).const_add x).congr_deriv (by simp)
        |>.hasDerivWithinAt
    exact ((hdf (γ t) (hγ_mem t ht)).comp_hasDerivWithinAt t hγ_d hγ_mem).congr_deriv (by simp)
  let B : ℝ → ℝ := fun t ↦ Ψ x + t * ⟪grad x, y - x⟫_ℝ + (L / 2 * ‖y - x‖ ^ 2) * (t * t)
  have hB_der : ∀ t : ℝ, HasDerivAt B (⟪grad x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪grad x, y - x⟫_ℝ) ⟪grad x, y - x⟫_ℝ t :=
      ((hasDerivAt_id' t).mul_const ⟪grad x, y - x⟫_ℝ).congr_deriv (by ring)
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2 * ‖y - x‖ ^ 2) * (s * s))
        (L * ‖y - x‖ ^ 2 * t) t :=
      (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul
        (L / 2 * ‖y - x‖ ^ 2)).congr_deriv (by ring)
    exact ((hasDerivAt_const t (Ψ x)).add hlin |>.add hquad).congr_deriv (by ring)
  have hΨ_Ici : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (Ψ ∘ γ) ⟪grad (γ t), y - x⟫_ℝ (Set.Ici t) t := fun t ht ↦
    (hΨ_der t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hle_B := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hΨ_der t ht).continuousWithinAt) hΨ_Ici (by simp [B, γ] : (Ψ ∘ γ) 0 ≤ B 0)
    (fun t _ ↦ (hB_der t).continuousAt.continuousWithinAt) (fun t _ ↦ (hB_der t).hasDerivWithinAt)
    (fun t ht ↦ by
      have hdist := hlip.dist_le_mul (γ t) (hγ_mem t ⟨ht.1, ht.2.le⟩) x hx
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL,
        show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_of_nonneg ht.1] at hdist
      have hcs := real_inner_le_norm (grad (γ t) - grad x) (y - x)
      rw [inner_sub_left] at hcs
      linarith [mul_le_mul_of_nonneg_right hdist (norm_nonneg (y - x)),
        show L * (t * ‖y - x‖) * ‖y - x‖ = L * ‖y - x‖ ^ 2 * t by ring])
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [B, γ, sq] using hle_B

/-- **Jaggi curvature bound from Lipschitz gradient on a bounded convex set.** -/
theorem hasJaggiCurvatureOn_of_lipschitzOnWith_grad {C : Set V} (hC : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) {Ψ : V → ℝ} {grad : V → V} {L : ℝ} (hL : 0 ≤ L)
    (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C) :
    TauCeti.HasJaggiCurvatureOn C (L * Metric.diam C ^ 2) Ψ
      (fun x ↦ (innerSL ℝ (grad x)).toLinearMap) :=
  TauCeti.hasJaggiCurvatureOn_of_isBounded_quad_upper_bound hC hbdd hL
    fun _ hx _ hy ↦ quad_upper_bound_of_lipschitzOnWith_grad hC hL hdf hlip hx hy

private lemma convexOn_supp_inner {C : Set V} {Ψ : V → ℝ} (hconv : ConvexOn ℝ C Ψ) {grad : V → V}
    (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x) {x y : V} (hx : x ∈ C)
    (hy : y ∈ C) : Ψ x + ⟪grad x, y - x⟫_ℝ ≤ Ψ y := by
  have hloc : IsLocalMinOn (fun z ↦ Ψ z - Ψ z) C x :=
    IsMinOn.isLocalMinOn (isMinOn_iff.mpr fun _ _ ↦ by simp)
  simpa using hconv.add_le_of_isLocalMinOn_sub hx (hdf x hx) hloc y hy

/-- **Exact-line-search Frank-Wolfe trajectory** on `C`. -/
def IsExactLineSearchFWSeqOn (C : Set V) (Ψ : V → ℝ) (grad : V → V) (f s : ℕ → V)
    (γ : ℕ → ℝ) : Prop :=
  (∀ k, f k ∈ C) ∧ ∀ k, s k ∈ C ∧ IsMinOn (fun y ↦ ⟪grad (f k), y⟫_ℝ) C (s k) ∧
    IsExactLineSearchStep Ψ (f k) (fwStepDirection (f k) (s k)) (γ k) ∧
    f (k + 1) = f k + γ k • fwStepDirection (f k) (s k)
theorem isExactLineSearchFWSeqOn_def (C : Set V) (Ψ : V → ℝ) (grad : V → V) (f s : ℕ → V)
    (γ : ℕ → ℝ) : IsExactLineSearchFWSeqOn C Ψ grad f s γ =
      ((∀ k, f k ∈ C) ∧ ∀ k, s k ∈ C ∧ IsMinOn (fun y ↦ ⟪grad (f k), y⟫_ℝ) C (s k) ∧
        IsExactLineSearchStep Ψ (f k) (fwStepDirection (f k) (s k)) (γ k) ∧
        f (k + 1) = f k + γ k • fwStepDirection (f k) (s k)) := rfl
@[simp, grind =] theorem isExactLineSearchFWSeqOn_iff {C : Set V} {Ψ : V → ℝ} {grad : V → V}
    {f s : ℕ → V} {γ : ℕ → ℝ} : IsExactLineSearchFWSeqOn C Ψ grad f s γ ↔
      (∀ k, f k ∈ C) ∧ ∀ k, s k ∈ C ∧ IsMinOn (fun y ↦ ⟪grad (f k), y⟫_ℝ) C (s k) ∧
        IsExactLineSearchStep Ψ (f k) (fwStepDirection (f k) (s k)) (γ k) ∧
        f (k + 1) = f k + γ k • fwStepDirection (f k) (s k) := Iff.rfl

/-- Iterate feasibility `f k ∈ C` along an `IsExactLineSearchFWSeqOn` trajectory. -/
theorem IsExactLineSearchFWSeqOn.mem {C : Set V} {Ψ : V → ℝ} {grad : V → V} {f s : ℕ → V}
    {γ : ℕ → ℝ} (h : IsExactLineSearchFWSeqOn C Ψ grad f s γ) (k : ℕ) : f k ∈ C := h.1 k

/-- Objective values `k ↦ Ψ (f k)` are antitone along any `IsExactLineSearchFWSeqOn` trajectory. -/
theorem IsExactLineSearchFWSeqOn.antitone_obj {C : Set V} {Ψ : V → ℝ} {grad : V → V}
    {f s : ℕ → V} {γ : ℕ → ℝ} (h : IsExactLineSearchFWSeqOn C Ψ grad f s γ) :
    Antitone (fun k ↦ Ψ (f k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨-, -, hls, hnext⟩ := h.2 k; rw [hnext]; exact hls.apply_le_self

/-- Shifting an `IsExactLineSearchFWSeqOn` trajectory by `n` steps preserves it. -/
theorem IsExactLineSearchFWSeqOn.shift {C : Set V} {Ψ : V → ℝ} {grad : V → V}
    {f s : ℕ → V} {γ : ℕ → ℝ} (h : IsExactLineSearchFWSeqOn C Ψ grad f s γ) (n : ℕ) :
    IsExactLineSearchFWSeqOn C Ψ grad (fun k ↦ f (k + n)) (fun k ↦ s (k + n))
      (fun k ↦ γ (k + n)) :=
  ⟨fun k ↦ h.1 (k + n), fun k ↦ by
    obtain ⟨hs, hmin, hls, hnext⟩ := h.2 (k + n)
    exact ⟨hs, hmin, hls, by simpa [Nat.add_right_comm k 1 n] using hnext⟩⟩

/-- **Open-loop Frank-Wolfe trajectory** on `C` with step sizes `TauCeti.frankWolfeStepSize k`. -/
def IsOpenLoopFWSeqOn (C : Set V) (grad : V → V) (f s : ℕ → V) : Prop :=
  (∀ k, f k ∈ C) ∧ ∀ k, s k ∈ C ∧ IsMinOn (fun y ↦ ⟪grad (f k), y⟫_ℝ) C (s k) ∧
    f (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • f k + TauCeti.frankWolfeStepSize k • s k
theorem isOpenLoopFWSeqOn_def (C : Set V) (grad : V → V) (f s : ℕ → V) :
    IsOpenLoopFWSeqOn C grad f s =
      ((∀ k, f k ∈ C) ∧ ∀ k, s k ∈ C ∧ IsMinOn (fun y ↦ ⟪grad (f k), y⟫_ℝ) C (s k) ∧
        f (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • f k +
          TauCeti.frankWolfeStepSize k • s k) := rfl
@[simp, grind =] theorem isOpenLoopFWSeqOn_iff {C : Set V} {grad : V → V} {f s : ℕ → V} :
    IsOpenLoopFWSeqOn C grad f s ↔
      (∀ k, f k ∈ C) ∧ ∀ k, s k ∈ C ∧ IsMinOn (fun y ↦ ⟪grad (f k), y⟫_ℝ) C (s k) ∧
        f (k + 1) = (1 - TauCeti.frankWolfeStepSize k) • f k +
          TauCeti.frankWolfeStepSize k • s k := Iff.rfl

/-- Iterate feasibility `f k ∈ C` along an `IsOpenLoopFWSeqOn` trajectory. -/
theorem IsOpenLoopFWSeqOn.mem {C : Set V} {grad : V → V} {f s : ℕ → V}
    (h : IsOpenLoopFWSeqOn C grad f s) (k : ℕ) : f k ∈ C := h.1 k

/-- Every `IsOpenLoopFWSeqOn` trajectory is an exact (`δ = 0`) `TauCeti.IsFrankWolfeSeqOn`
trajectory for any curvature parameter `Ccurv`. -/
theorem IsOpenLoopFWSeqOn.isFrankWolfeSeqOn {C : Set V} {grad : V → V} {f s : ℕ → V}
    (h : IsOpenLoopFWSeqOn C grad f s) (Ccurv : ℝ) :
    TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun y ↦ (innerSL ℝ (grad y)).toLinearMap) f := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨h.1, fun k ↦ ?_⟩
  obtain ⟨hsC, hmin, hnext⟩ := h.2 k
  refine ⟨s k, hsC, hnext, fun z hz ↦ ?_⟩
  have hle : ⟪grad (f k), s k⟫_ℝ ≤ ⟪grad (f k), z⟫_ℝ := hmin hz
  change ⟪grad (f k), s k - f k⟫_ℝ ≤
    ⟪grad (f k), z - f k⟫_ℝ + 1 / 2 * TauCeti.frankWolfeStepSize k * 0 * Ccurv
  rw [inner_sub_right, inner_sub_right]; linarith

private lemma one_step_gap_quad_decrease {C : Set V} {Ψ : V → ℝ} {grad : V → V} {Ccurv : ℝ}
    {f s : ℕ → V} {γ : ℕ → ℝ}
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv Ψ (fun y ↦ (innerSL ℝ (grad y)).toLinearMap))
    (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ) (m : ℕ) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    η * linearizationFWGap (grad (f m)) (f m) (s m) - Ccurv / 2 * η ^ 2 ≤
      Ψ (f m) - Ψ (f (m + 1)) := by
  obtain ⟨hsC, -, hls, hnext⟩ := hseq.2 m
  have hstep_le : Ψ (f (m + 1)) ≤ Ψ (f m + η • (s m - f m)) := by
    rw [hnext]; simpa [fwStepDirection_def] using hls.apply_le hη
  have hjaggi := (TauCeti.hasJaggiCurvatureOn_iff.mp hcurv).2 (f m) (hseq.1 m) (s m) hsC η hη
  have hinner : ((innerSL ℝ (grad (f m))).toLinearMap) (s m - f m) =
      -linearizationFWGap (grad (f m)) (f m) (s m) := by
    change ⟪grad (f m), s m - f m⟫_ℝ = -linearizationFWGap (grad (f m)) (f m) (s m)
    rw [linearizationFWGap_def, inner_sub_right, inner_sub_right]; ring
  rw [hinner] at hjaggi; linarith

private lemma sum_range_telescope (u : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, (u m - u (m + 1)) = u 0 - u n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma minFWGapZero_le_of_jaggi {C : Set V} {Ψ : V → ℝ} {grad : V → V} {Ccurv : ℝ}
    {f s : ℕ → V} {γ : ℕ → ℝ} {fStar : V}
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv Ψ (fun y ↦ (innerSL ℝ (grad y)).toLinearMap))
    (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ)
    (hlow : Ψ fStar ≤ Ψ (f 0) ∧ ∀ n, Ψ fStar ≤ Ψ (f n)) (k : ℕ) :
    let gSeq := fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)
    let h0 := Ψ (f 0) - Ψ fStar
    (minFWGapZero gSeq k ≤ Ccurv →
      minFWGapZero gSeq k ≤ Real.sqrt (2 * h0 * Ccurv) / Real.sqrt ((k : ℝ) + 1)) ∧
    minFWGapZero gSeq k ≤ max (2 * h0) Ccurv / Real.sqrt ((k : ℝ) + 1) := by
  dsimp only
  set gSeq : ℕ → ℝ := fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)
  set h0 : ℝ := Ψ (f 0) - Ψ fStar
  set gMin : ℝ := minFWGapZero gSeq k
  have hCcurv : 0 ≤ Ccurv := hcurv.nonneg
  have hh0 : 0 ≤ h0 := sub_nonneg.mpr hlow.1
  have hgMin_nn : 0 ≤ gMin := minFWGapZero_nonneg fun m _ ↦
    linearizationFWGap_nonneg (hseq.1 m) (hseq.2 m).2.1
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  have hsum_bound : ∀ η ∈ Set.Icc (0 : ℝ) 1,
      ((k : ℝ) + 1) * (η * gMin - Ccurv / 2 * η ^ 2) ≤ h0 := fun η hη ↦ by
    have hle_each : ∀ m ∈ Finset.range (k + 1),
        η * gMin - Ccurv / 2 * η ^ 2 ≤ Ψ (f m) - Ψ (f (m + 1)) := fun m hm ↦ by
      have hm_icc := Finset.mem_Icc.mpr ⟨Nat.zero_le m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩
      have hmul := mul_le_mul_of_nonneg_left (minFWGapZero_le_of_mem (gSeq := gSeq) hm_icc) hη.1
      linarith [one_step_gap_quad_decrease hcurv hseq m hη]
    have hsum := Finset.sum_le_sum hle_each
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      sum_range_telescope (fun m ↦ Ψ (f m)) (k + 1)] at hsum
    linarith [hlow.2 (k + 1)]
  have hcase_le : gMin ≤ Ccurv →
      gMin ≤ Real.sqrt (2 * h0 * Ccurv) / Real.sqrt ((k : ℝ) + 1) := fun hleC ↦ by
    rcases eq_or_lt_of_le hCcurv with rfl | hCpos
    · simp [le_antisymm hleC hgMin_nn]
    · have hb := hsum_bound (gMin / Ccurv)
        ⟨div_nonneg hgMin_nn hCpos.le, (div_le_one hCpos).mpr hleC⟩
      have halg : (gMin / Ccurv) * gMin - Ccurv / 2 * (gMin / Ccurv) ^ 2 =
          gMin ^ 2 / (2 * Ccurv) := by field_simp [hCpos.ne']; ring
      rw [halg] at hb
      have hsq : gMin ^ 2 ≤ (2 * h0 * Ccurv) / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk1_pos]
        have hmul := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 * Ccurv)
        linarith [show ((k : ℝ) + 1) * (gMin ^ 2 / (2 * Ccurv)) * (2 * Ccurv) =
          gMin ^ 2 * ((k : ℝ) + 1) by field_simp [hCpos.ne']]
      have hsqrt_le := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hgMin_nn, Real.sqrt_div (by positivity)] at hsqrt_le
  refine ⟨hcase_le, ?_⟩
  set M : ℝ := max (2 * h0) Ccurv
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  rcases le_or_gt gMin Ccurv with hleC | hgtC
  · refine (hcase_le hleC).trans (div_le_div_of_nonneg_right ?_ hsqrt_pos.le)
    calc Real.sqrt (2 * h0 * Ccurv)
        ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by
          nlinarith [le_max_left (2 * h0) Ccurv, le_max_right (2 * h0) Ccurv])
      _ = M := Real.sqrt_sq hM_nn
  · have hb := hsum_bound 1 ⟨zero_le_one, le_rfl⟩
    have hprod : ((k : ℝ) + 1) * (gMin / 2) ≤ h0 :=
      (mul_le_mul_of_nonneg_left (by linarith : gMin / 2 ≤ 1 * gMin - Ccurv / 2 * 1 ^ 2)
        hk1_pos.le).trans hb
    have hg_div : gMin ≤ (2 * h0) / ((k : ℝ) + 1) := (le_div_iff₀ hk1_pos).mpr (by linarith)
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hsqrt_le_self : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have hge1 : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
      nlinarith [Real.mul_self_sqrt hk1_pos.le]
    exact hg_div.trans ((div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_self).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le))

/-- **Sublinear `O(1 / \sqrt{k + 1})` minimum Frank-Wolfe gap rate under a quadratic smoothness
bound.** Holds without requiring convexity of `Ψ`. -/
theorem minFWGapZero_le_of_quad_upper_bound {C : Set V} (hC : Convex ℝ C) {Ψ : V → ℝ}
    {grad : V → V} {L D : ℝ} (hL : 0 ≤ L) (hdiam : ∀ x ∈ C, ∀ y ∈ C, ‖y - x‖ ≤ D)
    (hquad : ∀ x ∈ C, ∀ y ∈ C, Ψ y ≤ Ψ x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    {f s : ℕ → V} {γ : ℕ → ℝ} (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ)
    {fStar : V} (hmin : ∀ x ∈ C, Ψ fStar ≤ Ψ x) (k : ℕ) :
    minFWGapZero (fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)) k ≤
      max (2 * (Ψ (f 0) - Ψ fStar)) (L * D ^ 2) / Real.sqrt ((k : ℝ) + 1) := by
  have hcurv := TauCeti.hasJaggiCurvatureOn_of_quad_upper_bound
    (df := fun x ↦ (innerSL ℝ (grad x)).toLinearMap) hC hL hdiam hquad
  exact (minFWGapZero_le_of_jaggi hcurv hseq ⟨hmin _ (hseq.1 0), fun n ↦ hmin _ (hseq.1 n)⟩ k).2

/-- **Sublinear `O(1 / \sqrt{k + 1})` minimum Frank-Wolfe gap rate on a bounded convex set with
Lipschitz gradient.** -/
theorem minFWGapZero_le_of_lipschitzOnWith_grad {C : Set V} (hC : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) {Ψ : V → ℝ} {grad : V → V} {L : ℝ} (hL : 0 ≤ L)
    (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C)
    {f s : ℕ → V} {γ : ℕ → ℝ} (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ)
    {fStar : V} (hmin : IsMinOn Ψ C fStar) (k : ℕ) :
    let df := fun y ↦ (innerSL ℝ (grad y)).toLinearMap
    minFWGapZero (fun m ↦ TauCeti.frankWolfeGap C df (f m)) k =
      minFWGapZero (fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)) k ∧
    minFWGapZero (fun m ↦ TauCeti.frankWolfeGap C df (f m)) k ≤
      max (2 * (Ψ (f 0) - Ψ fStar)) (L * Metric.diam C ^ 2) / Real.sqrt ((k : ℝ) + 1) := by
  dsimp only
  have hcurv := hasJaggiCurvatureOn_of_lipschitzOnWith_grad hC hbdd hL hdf hlip
  have hfun_eq : (fun m ↦
      TauCeti.frankWolfeGap C (fun y ↦ (innerSL ℝ (grad y)).toLinearMap) (f m)) =
      fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m) :=
    funext fun m ↦ frankWolfeGap_innerSL_eq_linearizationFWGap grad (hseq.2 m).1 (hseq.2 m).2.1
  rw [hfun_eq]
  exact ⟨rfl, (minFWGapZero_le_of_jaggi hcurv hseq
    ⟨hmin (hseq.1 0), fun n ↦ hmin (hseq.1 n)⟩ k).2⟩

/-- **One-indexed `O(1 / \sqrt{k})` minimum Frank-Wolfe gap rate (`1 ≤ k`).** -/
theorem minFWGapOne_le_of_lipschitzOnWith_grad {C : Set V} (hC : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) {Ψ : V → ℝ} {grad : V → V} {L : ℝ} (hL : 0 ≤ L)
    (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C)
    {f s : ℕ → V} {γ : ℕ → ℝ} (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ)
    {fStar : V} (hmin : IsMinOn Ψ C fStar) {k : ℕ} (hk : 1 ≤ k) :
    minFWGapOne (fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)) k ≤
      max (2 * (Ψ (f 0) - Ψ fStar)) (L * Metric.diam C ^ 2) / Real.sqrt (k : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [minFWGapOne_succ_eq_minFWGapZero_shift]
  obtain ⟨h1, h2⟩ := minFWGapZero_le_of_lipschitzOnWith_grad hC hbdd hL hdf hlip (hseq.shift 1)
    hmin j
  rw [h1, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at h2
  exact h2.trans (div_le_div_of_nonneg_right
    (max_le_max_right _ (by linarith [hseq.antitone_obj (Nat.zero_le 1)])) (Real.sqrt_nonneg _))

private lemma one_step_primal_jaggi_exactLineSearch {C : Set V} {Ψ : V → ℝ} {grad : V → V}
    {Ccurv : ℝ} {f s : ℕ → V} {γ : ℕ → ℝ}
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv Ψ (fun y ↦ (innerSL ℝ (grad y)).toLinearMap))
    (hsupp : ∀ x ∈ C, ∀ y ∈ C, Ψ x + ⟪grad x, y - x⟫_ℝ ≤ Ψ y)
    (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ) {z : V} (hz : z ∈ C) (m : ℕ) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    Ψ (f (m + 1)) - Ψ z ≤ (1 - η) * (Ψ (f m) - Ψ z) + Ccurv / 2 * η ^ 2 := by
  have hdec := one_step_gap_quad_decrease hcurv hseq m hη
  have hmin_z : ⟪grad (f m), s m⟫_ℝ ≤ ⟪grad (f m), z⟫_ℝ := (hseq.2 m).2.1 hz
  have hconv_z := hsupp (f m) (hseq.1 m) z hz
  have hgap_ge : Ψ (f m) - Ψ z ≤ linearizationFWGap (grad (f m)) (f m) (s m) := by
    rw [linearizationFWGap_def, inner_sub_right]; rw [inner_sub_right] at hconv_z; linarith
  linarith [mul_le_mul_of_nonneg_left hgap_ge hη.1]

/-- **One-indexed geometric-mean / curvature Frank-Wolfe gap bound under convexity (`1 ≤ k`).** -/
theorem minFWGapOne_le_geom_mean_of_convex_lipschitzOnWith_grad {C : Set V} (hC : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) {Ψ : V → ℝ} (hconv : ConvexOn ℝ C Ψ) {grad : V → V}
    {L : ℝ} (hL : 0 ≤ L) (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C)
    {f s : ℕ → V} {γ : ℕ → ℝ} (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ)
    {fStar : V} (hfStar : fStar ∈ C) (hmin : IsMinOn Ψ C fStar) {k : ℕ} (hk : 1 ≤ k) :
    minFWGapOne (fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)) k ≤
      min (L * Metric.diam C ^ 2)
        (Real.sqrt (2 * (Ψ (f 0) - Ψ fStar) * (L * Metric.diam C ^ 2))) /
        Real.sqrt (k : ℝ) := by
  have hsupp : ∀ x ∈ C, ∀ y ∈ C, Ψ x + ⟪grad x, y - x⟫_ℝ ≤ Ψ y :=
    fun _ hx _ hy ↦ convexOn_supp_inner hconv hdf hx hy
  have hcurv := hasJaggiCurvatureOn_of_lipschitzOnWith_grad hC hbdd hL hdf hlip
  set Ccurv : ℝ := L * Metric.diam C ^ 2
  have hCcurv_nn : 0 ≤ Ccurv := hcurv.nonneg
  have hf1_sub : Ψ (f 1) - Ψ fStar ≤ Ccurv / 2 := by
    linarith [one_step_primal_jaggi_exactLineSearch hcurv hsupp hseq hfStar 0 ⟨zero_le_one, le_rfl⟩]
  have hf1_le_f0 : Ψ (f 1) - Ψ fStar ≤ Ψ (f 0) - Ψ fStar := by
    linarith [hseq.antitone_obj (Nat.zero_le 1)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [minFWGapOne_succ_eq_minFWGapZero_shift]
  have hshift_jaggi := minFWGapZero_le_of_jaggi hcurv (hseq.shift 1)
    ⟨hmin (hseq.1 1), fun n ↦ hmin (hseq.1 (n + 1))⟩ j
  have hgMin_le_C : minFWGapZero
      (fun m ↦ linearizationFWGap (grad (f (m + 1))) (f (m + 1)) (s (m + 1))) j ≤ Ccurv := by
    by_contra hgt; push Not at hgt
    have hg1_gt : Ccurv < linearizationFWGap (grad (f 1)) (f 1) (s 1) :=
      hgt.trans_le (minFWGapZero_le_of_mem
        (gSeq := fun m ↦ linearizationFWGap (grad (f (m + 1))) (f (m + 1)) (s (m + 1)))
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩))
    have hdec1 := one_step_gap_quad_decrease hcurv hseq 1 ⟨zero_le_one, le_rfl⟩
    norm_num at hdec1
    have hf2_low : Ψ fStar ≤ Ψ (f 2) := hmin (hseq.1 2)
    linarith
  have hgeom1 := hshift_jaggi.1 hgMin_le_C
  rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hgeom1
  refine hgeom1.trans (div_le_div_of_nonneg_right (le_min ?_ ?_) (Real.sqrt_nonneg _))
  · calc Real.sqrt (2 * (Ψ (f (0 + 1)) - Ψ fStar) * Ccurv)
        ≤ Real.sqrt (Ccurv ^ 2) := Real.sqrt_le_sqrt (by simp only [zero_add]; nlinarith)
      _ = Ccurv := Real.sqrt_sq hCcurv_nn
  · exact Real.sqrt_le_sqrt (by simp only [zero_add]; nlinarith)

/-- **Jaggi `O(1 / k)` primal suboptimality rate for exact-line-search Frank-Wolfe.** -/
theorem primal_sub_le_of_isExactLineSearchFWSeqOn_jaggi {C : Set V} {Ψ : V → ℝ} {grad : V → V}
    {Ccurv : ℝ} {f s : ℕ → V} {γ : ℕ → ℝ}
    (hcurv : TauCeti.HasJaggiCurvatureOn C Ccurv Ψ (fun y ↦ (innerSL ℝ (grad y)).toLinearMap))
    (hsupp : ∀ x ∈ C, ∀ y ∈ C, Ψ x + ⟪grad x, y - x⟫_ℝ ≤ Ψ y)
    (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ) {z : V} (hz : z ∈ C) {k : ℕ} (hk : 1 ≤ k) :
    Ψ (f k) - Ψ z ≤ 2 * Ccurv / ((k : ℝ) + 2) ∧ Ψ (f k) - Ψ z ≤ 2 * Ccurv / ((k : ℝ) + 1) := by
  have hC_nn : 0 ≤ Ccurv := hcurv.nonneg
  have htight : Ψ (f k) - Ψ z ≤ 2 * Ccurv / ((k : ℝ) + 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      have h0 := one_step_primal_jaggi_exactLineSearch hcurv hsupp hseq hz 0 ⟨zero_le_one, le_rfl⟩
      norm_num at h0 ⊢; linarith
    | succ m ihm =>
      have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
      set d : ℝ := (m + 1 : ℕ) + 2
      have hd_pos : 0 < d := by positivity
      have hη_mem := TauCeti.frankWolfeStepSize_mem_Icc (m + 1)
      have hstep := one_step_primal_jaggi_exactLineSearch hcurv hsupp hseq hz (m + 1) hη_mem
      have hη_eq : TauCeti.frankWolfeStepSize (m + 1) = 2 / d :=
        TauCeti.frankWolfeStepSize_def (m + 1)
      have hm_step := mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hη_mem.2)
      have hcomb : Ψ (f (m + 1 + 1)) - Ψ z ≤ 2 * Ccurv * (d - 1) / d ^ 2 := by
        rw [hη_eq] at hstep hm_step
        linarith [show (1 - 2 / d) * (2 * Ccurv / d) + Ccurv / 2 * (2 / d) ^ 2 =
          2 * Ccurv * (d - 1) / d ^ 2 by field_simp; ring]
      refine hcomb.trans ?_
      rw [show ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 by simp only [d]; push_cast; ring,
        div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
      nlinarith [show (d - 1) * (d + 1) ≤ d ^ 2 by nlinarith]
  exact ⟨htight, htight.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))⟩

/-- **Primal `O(1 / (k + 1))` convergence bound for exact-line-search Frank-Wolfe on a bounded
convex set with Lipschitz gradient (`1 ≤ k`).** -/
theorem primal_sub_le_of_lipschitzOnWith_grad_exactLineSearch {C : Set V} (hC : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) {Ψ : V → ℝ} (hconv : ConvexOn ℝ C Ψ) {grad : V → V}
    {L : ℝ} (hL : 0 ≤ L) (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C)
    {f s : ℕ → V} {γ : ℕ → ℝ} (hseq : IsExactLineSearchFWSeqOn C Ψ grad f s γ)
    {fStar : V} (hfStar : fStar ∈ C) {k : ℕ} (hk : 1 ≤ k) :
    Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 2) ∧
      Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 1) := by
  simpa [mul_assoc] using primal_sub_le_of_isExactLineSearchFWSeqOn_jaggi
    (hasJaggiCurvatureOn_of_lipschitzOnWith_grad hC hbdd hL hdf hlip)
    (fun _ hx _ hy ↦ convexOn_supp_inner hconv hdf hx hy) hseq hfStar hk

/-- **Primal `O(1 / (k + 1))` convergence bound for open-loop Frank-Wolfe (`2 / (k + 2)`) on a
bounded convex set with Lipschitz gradient (`1 ≤ k`).** -/
theorem primal_sub_le_of_lipschitzOnWith_grad_openLoop {C : Set V} (hC : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) {Ψ : V → ℝ} (hconv : ConvexOn ℝ C Ψ) {grad : V → V}
    {L : ℝ} (hL : 0 ≤ L) (hdf : ∀ x ∈ C, HasFDerivWithinAt Ψ (innerSL ℝ (grad x)) C x)
    (hlip : LipschitzOnWith (Real.toNNReal L) grad C)
    {f s : ℕ → V} (hseq : IsOpenLoopFWSeqOn C grad f s)
    {fStar : V} (hfStar : fStar ∈ C) {k : ℕ} (hk : 1 ≤ k) :
    Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 2) ∧
      Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 1) := by
  have hcurv := hasJaggiCurvatureOn_of_lipschitzOnWith_grad hC hbdd hL hdf hlip
  have htight : Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 2) := by
    simpa [mul_assoc] using TauCeti.sub_le_of_isFrankWolfeSeqOn le_rfl hcurv
      (fun _ hx _ hy ↦ convexOn_supp_inner hconv hdf hx hy)
      (hseq.isFrankWolfeSeqOn (L * Metric.diam C ^ 2)) hfStar hk
  exact ⟨htight, htight.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))⟩

end ConvergenceTheory

/-! ### Beckmann traffic assignment trajectories and convergence on `edgeFlowPolytope` -/

section BeckmannFrankWolfe
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- **Existence of an Algorithm 1 exact-line-search Frank-Wolfe trajectory on `edgeFlowPolytope`.**
Initialized at a free-flow shortest-path flow `f 0` (`t^0 = tBar`), each step `k` computes `s k` via
shortest simple paths under `bprTravelTime tBar fBar ρ μ (f k)` and updates `f (k + 1)` by exact
one-dimensional line search on `[0, 1]`. -/
theorem exists_beckmann_exactLineSearch_fw_trajectory {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hd : ∀ w ∈ originDestPairs O D, 0 ≤ d w ∧ Nonempty (TauCeti.ArrowWalk Q w.1 w.2)) :
    ∃ (f s : ℕ → EuclideanSpace ℝ (RoadEdge Q)) (γ : ℕ → ℝ),
      IsMinOn (fun y ↦ ⟪(WithLp.equiv 2 (RoadEdge Q → ℝ)).symm tBar, y⟫_ℝ)
        (edgeFlowPolytope Q O D d) (f 0) ∧
      (∀ k, ∃ xMin ∈ pathFlowPolytope Q O D d, s k = edgeFlowMap Q O D xMin) ∧
      (∀ k, f (k + 1) = (1 - γ k) • f k + γ k • s k) ∧
      IsExactLineSearchFWSeqOn (edgeFlowPolytope Q O D d)
        (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ) f s γ := by
  classical
  let C := edgeFlowPolytope Q O D d
  have hsub := edgeFlowPolytope_subset_nonnegOrthant (Q := Q) O D d
  have hconvC := convex_edgeFlowPolytope (Q := Q) O D d
  have hcontΨ := (continuousOn_beckmannPotential (tBar := tBar) (ρ := ρ) hfBar hμ).mono hsub
  obtain ⟨x0, -, hf0_mem, hf0_min, -⟩ := exists_shortestPath_isMinOn_edgeFlowPolytope
    (Q := Q) (d := d) (t := (WithLp.equiv 2 (RoadEdge Q → ℝ)).symm tBar) htBar hd
  have hstep_ex : ∀ fCurr ∈ C,
      ∃ (xMin : ODPathIndex Q O D → ℝ) (γCurr : ℝ),
        xMin ∈ pathFlowPolytope Q O D d ∧ edgeFlowMap Q O D xMin ∈ C ∧
        IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ fCurr, y⟫_ℝ) C (edgeFlowMap Q O D xMin) ∧
        IsExactLineSearchStep (beckmannPotential tBar fBar ρ μ) fCurr
          (fwStepDirection fCurr (edgeFlowMap Q O D xMin)) γCurr := fun fCurr hfCurr ↦ by
    obtain ⟨xMin, hxMin, hsMem, hminInner, -⟩ :=
      exists_shortestPath_isMinOn_fwLinearApprox_beckmann μ htBar hfBar hρ hd (hsub hfCurr)
    have hEnd : fCurr + fwStepDirection fCurr (edgeFlowMap Q O D xMin) ∈ C := by
      rwa [fwStepDirection_def, add_sub_cancel]
    obtain ⟨γCurr, hγCurr⟩ :=
      exists_isExactLineSearchStep_of_continuousOn_convex hconvC hcontΨ hfCurr hEnd
    exact ⟨xMin, γCurr, hxMin, hsMem, hminInner, hγCurr⟩
  choose xStep γStep hxStep hsStep_mem hsStep_min hγStep using hstep_ex
  let state : ℕ → {fCurr : EuclideanSpace ℝ (RoadEdge Q) // fCurr ∈ C} := fun k ↦
    Nat.recOn k ⟨edgeFlowMap Q O D x0, hf0_mem⟩ fun _ st ↦
      ⟨st.1 + γStep st.1 st.2 • fwStepDirection st.1 (edgeFlowMap Q O D (xStep st.1 st.2)),
        add_smul_fwStepDirection_mem hconvC st.2 (hsStep_mem st.1 st.2)
          (hγStep st.1 st.2).mem_Icc⟩
  exact ⟨fun k ↦ (state k).1, fun k ↦ edgeFlowMap Q O D (xStep (state k).1 (state k).2),
    fun k ↦ γStep (state k).1 (state k).2, hf0_min,
    fun k ↦ ⟨xStep (state k).1 (state k).2, hxStep (state k).1 (state k).2, rfl⟩,
    fun _ ↦ (convexStep_eq_add_smul_fwStepDirection _ _ _).symm,
    fun k ↦ (state k).2, fun _ ↦ ⟨hsStep_mem _ _, hsStep_min _ _, hγStep _ _, rfl⟩⟩

/-- **Existence of an Algorithm 1 open-loop (`2 / (k + 2)`) Frank-Wolfe trajectory on
`edgeFlowPolytope`.** -/
theorem exists_beckmann_openLoop_fw_trajectory {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (μ : ℝ)
    (hd : ∀ w ∈ originDestPairs O D, 0 ≤ d w ∧ Nonempty (TauCeti.ArrowWalk Q w.1 w.2)) :
    ∃ (f s : ℕ → EuclideanSpace ℝ (RoadEdge Q)),
      IsMinOn (fun y ↦ ⟪(WithLp.equiv 2 (RoadEdge Q → ℝ)).symm tBar, y⟫_ℝ)
        (edgeFlowPolytope Q O D d) (f 0) ∧
      (∀ k, ∃ xMin ∈ pathFlowPolytope Q O D d, s k = edgeFlowMap Q O D xMin) ∧
      IsOpenLoopFWSeqOn (edgeFlowPolytope Q O D d) (bprTravelTime tBar fBar ρ μ) f s := by
  classical
  let C := edgeFlowPolytope Q O D d
  have hsub := edgeFlowPolytope_subset_nonnegOrthant (Q := Q) O D d
  have hconvC := convex_edgeFlowPolytope (Q := Q) O D d
  obtain ⟨x0, -, hf0_mem, hf0_min, -⟩ := exists_shortestPath_isMinOn_edgeFlowPolytope
    (Q := Q) (d := d) (t := (WithLp.equiv 2 (RoadEdge Q → ℝ)).symm tBar) htBar hd
  have hstep_ex : ∀ fCurr ∈ C,
      ∃ xMin ∈ pathFlowPolytope Q O D d, edgeFlowMap Q O D xMin ∈ C ∧
        IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ fCurr, y⟫_ℝ) C
          (edgeFlowMap Q O D xMin) := fun fCurr hfCurr ↦ by
    obtain ⟨xMin, hxMin, hsMem, hminInner, -⟩ :=
      exists_shortestPath_isMinOn_fwLinearApprox_beckmann μ htBar hfBar hρ hd (hsub hfCurr)
    exact ⟨xMin, hxMin, hsMem, hminInner⟩
  choose xStep hxStep hsStep_mem hsStep_min using hstep_ex
  let state : ℕ → {fCurr : EuclideanSpace ℝ (RoadEdge Q) // fCurr ∈ C} := fun k ↦
    Nat.recOn k ⟨edgeFlowMap Q O D x0, hf0_mem⟩ fun n st ↦
      ⟨(1 - TauCeti.frankWolfeStepSize n) • st.1 +
          TauCeti.frankWolfeStepSize n • edgeFlowMap Q O D (xStep st.1 st.2),
        hconvC st.2 (hsStep_mem st.1 st.2)
          (sub_nonneg.mpr (TauCeti.frankWolfeStepSize_le_one n))
          (TauCeti.frankWolfeStepSize_nonneg n) (sub_add_cancel 1 _)⟩
  exact ⟨fun k ↦ (state k).1, fun k ↦ edgeFlowMap Q O D (xStep (state k).1 (state k).2), hf0_min,
    fun k ↦ ⟨xStep (state k).1 (state k).2, hxStep (state k).1 (state k).2, rfl⟩,
    fun k ↦ (state k).2, fun _ ↦ ⟨hsStep_mem _ _, hsStep_min _ _, rfl⟩⟩

/-- **Beckmann primal `O(1 / (k + 1))` and minimum FW gap `O(1 / \sqrt{k + 1})` convergence for
exact-line-search Frank-Wolfe on `edgeFlowPolytope` (`0 < μ ≤ 1`).** -/
theorem beckmann_exactLineSearch_convergence_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {f s : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {γ : ℕ → ℝ}
    (hseq : IsExactLineSearchFWSeqOn (edgeFlowPolytope Q O D d)
      (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ) f s γ)
    {fStar : EuclideanSpace ℝ (RoadEdge Q)} (hfStar : fStar ∈ edgeFlowPolytope Q O D d)
    (hmin : IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar) :
    let C := edgeFlowPolytope Q O D d
    let Ψ := beckmannPotential tBar fBar ρ μ
    let grad := bprTravelTime tBar fBar ρ μ
    ∃ L ≥ 0, LipschitzOnWith (Real.toNNReal L) grad C ∧
      (∀ k : ℕ, minFWGapZero (fun m ↦ linearizationFWGap (grad (f m)) (f m) (s m)) k ≤
        max (2 * (Ψ (f 0) - Ψ fStar)) (L * Metric.diam C ^ 2) / Real.sqrt ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 1)) := by
  dsimp only
  let C := edgeFlowPolytope Q O D d
  have hsub := edgeFlowPolytope_subset_nonnegOrthant (Q := Q) O D d
  have hconvC := convex_edgeFlowPolytope (Q := Q) O D d
  have hbddC := isBounded_edgeFlowPolytope (Q := Q) O D d
  have hconvΨ := (convexOn_beckmannPotential htBar hfBar hρ hμ).subset hsub hconvC
  have hdf : ∀ x ∈ C, HasFDerivWithinAt (beckmannPotential tBar fBar ρ μ)
      (innerSL ℝ (bprTravelTime tBar fBar ρ μ x)) C x :=
    fun _ hx ↦ (hasFDerivWithinAt_beckmannPotential hfBar hμ (hsub hx)).mono hsub
  obtain ⟨L, hL, hlip, -⟩ :=
    exists_lipschitz_quad_upper_bound_edgeFlowPolytope O D d htBar hfBar hρ hμ hμ1
  refine ⟨L, hL, hlip, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · have hgap := minFWGapZero_le_of_lipschitzOnWith_grad hconvC hbddC hL hdf hlip hseq hmin k
    exact hgap.1 ▸ hgap.2
  · exact (primal_sub_le_of_lipschitzOnWith_grad_exactLineSearch
      hconvC hbddC hconvΨ hL hdf hlip hseq hfStar hk).2

/-- **Beckmann primal `O(1 / (k + 1))` convergence for open-loop Frank-Wolfe (`2 / (k + 2)`) on
`edgeFlowPolytope` (`0 < μ ≤ 1`).** -/
theorem beckmann_openLoop_primal_convergence_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {f s : ℕ → EuclideanSpace ℝ (RoadEdge Q)}
    (hseq : IsOpenLoopFWSeqOn (edgeFlowPolytope Q O D d) (bprTravelTime tBar fBar ρ μ) f s)
    {fStar : EuclideanSpace ℝ (RoadEdge Q)} (hfStar : fStar ∈ edgeFlowPolytope Q O D d) :
    let C := edgeFlowPolytope Q O D d
    let Ψ := beckmannPotential tBar fBar ρ μ
    let grad := bprTravelTime tBar fBar ρ μ
    ∃ L ≥ 0, LipschitzOnWith (Real.toNNReal L) grad C ∧
      ∀ k : ℕ, 1 ≤ k → Ψ (f k) - Ψ fStar ≤ 2 * L * Metric.diam C ^ 2 / ((k : ℝ) + 1) := by
  dsimp only
  let C := edgeFlowPolytope Q O D d
  have hsub := edgeFlowPolytope_subset_nonnegOrthant (Q := Q) O D d
  have hconvC := convex_edgeFlowPolytope (Q := Q) O D d
  have hbddC := isBounded_edgeFlowPolytope (Q := Q) O D d
  have hconvΨ := (convexOn_beckmannPotential htBar hfBar hρ hμ).subset hsub hconvC
  have hdf : ∀ x ∈ C, HasFDerivWithinAt (beckmannPotential tBar fBar ρ μ)
      (innerSL ℝ (bprTravelTime tBar fBar ρ μ x)) C x :=
    fun _ hx ↦ (hasFDerivWithinAt_beckmannPotential hfBar hμ (hsub hx)).mono hsub
  obtain ⟨L, hL, hlip, -⟩ :=
    exists_lipschitz_quad_upper_bound_edgeFlowPolytope O D d htBar hfBar hρ hμ hμ1
  exact ⟨L, hL, hlip, fun k hk ↦ (primal_sub_le_of_lipschitzOnWith_grad_openLoop
    hconvC hbddC hconvΨ hL hdf hlip hseq hfStar hk).2⟩

end BeckmannFrankWolfe

/-! ### Parallel road-network infrastructure and statement-discrepancy counterexamples -/

section RoadNetworkWitnesses

private abbrev parallelHomFW (n : ℕ) (u v : Fin 2) : Type := {_i : Fin n // u = 0 ∧ v = 1}
private def pEdge (n : ℕ) (i : Fin n) : RoadEdge (parallelHomFW n) := ⟨0, 1, ⟨i, rfl, rfl⟩⟩

private def pEdgeEquiv (n : ℕ) : Fin n ≃ RoadEdge (parallelHomFW n) where
  toFun := pEdge n
  invFun e := e.2.2.1
  left_inv _ := rfl
  right_inv := fun ⟨u, v, ⟨_, hu, hv⟩⟩ ↦ by subst hu; subst hv; rfl

@[simp] private lemma pEdge_idx (n : ℕ) (i : Fin n) : (pEdge n i).2.2.1 = i := rfl
@[simp] private lemma pEdgeEquiv_apply (n : ℕ) (i : Fin n) : pEdgeEquiv n i = pEdge n i := rfl

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j :=
  fun j ↦ by fin_cases j; exacts [h0, h1]

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j : Fin 3, P j :=
  fun j ↦ by fin_cases j; exacts [h0, h1, h2]

private lemma sum_roadEdge_parallelHomFW {n : ℕ} (F : RoadEdge (parallelHomFW n) → ℝ) :
    ∑ e : RoadEdge (parallelHomFW n), F e = ∑ i : Fin n, F (pEdge n i) := by
  rw [← (pEdgeEquiv n).sum_comp]; simp

private lemma inner_parallelHomFW {n : ℕ}
    (u v : EuclideanSpace ℝ (RoadEdge (parallelHomFW n))) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u (pEdge n i) * v (pEdge n i) := by
  rw [PiLp.inner_apply, sum_roadEdge_parallelHomFW]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma ext_parallelHomFW {n : ℕ} {u v : EuclideanSpace ℝ (RoadEdge (parallelHomFW n))}
    (h : ∀ i : Fin n, u (pEdge n i) = v (pEdge n i)) : u = v := by
  ext ⟨a, b, ⟨i, ha, hb⟩⟩; subst ha; subst hb; exact h i

private lemma walkCost_one_parallelHomFW {n : ℕ} {u v : Fin 2}
    (w : TauCeti.ArrowWalk (parallelHomFW n) u v) (huv : u = 0 ∧ v = 1) :
    TauCeti.walkCost (fun _ _ _ ↦ (1 : ℝ)) w = 1 := by
  cases w with
  | nil => exact absurd (huv.1.symm.trans huv.2) (by decide)
  | cons w' a =>
    cases w' with
    | nil => simp
    | cons _ b => exact absurd (b.2.2.symm.trans a.2.1) (by decide)

private abbrev w0OD : {w // w ∈ originDestPairs ({0} : Finset (Fin 2)) {1}} :=
  ⟨(0, 1), mem_originDestPairs.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_singleton_self 1⟩⟩

private abbrev pSingleFW (n : ℕ) (i : Fin n) : TauCeti.SimplePath (parallelHomFW n) 0 1 :=
  TauCeti.SimplePath.single ⟨i, rfl, rfl⟩ (by decide)

private lemma sum_pEdge_eq_demand {n : ℕ} {dem : ℝ}
    {y : EuclideanSpace ℝ (RoadEdge (parallelHomFW n))}
    (hy : y ∈ edgeFlowPolytope (parallelHomFW n) {0} {1} (fun _ ↦ dem)) :
    ∑ i : Fin n, y (pEdge n i) = dem := by
  obtain ⟨x, hx, rfl⟩ := mem_edgeFlowPolytope.mp hy
  obtain ⟨hx_sum, -⟩ := mem_pathFlowPolytope.mp hx
  let ones : EuclideanSpace ℝ (RoadEdge (parallelHomFW n)) :=
    (WithLp.equiv 2 (RoadEdge (parallelHomFW n) → ℝ)).symm (fun _ ↦ 1)
  have hlhs : ∑ i : Fin n, edgeFlowMap (parallelHomFW n) {0} {1} x (pEdge n i) =
      ⟪ones, edgeFlowMap (parallelHomFW n) {0} {1} x⟫_ℝ := by rw [inner_parallelHomFW]; simp [ones]
  rw [hlhs, inner_edgeFlowMap_eq_sum_walkCost]
  have huniv_od : (Finset.univ : Finset {w // w ∈ originDestPairs ({0} : Finset (Fin 2)) {1}}) =
      {w0OD} := by
    ext ⟨⟨u, v⟩, hw⟩; rcases mem_originDestPairs.mp hw with ⟨hu, hv⟩
    have hu0 := Finset.mem_singleton.mp hu; have hv1 := Finset.mem_singleton.mp hv
    subst hu0; subst hv1; simp [w0OD]
  rw [huniv_od, Finset.sum_singleton, show edgeCostAssignment ones = fun _ _ _ ↦ (1 : ℝ) by
    ext; simp [ones]]
  have hwalk : ∑ p ∈ TauCeti.simplePathFinset (parallelHomFW n) w0OD.1.1 w0OD.1.2,
      x ⟨w0OD, p⟩ * TauCeti.walkCost (fun _ _ _ ↦ (1 : ℝ)) p.1 =
      ∑ p ∈ TauCeti.simplePathFinset (parallelHomFW n) w0OD.1.1 w0OD.1.2, x ⟨w0OD, p⟩ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [walkCost_one_parallelHomFW p.1 ⟨rfl, rfl⟩, mul_one]
  rw [hwalk, ← hx_sum w0OD]

private noncomputable def pureLinkFlow (n : ℕ) (dem : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (RoadEdge (parallelHomFW n)) := by
  classical
  exact edgeFlowMap (parallelHomFW n) {0} {1}
    (fun idx ↦ if idx = ⟨w0OD, pSingleFW n i⟩ then dem else 0)

private lemma pureLinkFlow_mem {n : ℕ} {dem : ℝ} (hdem : 0 ≤ dem) (i : Fin n) :
    pureLinkFlow n dem i ∈ edgeFlowPolytope (parallelHomFW n) {0} {1} (fun _ ↦ dem) := by
  classical
  refine mem_edgeFlowPolytope.mpr ⟨fun idx ↦ if idx = ⟨w0OD, pSingleFW n i⟩ then dem else 0,
    mem_pathFlowPolytope.mpr ⟨fun w ↦ ?_, fun _ ↦ by split_ifs <;> linarith⟩, rfl⟩
  have hw : w = w0OD := Subtype.ext (by
    rcases mem_originDestPairs.mp w.2 with ⟨h1, h2⟩
    exact Prod.ext (Finset.mem_singleton.mp h1) (Finset.mem_singleton.mp h2))
  subst hw; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
  rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset (parallelHomFW n) 0 1) (pSingleFW n i)]; simp

private lemma pureLinkFlow_apply (n : ℕ) (dem : ℝ) (i j : Fin n) :
    pureLinkFlow n dem i (pEdge n j) = if j = i then dem else 0 := by
  classical
  change edgeFlowMap (parallelHomFW n) {0} {1}
      (fun idx ↦ if idx = ⟨w0OD, pSingleFW n i⟩ then dem else 0) (pEdge n j) =
    if j = i then dem else 0
  rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w0OD, pSingleFW n i⟩
    (fun _ _ hne ↦ by simp [hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
  simp only [↓reduceIte]
  by_cases hji : j = i
  · subst hji; have hmem : pEdge n j ∈ (pSingleFW n j).1.arrows := by simp [pSingleFW, pEdge]
    rw [edgePathIncidence_of_mem hmem, one_mul, ite_eq_left rfl]
  · have hnot : pEdge n j ∉ (pSingleFW n i).1.arrows := by simp [pSingleFW, pEdge, hji]
    rw [edgePathIncidence_of_notMem hnot, zero_mul, ite_eq_right hji]

private lemma unique_isMinOn_parallelHomFW {n : ℕ} {dem : ℝ} (hdem : 0 ≤ dem)
    {t : EuclideanSpace ℝ (RoadEdge (parallelHomFW n))} {i0 : Fin n}
    (hlt : ∀ j : Fin n, j ≠ i0 → t (pEdge n i0) < t (pEdge n j))
    (y : EuclideanSpace ℝ (RoadEdge (parallelHomFW n))) :
    (y ∈ edgeFlowPolytope (parallelHomFW n) {0} {1} (fun _ ↦ dem) ∧
      IsMinOn (fun z ↦ ⟪t, z⟫_ℝ) (edgeFlowPolytope (parallelHomFW n) {0} {1} (fun _ ↦ dem)) y) ↔
      y = pureLinkFlow n dem i0 := by
  let C := edgeFlowPolytope (parallelHomFW n) {0} {1} (fun _ ↦ dem)
  have hp_mem : pureLinkFlow n dem i0 ∈ C := pureLinkFlow_mem hdem i0
  have hp_inner : ⟪t, pureLinkFlow n dem i0⟫_ℝ = t (pEdge n i0) * dem := by
    rw [inner_parallelHomFW]; simp only [pureLinkFlow_apply, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ i0]; simp
  have hdiff_eq : ∀ z ∈ C, ⟪t, z⟫_ℝ - ⟪t, pureLinkFlow n dem i0⟫_ℝ =
      ∑ j : Fin n, (t (pEdge n j) - t (pEdge n i0)) * z (pEdge n j) := fun z hz ↦ by
    rw [inner_parallelHomFW, hp_inner, ← sum_pEdge_eq_demand hz, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_nn : ∀ z ∈ C, ∀ j : Fin n,
      0 ≤ (t (pEdge n j) - t (pEdge n i0)) * z (pEdge n j) := fun z hz j ↦ by
    by_cases hj : j = i0
    · subst hj; simp
    · exact mul_nonneg (sub_nonneg.mpr (hlt j hj).le) (edgeFlowPolytope_nonneg hz (pEdge n j))
  have hp_min : IsMinOn (fun z ↦ ⟪t, z⟫_ℝ) C (pureLinkFlow n dem i0) := fun z hz ↦ by
    change ⟪t, pureLinkFlow n dem i0⟫_ℝ ≤ ⟪t, z⟫_ℝ
    linarith [hdiff_eq z hz, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hterm_nn z hz j]
  refine ⟨fun ⟨hy, hy_min⟩ ↦ ?_, fun h ↦ h ▸ ⟨hp_mem, hp_min⟩⟩
  have hmin_le : ⟪t, y⟫_ℝ ≤ ⟪t, pureLinkFlow n dem i0⟫_ℝ := hy_min hp_mem
  have hsum_zero : ∑ j : Fin n, (t (pEdge n j) - t (pEdge n i0)) * y (pEdge n j) = 0 :=
    le_antisymm (by linarith [hdiff_eq y hy]) (Finset.sum_nonneg fun j _ ↦ hterm_nn y hy j)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn y hy j).mp hsum_zero
  have hy_off : ∀ j : Fin n, j ≠ i0 → y (pEdge n j) = 0 := fun j hj ↦
    (mul_eq_zero.mp (hall_zero j (Finset.mem_univ j))).resolve_left (sub_pos.mpr (hlt j hj)).ne'
  have hy_i0 : y (pEdge n i0) = dem := by
    have hsum := sum_pEdge_eq_demand hy
    rwa [Finset.sum_eq_single i0 (fun j _ hj ↦ hy_off j hj)
      (fun h ↦ False.elim (h (Finset.mem_univ i0)))] at hsum
  refine ext_parallelHomFW fun j ↦ ?_
  rw [pureLinkFlow_apply]; split_ifs with hj
  · subst hj; exact hy_i0
  · exact hy_off j hj

/-- **Concrete two-link BPR road-network witness for the Algorithm 1 open-loop `k = 0` step-size
discrepancy.** On a two-link parallel network (`μ = 1/4`, `ρ = 1`, `tBar = (1, 2)`, `fBar = (1, 1)`,
demand `2`), `f0 = (2, 0)` is the unique free-flow shortest-path initialization, `s0 = (0, 2)` is
the unique FW LP solution at `f0`, and `γ_0 = 2 / (0 + 1) = 2` sends `f1Alg1 = (-2, 4)` outside
both `nonnegOrthant` and `edgeFlowPolytope`, whereas `TauCeti.frankWolfeStepSize 0 = 1` stays in
`edgeFlowPolytope`. -/
theorem alg1_open_loop_step_zero_leaves_polytope_witness :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v))
      (O D : Finset (Fin 2)) (d : Fin 2 × Fin 2 → ℝ)
      (tBar fBar : RoadEdge Q → ℝ) (ρ μ : ℝ)
      (f0 s0 : EuclideanSpace ℝ (RoadEdge Q)),
      ρ = 1 ∧ μ = 1 / 4 ∧
      (∀ e, 0 < tBar e) ∧ (∀ e, 0 < fBar e) ∧
      (∀ y, (y ∈ edgeFlowPolytope Q O D d ∧
          IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar ρ μ 0, z⟫_ℝ)
            (edgeFlowPolytope Q O D d) y) ↔ y = f0) ∧
      (∀ y, (y ∈ edgeFlowPolytope Q O D d ∧
          IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar ρ μ f0, z⟫_ℝ)
            (edgeFlowPolytope Q O D d) y) ↔ y = s0) ∧
      (let γAlg1 : ℝ := 2 / ((0 : ℕ) + 1)
       let f1Alg1 := (1 - γAlg1) • f0 + γAlg1 • s0
       f1Alg1 ∉ nonnegOrthant (RoadEdge Q) ∧ f1Alg1 ∉ edgeFlowPolytope Q O D d) ∧
      ((1 - TauCeti.frankWolfeStepSize 0) • f0 + TauCeti.frankWolfeStepSize 0 • s0 ∈
        edgeFlowPolytope Q O D d) := by
  let tBar : RoadEdge (parallelHomFW 2) → ℝ := fun e ↦ if e.2.2.1 = 0 then 1 else 2
  let fBar : RoadEdge (parallelHomFW 2) → ℝ := fun _ ↦ 1
  have htBar : ∀ e, 0 < tBar e := fun e ↦ by dsimp [tBar]; split_ifs <;> norm_num
  let f0 := pureLinkFlow 2 2 0
  let s0 := pureLinkFlow 2 2 1
  have hf0_uniq : ∀ y, (y ∈ edgeFlowPolytope (parallelHomFW 2) {0} {1} (fun _ ↦ 2) ∧
      IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar 1 (1 / 4) 0, z⟫_ℝ)
        (edgeFlowPolytope (parallelHomFW 2) {0} {1} (fun _ ↦ 2)) y) ↔ y = f0 :=
    unique_isMinOn_parallelHomFW (by norm_num)
      (forall_fin2 (fun hj ↦ absurd rfl hj) fun _ ↦ by simp [tBar])
  have hs0_uniq : ∀ y, (y ∈ edgeFlowPolytope (parallelHomFW 2) {0} {1} (fun _ ↦ 2) ∧
      IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar 1 (1 / 4) f0, z⟫_ℝ)
        (edgeFlowPolytope (parallelHomFW 2) {0} {1} (fun _ ↦ 2)) y) ↔ y = s0 :=
    unique_isMinOn_parallelHomFW (by norm_num)
      (forall_fin2 (fun _ ↦ by
        have hp4 : ((2 : ℝ) / 1) ^ ((1 : ℝ) / (1 / 4)) = 16 := by
          rw [show (1 : ℝ) / (1 / 4) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
        simp only [bprTravelTime_apply, f0, pureLinkFlow_apply, bprEdgeCost_def, tBar, fBar,
          pEdge_idx, Fin.isValue, Fin.reduceEq, ↓reduceIte, hp4]
        norm_num) (fun hj ↦ absurd rfl hj))
  have hnot_orth :
      ((1 - (2 : ℝ) / ((0 : ℕ) + 1)) • f0 + ((2 : ℝ) / ((0 : ℕ) + 1)) • s0) ∉
        nonnegOrthant (RoadEdge (parallelHomFW 2)) := fun hmem ↦ by
    have h0 := mem_nonnegOrthant.mp hmem (pEdge 2 0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f0, s0, pureLinkFlow_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
    norm_num at h0
  exact ⟨parallelHomFW 2, inferInstance, {0}, {1}, fun _ ↦ 2, tBar, fBar, 1, 1 / 4, f0, s0,
    rfl, rfl, htBar, fun _ ↦ zero_lt_one, hf0_uniq, hs0_uniq,
    ⟨hnot_orth, fun hmem ↦ hnot_orth (edgeFlowPolytope_subset_nonnegOrthant _ _ _ hmem)⟩,
    by simpa [TauCeti.frankWolfeStepSize_zero] using pureLinkFlow_mem (n := 2) (by norm_num) 1⟩

/-- **Concrete three-link BPR road-network witness refuting the `\min` numerator in the Frank-Wolfe
gap bound.** On a three-link parallel BPR road network (`μ = 1`, `ρ = 1`,
`tBar = (1, 3/2, 199/100)`, `fBar = (1, 1/1000, 1)`, unit demand), `f0 = (1, 0, 0)` is the unique
free-flow shortest-path initialization, `s0 = (0, 1, 0)` and `γ0 = 1 / 3002` are the unique step-`0`
LP and exact line-search solutions, `s1 = (0, 0, 1)` is the unique step-`1` LP solution at `f1`, and
for **every** scalar `L : ℝ`,
`min (2 * (Ψ f0 - Ψ fStar)) (L * Metric.diam C ^ 2) / Real.sqrt (1 + 1) < minFWGapZero gSeq 1`
with `minFWGapZero gSeq 1 ≤ minFWGapOne gSeq 1`. -/
theorem fw_gap_min_numerator_discrepancy_beckmann_witness :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v))
      (O D : Finset (Fin 2)) (d : Fin 2 × Fin 2 → ℝ)
      (tBar fBar : RoadEdge Q → ℝ) (ρ μ : ℝ)
      (f0 s0 f1 s1 fStar : EuclideanSpace ℝ (RoadEdge Q)) (γ0 : ℝ),
      0 < ρ ∧ 0 < μ ∧ μ ≤ 1 ∧
      (∀ e, 0 < tBar e) ∧ (∀ e, 0 < fBar e) ∧
      fStar ∈ edgeFlowPolytope Q O D d ∧
      IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar ∧
      (∀ y, (y ∈ edgeFlowPolytope Q O D d ∧
          IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar ρ μ 0, z⟫_ℝ)
            (edgeFlowPolytope Q O D d) y) ↔ y = f0) ∧
      (∀ y, (y ∈ edgeFlowPolytope Q O D d ∧
          IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar ρ μ f0, z⟫_ℝ)
            (edgeFlowPolytope Q O D d) y) ↔ y = s0) ∧
      (∀ γ, IsExactLineSearchStep (beckmannPotential tBar fBar ρ μ)
          f0 (fwStepDirection f0 s0) γ ↔ γ = γ0) ∧
      f1 = f0 + γ0 • fwStepDirection f0 s0 ∧
      (∀ y, (y ∈ edgeFlowPolytope Q O D d ∧
          IsMinOn (fun z ↦ ⟪bprTravelTime tBar fBar ρ μ f1, z⟫_ℝ)
            (edgeFlowPolytope Q O D d) y) ↔ y = s1) ∧
      (let C := edgeFlowPolytope Q O D d
       let Ψ := beckmannPotential tBar fBar ρ μ
       let grad := bprTravelTime tBar fBar ρ μ
       let gSeq : ℕ → ℝ := fun m ↦
         if m = 0 then linearizationFWGap (grad f0) f0 s0
         else linearizationFWGap (grad f1) f1 s1
       ∀ L : ℝ,
         min (2 * (Ψ f0 - Ψ fStar)) (L * Metric.diam C ^ 2) / Real.sqrt ((1 : ℝ) + 1) <
           minFWGapZero gSeq 1 ∧
         minFWGapZero gSeq 1 ≤ minFWGapOne gSeq 1) := by
  let C := edgeFlowPolytope (parallelHomFW 3) {0} {1} (fun _ ↦ 1)
  let tBar : RoadEdge (parallelHomFW 3) → ℝ := fun e ↦
    if e.2.2.1 = 0 then 1 else if e.2.2.1 = 1 then 3 / 2 else 199 / 100
  let fBar : RoadEdge (parallelHomFW 3) → ℝ := fun e ↦ if e.2.2.1 = 1 then 1 / 1000 else 1
  have htBar : ∀ e, 0 < tBar e := fun e ↦ by dsimp [tBar]; split_ifs <;> norm_num
  have hfBar : ∀ e, 0 < fBar e := fun e ↦ by dsimp [fBar]; split_ifs <;> norm_num
  let Ψ := beckmannPotential tBar fBar 1 1
  let grad := bprTravelTime tBar fBar 1 1
  let f0 := pureLinkFlow 3 1 0
  let s0 := pureLinkFlow 3 1 1
  let s1 := pureLinkFlow 3 1 2
  let γ0 : ℝ := 1 / 3002
  let f1 := f0 + γ0 • fwStepDirection f0 s0
  have hbpr1 : ∀ tb fb fl : ℝ, bprEdgeCost tb fb 1 1 fl = tb * (1 + fl / fb) := fun tb fb fl ↦ by
    rw [bprEdgeCost_def, div_one, Real.rpow_one, one_mul]
  have hpot1 : ∀ {tb fb fl : ℝ}, 0 < fb → 0 ≤ fl →
      beckmannEdgePotential tb fb 1 1 fl = tb * (fl + fl ^ 2 / (2 * fb)) := by
    intro tb fb fl hfb hfl
    rw [beckmannEdgePotential_eq hfb zero_lt_one hfl,
      show (fl / fb) ^ ((1 : ℝ) + 1 / 1) = (fl / fb) ^ 2 by
        rw [show (1 : ℝ) + 1 / 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]]
    have hfb_ne : fb ≠ 0 := hfb.ne'; field_simp [hfb_ne]; ring
  have hΨ_eval : ∀ y : EuclideanSpace ℝ (RoadEdge (parallelHomFW 3)),
      0 ≤ y (pEdge 3 0) → 0 ≤ y (pEdge 3 1) → 0 ≤ y (pEdge 3 2) →
      Ψ y = (y (pEdge 3 0) + y (pEdge 3 0) ^ 2 / 2) +
        (3 / 2 * y (pEdge 3 1) + 750 * y (pEdge 3 1) ^ 2) +
        199 / 100 * (y (pEdge 3 2) + y (pEdge 3 2) ^ 2 / 2) := by
    intro y hy0 hy1 hy2; dsimp only [Ψ]
    rw [beckmannPotential_def, sum_roadEdge_parallelHomFW, Fin.sum_univ_three,
      hpot1 (hfBar _) hy0, hpot1 (hfBar _) hy1, hpot1 (hfBar _) hy2]
    simp only [tBar, fBar, pEdge_idx, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
  have hgrad_inner : ∀ x y : EuclideanSpace ℝ (RoadEdge (parallelHomFW 3)),
      ⟪grad x, y⟫_ℝ = (1 + x (pEdge 3 0)) * y (pEdge 3 0) +
        (3 / 2 + 1500 * x (pEdge 3 1)) * y (pEdge 3 1) +
        199 / 100 * (1 + x (pEdge 3 2)) * y (pEdge 3 2) := fun x y ↦ by
    dsimp only [grad]; rw [inner_parallelHomFW, Fin.sum_univ_three]
    simp only [bprTravelTime_apply, hbpr1, tBar, fBar, pEdge_idx, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    ring
  have hf1_c : f1 (pEdge 3 0) = 3001 / 3002 ∧ f1 (pEdge 3 1) = 1 / 3002 ∧ f1 (pEdge 3 2) = 0 := by
    simp only [f1, fwStepDirection_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, f0, s0, pureLinkFlow_apply, γ0, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hf0_uniq : ∀ y, (y ∈ C ∧ IsMinOn (fun z ↦ ⟪grad 0, z⟫_ℝ) C y) ↔ y = f0 :=
    unique_isMinOn_parallelHomFW zero_le_one (forall_fin3 (fun hj ↦ absurd rfl hj)
      (fun _ ↦ by
        simp only [grad, bprTravelTime_apply, PiLp.zero_apply, hbpr1, tBar, fBar, pEdge_idx,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)
      (fun _ ↦ by
        simp only [grad, bprTravelTime_apply, PiLp.zero_apply, hbpr1, tBar, fBar, pEdge_idx,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num))
  have hs0_uniq : ∀ y, (y ∈ C ∧ IsMinOn (fun z ↦ ⟪grad f0, z⟫_ℝ) C y) ↔ y = s0 :=
    unique_isMinOn_parallelHomFW zero_le_one (forall_fin3
      (fun _ ↦ by
        simp only [grad, bprTravelTime_apply, f0, pureLinkFlow_apply, hbpr1, tBar, fBar, pEdge_idx,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)
      (fun hj ↦ absurd rfl hj)
      (fun _ ↦ by
        simp only [grad, bprTravelTime_apply, f0, pureLinkFlow_apply, hbpr1, tBar, fBar, pEdge_idx,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num))
  have hs1_uniq : ∀ y, (y ∈ C ∧ IsMinOn (fun z ↦ ⟪grad f1, z⟫_ℝ) C y) ↔ y = s1 :=
    unique_isMinOn_parallelHomFW zero_le_one (forall_fin3
      (fun _ ↦ by
        simp only [grad, bprTravelTime_apply, hf1_c.1, hf1_c.2.2, hbpr1, tBar, fBar, pEdge_idx,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)
      (fun _ ↦ by
        simp only [grad, bprTravelTime_apply, hf1_c.2.1, hf1_c.2.2, hbpr1, tBar, fBar, pEdge_idx,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)
      (fun hj ↦ absurd rfl hj))
  have hline_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ψ (f0 + t • fwStepDirection f0 s0) = 1501 / 2 * (t - γ0) ^ 2 + (3 / 2 - 1 / 12008) := by
    intro t ht
    let yt := f0 + t • fwStepDirection f0 s0
    have hyt : yt (pEdge 3 0) = 1 - t ∧ yt (pEdge 3 1) = t ∧ yt (pEdge 3 2) = 0 := by
      simp only [yt, fwStepDirection_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, f0, s0, pureLinkFlow_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact ⟨by ring, by ring, by ring⟩
    rw [hΨ_eval yt (by linarith [hyt.1, ht.2]) (by linarith [hyt.2.1, ht.1])
      (by linarith [hyt.2.2]), hyt.1, hyt.2.1, hyt.2.2]
    dsimp only [γ0]; ring
  have hls_uniq : ∀ γ, IsExactLineSearchStep Ψ f0 (fwStepDirection f0 s0) γ ↔ γ = γ0 := fun γ ↦ by
    have hγ0_mem : γ0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [γ0], by norm_num [γ0]⟩
    refine ⟨fun ⟨hγ_mem, hγ_min⟩ ↦ ?_, fun h ↦ h ▸ ⟨hγ0_mem, fun t ht ↦ ?_⟩⟩
    · have hle : Ψ (f0 + γ • fwStepDirection f0 s0) ≤ Ψ (f0 + γ0 • fwStepDirection f0 s0) :=
        hγ_min hγ0_mem
      rw [hline_eval γ hγ_mem, hline_eval γ0 hγ0_mem, sub_self, zero_pow two_ne_zero,
        mul_zero, zero_add] at hle
      have hnp : 1501 / 2 * (γ - γ0) ^ 2 ≤ 0 := add_le_iff_nonpos_left.mp hle
      have hsq0 : (γ - γ0) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnp (by norm_num)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    · change Ψ (f0 + γ0 • fwStepDirection f0 s0) ≤ Ψ (f0 + t • fwStepDirection f0 s0)
      rw [hline_eval γ0 hγ0_mem, hline_eval t ht, sub_self, zero_pow two_ne_zero, mul_zero,
        zero_add]
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg (t - γ0)))
  have hd_reach : ∀ w ∈ originDestPairs ({0} : Finset (Fin 2)) {1},
      0 ≤ (1 : ℝ) ∧ ((1 : ℝ) ≠ 0 → Nonempty (TauCeti.ArrowWalk (parallelHomFW 3) w.1 w.2)) :=
    fun w hw ↦ by
      rcases mem_originDestPairs.mp hw with ⟨hu, hv⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact ⟨zero_le_one, fun _ ↦ ⟨(TauCeti.ArrowWalk.nil 0).cons ⟨0, rfl, rfl⟩⟩⟩
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    exists_isMinOn_beckmannPotential_edgeFlowPolytope (tBar := tBar) (fBar := fBar)
      (ρ := 1) (μ := 1) hfBar zero_lt_one hd_reach
  let zTest : EuclideanSpace ℝ (RoadEdge (parallelHomFW 3)) :=
    (2984 / 3000 : ℝ) • f0 + (1 / 3000 : ℝ) • s0 + (15 / 3000 : ℝ) • s1
  have hz_c : zTest (pEdge 3 0) = 2984 / 3000 ∧ zTest (pEdge 3 1) = 1 / 3000 ∧
      zTest (pEdge 3 2) = 15 / 3000 := by
    simp only [zTest, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f0, s0, s1,
      pureLinkFlow_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  have hz_orth : zTest ∈ nonnegOrthant (RoadEdge (parallelHomFW 3)) :=
    mem_nonnegOrthant.mpr fun ⟨u, v, ⟨i, hu, hv⟩⟩ ↦ by
      subst hu; subst hv
      exact forall_fin3 (P := fun j ↦ 0 ≤ zTest (pEdge 3 j))
        (by linarith [hz_c.1]) (by linarith [hz_c.2.1]) (by linarith [hz_c.2.2]) i
  have hh0_lt : 2 * (Ψ f0 - Ψ fStar) < 1 / 2500 := by
    have hsupp := beckmannPotential_ge_add_inner (fun e ↦ (htBar e).le) hfBar zero_le_one
      zero_lt_one hz_orth (edgeFlowPolytope_subset_nonnegOrthant _ _ _ hfStar_mem)
    have hsum := sum_pEdge_eq_demand hfStar_mem
    rw [Fin.sum_univ_three] at hsum
    have hs_1 := edgeFlowPolytope_nonneg hfStar_mem (pEdge 3 1)
    have hs_2 := edgeFlowPolytope_nonneg hfStar_mem (pEdge 3 2)
    have hf0_c : f0 (pEdge 3 0) = 1 ∧ f0 (pEdge 3 1) = 0 ∧ f0 (pEdge 3 2) = 0 := by
      simp [f0, pureLinkFlow_apply]
    have hgrad_fStar : ⟪grad zTest, f0⟫_ℝ ≤ ⟪grad zTest, fStar⟫_ℝ := by
      rw [hgrad_inner, hgrad_inner, hz_c.1, hz_c.2.1, hz_c.2.2, hf0_c.1, hf0_c.2.1, hf0_c.2.2]
      linarith
    have hlow_fStar : Ψ zTest + ⟪grad zTest, f0 - zTest⟫_ℝ ≤ Ψ fStar := by
      rw [inner_sub_right] at hsupp ⊢; linarith
    have hΨ_f0 : Ψ f0 = 3 / 2 := by
      rw [hΨ_eval f0 (by linarith [hf0_c.1]) (by linarith [hf0_c.2.1]) (by linarith [hf0_c.2.2]),
        hf0_c.1, hf0_c.2.1, hf0_c.2.2]; norm_num
    have hΨ_z : Ψ f0 - (Ψ zTest + ⟪grad zTest, f0 - zTest⟫_ℝ) < 1 / 5000 := by
      rw [hΨ_f0, hΨ_eval zTest (by linarith [hz_c.1]) (by linarith [hz_c.2.1])
        (by linarith [hz_c.2.2]), inner_sub_right, hgrad_inner, hgrad_inner,
        hz_c.1, hz_c.2.1, hz_c.2.2, hf0_c.1, hf0_c.2.1, hf0_c.2.2]; norm_num
    linarith
  have hg0_val : linearizationFWGap (grad f0) f0 s0 = 1 / 2 := by
    rw [linearizationFWGap_def, inner_sub_right, hgrad_inner, hgrad_inner]
    simp only [f0, s0, pureLinkFlow_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  have hg1_val : linearizationFWGap (grad f1) f1 s1 = 1451 / 150100 := by
    rw [linearizationFWGap_def, inner_sub_right, hgrad_inner, hgrad_inner,
      hf1_c.1, hf1_c.2.1, hf1_c.2.2]
    simp only [s1, pureLinkFlow_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  let gSeq : ℕ → ℝ := fun m ↦
    if m = 0 then linearizationFWGap (grad f0) f0 s0
    else linearizationFWGap (grad f1) f1 s1
  have hmin_gt : 9 / 1000 < minFWGapZero gSeq 1 := by
    rw [minFWGapZero_succ, minFWGapZero_zero]
    simp only [gSeq, ↓reduceIte, hg0_val, hg1_val]; norm_num
  refine ⟨parallelHomFW 3, inferInstance, {0}, {1}, fun _ ↦ 1, tBar, fBar, 1, 1,
    f0, s0, f1, s1, fStar, γ0, zero_lt_one, zero_lt_one, le_rfl, htBar, hfBar,
    hfStar_mem, hfStar_min, hf0_uniq, hs0_uniq, hls_uniq, rfl, hs1_uniq, fun L ↦ ⟨?_, ?_⟩⟩
  · set num := min (2 * (Ψ f0 - Ψ fStar)) (L * Metric.diam C ^ 2)
    have hnum_lt : num < 1 / 2500 := (min_le_left _ _).trans_lt hh0_lt
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((1 : ℝ) + 1) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 1 + 1)
    have hsqrt_pos : 0 < Real.sqrt ((1 : ℝ) + 1) := by positivity
    have hdiv_lt : num / Real.sqrt ((1 : ℝ) + 1) < 9 / 1000 := by
      rcases le_or_gt num 0 with hnp | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hnp hsqrt_pos.le).trans_lt (by norm_num)
      · linarith [div_le_div_of_nonneg_left hpos.le zero_lt_one hsqrt_ge1]
    exact hdiv_lt.trans hmin_gt
  · exact minFWGapZero_le_minFWGapOne gSeq 1

end RoadNetworkWitnesses

end Papers.arxiv_2403_04863
