module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Accurate and Warm-Startable Linear Cutting-Plane Relaxations for ACOPF", arXiv:2403.08800,
   https://arxiv.org/abs/2403.08800. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08800.Acopf
public import Papers.arxiv_2403_08800.CutSeparation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Linear Cutting-Plane Algorithm, Cut Management, and Warm-Start Soundness

This module formalizes the four branch-level inequality families, cut-quality violation measure,
sparse branch linear cuts, cut-separation operators, $\epsilon_{\mathrm{par}}$-parallel rejection,
cut-age and $\epsilon$-slack cleanup, dynamic relaxation soundness, stalling-counter termination,
and warm-start validity under load/operational-limit perturbations and branch shut-off
contingencies from Sections III.A.2, III.B, and III.C.3 of Bienstock and Villagra
(`arXiv:2403.08800`).

## Main declarations

- `Papers.arxiv_2403_08800.CutFamily`, `Papers.arxiv_2403_08800.branchViolation`: branch
  inequality families and nonnegative violation measure, with zero-violation theorems on Jabr-
  and $i^{(2)}$-feasible points.
- `Papers.arxiv_2403_08800.BranchLinearCut`, `Papers.arxiv_2403_08800.jabrCutOf`,
  `Papers.arxiv_2403_08800.i2CutOf`, `Papers.arxiv_2403_08800.thermalFromCutOf`,
  `Papers.arxiv_2403_08800.thermalToCutOf`, `Papers.arxiv_2403_08800.cutOf`: sparse branch
  linear cuts with validity and strict-separation theorems.
- `Papers.arxiv_2403_08800.IsEpsParallel`, `Papers.arxiv_2403_08800.AgedCut`,
  `Papers.arxiv_2403_08800.ShouldDropCut`, `Papers.arxiv_2403_08800.IsCutPoolFeasible`,
  `Papers.arxiv_2403_08800.selectCandidates`, `Papers.arxiv_2403_08800.addNonParallelCuts`,
  `Papers.arxiv_2403_08800.dropExpiredCuts`, `Papers.arxiv_2403_08800.updateCutPool`,
  `Papers.arxiv_2403_08800.cutPoolAfterRounds`,
  `Papers.arxiv_2403_08800.cuttingPlane_round_sound`: dynamic cut management and round-by-round
  soundness invariant.
- `Papers.arxiv_2403_08800.updateStallCount`, `Papers.arxiv_2403_08800.stallCountAfter`,
  `Papers.arxiv_2403_08800.stall_terminates`: stalling-counter dynamics and termination.
- `Papers.arxiv_2403_08800.warmstart_rotatedCone_arbitrary_limits`,
  `Papers.arxiv_2403_08800.warmstart_valid_load_gen_perturbation`,
  `Papers.arxiv_2403_08800.warmstart_infeasible_certificate`,
  `Papers.arxiv_2403_08800.PowerNetwork.restrictBranches`,
  `Papers.arxiv_2403_08800.filterActiveCuts`,
  `Papers.arxiv_2403_08800.warmstart_valid_branch_outage_i2`,
  `Papers.arxiv_2403_08800.warmstart_valid_branch_outage_acopf`,
  `Papers.arxiv_2403_08800.warmstart_branch_outage_infeasible_certificate`: warm-start validity
  and infeasibility certificates under load/limit perturbations and branch shut-off contingencies.

## Source correspondence

Corresponds to `paper_cdc.tex` (`arXiv:2403.08800`):
- Section III (lines 256–265): valid linear cuts and robustness to suboptimal primal points.
- Section III.A.2 (`cor:cuts`, `prop:thermalcuts`, lines 304–343): branch cut-separation formulas.
- Section III.B (`basemodel`, `thealgorithm`, lines 357–407): base model $M_0$, cut-quality
  violation, candidate selection, $\epsilon_{\mathrm{par}}$-parallel rejection, cut age and
  $\epsilon$-slack cleanup, and stalling-counter termination.
- Section III.C.3 (`subsubsection:experiments_warmstarts`, lines 649–684): warm-start validity for
  load/operational-limit perturbations and branch shut-off contingencies, plus infeasibility
  certificates.
-/

public section

namespace Papers.arxiv_2403_08800

/-! ### Inequality families and cut-quality violation -/

/-- Branch-level convex inequality families separated by the cutting-plane relaxation: Jabr
rotated-cone, $i^{(2)}$ rotated-cone, from-bus thermal limit, and to-bus thermal limit. -/
inductive CutFamily where
  | jabr
  | i2
  | thermalFrom
  | thermalTo
  deriving DecidableEq, Repr

/-- Finite enumeration of the four cutting-plane inequality families. -/
instance : Fintype CutFamily where
  elems := {.jabr, .i2, .thermalFrom, .thermalTo}
  complete := by rintro (_ | _ | _ | _) <;> simp

section Violation
variable {B E G : Type*}

/-- Nonnegative cut-quality violation $\max\{f_{km}(\bar{x}), 0\}$ of a lifted point `x` on branch
`e` for inequality family `τ`. -/
noncomputable def branchViolation (net : PowerNetwork B E G) (x : LiftedPoint B E G)
    (τ : CutFamily) (e : E) : ℝ :=
  match τ with
  | .jabr => max (x.c e ^ 2 + x.s e ^ 2 - x.vSq (net.fromBus e) * x.vSq (net.toBus e)) 0
  | .i2 => max (x.pFrom e ^ 2 + x.qFrom e ^ 2 - x.vSq (net.fromBus e) * net.i2Val x e) 0
  | .thermalFrom => max (x.pFrom e ^ 2 + x.qFrom e ^ 2 - net.thermalLimit e ^ 2) 0
  | .thermalTo => max (x.pTo e ^ 2 + x.qTo e ^ 2 - net.thermalLimit e ^ 2) 0

@[simp]
lemma branchViolation_jabr (net : PowerNetwork B E G) (x : LiftedPoint B E G) (e : E) :
    branchViolation net x .jabr e =
      max (x.c e ^ 2 + x.s e ^ 2 - x.vSq (net.fromBus e) * x.vSq (net.toBus e)) 0 := by rfl

@[simp]
lemma branchViolation_i2 (net : PowerNetwork B E G) (x : LiftedPoint B E G) (e : E) :
    branchViolation net x .i2 e =
      max (x.pFrom e ^ 2 + x.qFrom e ^ 2 - x.vSq (net.fromBus e) * net.i2Val x e) 0 := by rfl

@[simp]
lemma branchViolation_thermalFrom (net : PowerNetwork B E G) (x : LiftedPoint B E G) (e : E) :
    branchViolation net x .thermalFrom e =
      max (x.pFrom e ^ 2 + x.qFrom e ^ 2 - net.thermalLimit e ^ 2) 0 := by rfl

@[simp]
lemma branchViolation_thermalTo (net : PowerNetwork B E G) (x : LiftedPoint B E G) (e : E) :
    branchViolation net x .thermalTo e =
      max (x.pTo e ^ 2 + x.qTo e ^ 2 - net.thermalLimit e ^ 2) 0 := by rfl

/-- The branch cut-quality violation is always nonnegative. -/
theorem branchViolation_nonneg (net : PowerNetwork B E G) (x : LiftedPoint B E G)
    (τ : CutFamily) (e : E) :
    0 ≤ branchViolation net x τ e := by
  cases τ <;> simp

private lemma i2Beta_nonneg (br : PiBranch) : 0 ≤ br.i2Beta := by
  rw [PiBranch.i2Beta_def]; positivity

private lemma vSq_nonneg_of_isBaseFeasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {x : LiftedPoint B E G} (hx : net.IsBaseFeasible x) (k : B) :
    0 ≤ x.vSq k := by
  rw [PowerNetwork.isBaseFeasible_iff] at hx
  exact le_trans (sq_nonneg (net.vMin k)) (hx.2.2.2.2 k).1

private lemma i2_ineq_of_isJabrFeasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {x : LiftedPoint B E G} (hx : net.IsJabrFeasible x) (e : E) :
    x.pFrom e ^ 2 + x.qFrom e ^ 2 ≤ x.vSq (net.fromBus e) * net.i2Val x e := by
  rw [PowerNetwork.isJabrFeasible_iff] at hx
  have hbase := (PowerNetwork.isBaseFeasible_iff net x).mp hx.1
  have hflow := hbase.2.2.1 e
  have hjabr := hx.2.2 e
  have hid := (net.branch e).flow_normSq_sub_mul_i2Expr
    (x.vSq (net.fromBus e)) (x.vSq (net.toBus e)) (x.c e) (x.s e)
  rw [← hflow.1, ← hflow.2.2.1, ← PowerNetwork.i2Val_def] at hid
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (i2Beta_nonneg (net.branch e))
    (show x.c e ^ 2 + x.s e ^ 2 - x.vSq (net.fromBus e) * x.vSq (net.toBus e) ≤ 0 by linarith)
  linarith

private lemma i2Val_nonneg_of_isJabrFeasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {x : LiftedPoint B E G} (hx : net.IsJabrFeasible x) (e : E) :
    0 ≤ net.i2Val x e := by
  have hx' := (PowerNetwork.isJabrFeasible_iff net x).mp hx
  have hvk : 0 ≤ x.vSq (net.fromBus e) := vSq_nonneg_of_isBaseFeasible hx'.1 (net.fromBus e)
  have hvm : 0 ≤ x.vSq (net.toBus e) := vSq_nonneg_of_isBaseFeasible hx'.1 (net.toBus e)
  rcases eq_or_lt_of_le hvk with hzero | hpos
  · have hjabr := hx'.2.2 e
    rw [← hzero, zero_mul] at hjabr
    have hc : x.c e = 0 := by nlinarith [sq_nonneg (x.c e), sq_nonneg (x.s e)]
    have hs : x.s e = 0 := by nlinarith [sq_nonneg (x.c e), sq_nonneg (x.s e)]
    rw [PowerNetwork.i2Val_def, PiBranch.i2Expr_apply, ← hzero, hc, hs]
    nlinarith [i2Beta_nonneg (net.branch e)]
  · exact nonneg_of_mul_nonneg_right
      (le_trans (by positivity) (i2_ineq_of_isJabrFeasible hx e)) hpos

private lemma jabr_ineq_of_isI2Feasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {x : LiftedPoint B E G} {i2 : E → ℝ}
    (hx : net.IsI2Feasible x i2) {e : E} (hbeta : 0 < (net.branch e).i2Beta) :
    x.c e ^ 2 + x.s e ^ 2 ≤ x.vSq (net.fromBus e) * x.vSq (net.toBus e) := by
  rw [PowerNetwork.isI2Feasible_iff] at hx
  have hbase := (PowerNetwork.isBaseFeasible_iff net x).mp hx.1
  have hflow := hbase.2.2.1 e
  have hi2_ineq := hx.2.2.2.2.1 e
  rw [hx.2.2.1 e] at hi2_ineq
  have hid := (net.branch e).flow_normSq_sub_mul_i2Expr
    (x.vSq (net.fromBus e)) (x.vSq (net.toBus e)) (x.c e) (x.s e)
  rw [← hflow.1, ← hflow.2.2.1, ← PowerNetwork.i2Val_def] at hid
  have hdiff := nonpos_of_mul_nonpos_right (by linarith : (net.branch e).i2Beta *
    (x.c e ^ 2 + x.s e ^ 2 - x.vSq (net.fromBus e) * x.vSq (net.toBus e)) ≤ 0) hbeta
  linarith

/-- Every Jabr-feasible point has zero violation for all four branch inequality families. -/
theorem branchViolation_eq_zero_of_isJabrFeasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {x : LiftedPoint B E G} (hx : net.IsJabrFeasible x)
    (τ : CutFamily) (e : E) :
    branchViolation net x τ e = 0 := by
  cases τ with
  | jabr =>
    rw [branchViolation_jabr, max_eq_right_iff]
    linarith [((PowerNetwork.isJabrFeasible_iff net x).mp hx).2.2 e]
  | i2 =>
    rw [branchViolation_i2, max_eq_right_iff]
    linarith [i2_ineq_of_isJabrFeasible hx e]
  | thermalFrom =>
    rw [branchViolation_thermalFrom, max_eq_right_iff]
    linarith [le_trans (le_max_left _ _) (((PowerNetwork.isJabrFeasible_iff net x).mp hx).2.1 e)]
  | thermalTo =>
    rw [branchViolation_thermalTo, max_eq_right_iff]
    linarith [le_trans (le_max_right _ _) (((PowerNetwork.isJabrFeasible_iff net x).mp hx).2.1 e)]

/-- Every $i^{(2)}$-feasible point has zero violation for the $i^{(2)}$ and thermal inequality
families, and also for the Jabr family whenever the branch has positive $\beta_{km}$. -/
theorem branchViolation_eq_zero_of_isI2Feasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {x : LiftedPoint B E G} {i2 : E → ℝ}
    (hx : net.IsI2Feasible x i2) (τ : CutFamily) (e : E)
    (hbeta : τ = .jabr → 0 < (net.branch e).i2Beta) :
    branchViolation net x τ e = 0 := by
  cases τ with
  | jabr =>
    rw [branchViolation_jabr, max_eq_right_iff]
    linarith [jabr_ineq_of_isI2Feasible hx (hbeta rfl)]
  | i2 =>
    rw [branchViolation_i2, max_eq_right_iff]
    rw [PowerNetwork.isI2Feasible_iff] at hx
    have h1 := hx.2.2.2.2.1 e
    rw [hx.2.2.1 e] at h1
    linarith
  | thermalFrom =>
    rw [branchViolation_thermalFrom, max_eq_right_iff]
    linarith [le_trans (le_max_left _ _) (((PowerNetwork.isI2Feasible_iff net x i2).mp hx).2.1 e)]
  | thermalTo =>
    rw [branchViolation_thermalTo, max_eq_right_iff]
    linarith [le_trans (le_max_right _ _) (((PowerNetwork.isI2Feasible_iff net x i2).mp hx).2.1 e)]

end Violation

/-! ### Sparse branch linear cuts and separation operators -/

/-- A sparse linear inequality acting on the eight lifted variables of a single branch `edge`. -/
@[ext]
structure BranchLinearCut (E : Type*) where
  /-- Branch index on which the cut acts. -/
  edge : E
  /-- Coefficient of $v_k^{(2)}$ at the from-bus. -/
  cVk : ℝ
  /-- Coefficient of $v_m^{(2)}$ at the to-bus. -/
  cVm : ℝ
  /-- Coefficient of $c_e$. -/
  cC : ℝ
  /-- Coefficient of $s_e$. -/
  cS : ℝ
  /-- Coefficient of $P_{km}$. -/
  cPf : ℝ
  /-- Coefficient of $Q_{km}$. -/
  cQf : ℝ
  /-- Coefficient of $P_{mk}$. -/
  cPt : ℝ
  /-- Coefficient of $Q_{mk}$. -/
  cQt : ℝ
  /-- Right-hand side constant. -/
  rhs : ℝ

namespace BranchLinearCut
variable {B E G : Type*}

/-- Left-hand side of a sparse branch linear cut evaluated at a lifted point `x`. -/
def lhs (net : PowerNetwork B E G) (cut : BranchLinearCut E) (x : LiftedPoint B E G) : ℝ :=
  cut.cVk * x.vSq (net.fromBus cut.edge) + cut.cVm * x.vSq (net.toBus cut.edge) +
  cut.cC * x.c cut.edge + cut.cS * x.s cut.edge +
  cut.cPf * x.pFrom cut.edge + cut.cQf * x.qFrom cut.edge +
  cut.cPt * x.pTo cut.edge + cut.cQt * x.qTo cut.edge

@[simp]
lemma lhs_apply (net : PowerNetwork B E G) (cut : BranchLinearCut E) (x : LiftedPoint B E G) :
    cut.lhs net x =
      cut.cVk * x.vSq (net.fromBus cut.edge) + cut.cVm * x.vSq (net.toBus cut.edge) +
      cut.cC * x.c cut.edge + cut.cS * x.s cut.edge +
      cut.cPf * x.pFrom cut.edge + cut.cQf * x.qFrom cut.edge +
      cut.cPt * x.pTo cut.edge + cut.cQt * x.qTo cut.edge := by rfl

/-- Satisfaction predicate `cut.lhs net x ≤ cut.rhs` for a branch linear cut. -/
def IsSatisfied (net : PowerNetwork B E G) (cut : BranchLinearCut E)
    (x : LiftedPoint B E G) : Prop :=
  cut.lhs net x ≤ cut.rhs

@[simp]
lemma isSatisfied_iff (net : PowerNetwork B E G) (cut : BranchLinearCut E)
    (x : LiftedPoint B E G) :
    cut.IsSatisfied net x ↔ cut.lhs net x ≤ cut.rhs := Iff.rfl

/-- Slack `cut.rhs - cut.lhs net x` of a branch linear cut evaluated at `x`. -/
def slack (net : PowerNetwork B E G) (cut : BranchLinearCut E) (x : LiftedPoint B E G) : ℝ :=
  cut.rhs - cut.lhs net x

@[simp]
lemma slack_apply (net : PowerNetwork B E G) (cut : BranchLinearCut E) (x : LiftedPoint B E G) :
    cut.slack net x = cut.rhs - cut.lhs net x := by rfl

/-- A cut is satisfied at `x` if and only if its slack at `x` is nonnegative. -/
theorem isSatisfied_iff_slack_nonneg (net : PowerNetwork B E G) (cut : BranchLinearCut E)
    (x : LiftedPoint B E G) :
    cut.IsSatisfied net x ↔ 0 ≤ cut.slack net x := by
  rw [isSatisfied_iff, slack_apply]
  constructor <;> intro h <;> linarith

/-- Eight-dimensional coefficient vector of a branch linear cut in `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def normalVec (cut : BranchLinearCut E) : EuclideanSpace ℝ (Fin 8) :=
  !₂[cut.cVk, cut.cVm, cut.cC, cut.cS, cut.cPf, cut.cQf, cut.cPt, cut.cQt]

/-- Eight-dimensional local variable vector on branch `e` for a lifted point `x`. -/
noncomputable def branchVars (net : PowerNetwork B E G) (e : E)
    (x : LiftedPoint B E G) : EuclideanSpace ℝ (Fin 8) :=
  !₂[x.vSq (net.fromBus e), x.vSq (net.toBus e), x.c e, x.s e,
    x.pFrom e, x.qFrom e, x.pTo e, x.qTo e]

private lemma inner_fin8 (a b : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ a b =
      a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 + a.ofLp 3 * b.ofLp 3 +
      a.ofLp 4 * b.ofLp 4 + a.ofLp 5 * b.ofLp 5 + a.ofLp 6 * b.ofLp 6 + a.ofLp 7 * b.ofLp 7 := by
  rw [PiLp.inner_apply, Fin.sum_univ_eight]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- `cut.lhs net x` equals the inner product of `cut.normalVec` with `branchVars net cut.edge x`. -/
theorem lhs_eq_inner_normalVec (net : PowerNetwork B E G) (cut : BranchLinearCut E)
    (x : LiftedPoint B E G) :
    cut.lhs net x = inner ℝ cut.normalVec (branchVars net cut.edge x) := by
  rw [inner_fin8, lhs_apply]; rfl

/-- `BranchLinearCut.lhs` depends on the network solely through the branch endpoints. -/
theorem lhs_eq_of_endpoints {net net' : PowerNetwork B E G} (cut : BranchLinearCut E)
    (x : LiftedPoint B E G)
    (hfrom : net'.fromBus cut.edge = net.fromBus cut.edge)
    (hto : net'.toBus cut.edge = net.toBus cut.edge) :
    cut.lhs net' x = cut.lhs net x := by
  simp only [lhs_apply, hfrom, hto]

/-- Any branch linear cut with nonzero left-hand side at some point has a nonzero normal vector. -/
theorem normalVec_ne_zero_of_lhs_ne_zero {net : PowerNetwork B E G} {cut : BranchLinearCut E}
    {x : LiftedPoint B E G} (h : cut.lhs net x ≠ 0) :
    cut.normalVec ≠ 0 := by
  intro h0; apply h; rw [lhs_eq_inner_normalVec, h0, inner_zero_left]

end BranchLinearCut

section Separation
variable {B E G : Type*}

/-- Separating linear cut for the Jabr rotated-cone inequality on branch `e` at `xBar`. -/
noncomputable def jabrCutOf (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (e : E) : BranchLinearCut E :=
  let xb := xBar.c e; let yb := xBar.s e
  let wb := xBar.vSq (net.fromBus e); let zb := xBar.vSq (net.toBus e)
  let n0 := √((2 * xb) ^ 2 + (2 * yb) ^ 2 + (wb - zb) ^ 2)
  ⟨e, (wb - zb) - n0, -(wb - zb) - n0, 4 * xb, 4 * yb, 0, 0, 0, 0, 0⟩

/-- Separating linear cut for the $i^{(2)}$ rotated-cone inequality on branch `e` at `xBar`,
eliminating $i_{km}^{(2)}$ via its exact linear expression in lifted variables. -/
noncomputable def i2CutOf (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (e : E) : BranchLinearCut E :=
  let br := net.branch e
  let xb := xBar.pFrom e; let yb := xBar.qFrom e
  let wb := xBar.vSq (net.fromBus e); let zb := net.i2Val xBar e
  let n0 := √((2 * xb) ^ 2 + (2 * yb) ^ 2 + (wb - zb) ^ 2)
  let cw := (wb - zb) - n0; let cz := -(wb - zb) - n0
  ⟨e, cw + cz * br.i2Alpha, cz * br.i2Beta, cz * br.i2Gamma, cz * br.i2Zeta,
    4 * xb, 4 * yb, 0, 0, 0⟩

/-- Separating linear cut for the from-bus thermal limit on branch `e` at `xBar`. -/
noncomputable def thermalFromCutOf (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (e : E) : BranchLinearCut E :=
  ⟨e, 0, 0, 0, 0, xBar.pFrom e, xBar.qFrom e, 0, 0,
    net.thermalLimit e * √(xBar.pFrom e ^ 2 + xBar.qFrom e ^ 2)⟩

/-- Separating linear cut for the to-bus thermal limit on branch `e` at `xBar`. -/
noncomputable def thermalToCutOf (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (e : E) : BranchLinearCut E :=
  ⟨e, 0, 0, 0, 0, 0, 0, xBar.pTo e, xBar.qTo e,
    net.thermalLimit e * √(xBar.pTo e ^ 2 + xBar.qTo e ^ 2)⟩

/-- Dispatching cut-separation operator producing the branch linear cut for family `τ` on branch
`e` at `xBar`. -/
noncomputable def cutOf (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (τ : CutFamily) (e : E) : BranchLinearCut E :=
  match τ with
  | .jabr => jabrCutOf net xBar e
  | .i2 => i2CutOf net xBar e
  | .thermalFrom => thermalFromCutOf net xBar e
  | .thermalTo => thermalToCutOf net xBar e

@[simp] lemma jabrCutOf_edge (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    (jabrCutOf net xBar e).edge = e := by rfl
@[simp] lemma i2CutOf_edge (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    (i2CutOf net xBar e).edge = e := by rfl
@[simp] lemma thermalFromCutOf_edge (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (e : E) : (thermalFromCutOf net xBar e).edge = e := by rfl
@[simp] lemma thermalToCutOf_edge (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    (thermalToCutOf net xBar e).edge = e := by rfl
@[simp] lemma jabrCutOf_rhs (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    (jabrCutOf net xBar e).rhs = 0 := by rfl
@[simp] lemma i2CutOf_rhs (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    (i2CutOf net xBar e).rhs = 0 := by rfl
@[simp] lemma cutOf_jabr (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    cutOf net xBar .jabr e = jabrCutOf net xBar e := by rfl
@[simp] lemma cutOf_i2 (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    cutOf net xBar .i2 e = i2CutOf net xBar e := by rfl
@[simp] lemma cutOf_thermalFrom (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    cutOf net xBar .thermalFrom e = thermalFromCutOf net xBar e := by rfl
@[simp] lemma cutOf_thermalTo (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E) :
    cutOf net xBar .thermalTo e = thermalToCutOf net xBar e := by rfl
@[simp] lemma cutOf_edge (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (τ : CutFamily) (e : E) : (cutOf net xBar τ e).edge = e := by cases τ <;> rfl

private lemma jabrCutOf_lhs_eq (net : PowerNetwork B E G) (xBar x : LiftedPoint B E G) (e : E) :
    let xb := xBar.c e; let yb := xBar.s e
    let wb := xBar.vSq (net.fromBus e); let zb := xBar.vSq (net.toBus e)
    let n0 := √((2 * xb) ^ 2 + (2 * yb) ^ 2 + (wb - zb) ^ 2)
    (jabrCutOf net xBar e).lhs net x =
      4 * xb * x.c e + 4 * yb * x.s e + ((wb - zb) - n0) * x.vSq (net.fromBus e) +
        (-(wb - zb) - n0) * x.vSq (net.toBus e) := by
  dsimp only [jabrCutOf]; rw [BranchLinearCut.lhs_apply]; ring

private lemma i2CutOf_lhs_eq (net : PowerNetwork B E G) (xBar x : LiftedPoint B E G) (e : E) :
    let xb := xBar.pFrom e; let yb := xBar.qFrom e
    let wb := xBar.vSq (net.fromBus e); let zb := net.i2Val xBar e
    let n0 := √((2 * xb) ^ 2 + (2 * yb) ^ 2 + (wb - zb) ^ 2)
    (i2CutOf net xBar e).lhs net x =
      4 * xb * x.pFrom e + 4 * yb * x.qFrom e + ((wb - zb) - n0) * x.vSq (net.fromBus e) +
        (-(wb - zb) - n0) * net.i2Val x e := by
  dsimp only [i2CutOf]
  rw [BranchLinearCut.lhs_apply, PowerNetwork.i2Val_def net x e, PiBranch.i2Expr_apply]
  ring

private lemma thermalFromCutOf_lhs_eq (net : PowerNetwork B E G) (xBar x : LiftedPoint B E G)
    (e : E) :
    (thermalFromCutOf net xBar e).lhs net x = xBar.pFrom e * x.pFrom e + xBar.qFrom e * x.qFrom e :=
  by dsimp only [thermalFromCutOf]; rw [BranchLinearCut.lhs_apply]; ring

private lemma thermalToCutOf_lhs_eq (net : PowerNetwork B E G) (xBar x : LiftedPoint B E G)
    (e : E) :
    (thermalToCutOf net xBar e).lhs net x = xBar.pTo e * x.pTo e + xBar.qTo e * x.qTo e := by
  dsimp only [thermalToCutOf]; rw [BranchLinearCut.lhs_apply]; ring

/-- Validity of `jabrCutOf` on every lifted point satisfying nonnegativity of squared voltages and
the Jabr rotated-cone inequality on branch `e`. -/
theorem jabrCutOf_satisfied (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E)
    {x : LiftedPoint B E G} (hvk : 0 ≤ x.vSq (net.fromBus e)) (hvm : 0 ≤ x.vSq (net.toBus e))
    (hjabr : x.c e ^ 2 + x.s e ^ 2 ≤ x.vSq (net.fromBus e) * x.vSq (net.toBus e)) :
    (jabrCutOf net xBar e).IsSatisfied net x := by
  rw [BranchLinearCut.isSatisfied_iff, jabrCutOf_rhs, jabrCutOf_lhs_eq]
  exact cor_cuts_valid_scalar (xBar.c e) (xBar.s e)
    (xBar.vSq (net.fromBus e)) (xBar.vSq (net.toBus e)) hvk hvm hjabr

/-- Strict separation of `jabrCutOf` at `xBar` whenever the Jabr violation and endpoint squared
voltage sum at `xBar` are strictly positive. -/
theorem jabrCutOf_strictly_violated {net : PowerNetwork B E G} {xBar : LiftedPoint B E G} {e : E}
    (hviol : 0 < branchViolation net xBar .jabr e)
    (hsum : 0 < xBar.vSq (net.fromBus e) + xBar.vSq (net.toBus e)) :
    (jabrCutOf net xBar e).normalVec ≠ 0 ∧
      (jabrCutOf net xBar e).rhs < (jabrCutOf net xBar e).lhs net xBar := by
  rw [branchViolation_jabr, lt_max_iff] at hviol
  have hnot : ¬ (0 ≤ xBar.vSq (net.fromBus e) ∧ 0 ≤ xBar.vSq (net.toBus e) ∧
      xBar.c e ^ 2 + xBar.s e ^ 2 ≤ xBar.vSq (net.fromBus e) * xBar.vSq (net.toBus e)) := by
    intro h; rcases hviol with h1 | h2 <;> linarith [h.2.2]
  have hpos : 0 < (jabrCutOf net xBar e).lhs net xBar := by
    rw [jabrCutOf_lhs_eq]; exact cor_cuts_strictly_violated_scalar hnot hsum
  exact ⟨BranchLinearCut.normalVec_ne_zero_of_lhs_ne_zero hpos.ne', by simpa using hpos⟩

/-- Validity of `i2CutOf` on every lifted point satisfying nonnegativity of `vSq` and `i2Val` and
the $i^{(2)}$ rotated-cone inequality on branch `e`. -/
theorem i2CutOf_satisfied (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E)
    {x : LiftedPoint B E G} (hvk : 0 ≤ x.vSq (net.fromBus e)) (hi2 : 0 ≤ net.i2Val x e)
    (hcone : x.pFrom e ^ 2 + x.qFrom e ^ 2 ≤ x.vSq (net.fromBus e) * net.i2Val x e) :
    (i2CutOf net xBar e).IsSatisfied net x := by
  rw [BranchLinearCut.isSatisfied_iff, i2CutOf_rhs, i2CutOf_lhs_eq]
  exact cor_cuts_valid_scalar (xBar.pFrom e) (xBar.qFrom e)
    (xBar.vSq (net.fromBus e)) (net.i2Val xBar e) hvk hi2 hcone

/-- Strict separation of `i2CutOf` at `xBar` whenever the $i^{(2)}$ violation and
`vSq + i2Val` at `xBar` are strictly positive. -/
theorem i2CutOf_strictly_violated {net : PowerNetwork B E G} {xBar : LiftedPoint B E G} {e : E}
    (hviol : 0 < branchViolation net xBar .i2 e)
    (hsum : 0 < xBar.vSq (net.fromBus e) + net.i2Val xBar e) :
    (i2CutOf net xBar e).normalVec ≠ 0 ∧
      (i2CutOf net xBar e).rhs < (i2CutOf net xBar e).lhs net xBar := by
  rw [branchViolation_i2, lt_max_iff] at hviol
  have hnot : ¬ (0 ≤ xBar.vSq (net.fromBus e) ∧ 0 ≤ net.i2Val xBar e ∧
      xBar.pFrom e ^ 2 + xBar.qFrom e ^ 2 ≤ xBar.vSq (net.fromBus e) * net.i2Val xBar e) := by
    intro h; rcases hviol with h1 | h2 <;> linarith [h.2.2]
  have hpos : 0 < (i2CutOf net xBar e).lhs net xBar := by
    rw [i2CutOf_lhs_eq]; exact cor_cuts_strictly_violated_scalar hnot hsum
  exact ⟨BranchLinearCut.normalVec_ne_zero_of_lhs_ne_zero hpos.ne', by simpa using hpos⟩

/-- Validity of `thermalFromCutOf` on every lifted point satisfying the from-bus thermal limit
when `0 ≤ net.thermalLimit e`. -/
theorem thermalFromCutOf_satisfied (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E)
    (hth : 0 ≤ net.thermalLimit e) {x : LiftedPoint B E G}
    (hlim : x.pFrom e ^ 2 + x.qFrom e ^ 2 ≤ net.thermalLimit e ^ 2) :
    (thermalFromCutOf net xBar e).IsSatisfied net x := by
  rw [BranchLinearCut.isSatisfied_iff, thermalFromCutOf_lhs_eq]
  exact thermal_cut_valid_scalar hth (xBar.pFrom e) (xBar.qFrom e) hlim

/-- Strict separation of `thermalFromCutOf` at `xBar` whenever `0 ≤ net.thermalLimit e` and the
from-bus thermal violation is strictly positive. -/
theorem thermalFromCutOf_strictly_violated {net : PowerNetwork B E G} {xBar : LiftedPoint B E G}
    {e : E} (hth : 0 ≤ net.thermalLimit e)
    (hviol : 0 < branchViolation net xBar .thermalFrom e) :
    (thermalFromCutOf net xBar e).normalVec ≠ 0 ∧
      (thermalFromCutOf net xBar e).rhs < (thermalFromCutOf net xBar e).lhs net xBar := by
  rw [branchViolation_thermalFrom, lt_max_iff] at hviol
  have hlt : net.thermalLimit e ^ 2 < xBar.pFrom e ^ 2 + xBar.qFrom e ^ 2 := by
    rcases hviol with h1 | h2 <;> linarith
  have hstrict :
      (thermalFromCutOf net xBar e).rhs < (thermalFromCutOf net xBar e).lhs net xBar := by
    rw [thermalFromCutOf_lhs_eq]; exact thermal_cut_violated_scalar hth hlt
  have hlhs_pos : 0 < (thermalFromCutOf net xBar e).lhs net xBar :=
    lt_of_le_of_lt (mul_nonneg hth (Real.sqrt_nonneg _)) hstrict
  exact ⟨BranchLinearCut.normalVec_ne_zero_of_lhs_ne_zero hlhs_pos.ne', hstrict⟩

/-- Validity of `thermalToCutOf` on every lifted point satisfying the to-bus thermal limit
when `0 ≤ net.thermalLimit e`. -/
theorem thermalToCutOf_satisfied (net : PowerNetwork B E G) (xBar : LiftedPoint B E G) (e : E)
    (hth : 0 ≤ net.thermalLimit e) {x : LiftedPoint B E G}
    (hlim : x.pTo e ^ 2 + x.qTo e ^ 2 ≤ net.thermalLimit e ^ 2) :
    (thermalToCutOf net xBar e).IsSatisfied net x := by
  rw [BranchLinearCut.isSatisfied_iff, thermalToCutOf_lhs_eq]
  exact thermal_cut_valid_scalar hth (xBar.pTo e) (xBar.qTo e) hlim

/-- Strict separation of `thermalToCutOf` at `xBar` whenever `0 ≤ net.thermalLimit e` and the
to-bus thermal violation is strictly positive. -/
theorem thermalToCutOf_strictly_violated {net : PowerNetwork B E G} {xBar : LiftedPoint B E G}
    {e : E} (hth : 0 ≤ net.thermalLimit e)
    (hviol : 0 < branchViolation net xBar .thermalTo e) :
    (thermalToCutOf net xBar e).normalVec ≠ 0 ∧
      (thermalToCutOf net xBar e).rhs < (thermalToCutOf net xBar e).lhs net xBar := by
  rw [branchViolation_thermalTo, lt_max_iff] at hviol
  have hlt : net.thermalLimit e ^ 2 < xBar.pTo e ^ 2 + xBar.qTo e ^ 2 := by
    rcases hviol with h1 | h2 <;> linarith
  have hstrict :
      (thermalToCutOf net xBar e).rhs < (thermalToCutOf net xBar e).lhs net xBar := by
    rw [thermalToCutOf_lhs_eq]; exact thermal_cut_violated_scalar hth hlt
  have hlhs_pos : 0 < (thermalToCutOf net xBar e).lhs net xBar :=
    lt_of_le_of_lt (mul_nonneg hth (Real.sqrt_nonneg _)) hstrict
  exact ⟨BranchLinearCut.normalVec_ne_zero_of_lhs_ne_zero hlhs_pos.ne', hstrict⟩

/-- Every cut produced by `cutOf` at an arbitrary lifted point `xBar` is valid on every
Jabr-feasible point (requiring `0 ≤ net.thermalLimit e` for thermal cuts). -/
theorem cutOf_satisfied_of_isJabrFeasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} (xBar : LiftedPoint B E G) (τ : CutFamily) (e : E)
    {x : LiftedPoint B E G} (hx : net.IsJabrFeasible x)
    (hth : (τ = .thermalFrom ∨ τ = .thermalTo) → 0 ≤ net.thermalLimit e) :
    (cutOf net xBar τ e).IsSatisfied net x := by
  have hx' := (PowerNetwork.isJabrFeasible_iff net x).mp hx
  cases τ with
  | jabr =>
    exact jabrCutOf_satisfied net xBar e
      (vSq_nonneg_of_isBaseFeasible hx'.1 (net.fromBus e))
      (vSq_nonneg_of_isBaseFeasible hx'.1 (net.toBus e)) (hx'.2.2 e)
  | i2 =>
    exact i2CutOf_satisfied net xBar e
      (vSq_nonneg_of_isBaseFeasible hx'.1 (net.fromBus e))
      (i2Val_nonneg_of_isJabrFeasible hx e) (i2_ineq_of_isJabrFeasible hx e)
  | thermalFrom =>
    exact thermalFromCutOf_satisfied net xBar e (hth (Or.inl rfl))
      (le_trans (le_max_left _ _) (hx'.2.1 e))
  | thermalTo =>
    exact thermalToCutOf_satisfied net xBar e (hth (Or.inr rfl))
      (le_trans (le_max_right _ _) (hx'.2.1 e))

/-- Every cut produced by `cutOf` at an arbitrary lifted point `xBar` is valid on every
$i^{(2)}$-feasible point (requiring `0 < (net.branch e).i2Beta` for Jabr cuts and
`0 ≤ net.thermalLimit e` for thermal cuts). -/
theorem cutOf_satisfied_of_isI2Feasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} (xBar : LiftedPoint B E G) (τ : CutFamily) (e : E)
    {x : LiftedPoint B E G} {i2 : E → ℝ} (hx : net.IsI2Feasible x i2)
    (hbeta : τ = .jabr → 0 < (net.branch e).i2Beta)
    (hth : (τ = .thermalFrom ∨ τ = .thermalTo) → 0 ≤ net.thermalLimit e) :
    (cutOf net xBar τ e).IsSatisfied net x := by
  have hx' := (PowerNetwork.isI2Feasible_iff net x i2).mp hx
  cases τ with
  | jabr =>
    exact jabrCutOf_satisfied net xBar e
      (vSq_nonneg_of_isBaseFeasible hx'.1 (net.fromBus e))
      (vSq_nonneg_of_isBaseFeasible hx'.1 (net.toBus e))
      (jabr_ineq_of_isI2Feasible hx (hbeta rfl))
  | i2 =>
    have hi2_nn := hx'.2.2.2.1 e
    have hcone := hx'.2.2.2.2.1 e
    rw [hx'.2.2.1 e] at hi2_nn hcone
    exact i2CutOf_satisfied net xBar e
      (vSq_nonneg_of_isBaseFeasible hx'.1 (net.fromBus e)) hi2_nn hcone
  | thermalFrom =>
    exact thermalFromCutOf_satisfied net xBar e (hth (Or.inl rfl))
      (le_trans (le_max_left _ _) (hx'.2.1 e))
  | thermalTo =>
    exact thermalToCutOf_satisfied net xBar e (hth (Or.inr rfl))
      (le_trans (le_max_right _ _) (hx'.2.1 e))

/-- Predicate asserting that a branch linear cut was produced by one of the four separation
procedures at some lifted point. -/
def IsGeneratedCut (net : PowerNetwork B E G) (cut : BranchLinearCut E) : Prop :=
  ∃ (xBar : LiftedPoint B E G) (τ : CutFamily) (e : E), cut = cutOf net xBar τ e

/-- Predicate asserting that a branch linear cut was produced by either the Jabr or $i^{(2)}$
rotated-cone separation procedure at some lifted point. -/
def IsRotatedConeCut (net : PowerNetwork B E G) (cut : BranchLinearCut E) : Prop :=
  ∃ (xBar : LiftedPoint B E G) (e : E),
    cut = jabrCutOf net xBar e ∨ cut = i2CutOf net xBar e

@[simp] lemma isGeneratedCut_iff (net : PowerNetwork B E G) (cut : BranchLinearCut E) :
    IsGeneratedCut net cut ↔
      ∃ (xBar : LiftedPoint B E G) (τ : CutFamily) (e : E), cut = cutOf net xBar τ e := Iff.rfl

@[simp] lemma isRotatedConeCut_iff (net : PowerNetwork B E G) (cut : BranchLinearCut E) :
    IsRotatedConeCut net cut ↔
      ∃ (xBar : LiftedPoint B E G) (e : E),
        cut = jabrCutOf net xBar e ∨ cut = i2CutOf net xBar e := Iff.rfl

/-- Every rotated-cone cut is a generated cut. -/
theorem IsRotatedConeCut.isGeneratedCut {net : PowerNetwork B E G} {cut : BranchLinearCut E}
    (h : IsRotatedConeCut net cut) : IsGeneratedCut net cut := by
  rcases h with ⟨xBar, e, rfl | rfl⟩
  · exact ⟨xBar, .jabr, e, rfl⟩
  · exact ⟨xBar, .i2, e, rfl⟩

end Separation

/-! ### Cut management, dynamic relaxation, and stalling-counter termination -/

section CutManagement
variable {B E G : Type*}

/-- Two branch linear cuts are $\epsilon_{\mathrm{par}}$-parallel if both have nonzero normal
vectors and the cosine of the angle between their normal vectors strictly exceeds `1 - epsPar`. -/
def IsEpsParallel (epsPar : ℝ) (c₁ c₂ : BranchLinearCut E) : Prop :=
  c₁.normalVec ≠ 0 ∧ c₂.normalVec ≠ 0 ∧
  1 - epsPar < inner ℝ c₁.normalVec c₂.normalVec / (‖c₁.normalVec‖ * ‖c₂.normalVec‖)

@[simp]
lemma isEpsParallel_iff (epsPar : ℝ) (c₁ c₂ : BranchLinearCut E) :
    IsEpsParallel epsPar c₁ c₂ ↔
      c₁.normalVec ≠ 0 ∧ c₂.normalVec ≠ 0 ∧
      1 - epsPar < inner ℝ c₁.normalVec c₂.normalVec / (‖c₁.normalVec‖ * ‖c₂.normalVec‖) :=
  Iff.rfl

/-- $\epsilon_{\mathrm{par}}$-parallelism is symmetric. -/
theorem IsEpsParallel.symm {epsPar : ℝ} {c₁ c₂ : BranchLinearCut E}
    (h : IsEpsParallel epsPar c₁ c₂) : IsEpsParallel epsPar c₂ c₁ := by
  rw [isEpsParallel_iff] at h ⊢
  refine ⟨h.2.1, h.1, ?_⟩
  rw [real_inner_comm, mul_comm ‖c₂.normalVec‖ ‖c₁.normalVec‖]
  exact h.2.2

/-- Every cut with nonzero normal vector is $\epsilon_{\mathrm{par}}$-parallel to itself whenever
`0 < epsPar`, preventing duplicate re-insertion of identical cuts. -/
theorem isEpsParallel_self {epsPar : ℝ} (heps : 0 < epsPar)
    {c : BranchLinearCut E} (hc : c.normalVec ≠ 0) :
    IsEpsParallel epsPar c c := by
  rw [isEpsParallel_iff]
  refine ⟨hc, hc, ?_⟩
  have hnorm_pos : 0 < ‖c.normalVec‖ := norm_pos_iff.mpr hc
  have hcos : inner ℝ c.normalVec c.normalVec / (‖c.normalVec‖ * ‖c.normalVec‖) = 1 := by
    rw [real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnorm_pos.ne' hnorm_pos.ne')]
  linarith

/-- No two cuts are $\epsilon_{\mathrm{par}}$-parallel when `epsPar ≤ 0`. -/
theorem not_isEpsParallel_of_nonpos {epsPar : ℝ} (heps : epsPar ≤ 0)
    (c₁ c₂ : BranchLinearCut E) :
    ¬ IsEpsParallel epsPar c₁ c₂ := by
  rw [isEpsParallel_iff]
  rintro ⟨h1, h2, hlt⟩
  have hprod : 0 < ‖c₁.normalVec‖ * ‖c₂.normalVec‖ :=
    mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
  have hcs : inner ℝ c₁.normalVec c₂.normalVec / (‖c₁.normalVec‖ * ‖c₂.normalVec‖) ≤ 1 :=
    (div_le_one hprod).mpr (real_inner_le_norm c₁.normalVec c₂.normalVec)
  linarith

/-- A branch linear cut tagged with the iteration round in which it entered the pool. -/
@[ext]
structure AgedCut (E : Type*) where
  /-- The underlying sparse branch linear cut. -/
  cut : BranchLinearCut E
  /-- The iteration round in which the cut was inserted. -/
  addedRound : ℕ

/-- Age of an aged cut at iteration `round`, defined as `round - ac.addedRound`. -/
def AgedCut.age (round : ℕ) (ac : AgedCut E) : ℕ :=
  round - ac.addedRound

@[simp]
lemma AgedCut.age_apply (round : ℕ) (ac : AgedCut E) :
    ac.age round = round - ac.addedRound := by rfl

/-- Cleanup predicate: an aged cut is dropped at iteration `round` when it has existed for at least
`tAge` rounds (`ac.addedRound + tAge ≤ round`) and its slack at `xBar` exceeds `epsSlack`. -/
def ShouldDropCut (net : PowerNetwork B E G) (round tAge : ℕ)
    (epsSlack : ℝ) (ac : AgedCut E) (xBar : LiftedPoint B E G) : Prop :=
  ac.addedRound + tAge ≤ round ∧ epsSlack < ac.cut.slack net xBar

@[simp]
lemma shouldDropCut_iff (net : PowerNetwork B E G) (round tAge : ℕ)
    (epsSlack : ℝ) (ac : AgedCut E) (xBar : LiftedPoint B E G) :
    ShouldDropCut net round tAge epsSlack ac xBar ↔
      ac.addedRound + tAge ≤ round ∧ epsSlack < ac.cut.slack net xBar := Iff.rfl

/-- Whenever `ac.addedRound ≤ round`, `ShouldDropCut` is equivalent to `tAge ≤ ac.age round`
together with `epsSlack < ac.cut.slack net xBar`. -/
theorem shouldDropCut_iff_age (net : PowerNetwork B E G) {round tAge : ℕ}
    {epsSlack : ℝ} {ac : AgedCut E} {xBar : LiftedPoint B E G}
    (hround : ac.addedRound ≤ round) :
    ShouldDropCut net round tAge epsSlack ac xBar ↔
      tAge ≤ ac.age round ∧ epsSlack < ac.cut.slack net xBar := by
  rw [shouldDropCut_iff, AgedCut.age_apply, and_congr_left_iff]
  intro _; omega

/-- Feasibility for the dynamic linearly constrained relaxation $M(C)$, combining the base linear
model $M_0$, optional linear squared-current upper bounds, and all linear cuts in `pool`. -/
def IsCutPoolFeasible [Fintype E] [Fintype G] [DecidableEq B]
    (net : PowerNetwork B E G) (pool : List (AgedCut E)) (x : LiftedPoint B E G) : Prop :=
  net.IsBaseFeasible x ∧
  (∀ e : E, ∀ H : ℝ, net.currentSqLimit e = some H → net.i2Val x e ≤ H) ∧
  (∀ ac ∈ pool, ac.cut.IsSatisfied net x)

@[simp]
lemma isCutPoolFeasible_iff [Fintype E] [Fintype G] [DecidableEq B]
    (net : PowerNetwork B E G) (pool : List (AgedCut E)) (x : LiftedPoint B E G) :
    IsCutPoolFeasible net pool x ↔
      net.IsBaseFeasible x ∧
      (∀ e : E, ∀ H : ℝ, net.currentSqLimit e = some H → net.i2Val x e ≤ H) ∧
      (∀ ac ∈ pool, ac.cut.IsSatisfied net x) := Iff.rfl

/-- Candidate branches for inequality family `τ` at `xBar`: branches in `branches` whose violation
strictly exceeds `eps`, sorted in non-increasing order of violation and truncated to `maxCuts`. -/
noncomputable def selectCandidates (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (τ : CutFamily) (eps : ℝ) (maxCuts : ℕ) (branches : List E) : List E := by
  classical
  let violated := branches.filter (fun e ↦ decide (eps < branchViolation net xBar τ e))
  let sorted := violated.mergeSort
    (fun e₁ e₂ ↦ decide (branchViolation net xBar τ e₂ ≤ branchViolation net xBar τ e₁))
  exact sorted.take maxCuts

/-- Every branch returned by `selectCandidates` belongs to `branches` and has violation strictly
greater than `eps`. -/
theorem mem_selectCandidates {net : PowerNetwork B E G} {xBar : LiftedPoint B E G}
    {τ : CutFamily} {eps : ℝ} {maxCuts : ℕ} {branches : List E} {e : E}
    (he : e ∈ selectCandidates net xBar τ eps maxCuts branches) :
    e ∈ branches ∧ eps < branchViolation net xBar τ e := by
  classical
  dsimp only [selectCandidates] at he
  have he2 := (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take he)
  rw [List.mem_filter] at he2
  exact ⟨he2.1, of_decide_eq_true he2.2⟩

/-- Branches returned by `selectCandidates` are sorted in non-increasing order of violation. -/
theorem selectCandidates_sorted {net : PowerNetwork B E G} {xBar : LiftedPoint B E G}
    {τ : CutFamily} {eps : ℝ} {maxCuts : ℕ} {branches : List E} :
    (selectCandidates net xBar τ eps maxCuts branches).Pairwise
      (fun e₁ e₂ ↦ branchViolation net xBar τ e₂ ≤ branchViolation net xBar τ e₁) := by
  classical
  dsimp only [selectCandidates]
  have hpw := List.pairwise_mergeSort
    (le := fun e₁ e₂ ↦ decide (branchViolation net xBar τ e₂ ≤ branchViolation net xBar τ e₁))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b ↦ Bool.or_eq_true_iff.mpr (by
      rcases le_total (branchViolation net xBar τ b) (branchViolation net xBar τ a) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h)))
    (branches.filter (fun e ↦ decide (eps < branchViolation net xBar τ e)))
  exact hpw.take.imp fun h ↦ of_decide_eq_true h

/-- Builds the combined list of `(τ, e)` separation candidates across all four cut families. -/
noncomputable def selectAllCandidates (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (eps : ℝ) (maxCuts : CutFamily → ℕ) (branches : List E) : List (CutFamily × E) :=
  ([CutFamily.jabr, .i2, .thermalFrom, .thermalTo]).flatMap fun τ ↦
    (selectCandidates net xBar τ eps (maxCuts τ) branches).map (fun e ↦ (τ, e))

/-- Predicate asserting that `pool` already contains a cut on the same branch as `c` that is
$\epsilon_{\mathrm{par}}$-parallel to `c`. -/
def HasParallelCut (epsPar : ℝ) (pool : List (AgedCut E)) (c : BranchLinearCut E) : Prop :=
  ∃ ac ∈ pool, ac.cut.edge = c.edge ∧ IsEpsParallel epsPar c ac.cut

@[simp]
lemma hasParallelCut_iff (epsPar : ℝ) (pool : List (AgedCut E)) (c : BranchLinearCut E) :
    HasParallelCut epsPar pool c ↔
      ∃ ac ∈ pool, ac.cut.edge = c.edge ∧ IsEpsParallel epsPar c ac.cut := Iff.rfl

/-- Sequentially inserts candidate cuts into `pool` at iteration `round`, rejecting each cut that
is $\epsilon_{\mathrm{par}}$-parallel to an incumbent cut on the same branch. -/
noncomputable def addNonParallelCuts (epsPar : ℝ) (round : ℕ)
    (pool : List (AgedCut E)) (cands : List (BranchLinearCut E)) : List (AgedCut E) := by
  classical
  exact cands.foldl
    (fun acc c ↦ if HasParallelCut epsPar acc c then acc else ⟨c, round⟩ :: acc) pool

/-- Every cut in `addNonParallelCuts` either came from `pool` or was inserted from `cands` with
timestamp `round`. -/
theorem mem_addNonParallelCuts {epsPar : ℝ} {round : ℕ}
    {pool : List (AgedCut E)} {cands : List (BranchLinearCut E)} {ac : AgedCut E}
    (hac : ac ∈ addNonParallelCuts epsPar round pool cands) :
    ac ∈ pool ∨ ∃ c ∈ cands, ac = ⟨c, round⟩ := by
  classical
  induction cands generalizing pool with
  | nil => exact Or.inl hac
  | cons c rest ih =>
    dsimp only [addNonParallelCuts, List.foldl_cons] at hac
    rcases ih hac with hstep | ⟨c', hc', rfl⟩
    · split_ifs at hstep with hpar
      · exact Or.inl hstep
      · rcases List.mem_cons.mp hstep with rfl | hmem
        · exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
        · exact Or.inl hmem
    · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', rfl⟩

/-- `addNonParallelCuts` preserves pairwise non-$\epsilon_{\mathrm{par}}$-parallelism on cuts
acting on the same branch. -/
theorem pairwise_addNonParallelCuts {epsPar : ℝ} {round : ℕ}
    {pool : List (AgedCut E)} {cands : List (BranchLinearCut E)}
    (hpw : pool.Pairwise fun a b ↦ ¬ (a.cut.edge = b.cut.edge ∧ IsEpsParallel epsPar a.cut b.cut)) :
    (addNonParallelCuts epsPar round pool cands).Pairwise
      fun a b ↦ ¬ (a.cut.edge = b.cut.edge ∧ IsEpsParallel epsPar a.cut b.cut) := by
  classical
  induction cands generalizing pool with
  | nil => exact hpw
  | cons c rest ih =>
    dsimp only [addNonParallelCuts, List.foldl_cons]
    apply ih
    split_ifs with hpar
    · exact hpw
    · refine List.pairwise_cons.mpr ⟨fun b hb ⟨hedge, hpar'⟩ ↦ ?_, hpw⟩
      exact hpar ⟨b, hb, hedge.symm, hpar'⟩

/-- Removes from `pool` every cut satisfying `ShouldDropCut` at `round` and `xBar`. -/
noncomputable def dropExpiredCuts (net : PowerNetwork B E G) (round tAge : ℕ)
    (epsSlack : ℝ) (xBar : LiftedPoint B E G) (pool : List (AgedCut E)) : List (AgedCut E) := by
  classical
  exact pool.filter (fun ac ↦ !decide (ShouldDropCut net round tAge epsSlack ac xBar))

@[simp]
theorem mem_dropExpiredCuts_iff {net : PowerNetwork B E G} {round tAge : ℕ}
    {epsSlack : ℝ} {xBar : LiftedPoint B E G} {pool : List (AgedCut E)} {ac : AgedCut E} :
    ac ∈ dropExpiredCuts net round tAge epsSlack xBar pool ↔
      ac ∈ pool ∧ ¬ ShouldDropCut net round tAge epsSlack ac xBar := by
  classical
  simp only [dropExpiredCuts, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Candidate cuts produced at `xBar` from a list of `(τ, e)` separation pairs. -/
noncomputable def generatedCandidateCuts (net : PowerNetwork B E G) (xBar : LiftedPoint B E G)
    (selected : List (CutFamily × E)) : List (BranchLinearCut E) :=
  selected.map (fun p ↦ cutOf net xBar p.1 p.2)

/-- One round of cut-pool management: generate candidate cuts at `xBar`, insert those not
$\epsilon_{\mathrm{par}}$-parallel to incumbent cuts, and drop expired slack cuts. -/
noncomputable def updateCutPool (net : PowerNetwork B E G) (epsPar epsSlack : ℝ)
    (tAge round : ℕ) (xBar : LiftedPoint B E G) (selected : List (CutFamily × E))
    (pool : List (AgedCut E)) : List (AgedCut E) :=
  dropExpiredCuts net round tAge epsSlack xBar
    (addNonParallelCuts epsPar round pool (generatedCandidateCuts net xBar selected))

/-- Iterated cut pool after `n` rounds starting from `initPool` with arbitrary primal points
`xSeq` and candidate selections `selSeq`. -/
noncomputable def cutPoolAfterRounds (net : PowerNetwork B E G) (epsPar epsSlack : ℝ)
    (tAge : ℕ) (xSeq : ℕ → LiftedPoint B E G) (selSeq : ℕ → List (CutFamily × E))
    (initPool : List (AgedCut E)) : ℕ → List (AgedCut E)
  | 0 => initPool
  | n + 1 =>
    updateCutPool net epsPar epsSlack tAge n (xSeq n) (selSeq n)
      (cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq initPool n)

@[simp]
lemma cutPoolAfterRounds_zero (net : PowerNetwork B E G) (epsPar epsSlack : ℝ)
    (tAge : ℕ) (xSeq : ℕ → LiftedPoint B E G) (selSeq : ℕ → List (CutFamily × E))
    (initPool : List (AgedCut E)) :
    cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq initPool 0 = initPool := by rfl

@[simp]
lemma cutPoolAfterRounds_succ (net : PowerNetwork B E G) (epsPar epsSlack : ℝ)
    (tAge : ℕ) (xSeq : ℕ → LiftedPoint B E G) (selSeq : ℕ → List (CutFamily × E))
    (initPool : List (AgedCut E)) (n : ℕ) :
    cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq initPool (n + 1) =
      updateCutPool net epsPar epsSlack tAge n (xSeq n) (selSeq n)
        (cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq initPool n) := by rfl

/-- `updateCutPool` preserves the invariant that every cut in the pool is a generated cut on `net`,
independent of the primal point `xBar` used for separation. -/
theorem updateCutPool_generated {net : PowerNetwork B E G} {epsPar epsSlack : ℝ}
    {tAge round : ℕ} {xBar : LiftedPoint B E G} {selected : List (CutFamily × E)}
    {pool : List (AgedCut E)} (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut) :
    ∀ ac ∈ updateCutPool net epsPar epsSlack tAge round xBar selected pool,
      IsGeneratedCut net ac.cut := by
  intro ac hac
  rw [updateCutPool, mem_dropExpiredCuts_iff] at hac
  rcases mem_addNonParallelCuts hac.1 with hold | ⟨c, hc, rfl⟩
  · exact hpool ac hold
  · rw [generatedCandidateCuts, List.mem_map] at hc
    rcases hc with ⟨⟨τ, e⟩, _, rfl⟩
    exact ⟨xBar, τ, e, rfl⟩

/-- `updateCutPool` preserves pairwise non-$\epsilon_{\mathrm{par}}$-parallelism on cuts acting on
the same branch. -/
theorem updateCutPool_pairwise_nonParallel {net : PowerNetwork B E G} {epsPar epsSlack : ℝ}
    {tAge round : ℕ} {xBar : LiftedPoint B E G} {selected : List (CutFamily × E)}
    {pool : List (AgedCut E)}
    (hpw : pool.Pairwise fun a b ↦ ¬ (a.cut.edge = b.cut.edge ∧ IsEpsParallel epsPar a.cut b.cut)) :
    (updateCutPool net epsPar epsSlack tAge round xBar selected pool).Pairwise
      fun a b ↦ ¬ (a.cut.edge = b.cut.edge ∧ IsEpsParallel epsPar a.cut b.cut) :=
  List.Pairwise.filter _ (pairwise_addNonParallelCuts hpw)

/-- After any number of rounds `n`, every cut in `cutPoolAfterRounds` satisfies `IsGeneratedCut`
provided the initial pool does. -/
theorem cutPoolAfterRounds_generated {net : PowerNetwork B E G} {epsPar epsSlack : ℝ}
    {tAge : ℕ} {xSeq : ℕ → LiftedPoint B E G} {selSeq : ℕ → List (CutFamily × E)}
    {initPool : List (AgedCut E)} (hinit : ∀ ac ∈ initPool, IsGeneratedCut net ac.cut) (n : ℕ) :
    ∀ ac ∈ cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq initPool n,
      IsGeneratedCut net ac.cut := by
  induction n with
  | zero => exact hinit
  | succ _ ih => exact updateCutPool_generated ih

/-- After any number of rounds starting from the empty cut pool, no two distinct cuts on the same
branch are $\epsilon_{\mathrm{par}}$-parallel. -/
theorem cutPoolAfterRounds_pairwise_nonParallel {net : PowerNetwork B E G} {epsPar epsSlack : ℝ}
    {tAge : ℕ} {xSeq : ℕ → LiftedPoint B E G} {selSeq : ℕ → List (CutFamily × E)} (n : ℕ) :
    (cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq [] n).Pairwise
      fun a b ↦ ¬ (a.cut.edge = b.cut.edge ∧ IsEpsParallel epsPar a.cut b.cut) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ _ ih => exact updateCutPool_pairwise_nonParallel ih

/-- Every cut pool composed of generated cuts on `net` is a valid linear outer-approximation of the
$i^{(2)}$ SOCP relaxation, independent of the primal points used to separate the cuts. -/
theorem isCutPoolFeasible_of_isI2Feasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hbeta : ∀ e : E, 0 < (net.branch e).i2Beta) (hth : ∀ e : E, 0 ≤ net.thermalLimit e)
    {x : LiftedPoint B E G} {i2 : E → ℝ} (hx : net.IsI2Feasible x i2) :
    IsCutPoolFeasible net pool x := by
  have hx' := (PowerNetwork.isI2Feasible_iff net x i2).mp hx
  refine ⟨hx'.1, fun e H hH ↦ ?_, fun ac hac ↦ ?_⟩
  · rw [← hx'.2.2.1 e]; exact hx'.2.2.2.2.2 e H hH
  · rcases hpool ac hac with ⟨xBar, τ, e, heq⟩
    rw [heq]
    exact cutOf_satisfied_of_isI2Feasible xBar τ e hx (fun _ ↦ hbeta e) (fun _ ↦ hth e)

/-- Every cut pool composed of generated cuts on `net` is a valid linear outer-approximation of
polar ACOPF (preserving the objective value via `PowerNetwork.liftPolar`). -/
theorem isCutPoolFeasible_of_isAcopfFeasible [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hvMin : ∀ k : B, 0 ≤ net.vMin k) (hth : ∀ e : E, 0 ≤ net.thermalLimit e)
    {p : PolarPoint B G} (hp : net.IsAcopfFeasible p)
    (hcur : ∀ e : E, ∀ H : ℝ, net.currentSqLimit e = some H → net.polarCurrentSq p e ≤ H) :
    IsCutPoolFeasible net pool (net.liftPolar p) := by
  have hjabr := net.isJabrFeasible_liftPolar hvMin hp
  have hi2 := (PowerNetwork.isI2Feasible_iff _ _ _).mp (net.isI2Feasible_liftPolar hvMin hp hcur)
  refine ⟨hi2.1, fun e H hH ↦ ?_, fun ac hac ↦ ?_⟩
  · rw [← hi2.2.2.1 e]; exact hi2.2.2.2.2.2 e H hH
  · rcases hpool ac hac with ⟨xBar, τ, e, heq⟩
    rw [heq]
    exact cutOf_satisfied_of_isJabrFeasible xBar τ e hjabr (fun _ ↦ hth e)

/-- Soundness invariant across every round `n` of the cutting-plane algorithm starting from $M_0$:
independent of the quality or optimality of the primal points `xSeq`, the dynamic linear
relaxation at round `n` outer-approximates both the $i^{(2)}$ SOCP and polar ACOPF, and every
lower bound on the linear relaxation yields a valid lower bound on both problems. -/
theorem cuttingPlane_round_sound [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {epsPar epsSlack : ℝ} {tAge : ℕ}
    (xSeq : ℕ → LiftedPoint B E G) (selSeq : ℕ → List (CutFamily × E)) (n : ℕ)
    (hvMin : ∀ k : B, 0 ≤ net.vMin k) (hbeta : ∀ e : E, 0 < (net.branch e).i2Beta)
    (hth : ∀ e : E, 0 ≤ net.thermalLimit e) :
    let pool := cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq [] n
    (∀ x i2, net.IsI2Feasible x i2 → IsCutPoolFeasible net pool x) ∧
    (∀ p, net.IsAcopfFeasible p →
      (∀ e H, net.currentSqLimit e = some H → net.polarCurrentSq p e ≤ H) →
      IsCutPoolFeasible net pool (net.liftPolar p)) ∧
    (∀ lb : ℝ, (∀ x, IsCutPoolFeasible net pool x → lb ≤ net.objective x.pGen) →
      (∀ x i2, net.IsI2Feasible x i2 → lb ≤ net.objective x.pGen) ∧
      (∀ p, net.IsAcopfFeasible p →
        (∀ e H, net.currentSqLimit e = some H → net.polarCurrentSq p e ≤ H) →
        lb ≤ net.objective p.pGen)) := by
  have hgen := cutPoolAfterRounds_generated (net := net) (epsPar := epsPar)
    (epsSlack := epsSlack) (tAge := tAge) (xSeq := xSeq) (selSeq := selSeq)
    (initPool := []) (fun _ h ↦ nomatch h) n
  have hi2 : ∀ x i2, net.IsI2Feasible x i2 →
      IsCutPoolFeasible net (cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq [] n) x :=
    fun _ _ hx ↦ isCutPoolFeasible_of_isI2Feasible hgen hbeta hth hx
  have hac : ∀ p, net.IsAcopfFeasible p →
      (∀ e H, net.currentSqLimit e = some H → net.polarCurrentSq p e ≤ H) →
      IsCutPoolFeasible net (cutPoolAfterRounds net epsPar epsSlack tAge xSeq selSeq [] n)
        (net.liftPolar p) :=
    fun _ hp hcur ↦ isCutPoolFeasible_of_isAcopfFeasible hgen hvMin hth hp hcur
  refine ⟨hi2, hac, fun lb hlb ↦ ⟨fun x i2 hx ↦ hlb x (hi2 x i2 hx), fun p hp hcur ↦ ?_⟩⟩
  have hle := hlb (net.liftPolar p) (hac p hp hcur)
  rwa [net.objective_liftPolar p] at hle

/-- One-step stalling counter update: increments `r` if the objective increase `z - z0` falls
strictly below `z0 * epsFtol`, and resets to `0` otherwise. -/
noncomputable def updateStallCount (r : ℕ) (z0 z epsFtol : ℝ) : ℕ := by
  classical
  exact if z - z0 < z0 * epsFtol then r + 1 else 0

/-- `updateStallCount` increments `r` when relative objective improvement falls short. -/
lemma updateStallCount_eq_succ {r : ℕ} {z0 z epsFtol : ℝ} (h : z - z0 < z0 * epsFtol) :
    updateStallCount r z0 z epsFtol = r + 1 := by
  classical
  dsimp only [updateStallCount]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- `updateStallCount` resets to `0` when relative objective improvement meets the threshold. -/
lemma updateStallCount_eq_zero {r : ℕ} {z0 z epsFtol : ℝ} (h : z0 * epsFtol ≤ z - z0) :
    updateStallCount r z0 z epsFtol = 0 := by
  classical
  dsimp only [updateStallCount]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Reference objective value before step `n` given initial value `zInit` and sequence `zSeq`. -/
def prevObjValue (zSeq : ℕ → ℝ) (zInit : ℝ) : ℕ → ℝ
  | 0 => zInit
  | k + 1 => zSeq k

@[simp] lemma prevObjValue_zero (zSeq : ℕ → ℝ) (zInit : ℝ) :
    prevObjValue zSeq zInit 0 = zInit := by rfl

@[simp] lemma prevObjValue_succ (zSeq : ℕ → ℝ) (zInit : ℝ) (k : ℕ) :
    prevObjValue zSeq zInit (k + 1) = zSeq k := by rfl

/-- Stalling counter after `n` iterations starting from `(zInit, rInit)` with objective values
`zSeq`. -/
noncomputable def stallCountAfter (epsFtol : ℝ) (zSeq : ℕ → ℝ) (zInit : ℝ) (rInit : ℕ) : ℕ → ℕ
  | 0 => rInit
  | n + 1 =>
    updateStallCount (stallCountAfter epsFtol zSeq zInit rInit n)
      (prevObjValue zSeq zInit n) (zSeq n) epsFtol

@[simp] lemma stallCountAfter_zero (epsFtol : ℝ) (zSeq : ℕ → ℝ) (zInit : ℝ) (rInit : ℕ) :
    stallCountAfter epsFtol zSeq zInit rInit 0 = rInit := by rfl

@[simp] lemma stallCountAfter_succ (epsFtol : ℝ) (zSeq : ℕ → ℝ) (zInit : ℝ) (rInit n : ℕ) :
    stallCountAfter epsFtol zSeq zInit rInit (n + 1) =
      updateStallCount (stallCountAfter epsFtol zSeq zInit rInit n)
        (prevObjValue zSeq zInit n) (zSeq n) epsFtol := by rfl

/-- Sufficient relative improvement at step `n` resets the stalling counter to zero. -/
theorem stallCount_reset_of_improvement {epsFtol : ℝ} {zSeq : ℕ → ℝ} {zInit : ℝ} {rInit n : ℕ}
    (himp : prevObjValue zSeq zInit n * epsFtol ≤ zSeq n - prevObjValue zSeq zInit n) :
    stallCountAfter epsFtol zSeq zInit rInit (n + 1) = 0 :=
  updateStallCount_eq_zero himp

/-- Termination of the stalling-counter rule: if `tFtol` consecutive iterations starting at `m`
fail the relative improvement threshold, the stalling counter reaches at least `tFtol`. -/
theorem stall_terminates {epsFtol : ℝ} {zSeq : ℕ → ℝ} {zInit : ℝ} {rInit m tFtol : ℕ}
    (hstall : ∀ k < tFtol,
      zSeq (m + k) - prevObjValue zSeq zInit (m + k) < prevObjValue zSeq zInit (m + k) * epsFtol) :
    tFtol ≤ stallCountAfter epsFtol zSeq zInit rInit (m + tFtol) := by
  have hadd : ∀ j ≤ tFtol,
      stallCountAfter epsFtol zSeq zInit rInit (m + j) =
        stallCountAfter epsFtol zSeq zInit rInit m + j := by
    intro j hj
    induction j with
    | zero => simp
    | succ k ih =>
      have hk : k < tFtol := Nat.lt_of_succ_le hj
      have hprev := ih (Nat.le_of_lt hk)
      rw [show m + (k + 1) = (m + k) + 1 by omega]
      dsimp only [stallCountAfter]
      rw [updateStallCount_eq_succ (hstall k hk), hprev]
      omega
  have hfinal := hadd tFtol le_rfl
  omega

end CutManagement

/-! ### Warm-start soundness under perturbations and branch shut-off contingencies -/

section WarmStart
variable {B E G : Type*}

/-- `jabrCutOf` is invariant under arbitrary network perturbations preserving the endpoints. -/
theorem jabrCutOf_eq_of_endpoints {net net' : PowerNetwork B E G} (xBar : LiftedPoint B E G)
    (e : E) (hfrom : net'.fromBus e = net.fromBus e) (hto : net'.toBus e = net.toBus e) :
    jabrCutOf net' xBar e = jabrCutOf net xBar e := by
  ext <;> simp [jabrCutOf, hfrom, hto]

/-- `i2CutOf` is invariant under arbitrary network perturbations preserving the branch endpoints
and $\pi$-model admittance parameters. -/
theorem i2CutOf_eq_of_branch {net net' : PowerNetwork B E G} (xBar : LiftedPoint B E G) (e : E)
    (hfrom : net'.fromBus e = net.fromBus e) (hto : net'.toBus e = net.toBus e)
    (hbr : net'.branch e = net.branch e) :
    i2CutOf net' xBar e = i2CutOf net xBar e := by
  have hi2 : net'.i2Val xBar e = net.i2Val xBar e := by
    rw [PowerNetwork.i2Val_def, PowerNetwork.i2Val_def, hfrom, hto, hbr]
  ext <;> simp [i2CutOf, hfrom, hbr, hi2]

/-- Every rotated-cone cut generated on `net` remains a rotated-cone cut on any perturbed network
`net'` sharing the same topology and branch admittance parameters, regardless of arbitrary changes
to loads, generator limits, voltage limits, thermal limits, current limits, angle limits, or
costs. -/
theorem isRotatedConeCut_transfer {net net' : PowerNetwork B E G} {cut : BranchLinearCut E}
    (hcut : IsRotatedConeCut net cut)
    (hfrom : ∀ e : E, net'.fromBus e = net.fromBus e)
    (hto : ∀ e : E, net'.toBus e = net.toBus e)
    (hbr : ∀ e : E, net'.branch e = net.branch e) :
    IsRotatedConeCut net' cut := by
  rcases hcut with ⟨xBar, e, rfl | rfl⟩
  · exact ⟨xBar, e, Or.inl (jabrCutOf_eq_of_endpoints xBar e (hfrom e) (hto e)).symm⟩
  · exact ⟨xBar, e, Or.inr (i2CutOf_eq_of_branch xBar e (hfrom e) (hto e) (hbr e)).symm⟩

/-- Warm-start soundness for rotated-cone cut pools under arbitrary changes to loads, generator
limits, voltage limits, thermal limits, current limits, angle limits, and generation costs. -/
theorem warmstart_rotatedCone_arbitrary_limits [Fintype E] [Fintype G] [DecidableEq B]
    {net net' : PowerNetwork B E G} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsRotatedConeCut net ac.cut)
    (hfrom : ∀ e : E, net'.fromBus e = net.fromBus e)
    (hto : ∀ e : E, net'.toBus e = net.toBus e)
    (hbr : ∀ e : E, net'.branch e = net.branch e)
    (hbeta : ∀ e : E, 0 < (net.branch e).i2Beta)
    {x : LiftedPoint B E G} {i2 : E → ℝ} (hx : net'.IsI2Feasible x i2) :
    IsCutPoolFeasible net' pool x := by
  have hx' := (PowerNetwork.isI2Feasible_iff net' x i2).mp hx
  refine ⟨hx'.1, fun e H hH ↦ ?_, fun ac hac ↦ ?_⟩
  · rw [← hx'.2.2.1 e]; exact hx'.2.2.2.2.2 e H hH
  · rcases isRotatedConeCut_transfer (hpool ac hac) hfrom hto hbr with ⟨xBar, e, heq | heq⟩
    · rw [heq]
      exact cutOf_satisfied_of_isI2Feasible xBar .jabr e hx (fun _ ↦ by rw [hbr e]; exact hbeta e)
        (fun h ↦ by rcases h with h | h <;> cases h)
    · rw [heq]
      exact cutOf_satisfied_of_isI2Feasible xBar .i2 e hx (fun h ↦ by cases h)
        (fun h ↦ by rcases h with h | h <;> cases h)

/-- A from-bus thermal cut computed on `net` remains valid on `net'` whenever
`0 ≤ net'.thermalLimit e ≤ net.thermalLimit e`. -/
theorem thermalFromCutOf_satisfied_perturbed {net net' : PowerNetwork B E G}
    (xBar : LiftedPoint B E G) (e : E)
    (hth_nn : 0 ≤ net'.thermalLimit e) (hth_le : net'.thermalLimit e ≤ net.thermalLimit e)
    {x : LiftedPoint B E G} (hlim : x.pFrom e ^ 2 + x.qFrom e ^ 2 ≤ net'.thermalLimit e ^ 2) :
    (thermalFromCutOf net xBar e).IsSatisfied net' x := by
  rw [BranchLinearCut.isSatisfied_iff]
  have hlhs : (thermalFromCutOf net xBar e).lhs net' x =
      xBar.pFrom e * x.pFrom e + xBar.qFrom e * x.qFrom e := by
    dsimp only [thermalFromCutOf]; rw [BranchLinearCut.lhs_apply]; ring
  rw [hlhs]
  exact thermal_cut_valid_scalar (le_trans hth_nn hth_le) (xBar.pFrom e) (xBar.qFrom e)
    (le_trans hlim (by nlinarith))

/-- A to-bus thermal cut computed on `net` remains valid on `net'` whenever
`0 ≤ net'.thermalLimit e ≤ net.thermalLimit e`. -/
theorem thermalToCutOf_satisfied_perturbed {net net' : PowerNetwork B E G}
    (xBar : LiftedPoint B E G) (e : E)
    (hth_nn : 0 ≤ net'.thermalLimit e) (hth_le : net'.thermalLimit e ≤ net.thermalLimit e)
    {x : LiftedPoint B E G} (hlim : x.pTo e ^ 2 + x.qTo e ^ 2 ≤ net'.thermalLimit e ^ 2) :
    (thermalToCutOf net xBar e).IsSatisfied net' x := by
  rw [BranchLinearCut.isSatisfied_iff]
  have hlhs : (thermalToCutOf net xBar e).lhs net' x =
      xBar.pTo e * x.pTo e + xBar.qTo e * x.qTo e := by
    dsimp only [thermalToCutOf]; rw [BranchLinearCut.lhs_apply]; ring
  rw [hlhs]
  exact thermal_cut_valid_scalar (le_trans hth_nn hth_le) (xBar.pTo e) (xBar.qTo e)
    (le_trans hlim (by nlinarith))

/-- Warm-start soundness under arbitrary load, generator-limit, voltage-limit, angle-limit, and
cost perturbations (preserving branch topology, admittances, and non-increased nonnegative thermal
limits): every cut pool generated on `net` yields a valid linear relaxation of both `net'`'s
$i^{(2)}$ SOCP and polar ACOPF. -/
theorem warmstart_valid_load_gen_perturbation [Fintype E] [Fintype G] [DecidableEq B]
    {net net' : PowerNetwork B E G} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hfrom : ∀ e : E, net'.fromBus e = net.fromBus e)
    (hto : ∀ e : E, net'.toBus e = net.toBus e)
    (hbr : ∀ e : E, net'.branch e = net.branch e)
    (hth_nn : ∀ e : E, 0 ≤ net'.thermalLimit e)
    (hth_le : ∀ e : E, net'.thermalLimit e ≤ net.thermalLimit e)
    (hbeta : ∀ e : E, 0 < (net.branch e).i2Beta)
    (hvMin' : ∀ k : B, 0 ≤ net'.vMin k) :
    (∀ x i2, net'.IsI2Feasible x i2 → IsCutPoolFeasible net' pool x) ∧
    (∀ p, net'.IsAcopfFeasible p →
      (∀ e H, net'.currentSqLimit e = some H → net'.polarCurrentSq p e ≤ H) →
      IsCutPoolFeasible net' pool (net'.liftPolar p)) := by
  have hsat_i2 : ∀ x i2, net'.IsI2Feasible x i2 → IsCutPoolFeasible net' pool x := by
    intro x i2 hx
    have hx' := (PowerNetwork.isI2Feasible_iff net' x i2).mp hx
    refine ⟨hx'.1, fun e H hH ↦ ?_, fun ac hac ↦ ?_⟩
    · rw [← hx'.2.2.1 e]; exact hx'.2.2.2.2.2 e H hH
    · rcases hpool ac hac with ⟨xBar, τ, e, heq⟩
      rw [heq]
      cases τ with
      | jabr =>
        rw [cutOf_jabr, ← jabrCutOf_eq_of_endpoints xBar e (hfrom e) (hto e)]
        exact cutOf_satisfied_of_isI2Feasible xBar .jabr e hx
          (fun _ ↦ by rw [hbr e]; exact hbeta e) (fun h ↦ by rcases h with h | h <;> cases h)
      | i2 =>
        rw [cutOf_i2, ← i2CutOf_eq_of_branch xBar e (hfrom e) (hto e) (hbr e)]
        exact cutOf_satisfied_of_isI2Feasible xBar .i2 e hx (fun h ↦ by cases h)
          (fun h ↦ by rcases h with h | h <;> cases h)
      | thermalFrom =>
        exact thermalFromCutOf_satisfied_perturbed xBar e (hth_nn e) (hth_le e)
          (le_trans (le_max_left _ _) (hx'.2.1 e))
      | thermalTo =>
        exact thermalToCutOf_satisfied_perturbed xBar e (hth_nn e) (hth_le e)
          (le_trans (le_max_right _ _) (hx'.2.1 e))
  exact ⟨hsat_i2, fun p hp hcur ↦
    hsat_i2 (net'.liftPolar p) (net'.polarCurrentSq p)
      (net'.isI2Feasible_liftPolar hvMin' hp hcur)⟩

/-- Warm-start infeasibility certificate: if the warm-started linear relaxation on a perturbed
network `net'` is infeasible, then `net'` is provably infeasible for both the $i^{(2)}$ SOCP and
polar ACOPF. -/
theorem warmstart_infeasible_certificate [Fintype E] [Fintype G] [DecidableEq B]
    {net net' : PowerNetwork B E G} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hfrom : ∀ e : E, net'.fromBus e = net.fromBus e)
    (hto : ∀ e : E, net'.toBus e = net.toBus e)
    (hbr : ∀ e : E, net'.branch e = net.branch e)
    (hth_nn : ∀ e : E, 0 ≤ net'.thermalLimit e)
    (hth_le : ∀ e : E, net'.thermalLimit e ≤ net.thermalLimit e)
    (hbeta : ∀ e : E, 0 < (net.branch e).i2Beta)
    (hvMin' : ∀ k : B, 0 ≤ net'.vMin k)
    (hinfeas : ¬ ∃ x : LiftedPoint B E G, IsCutPoolFeasible net' pool x) :
    (¬ ∃ x i2, net'.IsI2Feasible x i2) ∧
    (¬ ∃ p : PolarPoint B G, net'.IsAcopfFeasible p ∧
      ∀ e H, net'.currentSqLimit e = some H → net'.polarCurrentSq p e ≤ H) := by
  obtain ⟨hi2, hac⟩ := warmstart_valid_load_gen_perturbation hpool hfrom hto hbr
    hth_nn hth_le hbeta hvMin'
  exact ⟨fun ⟨x, i2, hx⟩ ↦ hinfeas ⟨x, hi2 x i2 hx⟩,
    fun ⟨p, hp, hcur⟩ ↦ hinfeas ⟨net'.liftPolar p, hac p hp hcur⟩⟩

/-! ### Branch shut-off contingency and active-branch cut filtering -/

/-- Network restricted to the operational branches `{e : E // active e = true}`. -/
def PowerNetwork.restrictBranches (net : PowerNetwork B E G) (active : E → Bool) :
    PowerNetwork B {e : E // active e = true} G where
  fromBus e := net.fromBus e.1
  toBus e := net.toBus e.1
  genBus := net.genBus
  pLoad := net.pLoad
  qLoad := net.qLoad
  vMin := net.vMin
  vMax := net.vMax
  pMin := net.pMin
  pMax := net.pMax
  qMin := net.qMin
  qMax := net.qMax
  cost := net.cost
  branch e := net.branch e.1
  thermalLimit e := net.thermalLimit e.1
  angleLimit e := net.angleLimit e.1
  currentSqLimit e := net.currentSqLimit e.1

@[simp] lemma PowerNetwork.restrictBranches_fromBus (net : PowerNetwork B E G) (active : E → Bool)
    (e : {e : E // active e = true}) : (net.restrictBranches active).fromBus e = net.fromBus e.1 :=
  by rfl
@[simp] lemma PowerNetwork.restrictBranches_toBus (net : PowerNetwork B E G) (active : E → Bool)
    (e : {e : E // active e = true}) : (net.restrictBranches active).toBus e = net.toBus e.1 :=
  by rfl
@[simp] lemma PowerNetwork.restrictBranches_branch (net : PowerNetwork B E G) (active : E → Bool)
    (e : {e : E // active e = true}) : (net.restrictBranches active).branch e = net.branch e.1 :=
  by rfl
@[simp] lemma PowerNetwork.restrictBranches_thermalLimit (net : PowerNetwork B E G)
    (active : E → Bool) (e : {e : E // active e = true}) :
    (net.restrictBranches active).thermalLimit e = net.thermalLimit e.1 := by rfl
@[simp] lemma PowerNetwork.restrictBranches_vMin (net : PowerNetwork B E G) (active : E → Bool) :
    (net.restrictBranches active).vMin = net.vMin := by rfl
@[simp] lemma PowerNetwork.restrictBranches_currentSqLimit (net : PowerNetwork B E G)
    (active : E → Bool) (e : {e : E // active e = true}) :
    (net.restrictBranches active).currentSqLimit e = net.currentSqLimit e.1 := by rfl

/-- Restriction of a lifted point to the operational branches `{e : E // active e = true}`. -/
def LiftedPoint.restrictBranches (active : E → Bool) (x : LiftedPoint B E G) :
    LiftedPoint B {e : E // active e = true} G where
  vSq := x.vSq
  c e := x.c e.1
  s e := x.s e.1
  pFrom e := x.pFrom e.1
  pTo e := x.pTo e.1
  qFrom e := x.qFrom e.1
  qTo e := x.qTo e.1
  pGen := x.pGen
  qGen := x.qGen

/-- Re-indexes a branch linear cut on an active branch to `{e : E // active e = true}`. -/
def BranchLinearCut.restrictEdge {active : E → Bool}
    (cut : BranchLinearCut E) (h : active cut.edge = true) :
    BranchLinearCut {e : E // active e = true} :=
  ⟨⟨cut.edge, h⟩, cut.cVk, cut.cVm, cut.cC, cut.cS,
    cut.cPf, cut.cQf, cut.cPt, cut.cQt, cut.rhs⟩

/-- Filters an aged cut pool for a branch shut-off contingency, keeping only cuts on operational
branches (`active ac.cut.edge = true`) and skipping all cuts on inactive branches. -/
def filterActiveCuts (active : E → Bool) :
    List (AgedCut E) → List (AgedCut {e : E // active e = true})
  | [] => []
  | ac :: rest =>
    if h : active ac.cut.edge = true then
      ⟨ac.cut.restrictEdge h, ac.addedRound⟩ :: filterActiveCuts active rest
    else
      filterActiveCuts active rest

/-- Membership characterization for `filterActiveCuts`. -/
theorem mem_filterActiveCuts_iff {active : E → Bool} {pool : List (AgedCut E)}
    {ac' : AgedCut {e : E // active e = true}} :
    ac' ∈ filterActiveCuts active pool ↔
      ∃ (ac : AgedCut E) (h : active ac.cut.edge = true),
        ac ∈ pool ∧ ac' = ⟨ac.cut.restrictEdge h, ac.addedRound⟩ := by
  induction pool with
  | nil => simp [filterActiveCuts]
  | cons ac rest ih =>
    dsimp only [filterActiveCuts]
    split_ifs with h
    · constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact ⟨ac, h, List.mem_cons_self, rfl⟩
        · rcases ih.mp hrest with ⟨ac0, h0, hmem0, rfl⟩
          exact ⟨ac0, h0, List.mem_cons_of_mem ac hmem0, rfl⟩
      · rintro ⟨ac0, h0, hmem0, rfl⟩
        rcases List.mem_cons.mp hmem0 with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mpr ⟨ac0, h0, hrest, rfl⟩)
    · constructor
      · intro hrest
        rcases ih.mp hrest with ⟨ac0, h0, hmem0, rfl⟩
        exact ⟨ac0, h0, List.mem_cons_of_mem ac hmem0, rfl⟩
      · rintro ⟨ac0, h0, hmem0, rfl⟩
        rcases List.mem_cons.mp hmem0 with rfl | hrest
        · exact absurd h0 h
        · exact ih.mpr ⟨ac0, h0, hrest, rfl⟩

private lemma restrictEdge_cutOf (net : PowerNetwork B E G) (active : E → Bool)
    (xBar : LiftedPoint B E G) (τ : CutFamily) (e : E) (h : active e = true) :
    (cutOf net xBar τ e).restrictEdge (by rw [cutOf_edge]; exact h) =
      cutOf (net.restrictBranches active) (xBar.restrictBranches active) τ ⟨e, h⟩ := by
  cases τ with
  | jabr => ext <;> rfl
  | i2 =>
    have hi2 : (net.restrictBranches active).i2Val (xBar.restrictBranches active) ⟨e, h⟩ =
        net.i2Val xBar e := by
      rw [PowerNetwork.i2Val_def, PowerNetwork.i2Val_def]; rfl
    ext
    all_goals
      first
      | rfl
      | (dsimp only [cutOf, i2CutOf, BranchLinearCut.restrictEdge]; rw [hi2]; rfl)
  | thermalFrom => ext <;> rfl
  | thermalTo => ext <;> rfl

/-- Filtering a generated cut pool to active branches yields a generated cut pool on the restricted
network `net.restrictBranches active`. -/
theorem filterActiveCuts_generated {net : PowerNetwork B E G} {active : E → Bool}
    {pool : List (AgedCut E)} (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut) :
    ∀ ac' ∈ filterActiveCuts active pool,
      IsGeneratedCut (net.restrictBranches active) ac'.cut := by
  intro ac' hac'
  rcases mem_filterActiveCuts_iff.mp hac' with ⟨⟨cut, addedRound⟩, hact, hmem, rfl⟩
  rcases hpool ⟨cut, addedRound⟩ hmem with ⟨xBar, τ, e, heq⟩
  dsimp only at heq hact ⊢
  subst heq
  have he : active e = true := by simpa [cutOf_edge] using hact
  exact ⟨xBar.restrictBranches active, τ, ⟨e, he⟩, restrictEdge_cutOf net active xBar τ e he⟩

/-- Warm-start soundness under branch shut-off contingencies for the $i^{(2)}$ SOCP: loading
`filterActiveCuts active pool` into `net.restrictBranches active` yields a valid linear relaxation
of `(net.restrictBranches active).IsI2Feasible`. -/
theorem warmstart_valid_branch_outage_i2 [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {active : E → Bool} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hbeta : ∀ e : E, active e = true → 0 < (net.branch e).i2Beta)
    (hth : ∀ e : E, active e = true → 0 ≤ net.thermalLimit e)
    {x' : LiftedPoint B {e : E // active e = true} G}
    {i2' : {e : E // active e = true} → ℝ}
    (hx' : (net.restrictBranches active).IsI2Feasible x' i2') :
    IsCutPoolFeasible (net.restrictBranches active) (filterActiveCuts active pool) x' :=
  isCutPoolFeasible_of_isI2Feasible (filterActiveCuts_generated hpool)
    (fun e ↦ hbeta e.1 e.2) (fun e ↦ hth e.1 e.2) hx'

/-- Warm-start soundness under branch shut-off contingencies for polar ACOPF: loading
`filterActiveCuts active pool` into `net.restrictBranches active` yields a valid linear relaxation
of `(net.restrictBranches active).IsAcopfFeasible`. -/
theorem warmstart_valid_branch_outage_acopf [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {active : E → Bool} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hvMin : ∀ k : B, 0 ≤ net.vMin k)
    (hth : ∀ e : E, active e = true → 0 ≤ net.thermalLimit e)
    {p : PolarPoint B G} (hp : (net.restrictBranches active).IsAcopfFeasible p)
    (hcur : ∀ e : {e : E // active e = true}, ∀ H : ℝ,
      (net.restrictBranches active).currentSqLimit e = some H →
      (net.restrictBranches active).polarCurrentSq p e ≤ H) :
    IsCutPoolFeasible (net.restrictBranches active) (filterActiveCuts active pool)
      ((net.restrictBranches active).liftPolar p) :=
  isCutPoolFeasible_of_isAcopfFeasible (filterActiveCuts_generated hpool)
    hvMin (fun e ↦ hth e.1 e.2) hp hcur

/-- Infeasibility certificate under branch shut-off contingencies: if the warm-started linear
relaxation on `net.restrictBranches active` is infeasible, then the contingency network is provably
infeasible for both the $i^{(2)}$ SOCP and polar ACOPF. -/
theorem warmstart_branch_outage_infeasible_certificate [Fintype E] [Fintype G] [DecidableEq B]
    {net : PowerNetwork B E G} {active : E → Bool} {pool : List (AgedCut E)}
    (hpool : ∀ ac ∈ pool, IsGeneratedCut net ac.cut)
    (hvMin : ∀ k : B, 0 ≤ net.vMin k)
    (hbeta : ∀ e : E, active e = true → 0 < (net.branch e).i2Beta)
    (hth : ∀ e : E, active e = true → 0 ≤ net.thermalLimit e)
    (hinfeas : ¬ ∃ x', IsCutPoolFeasible (net.restrictBranches active)
      (filterActiveCuts active pool) x') :
    (¬ ∃ x' i2', (net.restrictBranches active).IsI2Feasible x' i2') ∧
    (¬ ∃ p : PolarPoint B G, (net.restrictBranches active).IsAcopfFeasible p ∧
      ∀ e : {e : E // active e = true}, ∀ H : ℝ,
        (net.restrictBranches active).currentSqLimit e = some H →
        (net.restrictBranches active).polarCurrentSq p e ≤ H) :=
  ⟨fun ⟨x', _, hx'⟩ ↦
      hinfeas ⟨x', warmstart_valid_branch_outage_i2 hpool hbeta hth hx'⟩,
    fun ⟨p, hp, hcur⟩ ↦
      hinfeas ⟨(net.restrictBranches active).liftPolar p,
        warmstart_valid_branch_outage_acopf hpool hvMin hth hp hcur⟩⟩

end WarmStart

end Papers.arxiv_2403_08800
