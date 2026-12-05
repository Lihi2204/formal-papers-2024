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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_08800.Acopf

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jabr and i2 Relaxation Equivalence, Rotated-Cone Outer Cuts, and Active-Power Losses

This module formalizes the theoretical comparison between the Jabr and $i^{(2)}$ second-order cone
relaxations of ACOPF, the rotated-cone rewriting into a standard second-order cone with generic
outer-envelope cuts, and the derivation of nonnegative active-power loss inequalities from the
Jabr relaxation in Sections II.C.2, III.A.1, Appendix A, and Appendix C of Bienstock and Villagra
(`arXiv:2403.08800`).

## Main declarations

- `Papers.arxiv_2403_08800.jabr_implies_i2_branch`,
  `Papers.arxiv_2403_08800.i2_implies_jabr_branch`,
  `Papers.arxiv_2403_08800.branch_jabr_iff_i2`: branch-level equivalence between the Jabr
  rotated-cone inequality and the $i^{(2)}$ rotated-cone system for any $\pi$-model branch with
  nonzero series admittance and nonzero tap ratio.
- `Papers.arxiv_2403_08800.prop_jabr_implies_i2_of_unbounded`,
  `Papers.arxiv_2403_08800.prop_i2_implies_jabr`,
  `Papers.arxiv_2403_08800.prop_jabr_iff_i2_of_unbounded`,
  `Papers.arxiv_2403_08800.jabrOptVal`, `Papers.arxiv_2403_08800.i2OptVal`,
  `Papers.arxiv_2403_08800.jabrOptVal_le_i2OptVal`,
  `Papers.arxiv_2403_08800.jabrOptVal_eq_i2OptVal_of_unbounded`: network-level equivalence when
  $i^{(2)}$ is not upper bounded and dominance of $i^{(2)}$ over Jabr in general.
- `Papers.arxiv_2403_08800.twoBusStrictNetwork`,
  `Papers.arxiv_2403_08800.twoBusStrictNetwork_acopf_lifts_to_i2`,
  `Papers.arxiv_2403_08800.twoBusStrictNetwork_i2_obj_ge_half`,
  `Papers.arxiv_2403_08800.prop_i2_strictly_stronger_witness`,
  `Papers.arxiv_2403_08800.appendixA_iis_inconsistent`: explicit two-bus separation witness
  proving strict inequality between the Jabr and $i^{(2)}$ optimal values under the
  thermal-derived squared-current upper bound (preserving polar ACOPF relaxation soundness),
  together with direct inconsistency of the six-constraint Appendix A subsystem.
- `Papers.arxiv_2403_08800.rotated_cone_iff_norm_le`,
  `Papers.arxiv_2403_08800.rotated_cone_iff_mem_secondOrderCone`,
  `Papers.arxiv_2403_08800.rotated_cone_generic_outer_cut`,
  `Papers.arxiv_2403_08800.jabr_outer_envelope_nonneg`: second-order-cone reformulation of the
  four-dimensional rotated cone and its linear outer-envelope cuts.
- `Papers.arxiv_2403_08800.active_loss_conic_combination`,
  `Papers.arxiv_2403_08800.prop_jabr_outer_active_loss_nonneg`,
  `Papers.arxiv_2403_08800.prop_jabrouter_branch`,
  `Papers.arxiv_2403_08800.prop_jabrouter_of_le_sqrt`,
  `Papers.arxiv_2403_08800.prop_jabrouter_iff_sqrt`,
  `Papers.arxiv_2403_08800.prop_jabrouter_passive_piBranch`: repaired active-power loss theorem,
  sharp geometric-mean characterization via a single rotated-cone outer-envelope cut, and
  specialization to passive non-phase-shifting $\pi$-model branches.
- `Papers.arxiv_2403_08800.prop_jabrouter_verbatim_counterexample`,
  `Papers.arxiv_2403_08800.prop_jabrouter_appendixC_step_counterexample`: compiling
  counterexamples documenting the missing $G_{mm}$ hypothesis in Proposition 2 and the
  sign-sensitive intermediate lower bound in Appendix C.

## Source correspondence

Corresponds to `paper_cdc.tex` (`arXiv:2403.08800`):
- Section II.C.2 (line 238) and Proposition 1 (`prop:i2_stronger_than_jabr`, lines 240–245):
  equivalence of the Jabr and $i^{(2)}$ relaxations without upper bounds on $i^{(2)}$, and strict
  strengthening under upper bounds.
- Appendix A (`appendix:i2strongerjabr`, lines 1011–1025): six-constraint Gurobi Irreducible
  Inconsistent Subsystem (IIS) for `case1354pegase`.
- Section III.A.1 (`eq:genericrotated`, `eq:rotatedrewrite`, `eq:genericouter`, lines 273–287):
  rotated-cone SOC rewrite `(11)` and generic outer-envelope cuts `(12)`.
- Section III.A.1, Proposition 2 (`prop:jabrouter`, lines 288–293) and Appendix C
  (`appendix:jabrouter`, `loss:3`, lines 1056–1062): active-power loss inequality from Jabr
  outer-envelope cuts.

## Formalization Notes

In Proposition 2 (`prop:jabrouter`) of `arXiv:2403.08800`, the stated condition
$G_{kk} > 0 > G_{km} = G_{mk} \ge -G_{kk}$ and $B_{km} = B_{mk}$ omits a matching bound involving
$G_{mm}$; on the $\pi$-model branch $(g, b, g^{\mathrm{sh}}, b^{\mathrm{sh}}, \tau, \sigma) =
(3/2, 0, -1, 0, 1/2, 0)$ (where $G_{kk} = 4, G_{mm} = 1, G_{km} = G_{mk} = -3$), all verbatim
hypotheses hold while $P_{km} + P_{mk} = -1 < 0$ at flat voltages
(`prop_jabrouter_verbatim_counterexample`). Moreover, Appendix C's intermediate step
$P_{km} + P_{mk} \ge \min\{G_{kk}, G_{mm}\}(v_k^{(2)} + v_m^{(2)} - 2 c_{km})$ reverses when
$c_{km} < 0$ even on a passive symmetric shunt line
(`prop_jabrouter_appendixC_step_counterexample`). Both issues are resolved by
`prop_jabr_outer_active_loss_nonneg` (under $G_{km} \ge -\min\{G_{kk}, G_{mm}\}$) and sharply
characterized by `prop_jabrouter_iff_sqrt` ($-G_{km} \le \sqrt{G_{kk} G_{mm}}$). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_08800

/-! ### Branch-Level and Network-Level Equivalence of Jabr and $i^{(2)}$ Relaxations -/

private lemma i2Beta_nonneg (br : PiBranch) : 0 ≤ br.i2Beta := by
  rw [PiBranch.i2Beta_def]
  positivity

/-- For any $\pi$-model branch, nonnegative squared bus voltages and the Jabr inequality
$c^2 + s^2 \le v_k^{(2)} v_m^{(2)}$ imply both nonnegativity of the linear squared-current
expression $i_{km}^{(2)}$ and the rotated-cone inequality
$P_{km}^2 + Q_{km}^2 \le v_k^{(2)} i_{km}^{(2)}$. -/
theorem jabr_implies_i2_branch (br : PiBranch) {vk2 vm2 c s : ℝ}
    (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2) :
    0 ≤ br.i2Expr vk2 vm2 c s ∧
      br.flowPFrom vk2 c s ^ 2 + br.flowQFrom vk2 c s ^ 2 ≤ vk2 * br.i2Expr vk2 vm2 c s := by
  have hbeta : 0 ≤ br.i2Beta := i2Beta_nonneg br
  have hid := br.flow_normSq_sub_mul_i2Expr vk2 vm2 c s
  have hdiff : c ^ 2 + s ^ 2 - vk2 * vm2 ≤ 0 := sub_nonpos.mpr hjabr
  have hmul_nonpos : br.i2Beta * (c ^ 2 + s ^ 2 - vk2 * vm2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hbeta hdiff
  have hineq :
      br.flowPFrom vk2 c s ^ 2 + br.flowQFrom vk2 c s ^ 2 ≤ vk2 * br.i2Expr vk2 vm2 c s := by
    linarith
  refine ⟨?_, hineq⟩
  rcases hvk.eq_or_lt with hvk0 | hvkpos
  · subst hvk0
    have hc0 : c = 0 := by nlinarith [sq_nonneg s]
    have hs0 : s = 0 := by nlinarith [sq_nonneg c]
    subst hc0; subst hs0
    simp only [PiBranch.i2Expr_apply, mul_zero, zero_add, add_zero]
    exact mul_nonneg hbeta hvm
  · have hprod : 0 ≤ vk2 * br.i2Expr vk2 vm2 c s := by
      have hsq : 0 ≤ br.flowPFrom vk2 c s ^ 2 + br.flowQFrom vk2 c s ^ 2 := by positivity
      linarith
    exact nonneg_of_mul_nonneg_right hprod hvkpos

/-- For any $\pi$-model branch with nonzero series admittance and nonzero tap ratio, the $i^{(2)}$
rotated-cone inequality $P_{km}^2 + Q_{km}^2 \le v_k^{(2)} i_{km}^{(2)}$ implies the Jabr
inequality $c^2 + s^2 \le v_k^{(2)} v_m^{(2)}$. -/
theorem i2_implies_jabr_branch (br : PiBranch) (hy : br.g ^ 2 + br.b ^ 2 ≠ 0)
    (htap : br.tap ≠ 0) {vk2 vm2 c s : ℝ}
    (hi2 : br.flowPFrom vk2 c s ^ 2 + br.flowQFrom vk2 c s ^ 2 ≤ vk2 * br.i2Expr vk2 vm2 c s) :
    c ^ 2 + s ^ 2 ≤ vk2 * vm2 := by
  have hbeta : 0 < br.i2Beta := br.i2Beta_pos hy htap
  have hid := br.flow_normSq_sub_mul_i2Expr vk2 vm2 c s
  have hprod : br.i2Beta * (c ^ 2 + s ^ 2 - vk2 * vm2) ≤ 0 := by linarith
  have hdiff : c ^ 2 + s ^ 2 - vk2 * vm2 ≤ 0 := nonpos_of_mul_nonpos_right hprod hbeta
  linarith

/-- Branch-level equivalence between the Jabr inequality and the linear-$i^{(2)}$ rotated-cone
system for a $\pi$-model branch with nonzero series admittance and nonzero tap ratio under
nonnegative squared bus voltages. -/
theorem branch_jabr_iff_i2 (br : PiBranch) (hy : br.g ^ 2 + br.b ^ 2 ≠ 0)
    (htap : br.tap ≠ 0) {vk2 vm2 c s : ℝ} (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) :
    c ^ 2 + s ^ 2 ≤ vk2 * vm2 ↔
      ∃ i2 : ℝ, i2 = br.i2Expr vk2 vm2 c s ∧ 0 ≤ i2 ∧
        br.flowPFrom vk2 c s ^ 2 + br.flowQFrom vk2 c s ^ 2 ≤ vk2 * i2 := by
  constructor
  · intro hjabr
    rcases jabr_implies_i2_branch br hvk hvm hjabr with ⟨hi2_nn, hcone⟩
    exact ⟨br.i2Expr vk2 vm2 c s, rfl, hi2_nn, hcone⟩
  · rintro ⟨i2, rfl, _, hcone⟩
    exact i2_implies_jabr_branch br hy htap hcone

section NetworkEquivalence
variable {B E G : Type*} [Fintype E] [Fintype G] [DecidableEq B]

/-- When no branch carries a squared-current upper bound, every Jabr-feasible lifted point is
feasible for the $i^{(2)}$ relaxation with $i_e^{(2)}$ given by `PowerNetwork.i2Val`. -/
theorem prop_jabr_implies_i2_of_unbounded {net : PowerNetwork B E G}
    (hunb : ∀ e : E, net.currentSqLimit e = none)
    {x : LiftedPoint B E G} (hx : net.IsJabrFeasible x) :
    net.IsI2Feasible x (net.i2Val x) := by
  rw [PowerNetwork.isJabrFeasible_iff] at hx
  rcases hx with ⟨hbase, htherm, hjabr⟩
  have hbase' := hbase
  rw [PowerNetwork.isBaseFeasible_iff] at hbase'
  rcases hbase' with ⟨_, _, hflow, _, hv⟩
  have hv_nn : ∀ k : B, 0 ≤ x.vSq k := fun k ↦ le_trans (sq_nonneg (net.vMin k)) (hv k).1
  rw [PowerNetwork.isI2Feasible_iff]
  refine ⟨hbase, htherm, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro e
    rw [PowerNetwork.i2Val_def]
    exact (jabr_implies_i2_branch (net.branch e) (hv_nn (net.fromBus e))
      (hv_nn (net.toBus e)) (hjabr e)).1
  · intro e
    rw [PowerNetwork.i2Val_def, (hflow e).1, (hflow e).2.2.1]
    exact (jabr_implies_i2_branch (net.branch e) (hv_nn (net.fromBus e))
      (hv_nn (net.toBus e)) (hjabr e)).2
  · intro e H hsome
    rw [hunb e] at hsome
    cases hsome

/-- For any network whose branches have nonzero series admittance and nonzero tap ratio, every
$i^{(2)}$-feasible point is Jabr-feasible, regardless of whether squared-current upper bounds are
imposed. -/
theorem prop_i2_implies_jabr {net : PowerNetwork B E G}
    (hy : ∀ e : E, (net.branch e).g ^ 2 + (net.branch e).b ^ 2 ≠ 0)
    (htap : ∀ e : E, (net.branch e).tap ≠ 0)
    {x : LiftedPoint B E G} {i2 : E → ℝ} (hx : net.IsI2Feasible x i2) :
    net.IsJabrFeasible x := by
  rw [PowerNetwork.isI2Feasible_iff] at hx
  rcases hx with ⟨hbase, htherm, hi2eq, _, hcone, _⟩
  have hbase' := hbase
  rw [PowerNetwork.isBaseFeasible_iff] at hbase'
  rcases hbase' with ⟨_, _, hflow, _, _⟩
  rw [PowerNetwork.isJabrFeasible_iff]
  refine ⟨hbase, htherm, ?_⟩
  intro e
  have hcone_e := hcone e
  rw [hi2eq e, PowerNetwork.i2Val_def, (hflow e).1, (hflow e).2.2.1] at hcone_e
  exact i2_implies_jabr_branch (net.branch e) (hy e) (htap e) hcone_e

/-- Network-level equivalence of the Jabr and $i^{(2)}$ feasible sets when every branch has
nonzero series admittance, nonzero tap ratio, and no squared-current upper bound. -/
theorem prop_jabr_iff_i2_of_unbounded {net : PowerNetwork B E G}
    (hy : ∀ e : E, (net.branch e).g ^ 2 + (net.branch e).b ^ 2 ≠ 0)
    (htap : ∀ e : E, (net.branch e).tap ≠ 0)
    (hunb : ∀ e : E, net.currentSqLimit e = none)
    (x : LiftedPoint B E G) :
    net.IsJabrFeasible x ↔ ∃ i2 : E → ℝ, net.IsI2Feasible x i2 :=
  ⟨fun hx ↦ ⟨net.i2Val x, prop_jabr_implies_i2_of_unbounded hunb hx⟩,
    fun ⟨_, hx⟩ ↦ prop_i2_implies_jabr hy htap hx⟩

/-- Optimal objective value of the Jabr SOCP relaxation on `net`. -/
noncomputable def jabrOptVal (net : PowerNetwork B E G) : ℝ :=
  sInf {v : ℝ | ∃ x : LiftedPoint B E G, net.IsJabrFeasible x ∧ net.objective x.pGen = v}

/-- Definitional formula for `jabrOptVal`. -/
lemma jabrOptVal_def (net : PowerNetwork B E G) :
    jabrOptVal net =
      sInf {v : ℝ | ∃ x : LiftedPoint B E G,
        net.IsJabrFeasible x ∧ net.objective x.pGen = v} := by
  rfl

/-- Optimal objective value of the $i^{(2)}$ SOCP relaxation on `net`. -/
noncomputable def i2OptVal (net : PowerNetwork B E G) : ℝ :=
  sInf {v : ℝ | ∃ (x : LiftedPoint B E G) (i2 : E → ℝ),
    net.IsI2Feasible x i2 ∧ net.objective x.pGen = v}

/-- Definitional formula for `i2OptVal`. -/
lemma i2OptVal_def (net : PowerNetwork B E G) :
    i2OptVal net =
      sInf {v : ℝ | ∃ (x : LiftedPoint B E G) (i2 : E → ℝ),
        net.IsI2Feasible x i2 ∧ net.objective x.pGen = v} := by
  rfl

/-- When the $i^{(2)}$ relaxation is feasible and the Jabr objective set is bounded below, the
$i^{(2)}$ optimal value is at least the Jabr optimal value. -/
theorem jabrOptVal_le_i2OptVal {net : PowerNetwork B E G}
    (hy : ∀ e : E, (net.branch e).g ^ 2 + (net.branch e).b ^ 2 ≠ 0)
    (htap : ∀ e : E, (net.branch e).tap ≠ 0)
    (hbdd : BddBelow {v : ℝ | ∃ x : LiftedPoint B E G,
      net.IsJabrFeasible x ∧ net.objective x.pGen = v})
    (hfeas : ∃ (x : LiftedPoint B E G) (i2 : E → ℝ), net.IsI2Feasible x i2) :
    jabrOptVal net ≤ i2OptVal net := by
  rw [jabrOptVal_def, i2OptVal_def]
  rcases hfeas with ⟨x0, i20, hx0⟩
  refine csInf_le_csInf hbdd ⟨net.objective x0.pGen, x0, i20, hx0, rfl⟩ ?_
  rintro v ⟨x, i2, hx, rfl⟩
  exact ⟨x, prop_i2_implies_jabr hy htap hx, rfl⟩

/-- When every branch has nonzero series admittance, nonzero tap ratio, and no squared-current
upper bound, the Jabr and $i^{(2)}$ relaxations have identical optimal objective values. -/
theorem jabrOptVal_eq_i2OptVal_of_unbounded {net : PowerNetwork B E G}
    (hy : ∀ e : E, (net.branch e).g ^ 2 + (net.branch e).b ^ 2 ≠ 0)
    (htap : ∀ e : E, (net.branch e).tap ≠ 0)
    (hunb : ∀ e : E, net.currentSqLimit e = none) :
    jabrOptVal net = i2OptVal net := by
  rw [jabrOptVal_def, i2OptVal_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, net.i2Val x, prop_jabr_implies_i2_of_unbounded hunb hx, rfl⟩
  · rintro ⟨x, i2, hx, rfl⟩
    exact ⟨x, prop_i2_implies_jabr hy htap hx, rfl⟩

end NetworkEquivalence

/-! ### Strict Separation Witness and Six-Constraint Inconsistent Subsystem -/

/-- Explicit two-bus, one-branch, two-generator ACOPF network with a purely resistive unit line
($r = 1, x = 0$), zero bus loads, convex quadratic generator costs $F_g(p) = (p - 1)^2$,
voltage limits $[1, 2]$, thermal limit $U_0 = 1$, and the thermal-derived squared-current upper
bound $H_0 = U_0^2 / (V_0^{\min})^2 = 1$. -/
noncomputable def twoBusStrictNetwork : PowerNetwork (Fin 2) (Fin 1) (Fin 2) where
  fromBus _ := 0
  toBus _ := 1
  genBus g := g
  pLoad _ := 0
  qLoad _ := 0
  vMin _ := 1
  vMax _ := 2
  pMin _ := 0
  pMax _ := 2
  qMin _ := -2
  qMax _ := 2
  cost _ p := (p - 1) ^ 2
  branch _ := PiBranch.simpleLine 1 0
  thermalLimit _ := 1
  angleLimit _ := Real.pi / 2
  currentSqLimit _ := some 1

/-- Definitional formula for `twoBusStrictNetwork`. -/
lemma twoBusStrictNetwork_def :
    twoBusStrictNetwork =
      ⟨fun _ ↦ 0, fun _ ↦ 1, fun g ↦ g, fun _ ↦ 0, fun _ ↦ 0,
        fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ -2, fun _ ↦ 2,
        fun _ p ↦ (p - 1) ^ 2, fun _ ↦ PiBranch.simpleLine 1 0,
        fun _ ↦ 1, fun _ ↦ Real.pi / 2, fun _ ↦ some 1⟩ := by
  rfl

private noncomputable def twoBusAcopfPolar : PolarPoint (Fin 2) (Fin 2) where
  vMag _ := 1
  theta k := if k = 0 then Real.pi / 3 else 0
  pGen _ := 1 / 2
  qGen g := if g = 0 then -Real.sqrt 3 / 2 else Real.sqrt 3 / 2

private def twoBusJabrLifted : LiftedPoint (Fin 2) (Fin 1) (Fin 2) :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩

private lemma simpleLine_one_zero_flows (vk2 vm2 c s : ℝ) :
    (PiBranch.simpleLine 1 0).flowPFrom vk2 c s = vk2 - c ∧
    (PiBranch.simpleLine 1 0).flowPTo vm2 c s = vm2 - c ∧
    (PiBranch.simpleLine 1 0).flowQFrom vk2 c s = -s ∧
    (PiBranch.simpleLine 1 0).flowQTo vm2 c s = s ∧
    (PiBranch.simpleLine 1 0).i2Expr vk2 vm2 c s = vk2 + vm2 - 2 * c := by
  have hi2 : (PiBranch.simpleLine 1 0).i2Expr vk2 vm2 c s = vk2 + vm2 - 2 * c := by
    rw [PiBranch.simpleLine_i2Expr (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hi2⟩
  all_goals
    simp only [PiBranch.flowPFrom_apply, PiBranch.flowPTo_apply,
      PiBranch.flowQFrom_apply, PiBranch.flowQTo_apply,
      PiBranch.gFrom_eq, PiBranch.bFrom_eq, PiBranch.gFromTo_eq, PiBranch.bFromTo_eq,
      PiBranch.gTo_eq, PiBranch.bTo_eq, PiBranch.gToFrom_eq, PiBranch.bToFrom_eq,
      PiBranch.simpleLine_g, PiBranch.simpleLine_b, PiBranch.simpleLine_gSh,
      PiBranch.simpleLine_bSh, PiBranch.simpleLine_tap, PiBranch.simpleLine_shift,
      Real.cos_zero, Real.sin_zero]
    ring

private lemma twoBusStrictNetwork_objective_eq (pGen : Fin 2 → ℝ) :
    twoBusStrictNetwork.objective pGen = (pGen 0 - 1) ^ 2 + (pGen 1 - 1) ^ 2 := by
  rw [PowerNetwork.objective_def, Fin.sum_univ_two]
  dsimp [twoBusStrictNetwork]

private lemma twoBusAcopfPolar_feasible :
    twoBusStrictNetwork.IsAcopfFeasible twoBusAcopfPolar := by
  rw [PowerNetwork.isAcopfFeasible_iff]
  have hfrom := (PiBranch.simpleLine 1 0).complexPowerFrom_polar 1 1 (Real.pi / 3) 0
  have hto := (PiBranch.simpleLine 1 0).complexPowerTo_polar 1 1 (Real.pi / 3) 0
  have hf := simpleLine_one_zero_flows 1 1 (1 / 2) (Real.sqrt 3 / 2)
  have hcos : Real.cos (Real.pi / 3 - 0) = 1 / 2 := by
    rw [sub_zero, Real.cos_pi_div_three]
  have hsin : Real.sin (Real.pi / 3 - 0) = Real.sqrt 3 / 2 := by
    rw [sub_zero, Real.sin_pi_div_three]
  have hpFrom : (twoBusStrictNetwork.liftPolar twoBusAcopfPolar).pFrom 0 = 1 / 2 := by
    rw [PowerNetwork.liftPolar_pFrom, PowerNetwork.polarVoltage_def, PowerNetwork.polarVoltage_def]
    dsimp [twoBusStrictNetwork, twoBusAcopfPolar] at hfrom ⊢
    rw [hfrom.1]; simp only [one_pow, one_mul, hcos, hsin]; linarith [hf.1]
  have hqFrom : (twoBusStrictNetwork.liftPolar twoBusAcopfPolar).qFrom 0 = -Real.sqrt 3 / 2 := by
    rw [PowerNetwork.liftPolar_qFrom, PowerNetwork.polarVoltage_def, PowerNetwork.polarVoltage_def]
    dsimp [twoBusStrictNetwork, twoBusAcopfPolar] at hfrom ⊢
    rw [hfrom.2]; simp only [one_pow, one_mul, hcos, hsin]; linarith [hf.2.2.1]
  have hpTo : (twoBusStrictNetwork.liftPolar twoBusAcopfPolar).pTo 0 = 1 / 2 := by
    rw [PowerNetwork.liftPolar_pTo, PowerNetwork.polarVoltage_def, PowerNetwork.polarVoltage_def]
    dsimp [twoBusStrictNetwork, twoBusAcopfPolar] at hto ⊢
    rw [hto.1]; simp only [one_pow, one_mul, hcos, hsin]; linarith [hf.2.1]
  have hqTo : (twoBusStrictNetwork.liftPolar twoBusAcopfPolar).qTo 0 = Real.sqrt 3 / 2 := by
    rw [PowerNetwork.liftPolar_qTo, PowerNetwork.polarVoltage_def, PowerNetwork.polarVoltage_def]
    dsimp [twoBusStrictNetwork, twoBusAcopfPolar] at hto ⊢
    rw [hto.2]; simp only [one_pow, one_mul, hcos, hsin]; linarith [hf.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [PowerNetwork.activeBalance_iff, Fin.sum_univ_one, Fin.sum_univ_two]
    rw [hpFrom, hpTo]
    fin_cases k <;> simp [twoBusStrictNetwork, twoBusAcopfPolar]
  · intro k; rw [PowerNetwork.reactiveBalance_iff, Fin.sum_univ_one, Fin.sum_univ_two]
    rw [hqFrom, hqTo]
    fin_cases k <;> simp [twoBusStrictNetwork, twoBusAcopfPolar]
  · intro g
    have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hs2 : Real.sqrt 3 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    dsimp [twoBusStrictNetwork, twoBusAcopfPolar]
    split_ifs <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro k; fin_cases k <;> norm_num [twoBusStrictNetwork, twoBusAcopfPolar]
  · intro e; rw [Subsingleton.elim e 0]
    dsimp [twoBusStrictNetwork, twoBusAcopfPolar]
    rw [sub_zero, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  · intro e; rw [Subsingleton.elim e 0, hpFrom, hqFrom, hpTo, hqTo]
    dsimp [twoBusStrictNetwork]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsum1 : (1 / 2 : ℝ) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith [hsq]
    have hsum2 : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith [hsq]
    rw [hsum1, hsum2]
    norm_num

/-- Every polar ACOPF feasible point on `twoBusStrictNetwork` lifts to a feasible point of the
$i^{(2)}$ relaxation (so `twoBusStrictNetwork`'s $i^{(2)}$ formulation is a true relaxation of
polar ACOPF). -/
theorem twoBusStrictNetwork_acopf_lifts_to_i2 {p : PolarPoint (Fin 2) (Fin 2)}
    (hp : twoBusStrictNetwork.IsAcopfFeasible p) :
    twoBusStrictNetwork.IsI2Feasible (twoBusStrictNetwork.liftPolar p)
      (twoBusStrictNetwork.polarCurrentSq p) := by
  refine twoBusStrictNetwork.isI2Feasible_liftPolar ?_ hp ?_
  · intro k; dsimp [twoBusStrictNetwork]; norm_num
  · intro e H hsome
    dsimp [twoBusStrictNetwork] at hsome
    rw [Option.some.inj hsome.symm]
    have hle := twoBusStrictNetwork.polarCurrentSq_le_thermal_div_vMin_sq hp (e := e) (by
      dsimp [twoBusStrictNetwork]; norm_num)
    simpa [twoBusStrictNetwork] using hle

private lemma twoBusJabrLifted_jabr_feasible :
    twoBusStrictNetwork.IsJabrFeasible twoBusJabrLifted := by
  rw [PowerNetwork.isJabrFeasible_iff, PowerNetwork.isBaseFeasible_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k; rw [PowerNetwork.activeBalance_iff, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases k <;> simp [twoBusStrictNetwork, twoBusJabrLifted]
  · intro k; rw [PowerNetwork.reactiveBalance_iff, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases k <;> simp [twoBusStrictNetwork, twoBusJabrLifted]
  · intro e; fin_cases e
    have hf := simpleLine_one_zero_flows 1 1 0 0
    dsimp [twoBusStrictNetwork, twoBusJabrLifted]
    exact ⟨by linarith [hf.1], by linarith [hf.2.1], by linarith [hf.2.2.1],
      by linarith [hf.2.2.2.1]⟩
  · intro g; fin_cases g <;> norm_num [twoBusStrictNetwork, twoBusJabrLifted]
  · intro k; fin_cases k <;> norm_num [twoBusStrictNetwork, twoBusJabrLifted]
  · intro e; fin_cases e; norm_num [twoBusStrictNetwork, twoBusJabrLifted]
  · intro e; fin_cases e; norm_num [twoBusStrictNetwork, twoBusJabrLifted]

/-- Every $i^{(2)}$-feasible point on `twoBusStrictNetwork` has objective value at least `1 / 2`. -/
theorem twoBusStrictNetwork_i2_obj_ge_half {x : LiftedPoint (Fin 2) (Fin 1) (Fin 2)}
    {i2 : Fin 1 → ℝ} (hx : twoBusStrictNetwork.IsI2Feasible x i2) :
    1 / 2 ≤ twoBusStrictNetwork.objective x.pGen := by
  rw [PowerNetwork.isI2Feasible_iff] at hx
  rcases hx with ⟨hbase, _, hi2eq, _, _, hlim⟩
  rw [PowerNetwork.isBaseFeasible_iff] at hbase
  rcases hbase with ⟨hact, _, hflow, _, _⟩
  have hpFrom_bal : x.pFrom 0 = x.pGen 0 := by
    have h0 := hact 0
    rw [PowerNetwork.activeBalance_iff, Fin.sum_univ_one, Fin.sum_univ_two] at h0
    simpa [twoBusStrictNetwork] using h0
  have hpTo_bal : x.pTo 0 = x.pGen 1 := by
    have h1 := hact 1
    rw [PowerNetwork.activeBalance_iff, Fin.sum_univ_one, Fin.sum_univ_two] at h1
    simpa [twoBusStrictNetwork] using h1
  have hf := simpleLine_one_zero_flows (x.vSq 0) (x.vSq 1) (x.c 0) (x.s 0)
  have hpFrom_flow : x.pFrom 0 = x.vSq 0 - x.c 0 := by
    have h0 := (hflow 0).1; dsimp [twoBusStrictNetwork] at h0; linarith [h0, hf.1]
  have hpTo_flow : x.pTo 0 = x.vSq 1 - x.c 0 := by
    have h0 := (hflow 0).2.1; dsimp [twoBusStrictNetwork] at h0; linarith [h0, hf.2.1]
  have hi2_ub : x.vSq 0 + x.vSq 1 - 2 * x.c 0 ≤ 1 := by
    have hle := hlim 0 1 rfl
    have heq := hi2eq 0; rw [PowerNetwork.i2Val_def] at heq; dsimp [twoBusStrictNetwork] at heq
    linarith [hle, heq, hf.2.2.2.2]
  have hsum_le : x.pGen 0 + x.pGen 1 ≤ 1 := by linarith
  have hident : 2 * ((x.pGen 0 - 1) ^ 2 + (x.pGen 1 - 1) ^ 2) =
      (x.pGen 0 + x.pGen 1 - 2) ^ 2 + (x.pGen 0 - x.pGen 1) ^ 2 := by ring
  have hneg : 1 ≤ (x.pGen 0 + x.pGen 1 - 2) ^ 2 := by
    nlinarith [show x.pGen 0 + x.pGen 1 - 2 ≤ -1 by linarith]
  rw [twoBusStrictNetwork_objective_eq]
  nlinarith [sq_nonneg (x.pGen 0 - x.pGen 1)]

/-- On `twoBusStrictNetwork`, every polar ACOPF-feasible point lifts into `IsI2Feasible`, polar
ACOPF and $i^{(2)}$ are feasible with `i2OptVal = 1 / 2`, the Jabr relaxation attains optimal
value `0`, and `0 = jabrOptVal < i2OptVal`. -/
theorem prop_i2_strictly_stronger_witness :
    (∃ p : PolarPoint (Fin 2) (Fin 2),
      twoBusStrictNetwork.IsAcopfFeasible p ∧ twoBusStrictNetwork.objective p.pGen = 1 / 2) ∧
    (∀ p : PolarPoint (Fin 2) (Fin 2),
      twoBusStrictNetwork.IsAcopfFeasible p →
      twoBusStrictNetwork.IsI2Feasible (twoBusStrictNetwork.liftPolar p)
        (twoBusStrictNetwork.polarCurrentSq p)) ∧
    (∃ x : LiftedPoint (Fin 2) (Fin 1) (Fin 2),
      twoBusStrictNetwork.IsJabrFeasible x ∧ twoBusStrictNetwork.objective x.pGen = 0) ∧
    jabrOptVal twoBusStrictNetwork = 0 ∧
    i2OptVal twoBusStrictNetwork = 1 / 2 ∧
    jabrOptVal twoBusStrictNetwork < i2OptVal twoBusStrictNetwork := by
  have hjabr_obj : twoBusStrictNetwork.objective twoBusJabrLifted.pGen = 0 := by
    rw [twoBusStrictNetwork_objective_eq]
    norm_num [twoBusJabrLifted]
  have hjabr_eq : jabrOptVal twoBusStrictNetwork = 0 := by
    rw [jabrOptVal_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro v ⟨x, _, rfl⟩; rw [twoBusStrictNetwork_objective_eq]; positivity⟩
        ⟨twoBusJabrLifted, twoBusJabrLifted_jabr_feasible, hjabr_obj⟩
    · refine le_csInf ⟨0, twoBusJabrLifted, twoBusJabrLifted_jabr_feasible, hjabr_obj⟩ ?_
      rintro v ⟨x, _, rfl⟩
      rw [twoBusStrictNetwork_objective_eq]
      positivity
  have hacopf_obj : twoBusStrictNetwork.objective twoBusAcopfPolar.pGen = 1 / 2 := by
    rw [twoBusStrictNetwork_objective_eq]
    norm_num [twoBusAcopfPolar]
  have hi2_witness := twoBusStrictNetwork_acopf_lifts_to_i2 twoBusAcopfPolar_feasible
  have hi2_witness_obj :
      twoBusStrictNetwork.objective (twoBusStrictNetwork.liftPolar twoBusAcopfPolar).pGen =
        1 / 2 := by
    rw [PowerNetwork.objective_liftPolar, hacopf_obj]
  have hi2_bdd : BddBelow {v : ℝ | ∃ (x : LiftedPoint (Fin 2) (Fin 1) (Fin 2)) (i2 : Fin 1 → ℝ),
      twoBusStrictNetwork.IsI2Feasible x i2 ∧ twoBusStrictNetwork.objective x.pGen = v} := by
    refine ⟨1 / 2, ?_⟩
    rintro v ⟨x, i2, hx, rfl⟩
    exact twoBusStrictNetwork_i2_obj_ge_half hx
  have hi2_eq : i2OptVal twoBusStrictNetwork = 1 / 2 := by
    rw [i2OptVal_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hi2_bdd ⟨twoBusStrictNetwork.liftPolar twoBusAcopfPolar,
        twoBusStrictNetwork.polarCurrentSq twoBusAcopfPolar, hi2_witness, hi2_witness_obj⟩
    · refine le_csInf ⟨1 / 2, twoBusStrictNetwork.liftPolar twoBusAcopfPolar,
        twoBusStrictNetwork.polarCurrentSq twoBusAcopfPolar, hi2_witness, hi2_witness_obj⟩ ?_
      rintro v ⟨x, i2, hx, rfl⟩
      exact twoBusStrictNetwork_i2_obj_ge_half hx
  refine ⟨⟨twoBusAcopfPolar, twoBusAcopfPolar_feasible, hacopf_obj⟩,
    fun p hp ↦ twoBusStrictNetwork_acopf_lifts_to_i2 hp,
    ⟨twoBusJabrLifted, twoBusJabrLifted_jabr_feasible, hjabr_obj⟩,
    hjabr_eq, hi2_eq, by linarith⟩

/-- Inconsistency of the six-constraint linear subsystem certifying that fixing a Jabr-optimal
solution within $\pm 10^{-5}$ on the `case1354pegase` branch `(549, 5002)` violates the
squared-current upper bound $i_{549,5002}^{(2)} \le 39.69$. -/
theorem appendixA_iis_inconsistent {i2 v549 v5002 c s : ℝ}
    (heq : i2 = 11822.45384038167 * v549 + 11822.45384038167 * v5002 -
      23644.8888107824 * c - 29.87235441454166 * s)
    (hv1 : 1.209989999283128 ≤ v549)
    (hv2 : 1.19745626014781 ≤ v5002)
    (hc : c ≤ 1.195643087927643)
    (hs : s ≤ 0.0246578041355137)
    (hi2 : i2 ≤ 39.69) : False := by
  linarith

/-! ### Rotated-Cone Second-Order-Cone Rewrite and Generic Outer-Envelope Cuts -/

private lemma norm_sq_fin3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma inner_fin3 (a b c : ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) lam =
      a * lam.ofLp 0 + b * lam.ofLp 1 + c * lam.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change lam.ofLp 0 * a + lam.ofLp 1 * b + lam.ofLp 2 * c =
    a * lam.ofLp 0 + b * lam.ofLp 1 + c * lam.ofLp 2
  ring

/-- Equivalence between membership in the four-dimensional rotated second-order cone
$0 \le w, 0 \le z, x^2 + y^2 \le w z$ and the three-dimensional Euclidean norm inequality
$\|(2x, 2y, w - z)\|_2 \le w + z$. -/
theorem rotated_cone_iff_norm_le (x y w z : ℝ) :
    (0 ≤ w ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 ≤ w * z) ↔
      ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ ≤ w + z := by
  constructor
  · rintro ⟨hw, hz, h⟩
    have hwz : 0 ≤ w + z := add_nonneg hw hz
    have hsq : ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (w + z) ^ 2 := by
      rw [norm_sq_fin3]
      nlinarith
    nlinarith [norm_nonneg (!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))]
  · intro h
    have hwz : 0 ≤ w + z := le_trans (norm_nonneg _) h
    have hsq : ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (w + z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sq_fin3] at hsq
    have hrot : x ^ 2 + y ^ 2 ≤ w * z := by nlinarith
    have hprod : 0 ≤ w * z := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hw : 0 ≤ w := by
      by_contra hlt
      push Not at hlt
      have hzpos : 0 < z := by linarith
      nlinarith
    have hz : 0 ≤ z := by
      by_contra hlt
      push Not at hlt
      have hwpos : 0 < w := by linarith
      nlinarith
    exact ⟨hw, hz, hrot⟩

/-- Equivalence between the four-dimensional rotated-cone constraints and membership in
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem rotated_cone_iff_mem_secondOrderCone (x y w z : ℝ) :
    (0 ≤ w ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 ≤ w * z) ↔
      WithLp.toLp 2 (w + z, (!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  exact rotated_cone_iff_norm_le x y w z

/-- Generic linear outer-envelope inequality for the rotated second-order cone obtained via
Cauchy–Schwarz from any vector `lam` in the unit Euclidean ball of $\mathbb{R}^3$. -/
theorem rotated_cone_generic_outer_cut {x y w z : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (h : x ^ 2 + y ^ 2 ≤ w * z)
    (lam : EuclideanSpace ℝ (Fin 3)) (hlam : ‖lam‖ ≤ 1) :
    2 * x * lam.ofLp 0 + 2 * y * lam.ofLp 1 + (w - z) * lam.ofLp 2 ≤ w + z := by
  have hnorm : ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ ≤ w + z :=
    (rotated_cone_iff_norm_le x y w z).mp ⟨hw, hz, h⟩
  calc
    2 * x * lam.ofLp 0 + 2 * y * lam.ofLp 1 + (w - z) * lam.ofLp 2
        = inner ℝ (!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3)) lam :=
          (inner_fin3 (2 * x) (2 * y) (w - z) lam).symm
    _ ≤ ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ * ‖lam‖ :=
          real_inner_le_norm _ _
    _ ≤ ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ * 1 :=
          mul_le_mul_of_nonneg_left hlam (norm_nonneg _)
    _ = ‖(!₂[2 * x, 2 * y, w - z] : EuclideanSpace ℝ (Fin 3))‖ := mul_one _
    _ ≤ w + z := hnorm

/-- Evaluating the generic rotated-cone outer-envelope cut at $\lambda = (1, 0, 0)^\top$ yields
$v_k^{(2)} + v_m^{(2)} - 2 c \ge 0$ from $c^2 + s^2 \le v_k^{(2)} v_m^{(2)}$. -/
theorem jabr_outer_envelope_nonneg {vk2 vm2 c s : ℝ}
    (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2) :
    0 ≤ vk2 + vm2 - 2 * c := by
  have hlam : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    have hsq : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [norm_sq_fin3]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  have hcut := rotated_cone_generic_outer_cut hvk hvm hjabr (!₂[1, 0, 0]) hlam
  change 2 * c * 1 + 2 * s * 0 + (vk2 - vm2) * 0 ≤ vk2 + vm2 at hcut
  linarith

/-! ### Active-Power Loss Inequalities from Jabr Outer-Envelope Cuts and Counterexamples -/

/-- Exact conic-combination identity expressing the symmetric branch active-power loss
$G_{kk} v_k^{(2)} + G_{mm} v_m^{(2)} + 2 G_{km} c$ as a linear combination of $v_k^{(2)}$,
$v_m^{(2)}$, and the outer-envelope expression $v_k^{(2)} + v_m^{(2)} - 2 c$. -/
theorem active_loss_conic_combination (Gkk Gmm Gkm vk2 vm2 c : ℝ) :
    Gkk * vk2 + Gmm * vm2 + 2 * Gkm * c =
      (Gkk + Gkm) * vk2 + (Gmm + Gkm) * vm2 + (-Gkm) * (vk2 + vm2 - 2 * c) := by
  ring

/-- Repaired active-power loss inequality: whenever $G_{km} = G_{mk} \le 0$,
$-\min\{G_{kk}, G_{mm}\} \le G_{km}$, and $B_{km} = B_{mk}$, the Jabr inequality
$c^2 + s^2 \le v_k^{(2)} v_m^{(2)}$ with $v_k^{(2)}, v_m^{(2)} \ge 0$ implies nonnegative total
active-power loss $P_{km} + P_{mk} \ge 0$ for all signs of $c$ via the single symmetric Jabr
outer-envelope cut $v_k^{(2)} + v_m^{(2)} - 2 c \ge 0$. -/
theorem prop_jabr_outer_active_loss_nonneg {Gkk Gmm Gkm Gmk Bkm Bmk vk2 vm2 c s : ℝ}
    (hGsym : Gkm = Gmk) (hGkm_le : Gkm ≤ 0) (hGkm_ge : -min Gkk Gmm ≤ Gkm)
    (hBsym : Bkm = Bmk) (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2) :
    0 ≤ (Gkk * vk2 + Gkm * c + Bkm * s) + (Gmm * vm2 + Gmk * c - Bmk * s) := by
  have hsum : (Gkk * vk2 + Gkm * c + Bkm * s) + (Gmm * vm2 + Gmk * c - Bmk * s) =
      Gkk * vk2 + Gmm * vm2 + 2 * Gkm * c := by
    rw [hGsym, hBsym]
    ring
  rw [hsum, active_loss_conic_combination]
  have hc1 : 0 ≤ Gkk + Gkm := by linarith [min_le_left Gkk Gmm]
  have hc2 : 0 ≤ Gmm + Gkm := by linarith [min_le_right Gkk Gmm]
  have hc3 : 0 ≤ -Gkm := neg_nonneg.mpr hGkm_le
  have hcut : 0 ≤ vk2 + vm2 - 2 * c := jabr_outer_envelope_nonneg hvk hvm hjabr
  positivity

/-- Specialization of `prop_jabr_outer_active_loss_nonneg` to a `PiBranch`. -/
theorem prop_jabrouter_branch (br : PiBranch)
    (hGsym : br.gFromTo = br.gToFrom) (hGkm_le : br.gFromTo ≤ 0)
    (hGkm_ge : -min br.gFrom br.gTo ≤ br.gFromTo) (hBsym : br.bFromTo = br.bToFrom)
    {vk2 vm2 c s : ℝ} (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2) :
    0 ≤ br.flowPFrom vk2 c s + br.flowPTo vm2 c s := by
  rw [PiBranch.flowPFrom_apply, PiBranch.flowPTo_apply]
  exact prop_jabr_outer_active_loss_nonneg hGsym hGkm_le hGkm_ge hBsym hvk hvm hjabr

/-- Sharp sufficient condition for nonnegative active-power loss as a single rotated-cone
outer-envelope cut: whenever $G_{kk} > 0$, $G_{mm} > 0$, $G_{km}^2 \le G_{kk} G_{mm}$,
$G_{km} = G_{mk}$, and $B_{km} = B_{mk}$, the Jabr inequality implies $P_{km} + P_{mk} \ge 0$ via
the tilted outer-envelope vector
$\lambda = (-2 G_{km} / (G_{kk} + G_{mm}),\, 0,\, (G_{mm} - G_{kk}) / (G_{kk} + G_{mm}))^\top$. -/
theorem prop_jabrouter_of_le_sqrt {Gkk Gmm Gkm Gmk Bkm Bmk vk2 vm2 c s : ℝ}
    (hGkk : 0 < Gkk) (hGmm : 0 < Gmm) (hGkm : Gkm ^ 2 ≤ Gkk * Gmm)
    (hGsym : Gkm = Gmk) (hBsym : Bkm = Bmk)
    (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2) :
    0 ≤ (Gkk * vk2 + Gkm * c + Bkm * s) + (Gmm * vm2 + Gmk * c - Bmk * s) := by
  have hden : 0 < Gkk + Gmm := add_pos hGkk hGmm
  have hne : Gkk + Gmm ≠ 0 := ne_of_gt hden
  let lam : EuclideanSpace ℝ (Fin 3) :=
    !₂[-2 * Gkm / (Gkk + Gmm), 0, (Gmm - Gkk) / (Gkk + Gmm)]
  have hlam_sq : ‖lam‖ ^ 2 ≤ 1 := by
    dsimp only [lam]
    rw [norm_sq_fin3, div_pow, div_pow, zero_pow two_ne_zero, add_zero, ← add_div,
      div_le_one (sq_pos_of_pos hden)]
    nlinarith
  have hlam : ‖lam‖ ≤ 1 := by nlinarith [norm_nonneg lam]
  have hcut := rotated_cone_generic_outer_cut hvk hvm hjabr lam hlam
  change 2 * c * (-2 * Gkm / (Gkk + Gmm)) + 2 * s * 0 +
      (vk2 - vm2) * ((Gmm - Gkk) / (Gkk + Gmm)) ≤ vk2 + vm2 at hcut
  have hmul :
      ((Gkk + Gmm) / 2) *
          (2 * c * (-2 * Gkm / (Gkk + Gmm)) + 2 * s * 0 +
            (vk2 - vm2) * ((Gmm - Gkk) / (Gkk + Gmm))) ≤
        ((Gkk + Gmm) / 2) * (vk2 + vm2) :=
    mul_le_mul_of_nonneg_left hcut (by positivity)
  have hrearr :
      ((Gkk + Gmm) / 2) * (vk2 + vm2) -
        ((Gkk + Gmm) / 2) *
          (2 * c * (-2 * Gkm / (Gkk + Gmm)) + 2 * s * 0 +
            (vk2 - vm2) * ((Gmm - Gkk) / (Gkk + Gmm))) =
        (Gkk * vk2 + Gkm * c + Bkm * s) + (Gmm * vm2 + Gmk * c - Bmk * s) := by
    rw [hGsym, hBsym]
    field_simp [hne]
    ring
  linarith

/-- Exact characterization of active-power loss nonnegativity on the Jabr cone: for
$G_{kk} > 0$, $G_{mm} > 0$, $G_{km} = G_{mk} \le 0$, and $B_{km} = B_{mk}$, the inequality
$P_{km} + P_{mk} \ge 0$ holds over the entire Jabr cone if and only if
$-G_{km} \le \sqrt{G_{kk} G_{mm}}$. -/
theorem prop_jabrouter_iff_sqrt {Gkk Gmm Gkm Gmk Bkm Bmk : ℝ}
    (hGkk : 0 < Gkk) (hGmm : 0 < Gmm) (hGkm : Gkm ≤ 0)
    (hGsym : Gkm = Gmk) (hBsym : Bkm = Bmk) :
    (∀ vk2 vm2 c s : ℝ, 0 ≤ vk2 → 0 ≤ vm2 → c ^ 2 + s ^ 2 ≤ vk2 * vm2 →
      0 ≤ (Gkk * vk2 + Gkm * c + Bkm * s) + (Gmm * vm2 + Gmk * c - Bmk * s)) ↔
    -Gkm ≤ Real.sqrt (Gkk * Gmm) := by
  constructor
  · intro hall
    have hprod_pos : 0 < Gkk * Gmm := mul_pos hGkk hGmm
    have hsqrt_pos : 0 < Real.sqrt (Gkk * Gmm) := Real.sqrt_pos.mpr hprod_pos
    have hjabr : Real.sqrt (Gkk * Gmm) ^ 2 + 0 ^ 2 ≤ Gmm * Gkk := by
      rw [Real.sq_sqrt (le_of_lt hprod_pos)]
      linarith
    have hval := hall Gmm Gkk (Real.sqrt (Gkk * Gmm)) 0 (le_of_lt hGmm) (le_of_lt hGkk) hjabr
    have hfac :
        (Gkk * Gmm + Gkm * Real.sqrt (Gkk * Gmm) + Bkm * 0) +
            (Gmm * Gkk + Gmk * Real.sqrt (Gkk * Gmm) - Bmk * 0) =
          2 * Real.sqrt (Gkk * Gmm) * (Real.sqrt (Gkk * Gmm) + Gkm) := by
      rw [hGsym, hBsym]
      have hsq : Real.sqrt (Gkk * Gmm) * Real.sqrt (Gkk * Gmm) = Gkk * Gmm :=
        Real.mul_self_sqrt (le_of_lt hprod_pos)
      nlinarith
    rw [hfac] at hval
    have hnonneg : 0 ≤ Real.sqrt (Gkk * Gmm) + Gkm :=
      nonneg_of_mul_nonneg_right hval (by positivity)
    linarith
  · intro hle vk2 vm2 c s hvk hvm hjabr
    have hsq : Gkm ^ 2 ≤ Gkk * Gmm := by
      have h1 : (-Gkm) ^ 2 ≤ Real.sqrt (Gkk * Gmm) ^ 2 :=
        pow_le_pow_left₀ (neg_nonneg.mpr hGkm) hle 2
      rw [Real.sq_sqrt (le_of_lt (mul_pos hGkk hGmm))] at h1
      linarith
    exact prop_jabrouter_of_le_sqrt hGkk hGmm hsq hGsym hBsym hvk hvm hjabr

/-- Every passive non-phase-shifting $\pi$-model branch ($g \ge 0$, $g^{\mathrm{sh}} \ge 0$,
$\tau > 0$, $\sigma = 0$) satisfies $P_{km} + P_{mk} \ge 0$ on the entire Jabr cone, even for
off-nominal transformer tap ratios $\tau \ne 1$. -/
theorem prop_jabrouter_passive_piBranch (br : PiBranch)
    (hg : 0 ≤ br.g) (hgSh : 0 ≤ br.gSh) (htap : 0 < br.tap) (hshift : br.shift = 0)
    {vk2 vm2 c s : ℝ} (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2) :
    0 ≤ br.flowPFrom vk2 c s + br.flowPTo vm2 c s := by
  have hGsym : br.gFromTo = br.gToFrom := by
    simp only [PiBranch.gFromTo_eq, PiBranch.gToFrom_eq, hshift, Real.cos_zero, Real.sin_zero]
    ring
  have hBsym : br.bFromTo = br.bToFrom := by
    simp only [PiBranch.bFromTo_eq, PiBranch.bToFrom_eq, hshift, Real.cos_zero, Real.sin_zero]
    ring
  by_cases hsum0 : br.g + br.gSh / 2 = 0
  · have hg0 : br.g = 0 := by linarith
    have hgSh0 : br.gSh = 0 := by linarith
    have hzero : br.flowPFrom vk2 c s + br.flowPTo vm2 c s = 0 := by
      simp only [PiBranch.flowPFrom_apply, PiBranch.flowPTo_apply, PiBranch.gFrom_eq,
        PiBranch.gTo_eq, PiBranch.gFromTo_eq, PiBranch.gToFrom_eq, PiBranch.bFromTo_eq,
        PiBranch.bToFrom_eq, hg0, hgSh0, hshift, Real.cos_zero, Real.sin_zero]
      ring
    linarith
  · have hpos : 0 < br.g + br.gSh / 2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
    have hGkk : 0 < br.gFrom := by rw [PiBranch.gFrom_eq]; exact div_pos hpos (sq_pos_of_pos htap)
    have hGmm : 0 < br.gTo := by rw [PiBranch.gTo_eq]; exact hpos
    have hsq : br.gFromTo ^ 2 ≤ br.gFrom * br.gTo := by
      simp only [PiBranch.gFromTo_eq, PiBranch.gFrom_eq, PiBranch.gTo_eq, hshift,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
      have hnum : br.g ^ 2 ≤ (br.g + br.gSh / 2) ^ 2 := by nlinarith
      rw [show (-br.g / br.tap) ^ 2 = br.g ^ 2 / br.tap ^ 2 by ring,
        show (br.g + br.gSh / 2) / br.tap ^ 2 * (br.g + br.gSh / 2) =
          (br.g + br.gSh / 2) ^ 2 / br.tap ^ 2 by ring]
      exact div_le_div_of_nonneg_right hnum (le_of_lt (sq_pos_of_pos htap))
    rw [PiBranch.flowPFrom_apply, PiBranch.flowPTo_apply]
    exact prop_jabrouter_of_le_sqrt hGkk hGmm hsq hGsym hBsym hvk hvm hjabr

/-- Counterexample showing that the conditions $G_{kk} > 0 > G_{km} = G_{mk} \ge -G_{kk}$ and
$B_{km} = B_{mk}$ alone (without constraining $G_{mm}$) do not imply $P_{km} + P_{mk} \ge 0$ on
the Jabr cone, even on a $\pi$-model branch at flat voltages $v_k^{(2)} = v_m^{(2)} = c = 1$,
$s = 0$: for $(g, b, g^{\mathrm{sh}}, b^{\mathrm{sh}}, \tau, \sigma) = (3/2, 0, -1, 0, 1/2, 0)$,
one has $G_{kk} = 4$, $G_{mm} = 1$, $G_{km} = G_{mk} = -3$, $B_{km} = B_{mk} = 0$, and
$P_{km} + P_{mk} = -1 < 0$. -/
theorem prop_jabrouter_verbatim_counterexample :
    let br : PiBranch := ⟨3 / 2, 0, -1, 0, 1 / 2, 0⟩
    let vk2 : ℝ := 1
    let vm2 : ℝ := 1
    let c : ℝ := 1
    let s : ℝ := 0
    0 < br.gFrom ∧
    0 < br.gTo ∧
    br.gFromTo < 0 ∧
    br.gFromTo = br.gToFrom ∧
    -br.gFrom < br.gFromTo ∧
    br.bFromTo = br.bToFrom ∧
    c ^ 2 + s ^ 2 = vk2 * vm2 ∧
    br.flowPFrom vk2 c s + br.flowPTo vm2 c s < 0 := by
  dsimp only
  simp only [PiBranch.flowPFrom_apply, PiBranch.flowPTo_apply, PiBranch.gFrom_eq, PiBranch.gTo_eq,
    PiBranch.gFromTo_eq, PiBranch.gToFrom_eq, PiBranch.bFromTo_eq, PiBranch.bToFrom_eq,
    Real.cos_zero, Real.sin_zero]
  norm_num

/-- Counterexample showing that the intermediate lower bound
$\min\{G_{kk}, G_{mm}\}(v_k^{(2)} + v_m^{(2)} - 2 c) \le P_{km} + P_{mk}$ fails when $c < 0$,
even on a passive symmetric shunt-equipped $\pi$-model branch $(g, b, g^{\mathrm{sh}},
b^{\mathrm{sh}}, \tau, \sigma) = (1, 0, 2, 0, 1, 0)$ (where $G_{kk} = G_{mm} = 2$,
$G_{km} = G_{mk} = -1$) at $v_k^{(2)} = v_m^{(2)} = 1$, $c = -1$, $s = 0$, where
$P_{km} + P_{mk} = 6 < 8 = \min\{G_{kk}, G_{mm}\}(v_k^{(2)} + v_m^{(2)} - 2 c)$. -/
theorem prop_jabrouter_appendixC_step_counterexample :
    let br : PiBranch := ⟨1, 0, 2, 0, 1, 0⟩
    let vk2 : ℝ := 1
    let vm2 : ℝ := 1
    let c : ℝ := -1
    let s : ℝ := 0
    0 < br.gFrom ∧
    br.gFrom = br.gTo ∧
    br.gFromTo < 0 ∧
    br.gFromTo = br.gToFrom ∧
    -min br.gFrom br.gTo ≤ br.gFromTo ∧
    br.bFromTo = br.bToFrom ∧
    c ^ 2 + s ^ 2 = vk2 * vm2 ∧
    br.flowPFrom vk2 c s + br.flowPTo vm2 c s < min br.gFrom br.gTo * (vk2 + vm2 - 2 * c) := by
  dsimp only
  simp only [PiBranch.flowPFrom_apply, PiBranch.flowPTo_apply, PiBranch.gFrom_eq, PiBranch.gTo_eq,
    PiBranch.gFromTo_eq, PiBranch.gToFrom_eq, PiBranch.bFromTo_eq, PiBranch.bToFrom_eq,
    Real.cos_zero, Real.sin_zero]
  norm_num

end Papers.arxiv_2403_08800
