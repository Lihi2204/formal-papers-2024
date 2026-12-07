module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Vistnes, Vijay Venu Vadlamudi,
   Oddbjørn Gjerde, "A Fast and Scalable Iterative Solution of a Socio-Economic
   Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control",
   arXiv:2407.14124 (v1), https://arxiv.org/abs/2407.14124. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14124.DCPowerFlow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Socio-Economic Two-Stage Corrective SCOPF, P-SCOPF, and Base SCOPF Formulations

Formalizes the probabilistic two-stage post-contingency Corrective Security-Constrained Optimal
Power Flow (C-SCOPF) model, preventive (P-SCOPF) and pre-contingency-only (SCOPF) specializations,
nodal active power balance and radial-islanding post-contingency DC power flow solvability, and
concrete radial-separation feasibility witnesses under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_14124.fractionalLoadShedCap`, `nodalInjection`, `IsPowerBalanced`,
  `sum_nodalInjection`, `exists_dcAngles_iff_isPowerBalanced`,
  `literalEq2b_not_solvable_twoBusGrid`: policy load-shedding cap, unit-to-bus nodal active power
  injection, system power balance characterization of DC solvability, and a counterexample on
  `twoBusGrid` for the literal power-balance equation omitting nominal demand.
- `effectivePostPTDFMatrix`, `postBranchFlows`, `exists_dcAngles_postBranchFlows`: unified linear
  post-contingency branch-flow operator handling both meshed contingencies and single-outage radial
  system separation with grounded post-contingency DC voltage-angle recovery.
- `CSCOPFParams`, `IsWellFormedParams`, `CSCOPFSchedule`, `baseCost`, `shortTermENS`,
  `longTermENS`, `stageCorrectiveCostShort`, `stageCorrectiveCostLong`, `expectedRecourseCost`,
  `eocObjective`, `IsBaseStateFeasible`, `IsStageFeasible`, `IsShortStageFeasible`,
  `IsLongStageFeasible`, `IsCSCOPFFeasible`, `IsBaseSCOPFFeasible`, `IsPSCOPFFeasible`,
  `fourBusRadialSeparation_cscopf_feasible`: complete two-stage C-SCOPF, P-SCOPF, and base SCOPF
  formulations with radial-separation feasibility witness on `fourBusLoopRadialGrid`.

## Source correspondence

Formalizes Section II, Subsection III-A (Eqs. (1a)--(1f) and (2)--(6)), radial separation load
shedding in Subsection III-C (p. 4), and the three-variant SCOPF/P-SCOPF/C-SCOPF definitions in
Section IV (p. 4) of Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn Gjerde,
`arXiv:2407.14124v1`.

## Formalization Notes

- In `arXiv:2407.14124v1`, Eq. (2) expresses net nodal injection as
  $\bm{u}_g - (\bm{\overline{h}}_d - \bm{u}_d)$, where $\bm{\overline{h}}_d$ is nominal demand and
  $\bm{u}_d$ is load shedding (so served demand is $\bm{\overline{h}}_d - \bm{u}_d$). Immediately
  below, Eq. (3) writes $\sum_{g \in \mathcal{G}} u_g - \sum_{d \in \mathcal{D}} u_d = 0$,
  omitting $\bm{\overline{h}}_d$. On `twoBusGrid` with positive nominal demand and zero load
  shedding (`u_d = 0`), literal $\sum_g u_g - \sum_d u_d = 0$ forces $u_g = 0$, giving nonzero
  total nodal injection $-\sum_d \overline{h}_d < 0$ for which no DC voltage angle vector exists
  (`literalEq2b_not_solvable_twoBusGrid`). Using `IsPowerBalanced`, namely
  $\sum_{g \in \mathcal{G}} u_g = \sum_{d \in \mathcal{D}} (\overline{h}_d - u_d)$, makes total
  nodal injection vanish and is necessary and sufficient for DC power flow solvability on every
  reference-connected grid (`exists_dcAngles_iff_isPowerBalanced`).
-/

public section

open Matrix

namespace Papers.arxiv_2407_14124

/-! ### 1. Nodal Active Power Injections, System Balance, and Post-Contingency Flows -/

section NodalAndFlows

variable {V E Gen Dem : Type*}

/-- Policy load-shedding cap $\Gamma = \gamma \sum_{d \in \mathcal{D}} \overline{h}_d^0$ defined as
a fraction `γ` of total system nominal demand. -/
@[expose] def fractionalLoadShedCap [Fintype Dem] (γ : ℝ) (demand : Dem → ℝ) : ℝ :=
  γ * ∑ d : Dem, demand d
theorem fractionalLoadShedCap_def [Fintype Dem] (γ : ℝ) (demand : Dem → ℝ) :
    fractionalLoadShedCap γ demand = γ * ∑ d : Dem, demand d := rfl
@[simp, grind =] theorem fractionalLoadShedCap_apply [Fintype Dem] (γ : ℝ) (demand : Dem → ℝ) :
    fractionalLoadShedCap γ demand = γ * ∑ d : Dem, demand d := rfl

/-- Nonnegativity of `fractionalLoadShedCap` for `0 ≤ γ` and nonnegative demands. -/
theorem fractionalLoadShedCap_nonneg [Fintype Dem] {γ : ℝ} {demand : Dem → ℝ} (hγ : 0 ≤ γ)
    (hdem : ∀ d, 0 ≤ demand d) : 0 ≤ fractionalLoadShedCap γ demand :=
  mul_nonneg hγ (Finset.sum_nonneg fun d _ ↦ hdem d)

/-- When `γ ≤ 1` and demands are nonnegative, `fractionalLoadShedCap γ demand` does not exceed
total system demand. -/
theorem fractionalLoadShedCap_le_sum_demand [Fintype Dem] {γ : ℝ} {demand : Dem → ℝ} (hγ : γ ≤ 1)
    (hdem : ∀ d, 0 ≤ demand d) : fractionalLoadShedCap γ demand ≤ ∑ d : Dem, demand d :=
  (mul_le_mul_of_nonneg_right hγ (Finset.sum_nonneg fun d _ ↦ hdem d)).trans_eq (one_mul _)

/-- Net nodal active power injection vector $\bm{P} = C_{\mathcal{G}} \bm{u}_g -
C_{\mathcal{D}} (\bm{\overline{h}}_d - \bm{u}_d)$ mapping unit generation `u_g` and load shedding
`u_d` to buses `V`. -/
@[expose] def nodalInjection [Fintype Gen] [Fintype Dem] [DecidableEq V] (genBus : Gen → V)
    (demBus : Dem → V) (demand : Dem → ℝ) (u_g : Gen → ℝ) (u_d : Dem → ℝ) : V → ℝ :=
  ElectricalNetwork.assignmentMatrix genBus *ᵥ u_g -
    ElectricalNetwork.assignmentMatrix demBus *ᵥ (demand - u_d)
theorem nodalInjection_def [Fintype Gen] [Fintype Dem] [DecidableEq V] (genBus : Gen → V)
    (demBus : Dem → V) (demand : Dem → ℝ) (u_g : Gen → ℝ) (u_d : Dem → ℝ) :
    nodalInjection genBus demBus demand u_g u_d =
      ElectricalNetwork.assignmentMatrix genBus *ᵥ u_g -
        ElectricalNetwork.assignmentMatrix demBus *ᵥ (demand - u_d) := rfl
@[simp, grind =] theorem nodalInjection_apply [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ) (u_g : Gen → ℝ) (u_d : Dem → ℝ)
    (v : V) : nodalInjection genBus demBus demand u_g u_d v =
      (ElectricalNetwork.assignmentMatrix genBus *ᵥ u_g) v -
        (ElectricalNetwork.assignmentMatrix demBus *ᵥ (demand - u_d)) v := rfl

/-- Corrective adjustments `Δu_g` and `Δu_d` shift `nodalInjection` additively by
`C_gen *ᵥ Δu_g + C_dem *ᵥ Δu_d`. -/
theorem nodalInjection_add_delta [Fintype Gen] [Fintype Dem] [DecidableEq V] (genBus : Gen → V)
    (demBus : Dem → V) (demand : Dem → ℝ) (u_g Δu_g : Gen → ℝ) (u_d Δu_d : Dem → ℝ) :
    nodalInjection genBus demBus demand (u_g + Δu_g) (u_d + Δu_d) =
      nodalInjection genBus demBus demand u_g u_d +
        (ElectricalNetwork.assignmentMatrix genBus *ᵥ Δu_g +
          ElectricalNetwork.assignmentMatrix demBus *ᵥ Δu_d) := by
  have hdem : demand - (u_d + Δu_d) = (demand - u_d) - Δu_d := by ext d; simp [sub_add_eq_sub_sub]
  ext v; simp only [nodalInjection_apply, hdem, Matrix.mulVec_add, Matrix.mulVec_sub,
    Pi.add_apply, Pi.sub_apply]; ring

/-- Summing `nodalInjection` over all buses equals total generation minus total served demand. -/
theorem sum_nodalInjection [Fintype V] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ) (u_g : Gen → ℝ) (u_d : Dem → ℝ) :
    ∑ v : V, nodalInjection genBus demBus demand u_g u_d v =
      ∑ g : Gen, u_g g - ∑ d : Dem, (demand d - u_d d) := by
  simp only [nodalInjection_apply, Finset.sum_sub_distrib,
    ElectricalNetwork.sum_assignmentMatrix_mulVec, Pi.sub_apply]

/-- System-wide active power balance: total generation equals total served load
$\sum_{g \in \mathcal{G}} u_g = \sum_{d \in \mathcal{D}} (\overline{h}_d - u_d)$. -/
@[expose] def IsPowerBalanced [Fintype Gen] [Fintype Dem] (demand : Dem → ℝ) (u_g : Gen → ℝ)
    (u_d : Dem → ℝ) : Prop :=
  ∑ g : Gen, u_g g = ∑ d : Dem, (demand d - u_d d)
theorem IsPowerBalanced_def [Fintype Gen] [Fintype Dem] (demand : Dem → ℝ) (u_g : Gen → ℝ)
    (u_d : Dem → ℝ) :
    IsPowerBalanced demand u_g u_d = (∑ g : Gen, u_g g = ∑ d : Dem, (demand d - u_d d)) := rfl
@[simp, grind =] theorem isPowerBalanced_iff [Fintype Gen] [Fintype Dem] (demand : Dem → ℝ)
    (u_g : Gen → ℝ) (u_d : Dem → ℝ) :
    IsPowerBalanced demand u_g u_d ↔ ∑ g : Gen, u_g g = ∑ d : Dem, (demand d - u_d d) := Iff.rfl

/-- Equivalent linear-sum form of `IsPowerBalanced`:
`∑ g, u_g g + ∑ d, u_d d = ∑ d, demand d`. -/
theorem isPowerBalanced_iff_add_eq_sum_demand [Fintype Gen] [Fintype Dem] (demand : Dem → ℝ)
    (u_g : Gen → ℝ) (u_d : Dem → ℝ) :
    IsPowerBalanced demand u_g u_d ↔ ∑ g : Gen, u_g g + ∑ d : Dem, u_d d = ∑ d : Dem, demand d := by
  rw [isPowerBalanced_iff, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- Total nodal injection sums to zero across `V` if and only if `IsPowerBalanced` holds. -/
theorem sum_nodalInjection_eq_zero_iff_isPowerBalanced [Fintype V] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ) (u_g : Gen → ℝ)
    (u_d : Dem → ℝ) :
    ∑ v : V, nodalInjection genBus demBus demand u_g u_d v = 0 ↔
      IsPowerBalanced demand u_g u_d := by
  rw [sum_nodalInjection, sub_eq_zero, isPowerBalanced_iff]

/-- On any reference-connected `PowerGrid`, a nodal voltage-angle vector solving the full DC power
flow equation exists if and only if `IsPowerBalanced` holds. -/
theorem exists_dcAngles_iff_isPowerBalanced [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {G : PowerGrid V E} (hconn : G.IsRefConnected)
    (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ) (u_g : Gen → ℝ) (u_d : Dem → ℝ) :
    (∃ θ : V → ℝ, G.fullSusceptanceMatrix *ᵥ θ = nodalInjection genBus demBus demand u_g u_d) ↔
      IsPowerBalanced demand u_g u_d := by
  rw [← sum_nodalInjection_eq_zero_iff_isPowerBalanced genBus demBus demand u_g u_d]
  refine ⟨?_, fun hbal ↦ ⟨G.liftedInvSusceptanceMatrix *ᵥ
      nodalInjection genBus demBus demand u_g u_d,
    G.fullSusceptanceMatrix_mulVec_liftedInv_eq
      (PowerGrid.isUnit_det_susceptanceMatrix_of_isRefConnected hconn) hbal⟩⟩
  rintro ⟨θ, hθ⟩
  rw [← hθ, PowerGrid.fullSusceptanceMatrix_def]
  exact ElectricalNetwork.sum_busSusceptanceMatrix_mulVec G.fromNode G.toNode G.susceptance θ

/-- Counterexample on `twoBusGrid` showing that literal `∑ g, u_g g - ∑ d, u_d d = 0` with positive
nominal demand (`demand = ![5]`) and zero load shedding (`u_d = 0`) forces `u_g = 0`, produces
unbalanced nodal injections summing to `-5 ≠ 0`, and admits no DC voltage-angle solution, whereas
`u_g = ![5]` satisfies `IsPowerBalanced` and solves the DC power flow equations with `θ = ![0, -5]`.
-/
theorem literalEq2b_not_solvable_twoBusGrid :
    let genBus : Fin 1 → Fin 2 := fun _ ↦ 0
    let demBus : Fin 1 → Fin 2 := fun _ ↦ 1
    let demand : Fin 1 → ℝ := fun _ ↦ 5
    let u_d : Fin 1 → ℝ := fun _ ↦ 0
    (∀ u_g : Fin 1 → ℝ, (∑ g : Fin 1, u_g g - ∑ d : Fin 1, u_d d = 0) →
      u_g = 0 ∧
      ∑ v : Fin 2, nodalInjection genBus demBus demand u_g u_d v = -5 ∧
      ¬ ∃ θ : Fin 2 → ℝ,
        twoBusGrid.fullSusceptanceMatrix *ᵥ θ = nodalInjection genBus demBus demand u_g u_d) ∧
    (IsPowerBalanced demand (fun _ : Fin 1 ↦ (5 : ℝ)) u_d ∧
      twoBusGrid.fullSusceptanceMatrix *ᵥ ![0, -5] =
        nodalInjection genBus demBus demand (fun _ : Fin 1 ↦ (5 : ℝ)) u_d) := by
  intro genBus demBus demand u_d
  refine ⟨fun u_g hlit ↦ ?_, ?_⟩
  · have hug0 : u_g 0 = 0 := by simpa [u_d] using hlit
    have hug : u_g = 0 := by ext i; fin_cases i; exact hug0
    have hsum : ∑ v : Fin 2, nodalInjection genBus demBus demand u_g u_d v = -5 := by
      rw [sum_nodalInjection]; simp [hug, demand, u_d]
    refine ⟨hug, hsum, fun hsol ↦ ?_⟩
    have hbal := (exists_dcAngles_iff_isPowerBalanced twoBusGrid_isRefConnected
      genBus demBus demand u_g u_d).mp hsol
    have hzero := (sum_nodalInjection_eq_zero_iff_isPowerBalanced
      genBus demBus demand u_g u_d).mpr hbal
    linarith
  · refine ⟨by simp [demand, u_d], ?_⟩
    ext v
    rw [PowerGrid.fullSusceptanceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
    fin_cases v <;> simp [genBus, demBus, demand, u_d, Matrix.mulVec, dotProduct]

/-- Unified post-contingency effective PTDF matrix on `E × V`: uses `G.contPTDFMatrix l` when the
post-contingency network remains connected to `G.refBus`, and `G.contLineSusceptance l *
G.liftedInvSusceptanceMatrix` under single-outage radial separation. -/
@[expose]
noncomputable def effectivePostPTDFMatrix [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l : E) : Matrix E V ℝ :=
  @ite _ (G.IsPostRefConnected l) (Classical.propDecidable _) (G.contPTDFMatrix l)
    (G.contLineSusceptance l * G.liftedInvSusceptanceMatrix)
theorem effectivePostPTDFMatrix_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l : E) :
    effectivePostPTDFMatrix G l =
      @ite _ (G.IsPostRefConnected l) (Classical.propDecidable _) (G.contPTDFMatrix l)
        (G.contLineSusceptance l * G.liftedInvSusceptanceMatrix) := rfl

/-- Under post-contingency connectivity, `effectivePostPTDFMatrix G l` equals `G.contPTDFMatrix l`.
-/
theorem effectivePostPTDFMatrix_of_isPostRefConnected [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : PowerGrid V E} {l : E} (h : G.IsPostRefConnected l) :
    effectivePostPTDFMatrix G l = G.contPTDFMatrix l := by
  rw [effectivePostPTDFMatrix_def]
  exact (@ite_eq_left_iff _ (G.IsPostRefConnected l) (Classical.propDecidable _) _ _).mpr
    fun hn ↦ absurd h hn

/-- Under single-outage system separation, `effectivePostPTDFMatrix G l` equals
`G.contLineSusceptance l * G.liftedInvSusceptanceMatrix`. -/
theorem effectivePostPTDFMatrix_of_not_isPostRefConnected [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : PowerGrid V E} {l : E} (h : ¬ G.IsPostRefConnected l) :
    effectivePostPTDFMatrix G l = G.contLineSusceptance l * G.liftedInvSusceptanceMatrix := by
  rw [effectivePostPTDFMatrix_def]
  exact (@ite_eq_right_iff _ (G.IsPostRefConnected l) (Classical.propDecidable _) _ _).mpr
    fun hp ↦ absurd hp h

/-- Unified linear post-contingency branch-flow map `effectivePostPTDFMatrix G l *ᵥ P_inj`. -/
@[expose] noncomputable def postBranchFlows [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l : E) (P_inj : V → ℝ) : E → ℝ :=
  effectivePostPTDFMatrix G l *ᵥ P_inj
theorem postBranchFlows_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l : E) (P_inj : V → ℝ) :
    postBranchFlows G l P_inj = effectivePostPTDFMatrix G l *ᵥ P_inj := rfl
@[simp, grind =] theorem postBranchFlows_apply [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : PowerGrid V E) (l : E) (P_inj : V → ℝ) (m : E) :
    postBranchFlows G l P_inj m = (effectivePostPTDFMatrix G l *ᵥ P_inj) m := rfl

/-- When `G.IsPostRefConnected l`, `postBranchFlows G l P_inj = G.contPTDFMatrix l *ᵥ P_inj`. -/
theorem postBranchFlows_of_isPostRefConnected [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : PowerGrid V E} {l : E} (h : G.IsPostRefConnected l) (P_inj : V → ℝ) :
    postBranchFlows G l P_inj = G.contPTDFMatrix l *ᵥ P_inj := by
  rw [postBranchFlows_def, effectivePostPTDFMatrix_of_isPostRefConnected h]

/-- When `¬ G.IsPostRefConnected l`, `postBranchFlows` evaluates `G.contLineSusceptance l` on
`G.liftedInvSusceptanceMatrix *ᵥ P_inj`. -/
theorem postBranchFlows_of_not_isPostRefConnected [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : PowerGrid V E} {l : E} (h : ¬ G.IsPostRefConnected l) (P_inj : V → ℝ) :
    postBranchFlows G l P_inj =
      G.contLineSusceptance l *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P_inj) := by
  rw [postBranchFlows_def, effectivePostPTDFMatrix_of_not_isPostRefConnected h,
    Matrix.mulVec_mulVec]

/-- Linearity of `postBranchFlows` under addition of nodal injection vectors. -/
theorem postBranchFlows_add [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l : E) (P₁ P₂ : V → ℝ) :
    postBranchFlows G l (P₁ + P₂) = postBranchFlows G l P₁ + postBranchFlows G l P₂ := by
  rw [postBranchFlows_def G, Matrix.mulVec_add]; rfl

/-- Linearity of `postBranchFlows` under scalar multiplication. -/
theorem postBranchFlows_smul [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l : E) (c : ℝ) (P_inj : V → ℝ) :
    postBranchFlows G l (c • P_inj) = c • postBranchFlows G l P_inj := by
  rw [postBranchFlows_def G, Matrix.mulVec_smul]; rfl

/-- Unified post-contingency DC solvability theorem: on any reference-connected grid `G`, if
`P_inj` is balanced (`∑ v, P_inj v = 0`) and vanishes on every bus disconnected from `G.refBus`
after outaging `l`, there exists a grounded voltage-angle vector `θ' : V → ℝ` (`θ' G.refBus = 0`)
solving `G.contFullSusceptanceMatrix l *ᵥ θ' = P_inj` whose physical branch flows equal
`postBranchFlows G l P_inj` (with zero flow on the outaged branch `l`). -/
theorem exists_dcAngles_postBranchFlows [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : PowerGrid V E} (hconn : G.IsRefConnected) (l : E) {P_inj : V → ℝ}
    (hbal : ∑ v : V, P_inj v = 0)
    (hcut : ∀ v : V, ¬ G.IsPostRefReachable l v → P_inj v = 0) :
    ∃ θ' : V → ℝ, θ' G.refBus = 0 ∧
      G.contFullSusceptanceMatrix l *ᵥ θ' = P_inj ∧
      G.contLineSusceptance l *ᵥ θ' = postBranchFlows G l P_inj ∧
      postBranchFlows G l P_inj l = 0 := by
  classical
  by_cases hpost : G.IsPostRefConnected l
  · let θ' : V → ℝ :=
      ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ *ᵥ P_inj
    have hdet : IsUnit (G.contSusceptanceMatrix l).det :=
      (G.isUnit_det_contSusceptanceMatrix_iff_isPostRefConnected l).mpr hpost
    have hdet' : IsUnit (ElectricalNetwork.slackReducedMatrix
        (ElectricalNetwork.busSusceptanceMatrix G.fromNode G.toNode (G.contSusceptance l))
        G.refBus).det := by
      rwa [← PowerGrid.contFullSusceptanceMatrix_def, ← PowerGrid.contSusceptanceMatrix_def]
    have hBθ : G.contFullSusceptanceMatrix l *ᵥ θ' = P_inj := by
      rw [PowerGrid.contFullSusceptanceMatrix_def]
      simpa [θ', PowerGrid.contSusceptanceMatrix_def, PowerGrid.contFullSusceptanceMatrix_def]
        using ElectricalNetwork.busSusceptanceMatrix_mulVec_slackLift_eq hdet' hbal
    have hflow : G.contLineSusceptance l *ᵥ θ' = postBranchFlows G l P_inj := by
      rw [postBranchFlows_of_isPostRefConnected hpost]
      change G.contLineSusceptance l *ᵥ
        (ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ *ᵥ P_inj) = _
      rw [Matrix.mulVec_mulVec]; congr 1
    have hl0 : postBranchFlows G l P_inj l = 0 := by
      rw [← hflow, G.contLineSusceptance_mulVec_apply, G.contSusceptance_apply]; simp
    exact ⟨θ', ElectricalNetwork.slackLiftMatrix_mulVec_slack _ _ _, hBθ, hflow, hl0⟩
  · let θ' : V → ℝ := G.liftedInvSusceptanceMatrix *ᵥ P_inj
    have hBθ : G.contFullSusceptanceMatrix l *ᵥ θ' = P_inj :=
      G.contFullSusceptanceMatrix_mulVec_liftedInv_of_islanded hconn hpost hbal hcut
    have hflow : G.contLineSusceptance l *ᵥ θ' = postBranchFlows G l P_inj :=
      (postBranchFlows_of_not_isPostRefConnected hpost P_inj).symm
    have hl0 : postBranchFlows G l P_inj l = 0 := by
      rw [← hflow]
      exact G.contLineSusceptance_mulVec_liftedInv_eq_zero_of_islanded hconn hpost hbal hcut
        (Or.inl rfl)
    exact ⟨θ', G.liftedInvSusceptanceMatrix_mulVec_refBus P_inj, hBθ, hflow, hl0⟩

end NodalAndFlows

/-! ### 2. Two-Stage C-SCOPF, P-SCOPF, and Base SCOPF Formulation -/

/-- Pure-data system, cost, probability, capacity, thermal, ramping, and policy parameters for the
two-stage post-contingency Security-Constrained Optimal Power Flow problem. -/
@[ext]
structure CSCOPFParams (V E Gen Dem K : Type*) where
  /-- Underlying transmission network. -/
  grid : PowerGrid V E
  /-- Bus location of each generating unit. -/
  genBus : Gen → V
  /-- Bus location of each demand unit. -/
  demBus : Dem → V
  /-- Single branch outaged in contingency `k`. -/
  outageBranch : K → E
  /-- Pre-contingency marginal generation cost $c_g$. -/
  genCost : Gen → ℝ
  /-- Pre-contingency value of lost load. -/
  vollPre : Dem → ℝ
  /-- Outage probability $\pi^k$ of contingency `k`. -/
  prob : K → ℝ
  /-- Short-term post-contingency redispatch cost per unit of $|\Delta u_g^{k1}|$. -/
  redispatchCostShort : K → Gen → ℝ
  /-- Long-term post-contingency redispatch cost per unit of $|\Delta u_g^{k2}|$. -/
  redispatchCostLong : K → Gen → ℝ
  /-- Short-term post-contingency value of lost load. -/
  vollShort : K → Dem → ℝ
  /-- Long-term post-contingency value of lost load. -/
  vollLong : K → Dem → ℝ
  /-- Maximum active power output $\overline{h}_g^0$ of generator `g`. -/
  genMax : Gen → ℝ
  /-- Nominal active power demand $\overline{h}_d^0$ of demand `d`. -/
  demand : Dem → ℝ
  /-- Pre-contingency branch active power thermal limit $\overline{h}_l^0$. -/
  branchLimitBase : E → ℝ
  /-- Short-term post-contingency emergency branch thermal limit $\overline{h}_l^{k1}$. -/
  branchLimitShort : K → E → ℝ
  /-- Long-term post-contingency emergency branch thermal limit $\overline{h}_l^{k2}$. -/
  branchLimitLong : K → E → ℝ
  /-- Short-term post-contingency generator ramping limit $\Delta u_g^{k1}$. -/
  rampLimitShort : K → Gen → ℝ
  /-- Long-term post-contingency generator ramping limit $\Delta u_g^{k2}$. -/
  rampLimitLong : K → Gen → ℝ
  /-- Pre-contingency system load-shedding cap $\Gamma^0$. -/
  maxLoadShedBase : ℝ
  /-- Short-term post-contingency policy load-shedding cap $\Gamma^{k1}$. -/
  maxLoadShedShort : K → ℝ
  /-- Long-term post-contingency policy load-shedding cap $\Gamma^{k2}$. -/
  maxLoadShedLong : K → ℝ

/-- Physical well-formedness of `CSCOPFParams`: reference-bus connectivity of `P.grid` together
with nonnegativity of probabilities, costs, capacities, demands, thermal limits, ramping bounds,
and load-shedding caps. -/
@[expose] def IsWellFormedParams {V E Gen Dem K : Type*} (P : CSCOPFParams V E Gen Dem K) : Prop :=
  P.grid.IsRefConnected ∧
    (∀ g, 0 ≤ P.genCost g) ∧ (∀ d, 0 ≤ P.vollPre d) ∧ (∀ k, 0 ≤ P.prob k) ∧
    (∀ k g, 0 ≤ P.redispatchCostShort k g) ∧ (∀ k g, 0 ≤ P.redispatchCostLong k g) ∧
    (∀ k d, 0 ≤ P.vollShort k d) ∧ (∀ k d, 0 ≤ P.vollLong k d) ∧
    (∀ g, 0 ≤ P.genMax g) ∧ (∀ d, 0 ≤ P.demand d) ∧
    (∀ l, 0 ≤ P.branchLimitBase l) ∧
    (∀ k l, 0 ≤ P.branchLimitShort k l) ∧ (∀ k l, 0 ≤ P.branchLimitLong k l) ∧
    (∀ k g, 0 ≤ P.rampLimitShort k g) ∧ (∀ k g, 0 ≤ P.rampLimitLong k g) ∧
    0 ≤ P.maxLoadShedBase ∧ (∀ k, 0 ≤ P.maxLoadShedShort k) ∧ (∀ k, 0 ≤ P.maxLoadShedLong k)
theorem IsWellFormedParams_def {V E Gen Dem K : Type*} (P : CSCOPFParams V E Gen Dem K) :
    IsWellFormedParams P =
      (P.grid.IsRefConnected ∧
        (∀ g, 0 ≤ P.genCost g) ∧ (∀ d, 0 ≤ P.vollPre d) ∧ (∀ k, 0 ≤ P.prob k) ∧
        (∀ k g, 0 ≤ P.redispatchCostShort k g) ∧ (∀ k g, 0 ≤ P.redispatchCostLong k g) ∧
        (∀ k d, 0 ≤ P.vollShort k d) ∧ (∀ k d, 0 ≤ P.vollLong k d) ∧
        (∀ g, 0 ≤ P.genMax g) ∧ (∀ d, 0 ≤ P.demand d) ∧
        (∀ l, 0 ≤ P.branchLimitBase l) ∧
        (∀ k l, 0 ≤ P.branchLimitShort k l) ∧ (∀ k l, 0 ≤ P.branchLimitLong k l) ∧
        (∀ k g, 0 ≤ P.rampLimitShort k g) ∧ (∀ k g, 0 ≤ P.rampLimitLong k g) ∧
        0 ≤ P.maxLoadShedBase ∧
        (∀ k, 0 ≤ P.maxLoadShedShort k) ∧ (∀ k, 0 ≤ P.maxLoadShedLong k)) := rfl
@[grind =] theorem isWellFormedParams_iff {V E Gen Dem K : Type*}
    (P : CSCOPFParams V E Gen Dem K) :
    IsWellFormedParams P ↔
      P.grid.IsRefConnected ∧
        (∀ g, 0 ≤ P.genCost g) ∧ (∀ d, 0 ≤ P.vollPre d) ∧ (∀ k, 0 ≤ P.prob k) ∧
        (∀ k g, 0 ≤ P.redispatchCostShort k g) ∧ (∀ k g, 0 ≤ P.redispatchCostLong k g) ∧
        (∀ k d, 0 ≤ P.vollShort k d) ∧ (∀ k d, 0 ≤ P.vollLong k d) ∧
        (∀ g, 0 ≤ P.genMax g) ∧ (∀ d, 0 ≤ P.demand d) ∧
        (∀ l, 0 ≤ P.branchLimitBase l) ∧
        (∀ k l, 0 ≤ P.branchLimitShort k l) ∧ (∀ k l, 0 ≤ P.branchLimitLong k l) ∧
        (∀ k g, 0 ≤ P.rampLimitShort k g) ∧ (∀ k g, 0 ≤ P.rampLimitLong k g) ∧
        0 ≤ P.maxLoadShedBase ∧
        (∀ k, 0 ≤ P.maxLoadShedShort k) ∧ (∀ k, 0 ≤ P.maxLoadShedLong k) := Iff.rfl

/-- Decision schedule of pre-contingency dispatch `(genBase, shedBase)` and two-stage
post-contingency corrective controls `(genDeltaShort, shedShort, genDeltaLong, shedLong)`. -/
@[ext]
structure CSCOPFSchedule (Gen Dem K : Type*) where
  /-- Pre-contingency active power generation $u_g^0$. -/
  genBase : Gen → ℝ
  /-- Pre-contingency load shedding $u_d^0$. -/
  shedBase : Dem → ℝ
  /-- Short-term post-contingency generation adjustment $\Delta u_g^{k1}$. -/
  genDeltaShort : K → Gen → ℝ
  /-- Short-term post-contingency corrective load shedding $u_d^{k1}$. -/
  shedShort : K → Dem → ℝ
  /-- Long-term post-contingency generation adjustment $\Delta u_g^{k2}$. -/
  genDeltaLong : K → Gen → ℝ
  /-- Long-term post-contingency corrective load shedding $u_d^{k2}$. -/
  shedLong : K → Dem → ℝ

namespace CSCOPFSchedule

section AlgebraAndTopology

variable {Gen Dem K : Type*}

/-- Canonical 6-tuple product projection of `CSCOPFSchedule`. -/
@[expose] def toTuple (s : CSCOPFSchedule Gen Dem K) :
    (Gen → ℝ) × (Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) :=
  (s.genBase, s.shedBase, s.genDeltaShort, s.shedShort, s.genDeltaLong, s.shedLong)
theorem toTuple_def (s : CSCOPFSchedule Gen Dem K) :
    s.toTuple =
      (s.genBase, s.shedBase, s.genDeltaShort, s.shedShort, s.genDeltaLong, s.shedLong) := rfl
@[simp, grind =] theorem toTuple_apply (s : CSCOPFSchedule Gen Dem K) :
    s.toTuple =
      (s.genBase, s.shedBase, s.genDeltaShort, s.shedShort, s.genDeltaLong, s.shedLong) := rfl

/-- Inverse constructor from a 6-tuple of component functions to `CSCOPFSchedule`. -/
@[expose] def ofTuple
    (t : (Gen → ℝ) × (Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ)) :
    CSCOPFSchedule Gen Dem K :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
theorem ofTuple_def
    (t : (Gen → ℝ) × (Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ)) :
    ofTuple t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩ := rfl
theorem toTuple_ofTuple
    (t : (Gen → ℝ) × (Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ)) :
    (ofTuple t).toTuple = t := rfl
theorem ofTuple_toTuple (s : CSCOPFSchedule Gen Dem K) :
    ofTuple s.toTuple = s := rfl

/-- Injectivity of `toTuple`. -/
theorem toTuple_injective : Function.Injective (toTuple : CSCOPFSchedule Gen Dem K → _) :=
  fun a b (h : toTuple a = toTuple b) ↦ by cases a; cases b; cases h; rfl

instance : Zero (CSCOPFSchedule Gen Dem K) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add (CSCOPFSchedule Gen Dem K) :=
  ⟨fun a b ↦ ⟨a.1 + b.1, a.2 + b.2, a.3 + b.3, a.4 + b.4, a.5 + b.5, a.6 + b.6⟩⟩
instance : Neg (CSCOPFSchedule Gen Dem K) := ⟨fun a ↦ ⟨-a.1, -a.2, -a.3, -a.4, -a.5, -a.6⟩⟩
instance : Sub (CSCOPFSchedule Gen Dem K) :=
  ⟨fun a b ↦ ⟨a.1 - b.1, a.2 - b.2, a.3 - b.3, a.4 - b.4, a.5 - b.5, a.6 - b.6⟩⟩
instance : SMul ℕ (CSCOPFSchedule Gen Dem K) :=
  ⟨fun n a ↦ ⟨n • a.1, n • a.2, n • a.3, n • a.4, n • a.5, n • a.6⟩⟩
instance : SMul ℤ (CSCOPFSchedule Gen Dem K) :=
  ⟨fun z a ↦ ⟨z • a.1, z • a.2, z • a.3, z • a.4, z • a.5, z • a.6⟩⟩
instance : SMul ℝ (CSCOPFSchedule Gen Dem K) :=
  ⟨fun c a ↦ ⟨c • a.1, c • a.2, c • a.3, c • a.4, c • a.5, c • a.6⟩⟩

@[simp] theorem zero_genBase : (0 : CSCOPFSchedule Gen Dem K).genBase = 0 := rfl
@[simp] theorem zero_shedBase : (0 : CSCOPFSchedule Gen Dem K).shedBase = 0 := rfl
@[simp] theorem zero_genDeltaShort : (0 : CSCOPFSchedule Gen Dem K).genDeltaShort = 0 := rfl
@[simp] theorem zero_shedShort : (0 : CSCOPFSchedule Gen Dem K).shedShort = 0 := rfl
@[simp] theorem zero_genDeltaLong : (0 : CSCOPFSchedule Gen Dem K).genDeltaLong = 0 := rfl
@[simp] theorem zero_shedLong : (0 : CSCOPFSchedule Gen Dem K).shedLong = 0 := rfl

@[simp] theorem add_genBase (a b : CSCOPFSchedule Gen Dem K) :
    (a + b).genBase = a.genBase + b.genBase := rfl
@[simp] theorem add_shedBase (a b : CSCOPFSchedule Gen Dem K) :
    (a + b).shedBase = a.shedBase + b.shedBase := rfl
@[simp] theorem add_genDeltaShort (a b : CSCOPFSchedule Gen Dem K) :
    (a + b).genDeltaShort = a.genDeltaShort + b.genDeltaShort := rfl
@[simp] theorem add_shedShort (a b : CSCOPFSchedule Gen Dem K) :
    (a + b).shedShort = a.shedShort + b.shedShort := rfl
@[simp] theorem add_genDeltaLong (a b : CSCOPFSchedule Gen Dem K) :
    (a + b).genDeltaLong = a.genDeltaLong + b.genDeltaLong := rfl
@[simp] theorem add_shedLong (a b : CSCOPFSchedule Gen Dem K) :
    (a + b).shedLong = a.shedLong + b.shedLong := rfl

@[simp] theorem smul_genBase (c : ℝ) (a : CSCOPFSchedule Gen Dem K) :
    (c • a).genBase = c • a.genBase := rfl
@[simp] theorem smul_shedBase (c : ℝ) (a : CSCOPFSchedule Gen Dem K) :
    (c • a).shedBase = c • a.shedBase := rfl
@[simp] theorem smul_genDeltaShort (c : ℝ) (a : CSCOPFSchedule Gen Dem K) :
    (c • a).genDeltaShort = c • a.genDeltaShort := rfl
@[simp] theorem smul_shedShort (c : ℝ) (a : CSCOPFSchedule Gen Dem K) :
    (c • a).shedShort = c • a.shedShort := rfl
@[simp] theorem smul_genDeltaLong (c : ℝ) (a : CSCOPFSchedule Gen Dem K) :
    (c • a).genDeltaLong = c • a.genDeltaLong := rfl
@[simp] theorem smul_shedLong (c : ℝ) (a : CSCOPFSchedule Gen Dem K) :
    (c • a).shedLong = c • a.shedLong := rfl

instance : AddCommGroup (CSCOPFSchedule Gen Dem K) :=
  toTuple_injective.addCommGroup toTuple rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (CSCOPFSchedule Gen Dem K) :=
  Function.Injective.module ℝ ⟨⟨toTuple, rfl⟩, fun _ _ ↦ rfl⟩ toTuple_injective fun _ _ ↦ rfl

instance : TopologicalSpace (CSCOPFSchedule Gen Dem K) :=
  TopologicalSpace.induced toTuple inferInstance

/-- Continuous linear equivalence between `CSCOPFSchedule Gen Dem K` and the 6-fold product of
component function spaces. -/
@[expose] def tupleCLE :
    CSCOPFSchedule Gen Dem K ≃L[ℝ]
      (Gen → ℝ) × (Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) × (K → Gen → ℝ) × (K → Dem → ℝ) where
  toFun := toTuple
  invFun := ofTuple
  left_inv := ofTuple_toTuple
  right_inv := toTuple_ofTuple
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space (CSCOPFSchedule Gen Dem K) :=
  Topology.IsEmbedding.t2Space (f := toTuple)
    ⟨Topology.IsInducing.induced toTuple, toTuple_injective⟩

/-- Continuity of `genBase`. -/
@[fun_prop] theorem continuous_genBase :
    Continuous (genBase : CSCOPFSchedule Gen Dem K → Gen → ℝ) :=
  show Continuous (genBase : CSCOPFSchedule Gen Dem K → Gen → ℝ) from
    continuous_fst.comp (continuous_induced_dom (f := toTuple))
/-- Continuity of `shedBase`. -/
@[fun_prop] theorem continuous_shedBase :
    Continuous (shedBase : CSCOPFSchedule Gen Dem K → Dem → ℝ) :=
  show Continuous (shedBase : CSCOPFSchedule Gen Dem K → Dem → ℝ) from
    continuous_fst.comp (continuous_snd.comp (continuous_induced_dom (f := toTuple)))
/-- Continuity of `genDeltaShort`. -/
@[fun_prop] theorem continuous_genDeltaShort :
    Continuous (genDeltaShort : CSCOPFSchedule Gen Dem K → K → Gen → ℝ) :=
  show Continuous (genDeltaShort : CSCOPFSchedule Gen Dem K → K → Gen → ℝ) from
    continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_induced_dom (f := toTuple))))
/-- Continuity of `shedShort`. -/
@[fun_prop] theorem continuous_shedShort :
    Continuous (shedShort : CSCOPFSchedule Gen Dem K → K → Dem → ℝ) :=
  show Continuous (shedShort : CSCOPFSchedule Gen Dem K → K → Dem → ℝ) from
    continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_induced_dom (f := toTuple)))))
/-- Continuity of `genDeltaLong`. -/
@[fun_prop] theorem continuous_genDeltaLong :
    Continuous (genDeltaLong : CSCOPFSchedule Gen Dem K → K → Gen → ℝ) :=
  show Continuous (genDeltaLong : CSCOPFSchedule Gen Dem K → K → Gen → ℝ) from
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_induced_dom (f := toTuple))))))
/-- Continuity of `shedLong`. -/
@[fun_prop] theorem continuous_shedLong :
    Continuous (shedLong : CSCOPFSchedule Gen Dem K → K → Dem → ℝ) :=
  show Continuous (shedLong : CSCOPFSchedule Gen Dem K → K → Dem → ℝ) from
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_induced_dom (f := toTuple))))))

end AlgebraAndTopology

end CSCOPFSchedule

section FormulationDefs

variable {V E Gen Dem K : Type*}

/-- Projection of `s` onto its pre-contingency dispatch with zero post-contingency adjustments. -/
@[expose] def zeroRecourseSchedule (s : CSCOPFSchedule Gen Dem K) : CSCOPFSchedule Gen Dem K :=
  ⟨s.genBase, s.shedBase, 0, 0, 0, 0⟩
theorem zeroRecourseSchedule_def (s : CSCOPFSchedule Gen Dem K) :
    zeroRecourseSchedule s = ⟨s.genBase, s.shedBase, 0, 0, 0, 0⟩ := rfl
@[simp, grind =] theorem zeroRecourseSchedule_genBase (s : CSCOPFSchedule Gen Dem K) :
    (zeroRecourseSchedule s).genBase = s.genBase := rfl
@[simp, grind =] theorem zeroRecourseSchedule_shedBase (s : CSCOPFSchedule Gen Dem K) :
    (zeroRecourseSchedule s).shedBase = s.shedBase := rfl
@[simp, grind =] theorem zeroRecourseSchedule_genDeltaShort (s : CSCOPFSchedule Gen Dem K) :
    (zeroRecourseSchedule s).genDeltaShort = 0 := rfl
@[simp, grind =] theorem zeroRecourseSchedule_shedShort (s : CSCOPFSchedule Gen Dem K) :
    (zeroRecourseSchedule s).shedShort = 0 := rfl
@[simp, grind =] theorem zeroRecourseSchedule_genDeltaLong (s : CSCOPFSchedule Gen Dem K) :
    (zeroRecourseSchedule s).genDeltaLong = 0 := rfl
@[simp, grind =] theorem zeroRecourseSchedule_shedLong (s : CSCOPFSchedule Gen Dem K) :
    (zeroRecourseSchedule s).shedLong = 0 := rfl

/-- Predicate stating that all post-contingency adjustments of `s` vanish identically. -/
@[expose] def IsZeroRecourse (s : CSCOPFSchedule Gen Dem K) : Prop :=
  s.genDeltaShort = 0 ∧ s.shedShort = 0 ∧ s.genDeltaLong = 0 ∧ s.shedLong = 0
theorem IsZeroRecourse_def (s : CSCOPFSchedule Gen Dem K) :
    IsZeroRecourse s =
      (s.genDeltaShort = 0 ∧ s.shedShort = 0 ∧ s.genDeltaLong = 0 ∧ s.shedLong = 0) := rfl
@[grind =] theorem isZeroRecourse_iff (s : CSCOPFSchedule Gen Dem K) :
    IsZeroRecourse s ↔
      s.genDeltaShort = 0 ∧ s.shedShort = 0 ∧ s.genDeltaLong = 0 ∧ s.shedLong = 0 := Iff.rfl

/-- `zeroRecourseSchedule s` always satisfies `IsZeroRecourse`. -/
theorem isZeroRecourse_zeroRecourseSchedule (s : CSCOPFSchedule Gen Dem K) :
    IsZeroRecourse (zeroRecourseSchedule s) := ⟨rfl, rfl, rfl, rfl⟩

/-- Pre-contingency nodal active power injection vector of schedule `s`. -/
@[expose] def baseNodalInjection [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) : V → ℝ :=
  nodalInjection P.genBus P.demBus P.demand s.genBase s.shedBase
theorem baseNodalInjection_def [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    baseNodalInjection P s = nodalInjection P.genBus P.demBus P.demand s.genBase s.shedBase := rfl
@[simp, grind =] theorem baseNodalInjection_apply [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (v : V) :
    baseNodalInjection P s v = nodalInjection P.genBus P.demBus P.demand s.genBase s.shedBase v :=
  rfl

/-- Short-term post-contingency nodal active power injection vector in contingency `k`. -/
@[expose] def shortNodalInjection [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) : V → ℝ :=
  nodalInjection P.genBus P.demBus P.demand (s.genBase + s.genDeltaShort k)
    (s.shedBase + s.shedShort k)
theorem shortNodalInjection_def [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortNodalInjection P s k =
      nodalInjection P.genBus P.demBus P.demand (s.genBase + s.genDeltaShort k)
        (s.shedBase + s.shedShort k) := rfl
@[simp, grind =] theorem shortNodalInjection_apply [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) (v : V) :
    shortNodalInjection P s k v =
      nodalInjection P.genBus P.demBus P.demand (s.genBase + s.genDeltaShort k)
        (s.shedBase + s.shedShort k) v := rfl

/-- Long-term post-contingency nodal active power injection vector in contingency `k`. -/
@[expose] def longNodalInjection [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) : V → ℝ :=
  nodalInjection P.genBus P.demBus P.demand (s.genBase + s.genDeltaLong k)
    (s.shedBase + s.shedLong k)
theorem longNodalInjection_def [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    longNodalInjection P s k =
      nodalInjection P.genBus P.demBus P.demand (s.genBase + s.genDeltaLong k)
        (s.shedBase + s.shedLong k) := rfl
@[simp, grind =] theorem longNodalInjection_apply [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) (v : V) :
    longNodalInjection P s k v =
      nodalInjection P.genBus P.demBus P.demand (s.genBase + s.genDeltaLong k)
        (s.shedBase + s.shedLong k) v := rfl

/-- Pre-contingency branch active power flows `P.grid.ptdfMatrix *ᵥ baseNodalInjection P s`. -/
@[expose] noncomputable def baseBranchFlows [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) : E → ℝ :=
  P.grid.ptdfMatrix *ᵥ baseNodalInjection P s
theorem baseBranchFlows_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    baseBranchFlows P s = P.grid.ptdfMatrix *ᵥ baseNodalInjection P s := rfl
@[simp, grind =] theorem baseBranchFlows_apply [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (l : E) :
    baseBranchFlows P s l = (P.grid.ptdfMatrix *ᵥ baseNodalInjection P s) l := rfl

/-- Short-term post-contingency branch active power flows in contingency `k`. -/
@[expose] noncomputable def shortBranchFlows [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) : E → ℝ :=
  postBranchFlows P.grid (P.outageBranch k) (shortNodalInjection P s k)
theorem shortBranchFlows_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortBranchFlows P s k =
      postBranchFlows P.grid (P.outageBranch k) (shortNodalInjection P s k) := rfl
@[simp, grind =] theorem shortBranchFlows_apply [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) (l : E) :
    shortBranchFlows P s k l =
      postBranchFlows P.grid (P.outageBranch k) (shortNodalInjection P s k) l := rfl

/-- Long-term post-contingency branch active power flows in contingency `k`. -/
@[expose] noncomputable def longBranchFlows [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) : E → ℝ :=
  postBranchFlows P.grid (P.outageBranch k) (longNodalInjection P s k)
theorem longBranchFlows_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    longBranchFlows P s k =
      postBranchFlows P.grid (P.outageBranch k) (longNodalInjection P s k) := rfl
@[simp, grind =] theorem longBranchFlows_apply [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) (l : E) :
    longBranchFlows P s k l =
      postBranchFlows P.grid (P.outageBranch k) (longNodalInjection P s k) l := rfl

/-- Pre-contingency operational cost (generation cost plus pre-contingency cost of energy not
served). -/
@[expose] def baseCost [Fintype Gen] [Fintype Dem] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) : ℝ :=
  ∑ g : Gen, P.genCost g * s.genBase g + ∑ d : Dem, P.vollPre d * s.shedBase d
theorem baseCost_def [Fintype Gen] [Fintype Dem] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    baseCost P s = ∑ g : Gen, P.genCost g * s.genBase g + ∑ d : Dem, P.vollPre d * s.shedBase d :=
  rfl
@[simp, grind =] theorem baseCost_apply [Fintype Gen] [Fintype Dem]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    baseCost P s = ∑ g : Gen, P.genCost g * s.genBase g + ∑ d : Dem, P.vollPre d * s.shedBase d :=
  rfl

/-- Short-term post-contingency energy not served (ENS) in contingency `k`. -/
@[expose] def shortTermENS [Fintype Dem] (s : CSCOPFSchedule Gen Dem K) (k : K) : ℝ :=
  ∑ d : Dem, s.shedShort k d
theorem shortTermENS_def [Fintype Dem] (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortTermENS s k = ∑ d : Dem, s.shedShort k d := rfl
@[simp, grind =] theorem shortTermENS_apply [Fintype Dem] (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortTermENS s k = ∑ d : Dem, s.shedShort k d := rfl

/-- Long-term post-contingency energy not served (ENS) in contingency `k`. -/
@[expose] def longTermENS [Fintype Dem] (s : CSCOPFSchedule Gen Dem K) (k : K) : ℝ :=
  ∑ d : Dem, s.shedLong k d
theorem longTermENS_def [Fintype Dem] (s : CSCOPFSchedule Gen Dem K) (k : K) :
    longTermENS s k = ∑ d : Dem, s.shedLong k d := rfl
@[simp, grind =] theorem longTermENS_apply [Fintype Dem] (s : CSCOPFSchedule Gen Dem K) (k : K) :
    longTermENS s k = ∑ d : Dem, s.shedLong k d := rfl

/-- Short-term post-contingency corrective cost in contingency `k`. -/
@[expose] def stageCorrectiveCostShort [Fintype Gen] [Fintype Dem] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) : ℝ :=
  ∑ g : Gen, P.redispatchCostShort k g * |s.genDeltaShort k g| +
    ∑ d : Dem, P.vollShort k d * s.shedShort k d
theorem stageCorrectiveCostShort_def [Fintype Gen] [Fintype Dem] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    stageCorrectiveCostShort P s k =
      ∑ g : Gen, P.redispatchCostShort k g * |s.genDeltaShort k g| +
        ∑ d : Dem, P.vollShort k d * s.shedShort k d := rfl
@[simp, grind =] theorem stageCorrectiveCostShort_apply [Fintype Gen] [Fintype Dem]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    stageCorrectiveCostShort P s k =
      ∑ g : Gen, P.redispatchCostShort k g * |s.genDeltaShort k g| +
        ∑ d : Dem, P.vollShort k d * s.shedShort k d := rfl

/-- Long-term post-contingency corrective cost in contingency `k`. -/
@[expose] def stageCorrectiveCostLong [Fintype Gen] [Fintype Dem] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) : ℝ :=
  ∑ g : Gen, P.redispatchCostLong k g * |s.genDeltaLong k g| +
    ∑ d : Dem, P.vollLong k d * s.shedLong k d
theorem stageCorrectiveCostLong_def [Fintype Gen] [Fintype Dem] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    stageCorrectiveCostLong P s k =
      ∑ g : Gen, P.redispatchCostLong k g * |s.genDeltaLong k g| +
        ∑ d : Dem, P.vollLong k d * s.shedLong k d := rfl
@[simp, grind =] theorem stageCorrectiveCostLong_apply [Fintype Gen] [Fintype Dem]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    stageCorrectiveCostLong P s k =
      ∑ g : Gen, P.redispatchCostLong k g * |s.genDeltaLong k g| +
        ∑ d : Dem, P.vollLong k d * s.shedLong k d := rfl

/-- Probability-weighted expected post-contingency recourse cost across all contingencies `K`. -/
@[expose]
def expectedRecourseCost [Fintype Gen] [Fintype Dem] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) : ℝ :=
  ∑ k : K, P.prob k * (stageCorrectiveCostShort P s k + stageCorrectiveCostLong P s k)
theorem expectedRecourseCost_def [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    expectedRecourseCost P s =
      ∑ k : K, P.prob k * (stageCorrectiveCostShort P s k + stageCorrectiveCostLong P s k) := rfl
@[simp, grind =] theorem expectedRecourseCost_apply [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    expectedRecourseCost P s =
      ∑ k : K, P.prob k * (stageCorrectiveCostShort P s k + stageCorrectiveCostLong P s k) := rfl

/-- Expected Operational Cost (EOC) objective combining pre-contingency base cost and expected
two-stage post-contingency corrective cost. -/
@[expose] def eocObjective [Fintype Gen] [Fintype Dem] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) : ℝ :=
  baseCost P s + expectedRecourseCost P s
theorem eocObjective_def [Fintype Gen] [Fintype Dem] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    eocObjective P s = baseCost P s + expectedRecourseCost P s := rfl
@[simp, grind =] theorem eocObjective_apply [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    eocObjective P s = baseCost P s + expectedRecourseCost P s := rfl

/-- When post-contingency adjustments vanish (`IsZeroRecourse s`), `eocObjective P s` reduces to
`baseCost P s`. -/
theorem eocObjective_eq_baseCost_of_isZeroRecourse [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) {s : CSCOPFSchedule Gen Dem K} (hz : IsZeroRecourse s) :
    eocObjective P s = baseCost P s := by
  rcases hz with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]

/-- Pre-contingency state feasibility: system power balance, generator capacity bounds, demand
load-shedding bounds, pre-contingency load-shedding cap, and normal branch thermal limits. -/
@[expose]
def IsBaseStateFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) : Prop :=
  IsPowerBalanced P.demand s.genBase s.shedBase ∧
    (∀ g : Gen, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
    (∀ d : Dem, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
    ∑ d : Dem, s.shedBase d ≤ P.maxLoadShedBase ∧
    (∀ l : E, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
      baseBranchFlows P s l ≤ P.branchLimitBase l)
theorem IsBaseStateFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    IsBaseStateFeasible P s =
      (IsPowerBalanced P.demand s.genBase s.shedBase ∧
        (∀ g : Gen, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
        (∀ d : Dem, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
        ∑ d : Dem, s.shedBase d ≤ P.maxLoadShedBase ∧
        (∀ l : E, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
          baseBranchFlows P s l ≤ P.branchLimitBase l)) := rfl
@[grind =] theorem isBaseStateFeasible_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsBaseStateFeasible P s ↔
      IsPowerBalanced P.demand s.genBase s.shedBase ∧
        (∀ g : Gen, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
        (∀ d : Dem, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
        ∑ d : Dem, s.shedBase d ≤ P.maxLoadShedBase ∧
        (∀ l : E, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
          baseBranchFlows P s l ≤ P.branchLimitBase l) := Iff.rfl

/-- Parameterized post-contingency stage feasibility in contingency `k` for branch emergency limits
`branchLim`, ramping limits `rampLim`, policy load-shedding cap `shedCap`, base dispatch
`(u_g0, u_d0)`, and corrective controls `(Δu_g, u_d)`. -/
@[expose] def IsStageFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (k : K) (branchLim : E → ℝ)
    (rampLim : Gen → ℝ) (shedCap : ℝ) (u_g0 : Gen → ℝ) (u_d0 : Dem → ℝ) (Δu_g : Gen → ℝ)
    (u_d : Dem → ℝ) : Prop :=
  let P_inj := nodalInjection P.genBus P.demBus P.demand (u_g0 + Δu_g) (u_d0 + u_d)
  let flows := postBranchFlows P.grid (P.outageBranch k) P_inj
  IsPowerBalanced P.demand (u_g0 + Δu_g) (u_d0 + u_d) ∧
    (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v → P_inj v = 0) ∧
    (∀ g : Gen, 0 ≤ u_g0 g + Δu_g g ∧ u_g0 g + Δu_g g ≤ P.genMax g) ∧
    (∀ g : Gen, |Δu_g g| ≤ rampLim g) ∧
    (∀ d : Dem, 0 ≤ u_d d ∧ u_d0 d + u_d d ≤ P.demand d) ∧
    ∑ d : Dem, u_d d ≤ shedCap ∧
    (∀ l : E, -branchLim l ≤ flows l ∧ flows l ≤ branchLim l)
theorem IsStageFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (k : K) (branchLim : E → ℝ)
    (rampLim : Gen → ℝ) (shedCap : ℝ) (u_g0 : Gen → ℝ) (u_d0 : Dem → ℝ) (Δu_g : Gen → ℝ)
    (u_d : Dem → ℝ) :
    IsStageFeasible P k branchLim rampLim shedCap u_g0 u_d0 Δu_g u_d =
      (let P_inj := nodalInjection P.genBus P.demBus P.demand (u_g0 + Δu_g) (u_d0 + u_d)
       let flows := postBranchFlows P.grid (P.outageBranch k) P_inj
       IsPowerBalanced P.demand (u_g0 + Δu_g) (u_d0 + u_d) ∧
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v → P_inj v = 0) ∧
        (∀ g : Gen, 0 ≤ u_g0 g + Δu_g g ∧ u_g0 g + Δu_g g ≤ P.genMax g) ∧
        (∀ g : Gen, |Δu_g g| ≤ rampLim g) ∧
        (∀ d : Dem, 0 ≤ u_d d ∧ u_d0 d + u_d d ≤ P.demand d) ∧
        ∑ d : Dem, u_d d ≤ shedCap ∧
        (∀ l : E, -branchLim l ≤ flows l ∧ flows l ≤ branchLim l)) := rfl
@[grind =] theorem isStageFeasible_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (k : K) (branchLim : E → ℝ)
    (rampLim : Gen → ℝ) (shedCap : ℝ) (u_g0 : Gen → ℝ) (u_d0 : Dem → ℝ) (Δu_g : Gen → ℝ)
    (u_d : Dem → ℝ) :
    IsStageFeasible P k branchLim rampLim shedCap u_g0 u_d0 Δu_g u_d ↔
      IsPowerBalanced P.demand (u_g0 + Δu_g) (u_d0 + u_d) ∧
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          nodalInjection P.genBus P.demBus P.demand (u_g0 + Δu_g) (u_d0 + u_d) v = 0) ∧
        (∀ g : Gen, 0 ≤ u_g0 g + Δu_g g ∧ u_g0 g + Δu_g g ≤ P.genMax g) ∧
        (∀ g : Gen, |Δu_g g| ≤ rampLim g) ∧
        (∀ d : Dem, 0 ≤ u_d d ∧ u_d0 d + u_d d ≤ P.demand d) ∧
        ∑ d : Dem, u_d d ≤ shedCap ∧
        (∀ l : E, -branchLim l ≤ postBranchFlows P.grid (P.outageBranch k)
            (nodalInjection P.genBus P.demBus P.demand (u_g0 + Δu_g) (u_d0 + u_d)) l ∧
          postBranchFlows P.grid (P.outageBranch k)
            (nodalInjection P.genBus P.demBus P.demand (u_g0 + Δu_g) (u_d0 + u_d)) l ≤
            branchLim l) := Iff.rfl

/-- Short-term post-contingency stage feasibility in contingency `k`. -/
@[expose]
def IsShortStageFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    Prop :=
  IsStageFeasible P k (P.branchLimitShort k) (P.rampLimitShort k) (P.maxLoadShedShort k)
    s.genBase s.shedBase (s.genDeltaShort k) (s.shedShort k)
theorem IsShortStageFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    IsShortStageFeasible P s k =
      IsStageFeasible P k (P.branchLimitShort k) (P.rampLimitShort k) (P.maxLoadShedShort k)
        s.genBase s.shedBase (s.genDeltaShort k) (s.shedShort k) := rfl
@[simp, grind =] theorem isShortStageFeasible_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    IsShortStageFeasible P s k ↔
      IsStageFeasible P k (P.branchLimitShort k) (P.rampLimitShort k) (P.maxLoadShedShort k)
        s.genBase s.shedBase (s.genDeltaShort k) (s.shedShort k) := Iff.rfl

/-- Long-term post-contingency stage feasibility in contingency `k`. -/
@[expose]
def IsLongStageFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    Prop :=
  IsStageFeasible P k (P.branchLimitLong k) (P.rampLimitLong k) (P.maxLoadShedLong k)
    s.genBase s.shedBase (s.genDeltaLong k) (s.shedLong k)
theorem IsLongStageFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) (k : K) :
    IsLongStageFeasible P s k =
      IsStageFeasible P k (P.branchLimitLong k) (P.rampLimitLong k) (P.maxLoadShedLong k)
        s.genBase s.shedBase (s.genDeltaLong k) (s.shedLong k) := rfl
@[simp, grind =] theorem isLongStageFeasible_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    IsLongStageFeasible P s k ↔
      IsStageFeasible P k (P.branchLimitLong k) (P.rampLimitLong k) (P.maxLoadShedLong k)
        s.genBase s.shedBase (s.genDeltaLong k) (s.shedLong k) := Iff.rfl

/-- Full two-stage Corrective SCOPF (C-SCOPF) feasibility across the pre-contingency state and both
short- and long-term post-contingency stages for every contingency `k : K`. -/
@[expose] def IsCSCOPFFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) : Prop :=
  IsBaseStateFeasible P s ∧ (∀ k : K, IsShortStageFeasible P s k) ∧
    (∀ k : K, IsLongStageFeasible P s k)
theorem IsCSCOPFFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    IsCSCOPFFeasible P s =
      (IsBaseStateFeasible P s ∧ (∀ k : K, IsShortStageFeasible P s k) ∧
        (∀ k : K, IsLongStageFeasible P s k)) := rfl
@[grind =] theorem isCSCOPFFeasible_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsCSCOPFFeasible P s ↔
      IsBaseStateFeasible P s ∧ (∀ k : K, IsShortStageFeasible P s k) ∧
        (∀ k : K, IsLongStageFeasible P s k) := Iff.rfl

/-- Pre-contingency-only SCOPF feasibility: enforces `IsBaseStateFeasible P s` with zero
post-contingency corrective adjustments. -/
@[expose]
def IsBaseSCOPFFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) : Prop :=
  IsBaseStateFeasible P s ∧ IsZeroRecourse s
theorem IsBaseSCOPFFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    IsBaseSCOPFFeasible P s = (IsBaseStateFeasible P s ∧ IsZeroRecourse s) := rfl
@[grind =] theorem isBaseSCOPFFeasible_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsBaseSCOPFFeasible P s ↔ IsBaseStateFeasible P s ∧ IsZeroRecourse s := Iff.rfl

/-- Preventive SCOPF (P-SCOPF) feasibility: zero post-contingency corrective adjustments, enforcing
pre-contingency feasibility together with post-contingency island balance and long-term branch
thermal limits under the unchanged pre-contingency nodal injections. -/
@[expose] def IsPSCOPFFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) : Prop :=
  IsBaseStateFeasible P s ∧ IsZeroRecourse s ∧
    ∀ k : K,
      (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v → baseNodalInjection P s v = 0) ∧
      (∀ l : E, -P.branchLimitLong k l ≤
          postBranchFlows P.grid (P.outageBranch k) (baseNodalInjection P s) l ∧
        postBranchFlows P.grid (P.outageBranch k) (baseNodalInjection P s) l ≤
          P.branchLimitLong k l)
theorem IsPSCOPFFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    IsPSCOPFFeasible P s =
      (IsBaseStateFeasible P s ∧ IsZeroRecourse s ∧
        ∀ k : K,
          (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            baseNodalInjection P s v = 0) ∧
          (∀ l : E, -P.branchLimitLong k l ≤
              postBranchFlows P.grid (P.outageBranch k) (baseNodalInjection P s) l ∧
            postBranchFlows P.grid (P.outageBranch k) (baseNodalInjection P s) l ≤
              P.branchLimitLong k l)) := rfl
@[grind =] theorem isPSCOPFFeasible_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsPSCOPFFeasible P s ↔
      IsBaseStateFeasible P s ∧ IsZeroRecourse s ∧
        ∀ k : K,
          (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            baseNodalInjection P s v = 0) ∧
          (∀ l : E, -P.branchLimitLong k l ≤
              postBranchFlows P.grid (P.outageBranch k) (baseNodalInjection P s) l ∧
            postBranchFlows P.grid (P.outageBranch k) (baseNodalInjection P s) l ≤
              P.branchLimitLong k l) := Iff.rfl

/-- Under `IsWellFormedParams P`, every C-SCOPF-feasible schedule has nonnegative base cost,
recourse cost, and EOC objective. -/
theorem baseCost_and_recourse_nonneg_of_isCSCOPFFeasible [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E]
    {P : CSCOPFParams V E Gen Dem K} {s : CSCOPFSchedule Gen Dem K}
    (hwf : IsWellFormedParams P) (hs : IsCSCOPFFeasible P s) :
    0 ≤ baseCost P s ∧ 0 ≤ expectedRecourseCost P s ∧ baseCost P s ≤ eocObjective P s := by
  obtain ⟨_, hcg, hv0, hprob, hrcs, hrcl, hvs, hvl, _⟩ := hwf
  have hb : 0 ≤ baseCost P s :=
    add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hcg g) (hs.1.2.1 g).1)
      (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hv0 d) (hs.1.2.2.1 d).1)
  have hr : 0 ≤ expectedRecourseCost P s := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hprob k) (add_nonneg ?_ ?_)
    · exact add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hrcs k g) (abs_nonneg _))
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hvs k d) ((hs.2.1 k).2.2.2.2.1 d).1)
    · exact add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hrcl k g) (abs_nonneg _))
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hvl k d) ((hs.2.2 k).2.2.2.2.1 d).1)
  exact ⟨hb, hr, by rw [eocObjective_apply]; linarith⟩

/-- Benchmark radial-separation C-SCOPF parameters on `fourBusLoopRadialGrid` where contingency `0`
outages radial spur `3 : 2 → 3`, isolating demand bus `3` from `refBus = 0`. -/
@[expose] noncomputable def fourBusRadialSeparationParams :
    CSCOPFParams (Fin 4) (Fin 4) (Fin 1) (Fin 1) (Fin 1) where
  grid := fourBusLoopRadialGrid
  genBus := fun _ ↦ 1
  demBus := fun _ ↦ 3
  outageBranch := fun _ ↦ 3
  genCost := fun _ ↦ 2
  vollPre := fun _ ↦ 100
  prob := fun _ ↦ 1 / 20
  redispatchCostShort := fun _ _ ↦ 1
  redispatchCostLong := fun _ _ ↦ 1
  vollShort := fun _ _ ↦ 50
  vollLong := fun _ _ ↦ 50
  genMax := fun _ ↦ 5
  demand := fun _ ↦ 1
  branchLimitBase := fun _ ↦ 5
  branchLimitShort := fun _ _ ↦ 5
  branchLimitLong := fun _ _ ↦ 5
  rampLimitShort := fun _ _ ↦ 2
  rampLimitLong := fun _ _ ↦ 2
  maxLoadShedBase := 1
  maxLoadShedShort := fun _ ↦ 1
  maxLoadShedLong := fun _ ↦ 1
theorem fourBusRadialSeparationParams_def :
    fourBusRadialSeparationParams =
      ⟨fourBusLoopRadialGrid, fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ 3, fun _ ↦ 2, fun _ ↦ 100,
        fun _ ↦ 1 / 20, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 50, fun _ _ ↦ 50, fun _ ↦ 5,
        fun _ ↦ 1, fun _ ↦ 5, fun _ _ ↦ 5, fun _ _ ↦ 5, fun _ _ ↦ 2, fun _ _ ↦ 2, 1,
        fun _ ↦ 1, fun _ ↦ 1⟩ := rfl

/-- Concrete radial-islanding C-SCOPF witness on `fourBusLoopRadialGrid`: outaging radial spur `3`
disconnects bus `3`, and shedding the isolated demand `1` at bus `3` while ramping down generation
by `-1` at bus `1` yields a well-formed, C-SCOPF-feasible schedule with grounded post-contingency
DC voltage angles solving the islanded network equations. -/
theorem fourBusRadialSeparation_cscopf_feasible :
    let P := fourBusRadialSeparationParams
    let s : CSCOPFSchedule (Fin 1) (Fin 1) (Fin 1) :=
      ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ -1, fun _ _ ↦ 1, fun _ _ ↦ -1, fun _ _ ↦ 1⟩
    IsWellFormedParams P ∧ ¬ P.grid.IsPostRefConnected (P.outageBranch 0) ∧
      IsCSCOPFFeasible P s ∧
      ∃ θ' : Fin 4 → ℝ, θ' P.grid.refBus = 0 ∧
        P.grid.contFullSusceptanceMatrix (P.outageBranch 0) *ᵥ θ' = shortNodalInjection P s 0 ∧
        P.grid.contLineSusceptance (P.outageBranch 0) *ᵥ θ' = shortBranchFlows P s 0 := by
  intro P s
  have hPgrid : P.grid = fourBusLoopRadialGrid := rfl
  have hwf : IsWellFormedParams P := by
    dsimp only [P, fourBusRadialSeparationParams_def, isWellFormedParams_iff]
    exact ⟨fourBusLoopRadialGrid_isRefConnected, by norm_num⟩
  have hsep : ¬ P.grid.IsPostRefConnected (P.outageBranch 0) :=
    fourBusLoopRadialGrid_not_isPostRefConnected_three
  have hbaseInj : baseNodalInjection P s = ![0, 1, 0, -1] := by
    ext v; fin_cases v <;>
      simp [P, s, fourBusRadialSeparationParams_def, Matrix.mulVec, dotProduct]
  have hθ0 : fourBusLoopRadialGrid.fullSusceptanceMatrix *ᵥ ![0, 1 / 5, -1 / 5, -6 / 5] =
      baseNodalInjection P s := by
    rw [hbaseInj]; ext v
    rw [PowerGrid.fullSusceptanceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
    fin_cases v <;>
      simp [Fin.sum_univ_four, fourBusLoopRadialGrid_fromNode, fourBusLoopRadialGrid_toNode,
        fourBusLoopRadialGrid_reactance] <;> norm_num
  have hbaseFlow : baseBranchFlows P s = ![1 / 5, -1 / 5, 4 / 5, 1] := by
    rw [baseBranchFlows_def, hPgrid, ← hθ0, PowerGrid.ptdfMatrix_def,
      PowerGrid.fullSusceptanceMatrix_def,
      ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix
        (by rw [← PowerGrid.fullSusceptanceMatrix_def, ← PowerGrid.susceptanceMatrix_def]
            exact PowerGrid.isUnit_det_susceptanceMatrix_of_isRefConnected
              fourBusLoopRadialGrid_isRefConnected)]
    ext l
    rw [ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply]
    fin_cases l <;> simp [fourBusLoopRadialGrid_fromNode, fourBusLoopRadialGrid_toNode,
      fourBusLoopRadialGrid_reactance] <;> norm_num
  have hshortInj : shortNodalInjection P s 0 = 0 := by
    ext v; fin_cases v <;>
      simp [P, s, fourBusRadialSeparationParams_def, Matrix.mulVec, dotProduct]
  have hstage : IsShortStageFeasible P s 0 := by
    rw [isShortStageFeasible_iff, isStageFeasible_iff]
    have hinj' : nodalInjection P.genBus P.demBus P.demand
        (s.genBase + s.genDeltaShort 0) (s.shedBase + s.shedShort 0) = 0 := hshortInj
    rw [hinj', postBranchFlows_def, Matrix.mulVec_zero]
    refine ⟨?_, fun _ _ ↦ rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩ <;>
      norm_num [P, s, fourBusRadialSeparationParams_def]
  have hfeas : IsCSCOPFFeasible P s := by
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [isBaseStateFeasible_iff, hbaseFlow]
      refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_, fun l ↦ ?_⟩
      · norm_num [P, s, fourBusRadialSeparationParams_def]
      · norm_num [P, s, fourBusRadialSeparationParams_def]
      · norm_num [P, s, fourBusRadialSeparationParams_def]
      · norm_num [P, s, fourBusRadialSeparationParams_def]
      · fin_cases l <;> norm_num [P, fourBusRadialSeparationParams_def]
    · rcases Subsingleton.elim k 0 with rfl; exact hstage
    · rcases Subsingleton.elim k 0 with rfl; exact hstage
  obtain ⟨θ', hθ'0, hBθ', hLθ', _⟩ :=
    exists_dcAngles_postBranchFlows fourBusLoopRadialGrid_isRefConnected (P.outageBranch 0)
      (P_inj := shortNodalInjection P s 0)
      (by rw [hshortInj]; simp) (fun _ _ ↦ by rw [hshortInj]; rfl)
  exact ⟨hwf, hsep, hfeas, θ', hθ'0, hBθ', hLθ'⟩

end FormulationDefs

end Papers.arxiv_2407_14124
