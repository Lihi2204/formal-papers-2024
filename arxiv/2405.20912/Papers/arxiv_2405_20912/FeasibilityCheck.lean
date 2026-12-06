module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch
Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with
Stochastic Travel Times", arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.List.Sort
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems

/-!
# Operational Feasibility Check Model and Disaggregated Feasibility (Appendices C and D)

Formalization of the operational feasibility check network-flow MIP
(Appendix C, Eqs. (31)–(38))
and the greedy construction proving that every feasible DMP solution admits a zero-slack
feasibility check solution (Algorithm 1 and Theorem 2)
of Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`), together with the converse
constructing a feasible binary DMP solution from a zero-slack AMP feasibility check solution
without zero-gap tour transfers, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_20912.predRoutes`, `Papers.arxiv_2405_20912.succRoutes`,
  `Papers.arxiv_2405_20912.disaggPredRoutes`, `Papers.arxiv_2405_20912.disaggSuccRoutes`:
  predecessor and successor route sets $\bar{\mathcal{R}}^r_-$ and $\bar{\mathcal{R}}^r_+$.
- `Papers.arxiv_2405_20912.AMPFeasCheckSol`, `Papers.arxiv_2405_20912.ampFeasCheckObj`,
  `Papers.arxiv_2405_20912.IsFeasibleAMPFeasCheck`: aggregated feasibility check model.
- `Papers.arxiv_2405_20912.DMPFeasCheckSol`, `Papers.arxiv_2405_20912.dmpFeasCheckObj`,
  `Papers.arxiv_2405_20912.IsFeasibleDMPFeasCheck`,
  `Papers.arxiv_2405_20912.IsExactSkillDMPFeasCheck`,
  `Papers.arxiv_2405_20912.IsExactSkillDMPFeasCheck.to_isFeasibleDMPFeasCheck`: disaggregated
  feasibility check model and exact-skill strengthening.
- `Papers.arxiv_2405_20912.constructDMPFeasCheckSol`,
  `Papers.arxiv_2405_20912.feasibilityCheck_zero_of_disaggSet`,
  `Papers.arxiv_2405_20912.feasibilityCheck_zero_of_binaryDMP`,
  `Papers.arxiv_2405_20912.feasibilityCheck_zero_of_dmp`: Appendix D Algorithm 1 and Theorem 2.
- `Papers.arxiv_2405_20912.trimSkillComp`,
  `Papers.arxiv_2405_20912.exists_binaryDMP_of_ampFeasCheck_zero`: converse from a zero-slack
  strictly separated AMP feasibility check solution to a feasible binary DMP solution.

## Source correspondence

- `sections/appendix.tex` (Appendix C, Eqs. (31)–(38), Algorithm 1, Theorem 2,
  `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Predecessor and Successor Route Sets -/

section PredSuccRoutes

variable {P : TaskRoutingProblem} {M : StochasticTravelModel P}

/-- Predecessor routes $\bar{\mathcal{R}}^r_- = \{\rho \in \bar{\mathcal{R}} :
\mathrm{tr}^{\rho} \le \mathrm{tl}^{r}\}$. -/
noncomputable def predRoutes (Rbar : Finset (TeamRoute P M)) (r : TeamRoute P M) :
    Finset (TeamRoute P M) :=
  Rbar.filter (fun ρ ↦ ρ.returnTime ≤ r.leaveTime)

/-- Definitional unfolding for `predRoutes`. -/
theorem predRoutes_def (Rbar : Finset (TeamRoute P M)) (r : TeamRoute P M) :
    predRoutes Rbar r = Rbar.filter (fun ρ ↦ ρ.returnTime ≤ r.leaveTime) := by rfl

/-- Membership characterization for `predRoutes`. -/
@[grind =]
theorem mem_predRoutes_iff (Rbar : Finset (TeamRoute P M)) (r ρ : TeamRoute P M) :
    ρ ∈ predRoutes Rbar r ↔ ρ ∈ Rbar ∧ ρ.returnTime ≤ r.leaveTime := by
  simp [predRoutes]

/-- Every predecessor belongs to `Rbar`. -/
theorem predRoutes_subset (Rbar : Finset (TeamRoute P M)) (r : TeamRoute P M) :
    predRoutes Rbar r ⊆ Rbar := by
  rw [predRoutes_def Rbar r]; exact Finset.filter_subset _ Rbar

/-- Successor routes $\bar{\mathcal{R}}^r_+ = \{\phi \in \bar{\mathcal{R}} :
\mathrm{tr}^{r} \le \mathrm{tl}^{\phi}\}$. -/
noncomputable def succRoutes (Rbar : Finset (TeamRoute P M)) (r : TeamRoute P M) :
    Finset (TeamRoute P M) :=
  Rbar.filter (fun φ ↦ r.returnTime ≤ φ.leaveTime)

/-- Definitional unfolding for `succRoutes`. -/
theorem succRoutes_def (Rbar : Finset (TeamRoute P M)) (r : TeamRoute P M) :
    succRoutes Rbar r = Rbar.filter (fun φ ↦ r.returnTime ≤ φ.leaveTime) := by rfl

/-- Membership characterization for `succRoutes`. -/
@[grind =]
theorem mem_succRoutes_iff (Rbar : Finset (TeamRoute P M)) (r φ : TeamRoute P M) :
    φ ∈ succRoutes Rbar r ↔ φ ∈ Rbar ∧ r.returnTime ≤ φ.leaveTime := by
  simp [succRoutes]

/-- Every successor belongs to `Rbar`. -/
theorem succRoutes_subset (Rbar : Finset (TeamRoute P M)) (r : TeamRoute P M) :
    succRoutes Rbar r ⊆ Rbar := by
  rw [succRoutes_def Rbar r]; exact Finset.filter_subset _ Rbar

/-- Predecessor-successor duality on `Rbar`. -/
theorem mem_succRoutes_iff_mem_predRoutes {Rbar : Finset (TeamRoute P M)}
    {r φ : TeamRoute P M} (hr : r ∈ Rbar) (hφ : φ ∈ Rbar) :
    φ ∈ succRoutes Rbar r ↔ r ∈ predRoutes Rbar φ := by
  simp [mem_succRoutes_iff, mem_predRoutes_iff, hr, hφ]

/-- Disaggregated predecessor routes $\bar{\mathcal{R}}^{\mathrm{D}, r}_- =
\{\rho \in \bar{\mathcal{R}} : \mathrm{tr}^{\rho} \le \mathrm{tl}^{r}\}$. -/
noncomputable def disaggPredRoutes (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) : Finset (DisaggTeamRoute P M) :=
  Rbar.filter (fun ρ ↦ ρ.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime)

/-- Definitional unfolding for `disaggPredRoutes`. -/
theorem disaggPredRoutes_def (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) :
    disaggPredRoutes Rbar dtr =
      Rbar.filter (fun ρ ↦ ρ.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime) := by rfl

/-- Membership characterization for `disaggPredRoutes`. -/
@[grind =]
theorem mem_disaggPredRoutes_iff (Rbar : Finset (DisaggTeamRoute P M))
    (dtr ρ : DisaggTeamRoute P M) :
    ρ ∈ disaggPredRoutes Rbar dtr ↔
      ρ ∈ Rbar ∧ ρ.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime := by
  simp [disaggPredRoutes]

/-- Every disaggregated predecessor belongs to `Rbar`. -/
theorem disaggPredRoutes_subset (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) :
    disaggPredRoutes Rbar dtr ⊆ Rbar := by
  rw [disaggPredRoutes_def Rbar dtr]; exact Finset.filter_subset _ Rbar

/-- Every disaggregated predecessor leaves strictly earlier than `dtr`. -/
theorem leaveTime_lt_of_mem_disaggPredRoutes {Rbar : Finset (DisaggTeamRoute P M)}
    {dtr ρ : DisaggTeamRoute P M} (hρ : ρ ∈ disaggPredRoutes Rbar dtr) :
    ρ.teamRoute.leaveTime < dtr.teamRoute.leaveTime :=
  lt_of_lt_of_le ρ.teamRoute.leaveTime_lt_returnTime
    ((mem_disaggPredRoutes_iff Rbar dtr ρ).mp hρ).2

/-- Disaggregated successor routes $\bar{\mathcal{R}}^{\mathrm{D}, r}_+ =
\{\phi \in \bar{\mathcal{R}} : \mathrm{tr}^{r} \le \mathrm{tl}^{\phi}\}$. -/
noncomputable def disaggSuccRoutes (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) : Finset (DisaggTeamRoute P M) :=
  Rbar.filter (fun φ ↦ dtr.teamRoute.returnTime ≤ φ.teamRoute.leaveTime)

/-- Definitional unfolding for `disaggSuccRoutes`. -/
theorem disaggSuccRoutes_def (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) :
    disaggSuccRoutes Rbar dtr =
      Rbar.filter (fun φ ↦ dtr.teamRoute.returnTime ≤ φ.teamRoute.leaveTime) := by rfl

/-- Membership characterization for `disaggSuccRoutes`. -/
@[grind =]
theorem mem_disaggSuccRoutes_iff (Rbar : Finset (DisaggTeamRoute P M))
    (dtr φ : DisaggTeamRoute P M) :
    φ ∈ disaggSuccRoutes Rbar dtr ↔
      φ ∈ Rbar ∧ dtr.teamRoute.returnTime ≤ φ.teamRoute.leaveTime := by
  simp [disaggSuccRoutes]

/-- Every disaggregated successor belongs to `Rbar`. -/
theorem disaggSuccRoutes_subset (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) :
    disaggSuccRoutes Rbar dtr ⊆ Rbar := by
  rw [disaggSuccRoutes_def Rbar dtr]; exact Finset.filter_subset _ Rbar

/-- Disaggregated predecessor-successor duality on `Rbar`. -/
theorem mem_disaggSuccRoutes_iff_mem_disaggPredRoutes
    {Rbar : Finset (DisaggTeamRoute P M)} {dtr φ : DisaggTeamRoute P M}
    (hdtr : dtr ∈ Rbar) (hφ : φ ∈ Rbar) :
    φ ∈ disaggSuccRoutes Rbar dtr ↔ dtr ∈ disaggPredRoutes Rbar φ := by
  simp [mem_disaggSuccRoutes_iff, mem_disaggPredRoutes_iff, hdtr, hφ]

end PredSuccRoutes

/-! ### Appendix C Feasibility Check Models (AMP and DMP) -/

section AMPAndDMPFeasibilityCheck

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Decision variable vector for the Appendix C feasibility check MIP on aggregated team routes
(Appendix C, Eqs. (31)–(38)). -/
@[ext]
structure AMPFeasCheckSol where
  /-- Inter-tour regrouping flow $x_k^{r,\phi} \in \mathbb{N}$ of skill level $k$. -/
  tourFlow : Fin P.numSkills → TeamRoute P M → TeamRoute P M → ℕ
  /-- Depot-to-tour flow $x_k^{o,r} \in \mathbb{N}$ of skill level $k$. -/
  depotOut : Fin P.numSkills → TeamRoute P M → ℕ
  /-- Tour-to-depot flow $x_k^{r,o'} \in \mathbb{N}$ of skill level $k$. -/
  depotIn : Fin P.numSkills → TeamRoute P M → ℕ
  /-- Workers $x_k^{o,o'} \in \mathbb{N}$ of skill level $k$ remaining at the depot. -/
  depotStay : Fin P.numSkills → ℕ
  /-- Deficit slack variable $\chi_k^{o,r} \in \mathbb{N}$ at skill level $k$ and route $r$. -/
  slack : Fin P.numSkills → TeamRoute P M → ℕ

/-- Total worker inflow entering team route `r` at skill level `k`. -/
noncomputable def AMPFeasCheckSol.inflow {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : AMPFeasCheckSol P M) (Rbar : Finset (TeamRoute P M))
    (r : TeamRoute P M) (k : Fin P.numSkills) : ℕ :=
  sol.depotOut k r + ∑ ρ ∈ predRoutes Rbar r, sol.tourFlow k ρ r

/-- Definitional unfolding for `AMPFeasCheckSol.inflow`. -/
theorem AMPFeasCheckSol.inflow_def {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : AMPFeasCheckSol P M) (Rbar : Finset (TeamRoute P M))
    (r : TeamRoute P M) (k : Fin P.numSkills) :
    sol.inflow Rbar r k = sol.depotOut k r + ∑ ρ ∈ predRoutes Rbar r, sol.tourFlow k ρ r := by rfl

/-- Total worker outflow leaving team route `r` at skill level `k`. -/
noncomputable def AMPFeasCheckSol.outflow {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : AMPFeasCheckSol P M) (Rbar : Finset (TeamRoute P M))
    (r : TeamRoute P M) (k : Fin P.numSkills) : ℕ :=
  sol.depotIn k r + ∑ φ ∈ succRoutes Rbar r, sol.tourFlow k r φ

/-- Definitional unfolding for `AMPFeasCheckSol.outflow`. -/
theorem AMPFeasCheckSol.outflow_def {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : AMPFeasCheckSol P M) (Rbar : Finset (TeamRoute P M))
    (r : TeamRoute P M) (k : Fin P.numSkills) :
    sol.outflow Rbar r k = sol.depotIn k r + ∑ φ ∈ succRoutes Rbar r, sol.tourFlow k r φ := by rfl

/-- Feasibility check objective (Appendix C, Eq. (31)) on `Rbar : Finset (TeamRoute P M)`. -/
def ampFeasCheckObj (Rbar : Finset (TeamRoute P M)) (sol : AMPFeasCheckSol P M) : ℕ :=
  ∑ r ∈ Rbar, ∑ k : Fin P.numSkills, sol.slack k r

/-- Definitional unfolding for `ampFeasCheckObj`. -/
theorem ampFeasCheckObj_def (Rbar : Finset (TeamRoute P M)) (sol : AMPFeasCheckSol P M) :
    ampFeasCheckObj P M Rbar sol = ∑ r ∈ Rbar, ∑ k : Fin P.numSkills, sol.slack k r := by rfl

/-- Characterization of zero objective for `ampFeasCheckObj`. -/
theorem ampFeasCheckObj_eq_zero_iff (Rbar : Finset (TeamRoute P M))
    (sol : AMPFeasCheckSol P M) :
    ampFeasCheckObj P M Rbar sol = 0 ↔ ∀ r ∈ Rbar, ∀ k : Fin P.numSkills, sol.slack k r = 0 := by
  rw [ampFeasCheckObj_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h r hr k ↦ (Finset.sum_eq_zero_iff.mp (h r hr)) k (Finset.mem_univ k),
    fun h r hr ↦ Finset.sum_eq_zero fun k _ ↦ h r hr k⟩

/-- Feasibility of `sol` for the Appendix C feasibility check MIP
(Appendix C, Eqs. (32)–(38)). -/
def IsFeasibleAMPFeasCheck (Rbar : Finset (TeamRoute P M))
    (sol : AMPFeasCheckSol P M) : Prop :=
  (∀ r ∈ Rbar, ∀ k : Fin P.numSkills, P.req r.profile k ≤
    (∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ),
      sol.inflow Rbar r κ) + sol.slack k r) ∧
  (∀ r ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar r k = sol.outflow Rbar r k) ∧
  (∀ k : Fin P.numSkills, sol.depotStay k + ∑ r ∈ Rbar, sol.depotOut k r = P.supply k) ∧
  (∀ k : Fin P.numSkills, sol.depotStay k + ∑ r ∈ Rbar, sol.depotIn k r = P.supply k)

/-- Definitional unfolding for `IsFeasibleAMPFeasCheck`. -/
theorem isFeasibleAMPFeasCheck_def (Rbar : Finset (TeamRoute P M))
    (sol : AMPFeasCheckSol P M) :
    IsFeasibleAMPFeasCheck P M Rbar sol =
      ((∀ r ∈ Rbar, ∀ k : Fin P.numSkills, P.req r.profile k ≤
        (∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ),
          sol.inflow Rbar r κ) + sol.slack k r) ∧
      (∀ r ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar r k = sol.outflow Rbar r k) ∧
      (∀ k : Fin P.numSkills, sol.depotStay k + ∑ r ∈ Rbar, sol.depotOut k r = P.supply k) ∧
      (∀ k : Fin P.numSkills, sol.depotStay k + ∑ r ∈ Rbar, sol.depotIn k r = P.supply k)) := by rfl

/-- Equivalence between cumulative inflow and split Eq. (32) (Appendix C). -/
theorem ampFeasCheck_workerReq_eq (Rbar : Finset (TeamRoute P M))
    (sol : AMPFeasCheckSol P M) (r : TeamRoute P M) (k : Fin P.numSkills) :
    (∑ ρ ∈ predRoutes Rbar r,
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ), sol.tourFlow κ ρ r) +
      (∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ), sol.depotOut κ r) +
      sol.slack k r =
      (∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ),
        sol.inflow Rbar r κ) + sol.slack k r := by
  rw [Finset.sum_comm]
  simp_rw [AMPFeasCheckSol.inflow_def (sol := sol) (r := r), Finset.sum_add_distrib]
  omega

/-- Decision variable vector for the Appendix C feasibility check MIP on disaggregated team routes
`DisaggTeamRoute P M`, avoiding collisions between skill compositions sharing a team route. -/
@[ext]
structure DMPFeasCheckSol where
  /-- Inter-tour regrouping flow $x_k^{r,\phi} \in \mathbb{N}$ of skill level $k$. -/
  tourFlow : Fin P.numSkills → DisaggTeamRoute P M → DisaggTeamRoute P M → ℕ
  /-- Depot-to-tour flow $x_k^{o,r} \in \mathbb{N}$ of skill level $k$. -/
  depotOut : Fin P.numSkills → DisaggTeamRoute P M → ℕ
  /-- Tour-to-depot flow $x_k^{r,o'} \in \mathbb{N}$ of skill level $k$. -/
  depotIn : Fin P.numSkills → DisaggTeamRoute P M → ℕ
  /-- Workers $x_k^{o,o'} \in \mathbb{N}$ of skill level $k$ remaining at the depot. -/
  depotStay : Fin P.numSkills → ℕ
  /-- Deficit slack variable $\chi_k^{o,r} \in \mathbb{N}$ at skill level $k$ and route `dtr`. -/
  slack : Fin P.numSkills → DisaggTeamRoute P M → ℕ

/-- Total worker inflow entering disaggregated team route `dtr` at skill level `k`. -/
noncomputable def DMPFeasCheckSol.inflow {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : DMPFeasCheckSol P M) (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) (k : Fin P.numSkills) : ℕ :=
  sol.depotOut k dtr + ∑ ρ ∈ disaggPredRoutes Rbar dtr, sol.tourFlow k ρ dtr

/-- Definitional unfolding for `DMPFeasCheckSol.inflow`. -/
theorem DMPFeasCheckSol.inflow_def {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : DMPFeasCheckSol P M) (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) (k : Fin P.numSkills) :
    sol.inflow Rbar dtr k =
      sol.depotOut k dtr + ∑ ρ ∈ disaggPredRoutes Rbar dtr, sol.tourFlow k ρ dtr := by rfl

/-- Total worker outflow leaving disaggregated team route `dtr` at skill level `k`. -/
noncomputable def DMPFeasCheckSol.outflow {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : DMPFeasCheckSol P M) (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) (k : Fin P.numSkills) : ℕ :=
  sol.depotIn k dtr + ∑ φ ∈ disaggSuccRoutes Rbar dtr, sol.tourFlow k dtr φ

/-- Definitional unfolding for `DMPFeasCheckSol.outflow`. -/
theorem DMPFeasCheckSol.outflow_def {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (sol : DMPFeasCheckSol P M) (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) (k : Fin P.numSkills) :
    sol.outflow Rbar dtr k =
      sol.depotIn k dtr + ∑ φ ∈ disaggSuccRoutes Rbar dtr, sol.tourFlow k dtr φ := by rfl

/-- Disaggregated feasibility check objective (Appendix C, Eq. (31)). -/
def dmpFeasCheckObj (Rbar : Finset (DisaggTeamRoute P M)) (sol : DMPFeasCheckSol P M) : ℕ :=
  ∑ dtr ∈ Rbar, ∑ k : Fin P.numSkills, sol.slack k dtr

/-- Definitional unfolding for `dmpFeasCheckObj`. -/
theorem dmpFeasCheckObj_def (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) :
    dmpFeasCheckObj P M Rbar sol = ∑ dtr ∈ Rbar, ∑ k : Fin P.numSkills, sol.slack k dtr := by rfl

/-- Characterization of zero objective for `dmpFeasCheckObj`. -/
theorem dmpFeasCheckObj_eq_zero_iff (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) :
    dmpFeasCheckObj P M Rbar sol = 0 ↔
      ∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, sol.slack k dtr = 0 := by
  rw [dmpFeasCheckObj_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h dtr hdtr k ↦ (Finset.sum_eq_zero_iff.mp (h dtr hdtr)) k (Finset.mem_univ k),
    fun h dtr hdtr ↦ Finset.sum_eq_zero fun k _ ↦ h dtr hdtr k⟩

/-- Feasibility of `sol` for the Appendix C feasibility check MIP on `DisaggTeamRoute P M`. -/
def IsFeasibleDMPFeasCheck (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) : Prop :=
  (∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, P.req dtr.teamRoute.profile k ≤
    (∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ),
      sol.inflow Rbar dtr κ) + sol.slack k dtr) ∧
  (∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar dtr k = sol.outflow Rbar dtr k) ∧
  (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotOut k dtr = P.supply k) ∧
  (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotIn k dtr = P.supply k)

/-- Definitional unfolding for `IsFeasibleDMPFeasCheck`. -/
theorem isFeasibleDMPFeasCheck_def (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) :
    IsFeasibleDMPFeasCheck P M Rbar sol =
      ((∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, P.req dtr.teamRoute.profile k ≤
        (∑ κ ∈ Finset.univ.filter (fun κ : Fin P.numSkills ↦ k ≤ κ),
          sol.inflow Rbar dtr κ) + sol.slack k dtr) ∧
      (∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar dtr k = sol.outflow Rbar dtr k) ∧
      (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotOut k dtr = P.supply k) ∧
      (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotIn k dtr = P.supply k)) :=
  by rfl

/-- Exact-skill strengthening requiring
`dtr.skillComp k ≤ sol.inflow Rbar dtr k + sol.slack k dtr` at every skill level `k`. -/
def IsExactSkillDMPFeasCheck (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) : Prop :=
  (∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills,
    dtr.skillComp k ≤ sol.inflow Rbar dtr k + sol.slack k dtr) ∧
  (∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar dtr k = sol.outflow Rbar dtr k) ∧
  (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotOut k dtr = P.supply k) ∧
  (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotIn k dtr = P.supply k)

/-- Definitional unfolding for `IsExactSkillDMPFeasCheck`. -/
theorem isExactSkillDMPFeasCheck_def (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) :
    IsExactSkillDMPFeasCheck P M Rbar sol =
      ((∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills,
        dtr.skillComp k ≤ sol.inflow Rbar dtr k + sol.slack k dtr) ∧
      (∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar dtr k = sol.outflow Rbar dtr k) ∧
      (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotOut k dtr = P.supply k) ∧
      (∀ k : Fin P.numSkills, sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotIn k dtr = P.supply k)) :=
  by rfl

/-- Zero-slack exact-skill feasibility check solutions satisfy `IsFeasibleDMPFeasCheck` via
`dtr.isAssignable.2`. -/
theorem IsExactSkillDMPFeasCheck.to_isFeasibleDMPFeasCheck
    {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {Rbar : Finset (DisaggTeamRoute P M)} {sol : DMPFeasCheckSol P M}
    (hexact : IsExactSkillDMPFeasCheck P M Rbar sol)
    (hzero : dmpFeasCheckObj P M Rbar sol = 0) :
    IsFeasibleDMPFeasCheck P M Rbar sol := by
  have hslack : ∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills, sol.slack k dtr = 0 :=
    (dmpFeasCheckObj_eq_zero_iff P M Rbar sol).mp hzero
  refine ⟨fun dtr hdtr k ↦ ?_, hexact.2.1, hexact.2.2.1, hexact.2.2.2⟩
  refine (dtr.isAssignable.2 k).trans ((Finset.sum_le_sum fun κ _ ↦ ?_).trans
    (Nat.le_add_right _ _))
  simpa [hslack dtr hdtr κ] using hexact.1 dtr hdtr κ

/-- Total disaggregated inter-tour inflow equals total disaggregated inter-tour outflow. -/
theorem disagg_sum_tourInflow_eq_sum_tourOutflow (Rbar : Finset (DisaggTeamRoute P M))
    (sol : DMPFeasCheckSol P M) (k : Fin P.numSkills) :
    (∑ dtr ∈ Rbar, ∑ ρ ∈ disaggPredRoutes Rbar dtr, sol.tourFlow k ρ dtr) =
      ∑ dtr ∈ Rbar, ∑ φ ∈ disaggSuccRoutes Rbar dtr, sol.tourFlow k dtr φ := by
  simp_rw [disaggPredRoutes_def, disaggSuccRoutes_def, Finset.sum_filter]
  exact Finset.sum_comm (f := fun dtr ρ ↦
    if ρ.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime then sol.tourFlow k ρ dtr else 0)

end AMPAndDMPFeasibilityCheck

/-! ### Appendix D Algorithm 1 and Theorem 2 -/

section Algorithm1

section Helpers

variable {P : TaskRoutingProblem} {M : StochasticTravelModel P}

/-- Routes in `Rbar` sorted nondecreasing by depot leave time. -/
noncomputable def sortedDisaggRoutes (Rbar : Finset (DisaggTeamRoute P M)) :
    List (DisaggTeamRoute P M) :=
  Rbar.toList.insertionSort (fun a b ↦ a.teamRoute.leaveTime ≤ b.teamRoute.leaveTime)

private lemma mem_sortedDisaggRoutes_iff (Rbar : Finset (DisaggTeamRoute P M))
    (dtr : DisaggTeamRoute P M) :
    dtr ∈ sortedDisaggRoutes Rbar ↔ dtr ∈ Rbar := by
  rw [sortedDisaggRoutes, List.mem_insertionSort, Finset.mem_toList]

private lemma sortedDisaggRoutes_nodup (Rbar : Finset (DisaggTeamRoute P M)) :
    (sortedDisaggRoutes Rbar).Nodup :=
  (List.perm_insertionSort _ Rbar.toList).nodup_iff.mpr (Finset.nodup_toList Rbar)

private lemma sortedDisaggRoutes_pairwise (Rbar : Finset (DisaggTeamRoute P M)) :
    (sortedDisaggRoutes Rbar).Pairwise
      (fun a b ↦ a.teamRoute.leaveTime ≤ b.teamRoute.leaveTime) := by
  let _ : Std.Total (fun a b : DisaggTeamRoute P M ↦
      a.teamRoute.leaveTime ≤ b.teamRoute.leaveTime) := ⟨fun _ _ ↦ le_total _ _⟩
  let _ : IsTrans (DisaggTeamRoute P M) (fun a b ↦
      a.teamRoute.leaveTime ≤ b.teamRoute.leaveTime) := ⟨fun _ _ _ ↦ le_trans⟩
  exact List.pairwise_insertionSort _ Rbar.toList

private lemma mem_take_of_mem_disaggPredRoutes (Rbar : Finset (DisaggTeamRoute P M))
    {m : ℕ} (hm : m < (sortedDisaggRoutes Rbar).length) {ρ : DisaggTeamRoute P M}
    (hρ : ρ ∈ disaggPredRoutes Rbar ((sortedDisaggRoutes Rbar)[m])) :
    ρ ∈ (sortedDisaggRoutes Rbar).take m := by
  have hmem := (mem_sortedDisaggRoutes_iff Rbar ρ).mpr (disaggPredRoutes_subset Rbar _ hρ)
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlt := leaveTime_lt_of_mem_disaggPredRoutes hρ
  have hjm : j < m := by
    by_contra hmj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hmj) with rfl | hmj_lt
    · rw [hget] at hlt; exact lt_irrefl _ hlt
    · have hle := (List.pairwise_iff_getElem.mp
        (sortedDisaggRoutes_pairwise Rbar)) m j hm hj hmj_lt
      rw [hget] at hle; omega
  exact List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨hjm, hj⟩, hget⟩

/-- Per-skill intermediate state `(tourFlow, depotOut)` maintained by Algorithm 1. -/
abbrev SkillFlowState (P : TaskRoutingProblem) (M : StochasticTravelModel P) : Type :=
  (DisaggTeamRoute P M → DisaggTeamRoute P M → ℕ) × (DisaggTeamRoute P M → ℕ)

/-- Total inter-tour inflow entering disaggregated route `dtr` under intermediate state `st`. -/
noncomputable def tourIn (Rbar : Finset (DisaggTeamRoute P M))
    (st : SkillFlowState P M) (dtr : DisaggTeamRoute P M) : ℕ :=
  ∑ ρ ∈ disaggPredRoutes Rbar dtr, st.1 ρ dtr

/-- Total inter-tour outflow leaving disaggregated route `dtr` under intermediate state `st`. -/
noncomputable def tourOut (Rbar : Finset (DisaggTeamRoute P M))
    (st : SkillFlowState P M) (dtr : DisaggTeamRoute P M) : ℕ :=
  ∑ φ ∈ disaggSuccRoutes Rbar dtr, st.1 dtr φ

/-- Combined depot and inter-tour inflow entering `dtr` under intermediate state `st`. -/
noncomputable def fullIn (Rbar : Finset (DisaggTeamRoute P M))
    (st : SkillFlowState P M) (dtr : DisaggTeamRoute P M) : ℕ :=
  st.2 dtr + tourIn Rbar st dtr

/-- Single predecessor update in Algorithm 1 pulling available flow from `ρ` to `dtr`. -/
noncomputable def feasCheckPredStep (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) (dtr : DisaggTeamRoute P M)
    (st : SkillFlowState P M) (ρ : DisaggTeamRoute P M) : SkillFlowState P M := by
  classical
  let amt := min (dtr.skillComp k - tourIn Rbar st dtr) (fullIn Rbar st ρ - tourOut Rbar st ρ)
  exact (fun a b ↦ if a = ρ ∧ b = dtr then st.1 a b + amt else st.1 a b, st.2)

/-- Single-route step in Algorithm 1: fold over sorted predecessors then pull from depot. -/
noncomputable def feasCheckRouteStep (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) (st : SkillFlowState P M)
    (dtr : DisaggTeamRoute P M) : SkillFlowState P M := by
  classical
  let preds := (sortedDisaggRoutes Rbar).filter
    (fun ρ ↦ decide (ρ.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime))
  let stMid := preds.foldl (feasCheckPredStep Rbar k dtr) st
  let depAmt := min (dtr.skillComp k - tourIn Rbar stMid dtr)
    (P.supply k - ∑ x ∈ Rbar, stMid.2 x)
  exact (stMid.1, fun x ↦ if x = dtr then stMid.2 x + depAmt else stMid.2 x)

/-- Complete per-skill flow `(tourFlow k, depotOut k)` constructed by Algorithm 1. -/
noncomputable def feasCheckSkillFlow (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) : SkillFlowState P M :=
  (sortedDisaggRoutes Rbar).foldl (feasCheckRouteStep Rbar k) (fun _ _ ↦ 0, fun _ ↦ 0)

end Helpers

/-- Appendix D Algorithm 1: constructs a
candidate `DMPFeasCheckSol P M` for `Rbar : Finset (DisaggTeamRoute P M)` with zero slack. -/
noncomputable def constructDMPFeasCheckSol (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (Rbar : Finset (DisaggTeamRoute P M)) : DMPFeasCheckSol P M where
  tourFlow := fun k ↦ (feasCheckSkillFlow Rbar k).1
  depotOut := fun k ↦ (feasCheckSkillFlow Rbar k).2
  depotIn := fun k dtr ↦
    fullIn Rbar (feasCheckSkillFlow Rbar k) dtr - tourOut Rbar (feasCheckSkillFlow Rbar k) dtr
  depotStay := fun k ↦ P.supply k - ∑ dtr ∈ Rbar, (feasCheckSkillFlow Rbar k).2 dtr
  slack := fun _ _ ↦ 0

/-- Every slack variable in `constructDMPFeasCheckSol` is zero. -/
@[simp]
theorem constructDMPFeasCheckSol_slack (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills) (dtr : DisaggTeamRoute P M) :
    (constructDMPFeasCheckSol P M Rbar).slack k dtr = 0 := by rfl

/-- `constructDMPFeasCheckSol` always achieves feasibility check objective value `0`. -/
theorem constructDMPFeasCheckSol_obj_eq_zero (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (Rbar : Finset (DisaggTeamRoute P M)) :
    dmpFeasCheckObj P M Rbar (constructDMPFeasCheckSol P M Rbar) = 0 := by
  simp [dmpFeasCheckObj_eq_zero_iff P M Rbar]

section ProofHelpers

variable {P : TaskRoutingProblem} {M : StochasticTravelModel P}

private lemma predStep_snd (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (st : SkillFlowState P M) (ρ : DisaggTeamRoute P M) :
    (feasCheckPredStep Rbar k dtr st ρ).2 = st.2 := by
  classical
  simp [feasCheckPredStep]

private lemma predStep_fst_eq (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (st : SkillFlowState P M) (ρ : DisaggTeamRoute P M) :
    (feasCheckPredStep Rbar k dtr st ρ).1 ρ dtr =
      st.1 ρ dtr + min (dtr.skillComp k - tourIn Rbar st dtr)
        (fullIn Rbar st ρ - tourOut Rbar st ρ) := by
  classical
  simp [feasCheckPredStep]

private lemma predStep_fst_ne (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (st : SkillFlowState P M) (ρ a b : DisaggTeamRoute P M)
    (hne : ¬ (a = ρ ∧ b = dtr)) :
    (feasCheckPredStep Rbar k dtr st ρ).1 a b = st.1 a b := by
  classical
  simp [feasCheckPredStep, hne]

private lemma predStep_fullIn_ne (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (st : SkillFlowState P M) (ρ x : DisaggTeamRoute P M)
    (hx : x ≠ dtr) :
    fullIn Rbar (feasCheckPredStep Rbar k dtr st ρ) x = fullIn Rbar st x := by
  simp only [fullIn, tourIn, predStep_snd]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ predStep_fst_ne Rbar k dtr st ρ a x (fun h ↦ hx h.2)

private lemma predStep_tourOut_ne (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (st : SkillFlowState P M) (ρ x : DisaggTeamRoute P M)
    (hx : x ≠ ρ) :
    tourOut Rbar (feasCheckPredStep Rbar k dtr st ρ) x = tourOut Rbar st x := by
  simp only [tourOut]
  exact Finset.sum_congr rfl fun φ _ ↦ predStep_fst_ne Rbar k dtr st ρ x φ (fun h ↦ hx h.1)

private lemma predStep_tourIn_dtr (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (st : SkillFlowState P M) {ρ : DisaggTeamRoute P M}
    (hρ : ρ ∈ disaggPredRoutes Rbar dtr) :
    tourIn Rbar (feasCheckPredStep Rbar k dtr st ρ) dtr =
      tourIn Rbar st dtr + min (dtr.skillComp k - tourIn Rbar st dtr)
        (fullIn Rbar st ρ - tourOut Rbar st ρ) := by
  classical
  have hr : (∑ a ∈ (disaggPredRoutes Rbar dtr).erase ρ,
      (feasCheckPredStep Rbar k dtr st ρ).1 a dtr) =
      ∑ a ∈ (disaggPredRoutes Rbar dtr).erase ρ, st.1 a dtr :=
    Finset.sum_congr rfl fun a ha ↦
      predStep_fst_ne Rbar k dtr st ρ a dtr (fun h ↦ (Finset.mem_erase.mp ha).1 h.1)
  conv_lhs => rw [tourIn, ← Finset.sum_erase_add (disaggPredRoutes Rbar dtr) _ hρ]
  rw [hr, predStep_fst_eq, ← Nat.add_assoc, Finset.sum_erase_add (disaggPredRoutes Rbar dtr) _ hρ]
  rfl

private lemma predStep_tourOut_pred (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    {dtr : DisaggTeamRoute P M} (hdtr : dtr ∈ Rbar) (st : SkillFlowState P M)
    {ρ : DisaggTeamRoute P M} (hρ : ρ ∈ disaggPredRoutes Rbar dtr) :
    tourOut Rbar (feasCheckPredStep Rbar k dtr st ρ) ρ =
      tourOut Rbar st ρ + min (dtr.skillComp k - tourIn Rbar st dtr)
        (fullIn Rbar st ρ - tourOut Rbar st ρ) := by
  classical
  have hsuc : dtr ∈ disaggSuccRoutes Rbar ρ :=
    (mem_disaggSuccRoutes_iff_mem_disaggPredRoutes
      (disaggPredRoutes_subset Rbar dtr hρ) hdtr).mpr hρ
  have hr : (∑ φ ∈ (disaggSuccRoutes Rbar ρ).erase dtr,
      (feasCheckPredStep Rbar k dtr st ρ).1 ρ φ) =
      ∑ φ ∈ (disaggSuccRoutes Rbar ρ).erase dtr, st.1 ρ φ :=
    Finset.sum_congr rfl fun φ hφ ↦
      predStep_fst_ne Rbar k dtr st ρ ρ φ (fun h ↦ (Finset.mem_erase.mp hφ).1 h.2)
  conv_lhs => rw [tourOut, ← Finset.sum_erase_add (disaggSuccRoutes Rbar ρ) _ hsuc]
  rw [hr, predStep_fst_eq, ← Nat.add_assoc, Finset.sum_erase_add (disaggSuccRoutes Rbar ρ) _ hsuc]
  rfl

private lemma foldl_predStep_snd (Rbar : Finset (DisaggTeamRoute P M)) (k : Fin P.numSkills)
    (dtr : DisaggTeamRoute P M) (Q : List (DisaggTeamRoute P M)) (st : SkillFlowState P M) :
    (Q.foldl (feasCheckPredStep Rbar k dtr) st).2 = st.2 := by
  induction Q generalizing st with
  | nil => rfl
  | cons ρ Q' ih => simp only [List.foldl_cons]; rw [ih, predStep_snd]

private lemma foldl_predStep_fullIn_ne (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) (dtr : DisaggTeamRoute P M) (Q : List (DisaggTeamRoute P M))
    (st : SkillFlowState P M) (x : DisaggTeamRoute P M) (hx : x ≠ dtr) :
    fullIn Rbar (Q.foldl (feasCheckPredStep Rbar k dtr) st) x = fullIn Rbar st x := by
  induction Q generalizing st with
  | nil => rfl
  | cons ρ Q' ih => simp only [List.foldl_cons]; rw [ih, predStep_fullIn_ne Rbar k dtr st ρ x hx]

private lemma foldl_predStep_tourOut_notMem (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) (dtr : DisaggTeamRoute P M) (Q : List (DisaggTeamRoute P M))
    (st : SkillFlowState P M) (x : DisaggTeamRoute P M) (hx : x ∉ Q) :
    tourOut Rbar (Q.foldl (feasCheckPredStep Rbar k dtr) st) x = tourOut Rbar st x := by
  induction Q generalizing st with
  | nil => rfl
  | cons ρ Q' ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [List.foldl_cons]
    rw [ih _ hx.2, predStep_tourOut_ne Rbar k dtr st ρ x hx.1]

private lemma foldl_predStep_tourIn_mono (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) (dtr : DisaggTeamRoute P M) (Q : List (DisaggTeamRoute P M))
    (st : SkillFlowState P M) :
    tourIn Rbar st dtr ≤ tourIn Rbar (Q.foldl (feasCheckPredStep Rbar k dtr) st) dtr := by
  induction Q generalizing st with
  | nil => exact le_rfl
  | cons ρ Q' ih =>
    simp only [List.foldl_cons]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (ih _)
    by_cases ha : a = ρ
    · subst ha; rw [predStep_fst_eq]; exact Nat.le_add_right _ _
    · rw [predStep_fst_ne Rbar k dtr st ρ a dtr (fun h ↦ ha h.1)]

private lemma foldl_predStep_invariant (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills) (Pfx Q : List (DisaggTeamRoute P M)) {dtr : DisaggTeamRoute P M}
    (hdtr_mem : dtr ∈ Rbar) (hdtr_not : dtr ∉ Pfx) (hQ_nodup : Q.Nodup)
    (hQ_pred : ∀ ρ ∈ Q, ρ ∈ disaggPredRoutes Rbar dtr) (hQ_pfx : ∀ ρ ∈ Q, ρ ∈ Pfx)
    (st : SkillFlowState P M)
    (h1 : ∀ x ∈ Pfx, fullIn Rbar st x = x.skillComp k)
    (h2 : ∀ x, tourOut Rbar st x ≤ fullIn Rbar st x)
    (h3 : ∀ a b, st.1 a b ≠ 0 →
      a ∈ Pfx ∧ (b ∈ Pfx ∨ b = dtr) ∧ a.teamRoute.returnTime ≤ b.teamRoute.leaveTime)
    (h6 : tourIn Rbar st dtr ≤ dtr.skillComp k) :
    let stEnd := Q.foldl (feasCheckPredStep Rbar k dtr) st
    (∀ x ∈ Pfx, fullIn Rbar stEnd x = x.skillComp k) ∧
    (∀ x, tourOut Rbar stEnd x ≤ fullIn Rbar stEnd x) ∧
    (∀ a b, stEnd.1 a b ≠ 0 →
      a ∈ Pfx ∧ (b ∈ Pfx ∨ b = dtr) ∧ a.teamRoute.returnTime ≤ b.teamRoute.leaveTime) ∧
    tourIn Rbar stEnd dtr ≤ dtr.skillComp k ∧
    (tourIn Rbar stEnd dtr < dtr.skillComp k →
      ∀ ρ ∈ Q, tourOut Rbar stEnd ρ = fullIn Rbar stEnd ρ) := by
  induction Q generalizing st with
  | nil => exact ⟨h1, h2, h3, h6, fun _ _ hm ↦ by simp at hm⟩
  | cons ρ Q' ih =>
    rw [List.nodup_cons] at hQ_nodup
    have hρ_pred := hQ_pred ρ (List.mem_cons_self ..)
    have hρ_pfx := hQ_pfx ρ (List.mem_cons_self ..)
    have hρ_ne : ρ ≠ dtr := fun heq ↦ hdtr_not (heq ▸ hρ_pfx)
    let st1 := feasCheckPredStep Rbar k dtr st ρ
    have h1' : ∀ x ∈ Pfx, fullIn Rbar st1 x = x.skillComp k := fun x hx ↦ by
      rw [predStep_fullIn_ne Rbar k dtr st ρ x (fun heq ↦ hdtr_not (heq ▸ hx))]; exact h1 x hx
    have h2' : ∀ x, tourOut Rbar st1 x ≤ fullIn Rbar st1 x := fun x ↦ by
      by_cases hx_dtr : x = dtr
      · rw [hx_dtr, predStep_tourOut_ne Rbar k dtr st ρ dtr hρ_ne.symm]
        have hm : fullIn Rbar st dtr ≤ fullIn Rbar st1 dtr := by
          simp only [fullIn, st1, predStep_snd, predStep_tourIn_dtr Rbar k dtr st hρ_pred]; omega
        exact (h2 dtr).trans hm
      · rw [predStep_fullIn_ne Rbar k dtr st ρ x hx_dtr]
        by_cases hx_ρ : x = ρ
        · rw [hx_ρ, predStep_tourOut_pred Rbar k hdtr_mem st hρ_pred]
          have := h2 ρ; omega
        · rw [predStep_tourOut_ne Rbar k dtr st ρ x hx_ρ]; exact h2 x
    have h3' : ∀ a b, st1.1 a b ≠ 0 →
        a ∈ Pfx ∧ (b ∈ Pfx ∨ b = dtr) ∧ a.teamRoute.returnTime ≤ b.teamRoute.leaveTime := by
      intro a b hne
      by_cases hab : a = ρ ∧ b = dtr
      · rcases hab with ⟨ha, hb⟩; rw [ha, hb]
        exact ⟨hρ_pfx, Or.inr rfl, ((mem_disaggPredRoutes_iff Rbar dtr ρ).mp hρ_pred).2⟩
      · rw [predStep_fst_ne Rbar k dtr st ρ a b hab] at hne; exact h3 a b hne
    have h6' : tourIn Rbar st1 dtr ≤ dtr.skillComp k := by
      rw [predStep_tourIn_dtr Rbar k dtr st hρ_pred]; omega
    obtain ⟨ih1, ih2, ih3, ih6, ih8⟩ := ih hQ_nodup.2
      (fun r hr ↦ hQ_pred r (List.mem_cons_of_mem ρ hr))
      (fun r hr ↦ hQ_pfx r (List.mem_cons_of_mem ρ hr)) st1 h1' h2' h3' h6'
    refine ⟨ih1, ih2, ih3, ih6, fun hlt r hr ↦ ?_⟩
    simp only [List.foldl_cons] at ih1 ih2 ih3 ih6 ih8 ⊢
    rcases List.mem_cons.mp hr with hrr | hr'
    · have hlt1 := lt_of_le_of_lt (foldl_predStep_tourIn_mono Rbar k dtr Q' st1) hlt
      dsimp only [st1] at hlt1
      have hin1 := predStep_tourIn_dtr Rbar k dtr st hρ_pred
      have hle := h2 ρ
      have heq1 : tourOut Rbar st1 ρ = fullIn Rbar st1 ρ := by
        rw [predStep_tourOut_pred Rbar k hdtr_mem st hρ_pred,
          predStep_fullIn_ne Rbar k dtr st ρ ρ hρ_ne]; omega
      rw [hrr, foldl_predStep_tourOut_notMem Rbar k dtr Q' st1 ρ hQ_nodup.1,
        foldl_predStep_fullIn_ne Rbar k dtr Q' st1 ρ hρ_ne, heq1]
    · exact ih8 hlt r hr'

private lemma sum_tourOut_prefix_eq (Rbar S : Finset (DisaggTeamRoute P M))
    (Pfx : List (DisaggTeamRoute P M)) (hS_iff : ∀ x, x ∈ S ↔ x ∈ Pfx)
    (hS_sub : S ⊆ Rbar) {dtr : DisaggTeamRoute P M} (hdtr_mem : dtr ∈ Rbar)
    (hdtr_not : dtr ∉ S) (st : SkillFlowState P M)
    (h3 : ∀ a b, st.1 a b ≠ 0 →
      a ∈ Pfx ∧ (b ∈ Pfx ∨ b = dtr) ∧ a.teamRoute.returnTime ≤ b.teamRoute.leaveTime) :
    (∑ x ∈ S, tourOut Rbar st x) = (∑ x ∈ S, tourIn Rbar st x) + tourIn Rbar st dtr := by
  classical
  have h_out : ∀ x ∈ S, tourOut Rbar st x =
      (if x.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime then st.1 x dtr else 0) +
        ∑ φ ∈ S, if x.teamRoute.returnTime ≤ φ.teamRoute.leaveTime then st.1 x φ else 0 := by
    intro x _
    rw [tourOut, disaggSuccRoutes_def, Finset.sum_filter,
      ← Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨hdtr_mem, hS_sub⟩)]
    · exact Finset.sum_insert hdtr_not
    · intro φ _ hnot
      by_cases hle : x.teamRoute.returnTime ≤ φ.teamRoute.leaveTime
      · simp only [hle, ↓reduceIte]; by_contra hnz
        rcases (h3 x φ hnz).2.1 with hS' | rfl
        · exact hnot (Finset.mem_insert_of_mem ((hS_iff φ).mpr hS'))
        · exact hnot (Finset.mem_insert_self _ _)
      · simp [hle]
  have h_in_gen : ∀ z, tourIn Rbar st z =
      ∑ x ∈ S, if x.teamRoute.returnTime ≤ z.teamRoute.leaveTime then st.1 x z else 0 := by
    intro z
    rw [tourIn, disaggPredRoutes_def, Finset.sum_filter, ← Finset.sum_subset hS_sub]
    intro x _ hnot
    by_cases hle : x.teamRoute.returnTime ≤ z.teamRoute.leaveTime
    · simp only [hle, ↓reduceIte]; by_contra hnz
      exact hnot ((hS_iff x).mpr (h3 x z hnz).1)
    · simp [hle]
  have h_in_sum :
      (∑ φ ∈ S, ∑ x ∈ S, if x.teamRoute.returnTime ≤ φ.teamRoute.leaveTime then st.1 x φ else 0) =
        ∑ φ ∈ S, tourIn Rbar st φ :=
    Finset.sum_congr rfl fun φ _ ↦ (h_in_gen φ).symm
  rw [Finset.sum_congr rfl h_out, Finset.sum_add_distrib, ← h_in_gen dtr, Finset.sum_comm,
    h_in_sum, add_comm]

private lemma depot_capacity_step_bound (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills)
    (hwork : ∀ τ ∈ P.horizon, (∑ x ∈ Rbar, disaggWorkforceUsage P M x k τ) ≤ P.supply k)
    (Pfx : List (DisaggTeamRoute P M)) (hPfx_sub : ∀ x ∈ Pfx, x ∈ Rbar)
    {dtr : DisaggTeamRoute P M} (hdtr_mem : dtr ∈ Rbar) (hdtr_not : dtr ∉ Pfx)
    (hPfx_le : ∀ x ∈ Pfx, x.teamRoute.leaveTime ≤ dtr.teamRoute.leaveTime)
    (hpred_sub : ∀ ρ ∈ disaggPredRoutes Rbar dtr, ρ ∈ Pfx)
    (stMid : SkillFlowState P M) (h1 : ∀ x ∈ Pfx, fullIn Rbar stMid x = x.skillComp k)
    (h3 : ∀ a b, stMid.1 a b ≠ 0 →
      a ∈ Pfx ∧ (b ∈ Pfx ∨ b = dtr) ∧ a.teamRoute.returnTime ≤ b.teamRoute.leaveTime)
    (h4 : ∀ y, stMid.2 y ≠ 0 → y ∈ Pfx)
    (h8 : ∀ ρ ∈ disaggPredRoutes Rbar dtr, tourOut Rbar stMid ρ = fullIn Rbar stMid ρ) :
    dtr.skillComp k + (∑ y ∈ Rbar, stMid.2 y) ≤ P.supply k + tourIn Rbar stMid dtr := by
  classical
  let S := Pfx.toFinset
  have hS_iff : ∀ x, x ∈ S ↔ x ∈ Pfx := fun x ↦ List.mem_toFinset
  have hS_sub : S ⊆ Rbar := fun x hx ↦ hPfx_sub x ((hS_iff x).mp hx)
  have hdtr_not_S : dtr ∉ S := fun h ↦ hdtr_not ((hS_iff dtr).mp h)
  have hP_sub : disaggPredRoutes Rbar dtr ⊆ S := fun ρ hρ ↦ (hS_iff ρ).mpr (hpred_sub ρ hρ)
  let A := S \ disaggPredRoutes Rbar dtr
  have hdep_eq : (∑ y ∈ Rbar, stMid.2 y) = ∑ x ∈ S, stMid.2 x := by
    rw [← Finset.sum_subset hS_sub]
    intro y _ hnot; by_contra hnz; exact hnot ((hS_iff y).mpr (h4 y hnz))
  have hflow_sum := sum_tourOut_prefix_eq Rbar S Pfx hS_iff hS_sub hdtr_mem hdtr_not_S stMid h3
  have hin_split : (∑ x ∈ S, fullIn Rbar stMid x) =
      (∑ x ∈ S, stMid.2 x) + ∑ x ∈ S, tourIn Rbar stMid x := by
    simp_rw [fullIn]; exact Finset.sum_add_distrib
  have hpart_out := Finset.sum_sdiff hP_sub (f := tourOut Rbar stMid)
  have hpart_in := Finset.sum_sdiff hP_sub (f := fullIn Rbar stMid)
  have hpred_eq :
      (∑ ρ ∈ disaggPredRoutes Rbar dtr, tourOut Rbar stMid ρ) =
        ∑ ρ ∈ disaggPredRoutes Rbar dtr, fullIn Rbar stMid ρ :=
    Finset.sum_congr rfl fun ρ hρ ↦ h8 ρ hρ
  have hA_eq :
      (∑ x ∈ S \ disaggPredRoutes Rbar dtr, fullIn Rbar stMid x) = ∑ x ∈ A, x.skillComp k :=
    Finset.sum_congr rfl fun x hx ↦ h1 x ((hS_iff x).mp (Finset.sdiff_subset hx))
  have hdtr_not_A : dtr ∉ A := fun h ↦ hdtr_not_S (Finset.sdiff_subset h)
  have hwork_dtr : disaggWorkforceUsage P M dtr k dtr.teamRoute.leaveTime = dtr.skillComp k :=
    disaggWorkforceUsage_of_mem P M le_rfl dtr.teamRoute.leaveTime_lt_returnTime.le k
  have hwork_A : ∀ x ∈ A,
      disaggWorkforceUsage P M x k dtr.teamRoute.leaveTime = x.skillComp k := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hx_pfx := (hS_iff x).mp hx.1
    have hx_not : ¬ (x.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime) := fun hle ↦
      hx.2 ((mem_disaggPredRoutes_iff Rbar dtr x).mpr ⟨hPfx_sub x hx_pfx, hle⟩)
    exact disaggWorkforceUsage_of_mem P M (hPfx_le x hx_pfx) (by omega) k
  have hA_work :
      (∑ x ∈ A, x.skillComp k) =
        ∑ x ∈ A, disaggWorkforceUsage P M x k dtr.teamRoute.leaveTime :=
    (Finset.sum_congr rfl hwork_A).symm
  have hcap_ins : dtr.skillComp k + ∑ x ∈ A, x.skillComp k ≤
      ∑ x ∈ Rbar, disaggWorkforceUsage P M x k dtr.teamRoute.leaveTime := by
    have h_ins := Finset.sum_insert
      (f := fun x ↦ disaggWorkforceUsage P M x k dtr.teamRoute.leaveTime) hdtr_not_A
    rw [← hwork_dtr, hA_work, ← h_ins]
    exact Finset.sum_le_sum_of_subset
      (Finset.insert_subset_iff.mpr ⟨hdtr_mem, Finset.sdiff_subset.trans hS_sub⟩)
  have hcap_sup := hwork dtr.teamRoute.leaveTime dtr.teamRoute.leaveTime_mem_horizon
  omega

private lemma take_skillFlow_invariant (Rbar : Finset (DisaggTeamRoute P M))
    (k : Fin P.numSkills)
    (hwork : ∀ τ ∈ P.horizon, (∑ x ∈ Rbar, disaggWorkforceUsage P M x k τ) ≤ P.supply k)
    (m : ℕ) (hm : m ≤ (sortedDisaggRoutes Rbar).length) :
    let Pfx := (sortedDisaggRoutes Rbar).take m
    let st := Pfx.foldl (feasCheckRouteStep Rbar k) (fun _ _ ↦ 0, fun _ ↦ 0)
    (∀ x ∈ Pfx, fullIn Rbar st x = x.skillComp k) ∧
    (∀ x, tourOut Rbar st x ≤ fullIn Rbar st x) ∧
    (∀ a b, st.1 a b ≠ 0 →
      a ∈ Pfx ∧ b ∈ Pfx ∧ a.teamRoute.returnTime ≤ b.teamRoute.leaveTime) ∧
    (∀ y, st.2 y ≠ 0 → y ∈ Pfx) ∧
    (∑ y ∈ Rbar, st.2 y) ≤ P.supply k := by
  classical
  induction m with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    exact ⟨fun _ h ↦ by simp at h, fun _ ↦ by simp [tourOut],
      fun _ _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp⟩
  | succ m ih =>
    have hm_lt : m < (sortedDisaggRoutes Rbar).length := Nat.lt_of_succ_le hm
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih hm_lt.le
    let L := sortedDisaggRoutes Rbar
    let Pfx := L.take m
    let dtr := L[m]
    let st := Pfx.foldl (feasCheckRouteStep Rbar k) (fun _ _ ↦ 0, fun _ ↦ 0)
    have htake_succ : L.take (m + 1) = Pfx ++ [dtr] := List.take_succ_eq_append_getElem hm_lt
    have hPfx_sub : ∀ x ∈ Pfx, x ∈ Rbar :=
      fun x hx ↦ (mem_sortedDisaggRoutes_iff Rbar x).mp (List.mem_of_mem_take hx)
    have hdtr_mem : dtr ∈ Rbar :=
      (mem_sortedDisaggRoutes_iff Rbar dtr).mp (List.getElem_mem hm_lt)
    have hdtr_not : dtr ∉ Pfx := by
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.mem_take_iff_getElem.mp hmem
      have hjm : j < m := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have heq := (List.nodup_iff_injective_getElem.mp (sortedDisaggRoutes_nodup Rbar))
        (a₁ := ⟨j, lt_trans hjm hm_lt⟩) (a₂ := ⟨m, hm_lt⟩) hget
      have : j = m := congrArg Fin.val heq
      omega
    have hPfx_le : ∀ x ∈ Pfx, x.teamRoute.leaveTime ≤ dtr.teamRoute.leaveTime := by
      intro x hx
      obtain ⟨j, hj, hget⟩ := List.mem_take_iff_getElem.mp hx
      have hjm : j < m := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hle := (List.pairwise_iff_getElem.mp (sortedDisaggRoutes_pairwise Rbar))
        j m (lt_trans hjm hm_lt) hm_lt hjm
      rwa [hget] at hle
    have hpred_sub : ∀ ρ ∈ disaggPredRoutes Rbar dtr, ρ ∈ Pfx :=
      fun ρ hρ ↦ mem_take_of_mem_disaggPredRoutes Rbar hm_lt hρ
    let preds := L.filter (fun ρ ↦ decide (ρ.teamRoute.returnTime ≤ dtr.teamRoute.leaveTime))
    have hpreds_iff : ∀ ρ, ρ ∈ preds ↔ ρ ∈ disaggPredRoutes Rbar dtr := fun ρ ↦ by
      rw [List.mem_filter, mem_sortedDisaggRoutes_iff, mem_disaggPredRoutes_iff,
        decide_eq_true_iff]
    have h_in_dtr0 : tourIn Rbar st dtr = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by by_contra hnz; exact hdtr_not (ih3 a dtr hnz).2.1
    obtain ⟨hm1, hm2, hm3, hm6, hm8⟩ := foldl_predStep_invariant Rbar k Pfx preds hdtr_mem
      hdtr_not ((sortedDisaggRoutes_nodup Rbar).filter _) (fun ρ hρ ↦ (hpreds_iff ρ).mp hρ)
      (fun ρ hρ ↦ hpred_sub ρ ((hpreds_iff ρ).mp hρ)) st ih1 ih2
      (fun a b hnz ↦ ⟨(ih3 a b hnz).1, Or.inl (ih3 a b hnz).2.1, (ih3 a b hnz).2.2⟩) (by omega)
    let stMid := preds.foldl (feasCheckPredStep Rbar k dtr) st
    have hm4 : ∀ y, stMid.2 y ≠ 0 → y ∈ Pfx :=
      fun y hy ↦ ih4 y (by rwa [foldl_predStep_snd] at hy)
    have hm5 : (∑ y ∈ Rbar, stMid.2 y) ≤ P.supply k := by rw [foldl_predStep_snd]; exact ih5
    have hm_dtr_dep : stMid.2 dtr = 0 := by by_contra hnz; exact hdtr_not (hm4 dtr hnz)
    let stNext := feasCheckRouteStep Rbar k st dtr
    have hnext_eq : (L.take (m + 1)).foldl (feasCheckRouteStep Rbar k)
        (fun _ _ ↦ 0, fun _ ↦ 0) = stNext := by
      rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hnext_eq]
    have hnext1 : stNext.1 = stMid.1 := rfl
    have hnext2_eq : stNext.2 dtr =
        min (dtr.skillComp k - tourIn Rbar stMid dtr)
          (P.supply k - ∑ x ∈ Rbar, stMid.2 x) := by
      change (if dtr = dtr then stMid.2 dtr + min (dtr.skillComp k - tourIn Rbar stMid dtr)
        (P.supply k - ∑ x ∈ Rbar, stMid.2 x) else stMid.2 dtr) = _
      simp [hm_dtr_dep]
    have hnext2_ne : ∀ x, x ≠ dtr → stNext.2 x = stMid.2 x := fun x hx ↦ by
      change (if x = dtr then stMid.2 x + min (dtr.skillComp k - tourIn Rbar stMid dtr)
        (P.supply k - ∑ x ∈ Rbar, stMid.2 x) else stMid.2 x) = _
      simp [hx]
    have hdtr_in_succ : fullIn Rbar stNext dtr = dtr.skillComp k := by
      have htin : tourIn Rbar stNext dtr = tourIn Rbar stMid dtr := by simp [tourIn, hnext1]
      change tourIn Rbar stMid dtr ≤ dtr.skillComp k at hm6
      change tourIn Rbar stMid dtr < dtr.skillComp k → _ at hm8
      rw [fullIn, htin, hnext2_eq]
      by_cases hfull : tourIn Rbar stMid dtr = dtr.skillComp k
      · omega
      · have hbound := depot_capacity_step_bound Rbar k hwork Pfx hPfx_sub hdtr_mem hdtr_not
          hPfx_le hpred_sub stMid hm1 hm3 hm4
          (fun ρ hρ ↦ hm8 (by omega) ρ ((hpreds_iff ρ).mpr hρ))
        omega
    have hdep_sum : (∑ y ∈ Rbar, stNext.2 y) ≤ P.supply k := by
      have h_erase : (∑ y ∈ Rbar.erase dtr, stNext.2 y) = ∑ y ∈ Rbar.erase dtr, stMid.2 y :=
        Finset.sum_congr rfl fun y hy ↦ hnext2_ne y (Finset.mem_erase.mp hy).1
      have hmid_sum : (∑ y ∈ Rbar.erase dtr, stMid.2 y) = ∑ y ∈ Rbar, stMid.2 y := by
        calc (∑ y ∈ Rbar.erase dtr, stMid.2 y)
            = (∑ y ∈ Rbar.erase dtr, stMid.2 y) + stMid.2 dtr := by rw [hm_dtr_dep, add_zero]
          _ = ∑ y ∈ Rbar, stMid.2 y := Finset.sum_erase_add Rbar stMid.2 hdtr_mem
      rw [← Finset.sum_erase_add _ _ hdtr_mem, h_erase, hmid_sum, hnext2_eq]
      omega
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun a b hnz ↦ ?_, fun y hy ↦ ?_, hdep_sum⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx_pfx | rfl
      · have hfeq : fullIn Rbar stNext x = fullIn Rbar stMid x := by
          simp [fullIn, tourIn, hnext1, hnext2_ne x (fun heq ↦ hdtr_not (heq ▸ hx_pfx))]
        rw [hfeq]; exact hm1 x hx_pfx
      · exact hdtr_in_succ
    · have htout : tourOut Rbar stNext x = tourOut Rbar stMid x := by simp [tourOut, hnext1]
      have htin : tourIn Rbar stNext x = tourIn Rbar stMid x := by simp [tourIn, hnext1]
      rw [htout, fullIn, htin]
      by_cases hx_dtr : x = dtr
      · subst hx_dtr; have hle2 := hm2 dtr; rw [fullIn, hm_dtr_dep, zero_add] at hle2
        exact hle2.trans (Nat.le_add_left _ _)
      · rw [hnext2_ne x hx_dtr]; exact hm2 x
    · rw [hnext1] at hnz; obtain ⟨ha, hb, hle⟩ := hm3 a b hnz
      exact ⟨by rw [htake_succ, List.mem_append]; exact Or.inl ha,
        by rw [htake_succ, List.mem_append, List.mem_singleton]; exact hb, hle⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton]
      by_cases hy_dtr : y = dtr
      · exact Or.inr hy_dtr
      · rw [hnext2_ne y hy_dtr] at hy; exact Or.inl (hm4 y hy)

end ProofHelpers

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Algorithm 1 produces an exact-skill zero-slack solution whenever disaggregated workforce
usage along `Rbar` stays within `P.supply k` at every horizon point. -/
theorem constructDMPFeasCheckSol_isExactSkill (Rbar : Finset (DisaggTeamRoute P M))
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (∑ dtr ∈ Rbar, disaggWorkforceUsage P M dtr k τ) ≤ P.supply k) :
    IsExactSkillDMPFeasCheck P M Rbar (constructDMPFeasCheckSol P M Rbar) := by
  let sol := constructDMPFeasCheckSol P M Rbar
  have hskill : ∀ k : Fin P.numSkills,
      (∀ dtr ∈ Rbar, fullIn Rbar (feasCheckSkillFlow Rbar k) dtr = dtr.skillComp k) ∧
      (∀ dtr, tourOut Rbar (feasCheckSkillFlow Rbar k) dtr ≤
        fullIn Rbar (feasCheckSkillFlow Rbar k) dtr) ∧
      (∑ dtr ∈ Rbar, (feasCheckSkillFlow Rbar k).2 dtr) ≤ P.supply k := by
    intro k
    have hinv := take_skillFlow_invariant Rbar k (hwork k)
      (sortedDisaggRoutes Rbar).length le_rfl
    rw [List.take_length] at hinv
    exact ⟨fun dtr hdtr ↦ hinv.1 dtr ((mem_sortedDisaggRoutes_iff Rbar dtr).mpr hdtr),
      hinv.2.1, hinv.2.2.2.2⟩
  have hflow_cons : ∀ dtr ∈ Rbar, ∀ k : Fin P.numSkills,
      sol.inflow Rbar dtr k = sol.outflow Rbar dtr k := fun dtr _ k ↦ by
    have hle := (hskill k).2.1 dtr
    rw [DMPFeasCheckSol.inflow_def, DMPFeasCheckSol.outflow_def]
    change fullIn Rbar (feasCheckSkillFlow Rbar k) dtr =
      (fullIn Rbar (feasCheckSkillFlow Rbar k) dtr -
        tourOut Rbar (feasCheckSkillFlow Rbar k) dtr) +
      tourOut Rbar (feasCheckSkillFlow Rbar k) dtr
    omega
  have hdep_leave : ∀ k : Fin P.numSkills,
      sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotOut k dtr = P.supply k := fun k ↦ by
    have hle := (hskill k).2.2
    change (P.supply k - ∑ dtr ∈ Rbar, (feasCheckSkillFlow Rbar k).2 dtr) +
      ∑ dtr ∈ Rbar, (feasCheckSkillFlow Rbar k).2 dtr = P.supply k
    omega
  have hdep_return : ∀ k : Fin P.numSkills,
      sol.depotStay k + ∑ dtr ∈ Rbar, sol.depotIn k dtr = P.supply k := fun k ↦ by
    have hsum_flow := Finset.sum_congr rfl fun dtr hdtr ↦ hflow_cons dtr hdtr k
    simp_rw [DMPFeasCheckSol.inflow_def, DMPFeasCheckSol.outflow_def, Finset.sum_add_distrib]
      at hsum_flow
    rw [disagg_sum_tourInflow_eq_sum_tourOutflow P M Rbar sol k] at hsum_flow
    have hdep_eq : ∑ dtr ∈ Rbar, sol.depotIn k dtr = ∑ dtr ∈ Rbar, sol.depotOut k dtr := by omega
    rw [hdep_eq]; exact hdep_leave k
  refine ⟨fun dtr hdtr k ↦ ?_, hflow_cons, hdep_leave, hdep_return⟩
  change fullIn Rbar (feasCheckSkillFlow Rbar k) dtr + sol.slack k dtr ≥ dtr.skillComp k
  rw [(hskill k).1 dtr hdtr, constructDMPFeasCheckSol_slack]
  omega

/-- Algorithm 1 produces a feasible zero-slack solution to `IsFeasibleDMPFeasCheck`. -/
theorem constructDMPFeasCheckSol_isFeasible (Rbar : Finset (DisaggTeamRoute P M))
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (∑ dtr ∈ Rbar, disaggWorkforceUsage P M dtr k τ) ≤ P.supply k) :
    IsFeasibleDMPFeasCheck P M Rbar (constructDMPFeasCheckSol P M Rbar) :=
  (constructDMPFeasCheckSol_isExactSkill P M Rbar hwork).to_isFeasibleDMPFeasCheck
    (constructDMPFeasCheckSol_obj_eq_zero P M Rbar)

/-- Any disaggregated team-route set satisfying DMP workforce capacity constraints admits a
zero-slack solution to both `IsExactSkillDMPFeasCheck` and `IsFeasibleDMPFeasCheck`. -/
theorem feasibilityCheck_zero_of_disaggSet (Rbar : Finset (DisaggTeamRoute P M))
    (hwork : ∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
      (∑ dtr ∈ Rbar, disaggWorkforceUsage P M dtr k τ) ≤ P.supply k) :
    ∃ sol : DMPFeasCheckSol P M,
      IsExactSkillDMPFeasCheck P M Rbar sol ∧
      IsFeasibleDMPFeasCheck P M Rbar sol ∧
      dmpFeasCheckObj P M Rbar sol = 0 :=
  ⟨constructDMPFeasCheckSol P M Rbar,
    constructDMPFeasCheckSol_isExactSkill P M Rbar hwork,
    constructDMPFeasCheckSol_isFeasible P M Rbar hwork,
    constructDMPFeasCheckSol_obj_eq_zero P M Rbar⟩

/-- Appendix D Theorem 2 for a binary feasible DMP
solution `lam` (`lam dtr ≤ 1`). -/
theorem feasibilityCheck_zero_of_binaryDMP (lam : DisaggTeamRoute P M →₀ ℕ)
    (hfeas : IsFeasibleDMP P M lam) (hbin : ∀ dtr : DisaggTeamRoute P M, lam dtr ≤ 1) :
    ∃ sol : DMPFeasCheckSol P M,
      IsExactSkillDMPFeasCheck P M lam.support sol ∧
      IsFeasibleDMPFeasCheck P M lam.support sol ∧
      dmpFeasCheckObj P M lam.support sol = 0 := by
  refine feasibilityCheck_zero_of_disaggSet P M lam.support fun k τ hτ ↦ ?_
  have hlam_one : ∀ dtr ∈ lam.support, lam dtr = 1 := fun dtr hdtr ↦ by
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdtr)
    have hle := hbin dtr; omega
  have heq : (∑ dtr ∈ lam.support, disaggWorkforceUsage P M dtr k τ) =
      lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v := by
    rw [Finsupp.sum]; exact Finset.sum_congr rfl fun dtr hdtr ↦ by rw [hlam_one dtr hdtr, mul_one]
  rw [heq]; exact ((isFeasibleDMP_def P M lam).mp hfeas).2 k τ hτ

/-- Appendix D Theorem 2 for an arbitrary integer
feasible DMP solution `lam : DisaggTeamRoute P M →₀ ℕ`. -/
theorem feasibilityCheck_zero_of_dmp (lam : DisaggTeamRoute P M →₀ ℕ)
    (hfeas : IsFeasibleDMP P M lam) :
    ∃ sol : DMPFeasCheckSol P M,
      IsExactSkillDMPFeasCheck P M lam.support sol ∧
      IsFeasibleDMPFeasCheck P M lam.support sol ∧
      dmpFeasCheckObj P M lam.support sol = 0 := by
  refine feasibilityCheck_zero_of_disaggSet P M lam.support fun k τ hτ ↦ ?_
  have hle : (∑ dtr ∈ lam.support, disaggWorkforceUsage P M dtr k τ) ≤
      lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v := by
    rw [Finsupp.sum]
    exact Finset.sum_le_sum fun dtr hdtr ↦
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdtr))
  exact hle.trans (((isFeasibleDMP_def P M lam).mp hfeas).2 k τ hτ)

end Algorithm1

/-! ### Converse from Zero-Slack AMP Feasibility Check to Binary DMP -/

section AMPConverse

/-- Trims excess workers from bottom skill levels of `u : Fin K → ℕ` down to total team size
`req 0` while preserving cumulative requirements `req k'`. -/
def trimSkillComp {K : ℕ} [NeZero K] (req u : Fin K → ℕ) : Fin K → ℕ :=
  fun k ↦ min (u k) (req 0 - ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k < j), u j)

/-- Definitional unfolding for `trimSkillComp`. -/
theorem trimSkillComp_def {K : ℕ} [NeZero K] (req u : Fin K → ℕ) (k : Fin K) :
    trimSkillComp req u k =
      min (u k) (req 0 - ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k < j), u j) := by rfl

/-- Trimming never increases the worker count at any skill level. -/
theorem trimSkillComp_le {K : ℕ} [NeZero K] (req u : Fin K → ℕ) (k : Fin K) :
    trimSkillComp req u k ≤ u k := Nat.min_le_left _ _

private lemma sum_filter_trimSkillComp_aux {K : ℕ} [NeZero K] (req u : Fin K → ℕ) :
    ∀ n : ℕ, ∀ k : Fin K, K - k.1 = n →
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), trimSkillComp req u j) =
        min (req 0) (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), u j) := by
  intro n; induction n with
  | zero => intro k hk; have := k.2; omega
  | succ n ih =>
    intro k hk
    by_cases hlast : k.1 + 1 = K
    · have hlt_empty : Finset.univ.filter (fun j : Fin K ↦ k < j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; rw [Fin.lt_def]; have := j.2; omega
      have hle_sing : Finset.univ.filter (fun j : Fin K ↦ k ≤ j) = {k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_iff_val_le_val]; have := j.2; omega
      rw [hle_sing, Finset.sum_singleton, Finset.sum_singleton, trimSkillComp_def, hlt_empty,
        Finset.sum_empty, Nat.sub_zero, Nat.min_comm]
    · have hk'_lt : k.1 + 1 < K := by have := k.2; omega
      let k' : Fin K := ⟨k.1 + 1, hk'_lt⟩
      have ihk' := ih k' (by dsimp only [k']; omega)
      have hfilt_eq : Finset.univ.filter (fun j : Fin K ↦ k < j) =
          Finset.univ.filter (fun j : Fin K ↦ k' ≤ j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.le_iff_val_le_val, k']; omega
      have hfilt_ins : Finset.univ.filter (fun j : Fin K ↦ k ≤ j) =
          insert k (Finset.univ.filter (fun j : Fin K ↦ k' ≤ j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_iff_val_le_val, k']; omega
      have hk_not : k ∉ Finset.univ.filter (fun j : Fin K ↦ k' ≤ j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, k']; omega
      rw [hfilt_ins, Finset.sum_insert hk_not, Finset.sum_insert hk_not, ihk',
        trimSkillComp_def, hfilt_eq]; omega

/-- Cumulative tail sums of `trimSkillComp req u` equal `min (req 0)` with the tail sum of `u`. -/
theorem sum_filter_trimSkillComp {K : ℕ} [NeZero K] (req u : Fin K → ℕ) (k : Fin K) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), trimSkillComp req u j) =
      min (req 0) (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), u j) :=
  sum_filter_trimSkillComp_aux req u (K - k.1) k rfl

/-- If `u` meets cumulative requirements `req` (`Antitone req`), then `trimSkillComp req u`
is assignable to `req`. -/
theorem isAssignableSkillComp_trimSkillComp {K : ℕ} [NeZero K] {req u : Fin K → ℕ}
    (hant : Antitone req)
    (hcum : ∀ k' : Fin K, req k' ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k' ≤ k), u k) :
    IsAssignableSkillComp req (trimSkillComp req u) := by
  rw [isAssignableSkillComp_def]
  have h0_univ : Finset.univ.filter (fun k : Fin K ↦ (0 : Fin K) ≤ k) = Finset.univ := by
    ext k; simp
  have hsum0 := sum_filter_trimSkillComp req u 0
  have hcum0 := hcum 0
  rw [h0_univ] at hsum0 hcum0
  refine ⟨by omega, fun k' ↦ ?_⟩
  rw [sum_filter_trimSkillComp]
  exact le_min (hant (Fin.zero_le k')) (hcum k')

private lemma sum_active_inflow_le_supply (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (Rbar : Finset (TeamRoute P M)) (sol : AMPFeasCheckSol P M)
    (hflow : ∀ r ∈ Rbar, ∀ k : Fin P.numSkills, sol.inflow Rbar r k = sol.outflow Rbar r k)
    (hdepL : ∀ k : Fin P.numSkills, sol.depotStay k + ∑ r ∈ Rbar, sol.depotOut k r = P.supply k)
    (hstrict : ∀ k : Fin P.numSkills, ∀ ρ ∈ Rbar, ∀ r ∈ Rbar,
      ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0)
    (k : Fin P.numSkills) (τ : ℕ) :
    (∑ r ∈ Rbar.filter (fun r ↦ r.leaveTime ≤ τ ∧ τ ≤ r.returnTime), sol.inflow Rbar r k) ≤
      P.supply k := by
  classical
  let Done := Rbar.filter (fun r ↦ r.returnTime < τ)
  let Active := Rbar.filter (fun r ↦ r.leaveTime ≤ τ ∧ τ ≤ r.returnTime)
  have hDone_sub : Done ⊆ Rbar := Finset.filter_subset _ Rbar
  have hActive_sub : Active ⊆ Rbar := Finset.filter_subset _ Rbar
  have hdisj : Disjoint Done Active := Finset.disjoint_left.mpr fun r hD hA ↦ by
    rw [Finset.mem_filter] at hD hA; omega
  have hActive_sdiff : Active ⊆ Rbar \ Done :=
    fun r hrA ↦ Finset.mem_sdiff.mpr ⟨hActive_sub hrA, Finset.disjoint_right.mp hdisj hrA⟩
  have hpred_done : ∀ φ ∈ Done, ∀ ρ ∈ predRoutes Rbar φ, ρ ∈ Done := fun φ hφ ρ hρ ↦ by
    rw [Finset.mem_filter] at hφ ⊢; rw [mem_predRoutes_iff] at hρ
    exact ⟨hρ.1, lt_of_le_of_lt (hρ.2.trans φ.leaveTime_lt_returnTime.le) hφ.2⟩
  have hpred_act : ∀ r ∈ Active, ∀ ρ ∈ predRoutes Rbar r, sol.tourFlow k ρ r ≠ 0 → ρ ∈ Done :=
    fun r hr ρ hρ hnz ↦ by
      rw [Finset.mem_filter] at hr ⊢; rw [mem_predRoutes_iff] at hρ
      refine ⟨hρ.1, lt_of_le_of_ne (hρ.2.trans hr.2.1) fun heq ↦
        hnz (hstrict k ρ hρ.1 r hr.1 (by omega))⟩
  have hDone_in_eq :
      (∑ φ ∈ Done, ∑ ρ ∈ predRoutes Rbar φ, sol.tourFlow k ρ φ) =
        ∑ φ ∈ Done, ∑ ρ ∈ Done, if ρ ∈ predRoutes Rbar φ then sol.tourFlow k ρ φ else 0 :=
    Finset.sum_congr rfl fun φ hφ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext ρ; simp only [Finset.mem_filter]; exact
        ⟨fun hρ ↦ ⟨hpred_done φ hφ ρ hρ, hρ⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
  have hDone_out_split :
      (∑ ρ ∈ Done, ∑ φ ∈ succRoutes Rbar ρ, sol.tourFlow k ρ φ) =
        (∑ ρ ∈ Done, ∑ φ ∈ Done, if φ ∈ succRoutes Rbar ρ then sol.tourFlow k ρ φ else 0) +
        ∑ ρ ∈ Done, ∑ φ ∈ Rbar \ Done,
          if φ ∈ succRoutes Rbar ρ then sol.tourFlow k ρ φ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hsplit : succRoutes Rbar ρ =
        (Done.filter (· ∈ succRoutes Rbar ρ)) ∪
          ((Rbar \ Done).filter (· ∈ succRoutes Rbar ρ)) := by
      ext φ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_cases hφD : φ ∈ Done
        · exact Or.inl ⟨hφD, h⟩
        · exact Or.inr ⟨⟨succRoutes_subset Rbar ρ h, hφD⟩, h⟩
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    have hdj : Disjoint (Done.filter (· ∈ succRoutes Rbar ρ))
        ((Rbar \ Done).filter (· ∈ succRoutes Rbar ρ)) :=
      Finset.disjoint_left.mpr fun φ h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have h1 : (∑ φ ∈ Done.filter (· ∈ succRoutes Rbar ρ), sol.tourFlow k ρ φ) =
        ∑ φ ∈ Done, if φ ∈ succRoutes Rbar ρ then sol.tourFlow k ρ φ else 0 :=
      Finset.sum_filter _ _
    have h2 : (∑ φ ∈ (Rbar \ Done).filter (· ∈ succRoutes Rbar ρ), sol.tourFlow k ρ φ) =
        ∑ φ ∈ Rbar \ Done, if φ ∈ succRoutes Rbar ρ then sol.tourFlow k ρ φ else 0 :=
      Finset.sum_filter _ _
    conv_lhs => rw [hsplit, Finset.sum_union hdj, h1, h2]
  have hDone_cancel :
      (∑ ρ ∈ Done, ∑ φ ∈ Done, if φ ∈ succRoutes Rbar ρ then sol.tourFlow k ρ φ else 0) =
        ∑ φ ∈ Done, ∑ ρ ∈ predRoutes Rbar φ, sol.tourFlow k ρ φ := by
    rw [hDone_in_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun φ hφ ↦ Finset.sum_congr rfl fun ρ hρ ↦ by
      simp only [mem_succRoutes_iff_mem_predRoutes (hDone_sub hρ) (hDone_sub hφ)]
  have hDone_bal := Finset.sum_congr rfl fun ρ hρ ↦ hflow ρ (hDone_sub hρ) k
  simp_rw [AMPFeasCheckSol.inflow_def, AMPFeasCheckSol.outflow_def, Finset.sum_add_distrib]
    at hDone_bal
  have hAct_in_le :
      (∑ r ∈ Active, ∑ ρ ∈ predRoutes Rbar r, sol.tourFlow k ρ r) ≤
        ∑ ρ ∈ Done, sol.depotOut k ρ := by
    have h1 :
        (∑ r ∈ Active, ∑ ρ ∈ predRoutes Rbar r, sol.tourFlow k ρ r) =
          ∑ r ∈ Active, ∑ ρ ∈ Done, if ρ ∈ predRoutes Rbar r then sol.tourFlow k ρ r else 0 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [← Finset.sum_filter]
        refine (Finset.sum_subset (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
          fun ρ hρ hnot ↦ ?_).symm
        simp only [Finset.mem_filter] at hnot
        by_contra hnz; exact hnot ⟨hpred_act r hr ρ hρ hnz, hρ⟩
    have h2 :
        (∑ r ∈ Active, ∑ ρ ∈ Done, if ρ ∈ predRoutes Rbar r then sol.tourFlow k ρ r else 0) =
          ∑ ρ ∈ Done, ∑ r ∈ Active, if r ∈ succRoutes Rbar ρ then sol.tourFlow k ρ r else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ hρ ↦ Finset.sum_congr rfl fun r hr ↦ by
        simp only [mem_succRoutes_iff_mem_predRoutes (hDone_sub hρ) (hActive_sub hr)]
    have h3 :
        (∑ ρ ∈ Done, ∑ r ∈ Active, if r ∈ succRoutes Rbar ρ then sol.tourFlow k ρ r else 0) ≤
          ∑ ρ ∈ Done, ∑ φ ∈ Rbar \ Done,
            if φ ∈ succRoutes Rbar ρ then sol.tourFlow k ρ φ else 0 :=
      Finset.sum_le_sum fun ρ _ ↦ Finset.sum_le_sum_of_subset hActive_sdiff
    omega
  have hsum_act : (∑ r ∈ Active, sol.inflow Rbar r k) =
      (∑ r ∈ Active, sol.depotOut k r) +
        ∑ r ∈ Active, ∑ ρ ∈ predRoutes Rbar r, sol.tourFlow k ρ r := by
    simp_rw [AMPFeasCheckSol.inflow_def]; exact Finset.sum_add_distrib
  have hdep_sub :
      (∑ r ∈ Active, sol.depotOut k r) + ∑ ρ ∈ Done, sol.depotOut k ρ ≤ P.supply k := by
    rw [← Finset.sum_union hdisj.symm]
    exact (Finset.sum_le_sum_of_subset (Finset.union_subset hActive_sub hDone_sub)).trans
      (by have := hdepL k; omega)
  change (∑ r ∈ Active, sol.inflow Rbar r k) ≤ P.supply k
  omega

/-- Converse connecting Appendix C to Section 4.2: if a covering selection
`Rbar : Finset (TeamRoute P M)` admits a zero-slack `AMPFeasCheckSol` with no zero-gap tour
transfers (`ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0`, needed because
`disaggWorkforceUsage` counts closed intervals `[tl, tr]`), trimming excess workers from bottom
skill levels yields a binary feasible DMP solution in bijection with `Rbar`. -/
theorem exists_binaryDMP_of_ampFeasCheck_zero (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (Rbar : Finset (TeamRoute P M))
    (hcov : ∀ i : Fin P.numTasks, ∃ tr ∈ Rbar, i ∈ tr.route.taskSet)
    (sol : AMPFeasCheckSol P M) (hfeas : IsFeasibleAMPFeasCheck P M Rbar sol)
    (hzero : ampFeasCheckObj P M Rbar sol = 0)
    (hstrict : ∀ k : Fin P.numSkills, ∀ ρ ∈ Rbar, ∀ r ∈ Rbar,
      ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0) :
    ∃ lam : DisaggTeamRoute P M →₀ ℕ,
      IsFeasibleDMP P M lam ∧
      (∀ dtr : DisaggTeamRoute P M, lam dtr ≤ 1) ∧
      (∀ dtr ∈ lam.support, dtr.teamRoute ∈ Rbar) ∧
      (∀ tr ∈ Rbar, ∃! dtr ∈ lam.support, dtr.teamRoute = tr) := by
  classical
  have hslack := (ampFeasCheckObj_eq_zero_iff P M Rbar sol).mp hzero
  let mkDtr : ∀ tr : TeamRoute P M, tr ∈ Rbar → DisaggTeamRoute P M := fun tr htr ↦
    { teamRoute := tr
      skillComp := trimSkillComp (P.req tr.profile) (fun k ↦ sol.inflow Rbar tr k)
      isAssignable := isAssignableSkillComp_trimSkillComp (P.req_antitone tr.profile) fun k ↦ by
        have hreq := ((isFeasibleAMPFeasCheck_def P M Rbar sol).mp hfeas).1 tr htr k
        rwa [hslack tr htr k, add_zero] at hreq }
  let RbarD : Finset (DisaggTeamRoute P M) := Rbar.attach.image (fun p ↦ mkDtr p.1 p.2)
  let lam : DisaggTeamRoute P M →₀ ℕ :=
    Finsupp.onFinset RbarD (fun dtr ↦ if dtr ∈ RbarD then 1 else 0)
      (fun dtr hdtr ↦ by by_contra hnot; simp [hnot] at hdtr)
  have hlam_apply : ∀ dtr, lam dtr = if dtr ∈ RbarD then 1 else 0 :=
    fun dtr ↦ Finsupp.onFinset_apply
  have hsupp : lam.support = RbarD := by
    ext dtr; simp only [Finsupp.mem_support_iff, hlam_apply]; split_ifs <;> simp_all
  have hinj : ∀ p₁ p₂ : {tr // tr ∈ Rbar}, mkDtr p₁.1 p₁.2 = mkDtr p₂.1 p₂.2 → p₁ = p₂ :=
    fun _ _ heq ↦ Subtype.ext (congrArg DisaggTeamRoute.teamRoute heq)
  have hfeasDMP : IsFeasibleDMP P M lam := by
    rw [isFeasibleDMP_def]
    refine ⟨fun i ↦ ?_, fun k τ _ ↦ ?_⟩
    · obtain ⟨tr, htr, hi⟩ := hcov i
      let dtr := mkDtr tr htr
      have hdtr_mem : dtr ∈ lam.support := by
        rw [hsupp]; exact Finset.mem_image.mpr ⟨⟨tr, htr⟩, Finset.mem_attach Rbar _, rfl⟩
      have hterm : (if i ∈ dtr.teamRoute.route.taskSet then lam dtr else 0) = 1 := by
        have h1 : lam dtr = 1 := by simp [hlam_apply, hsupp.symm ▸ hdtr_mem]
        simp [dtr, mkDtr, hi, h1]
      rw [Finsupp.sum]
      exact hterm ▸ Finset.single_le_sum
        (f := fun d ↦ if i ∈ d.teamRoute.route.taskSet then lam d else 0)
        (fun _ _ ↦ Nat.zero_le _) hdtr_mem
    · have hsum_eq :
          (lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v) =
            ∑ p ∈ Rbar.attach, disaggWorkforceUsage P M (mkDtr p.1 p.2) k τ := by
        rw [Finsupp.sum, hsupp]
        have h1 : (∑ dtr ∈ RbarD, disaggWorkforceUsage P M dtr k τ * lam dtr) =
            ∑ dtr ∈ RbarD, disaggWorkforceUsage P M dtr k τ :=
          Finset.sum_congr rfl fun dtr hdtr ↦ by
            rw [hlam_apply, ite_eq_left hdtr, mul_one]
        rw [h1, Finset.sum_image fun p₁ _ p₂ _ heq ↦ hinj p₁ p₂ heq]
      have hle_in :
          (∑ p ∈ Rbar.attach, disaggWorkforceUsage P M (mkDtr p.1 p.2) k τ) ≤
            ∑ tr ∈ Rbar.filter (fun r ↦ r.leaveTime ≤ τ ∧ τ ≤ r.returnTime),
              sol.inflow Rbar tr k := by
        have hpt : ∀ p : {tr // tr ∈ Rbar},
            disaggWorkforceUsage P M (mkDtr p.1 p.2) k τ ≤
              if p.1.leaveTime ≤ τ ∧ τ ≤ p.1.returnTime then sol.inflow Rbar p.1 k else 0 :=
          fun p ↦ by
            by_cases hm : p.1.leaveTime ≤ τ ∧ τ ≤ p.1.returnTime
            · rw [disaggWorkforceUsage_of_mem P M hm.1 hm.2 k, ite_eq_left hm]
              exact trimSkillComp_le _ _ k
            · rw [disaggWorkforceUsage_of_not_mem P M hm k, ite_eq_right hm]
        refine (Finset.sum_le_sum fun p _ ↦ hpt p).trans_eq ?_
        rw [Finset.sum_attach (f := fun tr ↦
          if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then sol.inflow Rbar tr k else 0),
          ← Finset.sum_filter]
      exact hsum_eq.trans_le (hle_in.trans (sum_active_inflow_le_supply P M Rbar sol
        ((isFeasibleAMPFeasCheck_def P M Rbar sol).mp hfeas).2.1
        ((isFeasibleAMPFeasCheck_def P M Rbar sol).mp hfeas).2.2.1 hstrict k τ))
  refine ⟨lam, hfeasDMP, fun dtr ↦ by rw [hlam_apply]; split_ifs <;> omega, fun dtr hdtr ↦ ?_,
    fun tr htr ↦ ⟨mkDtr tr htr, ⟨?_, rfl⟩, fun dtr ⟨hdtr, htr_eq⟩ ↦ ?_⟩⟩
  · rw [hsupp, Finset.mem_image] at hdtr; obtain ⟨⟨tr, htr⟩, _, rfl⟩ := hdtr; exact htr
  · rw [hsupp]; exact Finset.mem_image.mpr ⟨⟨tr, htr⟩, Finset.mem_attach Rbar _, rfl⟩
  · rw [hsupp, Finset.mem_image] at hdtr; obtain ⟨⟨tr', htr'⟩, _, rfl⟩ := hdtr
    have hteq : tr' = tr := htr_eq; subst hteq; rfl

/-- Corollary of `exists_binaryDMP_of_ampFeasCheck_zero` for a binary feasible AMP solution
`lamAMP`, preserving the objective value `dmpObj P M lamDMP = ampObj P M lamAMP`. -/
theorem exists_binaryDMP_of_isFeasibleAMP_feasCheck_zero (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (lamAMP : TeamRoute P M →₀ ℕ)
    (hamp : IsFeasibleAMP P M lamAMP) (hbin : ∀ tr : TeamRoute P M, lamAMP tr ≤ 1)
    (sol : AMPFeasCheckSol P M) (hfeas : IsFeasibleAMPFeasCheck P M lamAMP.support sol)
    (hzero : ampFeasCheckObj P M lamAMP.support sol = 0)
    (hstrict : ∀ k : Fin P.numSkills, ∀ ρ ∈ lamAMP.support, ∀ r ∈ lamAMP.support,
      ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0) :
    ∃ lamDMP : DisaggTeamRoute P M →₀ ℕ,
      IsFeasibleDMP P M lamDMP ∧
      (∀ dtr : DisaggTeamRoute P M, lamDMP dtr ≤ 1) ∧
      dmpObj P M lamDMP = ampObj P M lamAMP := by
  classical
  have hcov : ∀ i : Fin P.numTasks, ∃ tr ∈ lamAMP.support, i ∈ tr.route.taskSet := fun i ↦ by
    have hi := ((isFeasibleAMP_def P M lamAMP).mp hamp).1 i
    by_contra hnot; push Not at hnot
    have h0 : (lamAMP.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 0 := by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun tr htr ↦ ite_eq_right (hnot tr htr)
    omega
  obtain ⟨lamDMP, hfeasDMP, hbinDMP, hsub, huniq⟩ :=
    exists_binaryDMP_of_ampFeasCheck_zero P M lamAMP.support hcov sol hfeas hzero hstrict
  refine ⟨lamDMP, hfeasDMP, hbinDMP, ?_⟩
  have hone : ∀ {α : Type} (f : α →₀ ℕ), (∀ a, f a ≤ 1) → ∀ a ∈ f.support, f a = 1 :=
    fun f hb a ha ↦ by
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      have := hb a; omega
  have hsumD :
      (∑ dtr ∈ lamDMP.support,
        expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile
          dtr.teamRoute.leaveTime * (lamDMP dtr : ℝ)) =
      ∑ dtr ∈ lamDMP.support,
        expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile
          dtr.teamRoute.leaveTime :=
    Finset.sum_congr rfl fun dtr hdtr ↦ by
      rw [hone lamDMP hbinDMP dtr hdtr, Nat.cast_one, mul_one]
  have hsumA :
      (∑ tr ∈ lamAMP.support,
        expectedRouteCost P M tr.route tr.profile tr.leaveTime * (lamAMP tr : ℝ)) =
      ∑ tr ∈ lamAMP.support, expectedRouteCost P M tr.route tr.profile tr.leaveTime :=
    Finset.sum_congr rfl fun tr htr ↦ by
      rw [hone lamAMP hbin tr htr, Nat.cast_one, mul_one]
  rw [dmpObj_def, ampObj_def, Finsupp.sum, Finsupp.sum, hsumD, hsumA]
  refine Finset.sum_bij (fun dtr _ ↦ dtr.teamRoute) hsub ?_ ?_ (fun _ _ ↦ rfl)
  · intro d₁ hd₁ d₂ hd₂ heq
    obtain ⟨d₀, _, h₀⟩ := huniq d₁.teamRoute (hsub d₁ hd₁)
    exact (h₀ d₁ ⟨hd₁, rfl⟩).trans (h₀ d₂ ⟨hd₂, heq.symm⟩).symm
  · intro tr htr; obtain ⟨dtr, ⟨hdtr, rfl⟩, _⟩ := huniq tr htr; exact ⟨dtr, hdtr, rfl⟩

end AMPConverse

end Papers.arxiv_2405_20912
