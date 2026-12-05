module

/- Source paper attribution (adapted work):
   Title: GO Competition Challenge 3: Problem, Solvers, and Solution Analysis
   Authors: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, HyungSeon Oh
   Source: https://arxiv.org/abs/2411.12033 (arXiv:2411.12033, 2024-11-18)
   Copyright (c) 2024 the authors, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (CC BY 4.0 Section 5).
   This Lean 4 module is an AI-generated adapted formalization derived from the source paper.
   No endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_2411_12033.PowerBalance

/-!
# Post-Contingency DC Security Constraints, Connectivity, and Angle-Shift Uniqueness

Formalization of the post-contingency DC real-power flow equations, uniform slack balance,
active network connectivity predicates, post-contingency angle-shift invariance, weighted-graph
Laplacian reduction, existence and uniqueness up to global shift under uniform-sign AC
connectivity, and concrete counterexamples to literal connectivity uniqueness for
`arXiv:2411.12033`.

## Main declarations

- **Post-contingency feasibility and connectivity predicates**:
  `Papers.arxiv_2411_12033.IsPostContingencyFeasible`,
  `Papers.arxiv_2411_12033.IsConnectedFeasible`,
  `Papers.arxiv_2411_12033.IsACUniformCtgConnected`, `_def` / `_iff` characterizations, and
  base-case gauge-shift invariance (`isPostContingencyFeasible_shiftBaseAngles`,
  `isConnectedFeasible_shiftBaseAngles`, `isACUniformCtgConnected_shiftBaseAngles`).
- **Post-contingency angle shift and global slack conservation**:
  `Papers.arxiv_2411_12033.shiftCtgAngles`, projection lemmas `shiftCtgAngles_*`,
  `isPostContingencyFeasible_shiftCtgAngles`, `isConnectedFeasible_shiftCtgAngles`,
  `isACUniformCtgConnected_shiftCtgAngles`,
  `Papers.arxiv_2411_12033.sum_postContingency_rhs_eq_pSlack`.
- **Weighted-graph Laplacian reduction and Section 5.9 solvability**:
  `Papers.arxiv_2411_12033.phaseTerm`, `Papers.arxiv_2411_12033.sum_phaseTerm_eq_zero`,
  `Papers.arxiv_2411_12033.acCtgBalance_eq_neg_smul_graphLaplacian_add_phaseTerm`,
  `Papers.arxiv_2411_12033.existsUniqueShift_postContingencyDC`.
- **Counterexamples to literal post-contingency connectivity uniqueness**:
  `Papers.arxiv_2411_12033.exists_ctgConnected_dcBridge_nonunique_angles`,
  `Papers.arxiv_2411_12033.exists_ctgConnected_zeroSusceptance_nonunique_angles`,
  `Papers.arxiv_2411_12033.exists_ctgConnected_cancelingParallel_nonunique_angles`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12033`):
- Section "Security constraints" (lines 562–586): `IsPostContingencyFeasible`,
  `sum_postContingency_rhs_eq_pSlack`, and `acCtgBalance_eq_neg_smul_graphLaplacian_add_phaseTerm`.
- Section "Connectivity constraints" (lines 588–590): `IsConnectedFeasible`,
  `IsACUniformCtgConnected`, `shiftCtgAngles`, and `existsUniqueShift_postContingencyDC`.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Post-Contingency DC Flow and Connectivity Predicates -/

section ConnectivityPredicates

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}

/-- Literal base-case and post-contingency active branch connectivity requirement across all
time intervals and contingencies. -/
def IsConnectedFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ t : Fin nTime, (baseActiveGraph G d.u t).Connected) ∧
    ∀ t : Fin nTime, ∀ k : Contingency, (ctgActiveGraph G d.u t k).Connected

/-- Definitional unfolding of `IsConnectedFeasible`. -/
lemma isConnectedFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsConnectedFeasible G d =
      ((∀ t : Fin nTime, (baseActiveGraph G d.u t).Connected) ∧
        ∀ t : Fin nTime, ∀ k : Contingency, (ctgActiveGraph G d.u t k).Connected) := rfl

/-- Characterization of `IsConnectedFeasible`. -/
@[simp, grind =]
theorem isConnectedFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsConnectedFeasible G d ↔
      (∀ t : Fin nTime, (baseActiveGraph G d.u t).Connected) ∧
        ∀ t : Fin nTime, ∀ k : Contingency, (ctgActiveGraph G d.u t k).Connected := Iff.rfl

/-- `IsConnectedFeasible` is invariant under base-case voltage-angle gauge shifts. -/
theorem isConnectedFeasible_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ) :
    IsConnectedFeasible G (shiftBaseAngles d α) ↔ IsConnectedFeasible G d := by
  simp only [isConnectedFeasible_iff, shiftBaseAngles_u]

end ConnectivityPredicates

section ACUniformPredicate

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Repaired post-contingency connectivity predicate requiring connectedness of the
nonzero-susceptance closed AC subnetwork `ctgActiveACGraph` together with a uniform sign
`sgn ∈ {1, -1}` making `sgn * (-G.bSeries j) ≥ 0` on all closed in-service AC branches. -/
def IsACUniformCtgConnected
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  ∀ t : Fin nTime, ∀ k : Contingency,
    (ctgActiveACGraph G d.u t k).Connected ∧
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ j ∈ G.acDevs ∩ G.inServiceDevs k, d.u j t = 1 → 0 ≤ sgn * (-G.bSeries j)

/-- Definitional unfolding of `IsACUniformCtgConnected`. -/
lemma isACUniformCtgConnected_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsACUniformCtgConnected G d =
      (∀ t : Fin nTime, ∀ k : Contingency,
        (ctgActiveACGraph G d.u t k).Connected ∧
          ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
            ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
              d.u j t = 1 → 0 ≤ sgn * (-G.bSeries j)) := rfl

/-- Characterization of `IsACUniformCtgConnected`. -/
@[simp, grind =]
theorem isACUniformCtgConnected_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsACUniformCtgConnected G d ↔
      ∀ t : Fin nTime, ∀ k : Contingency,
        (ctgActiveACGraph G d.u t k).Connected ∧
          ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
            ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
              d.u j t = 1 → 0 ≤ sgn * (-G.bSeries j) := Iff.rfl

/-- `IsACUniformCtgConnected` is invariant under base-case voltage-angle gauge shifts. -/
theorem isACUniformCtgConnected_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ) :
    IsACUniformCtgConnected G (shiftBaseAngles d α) ↔ IsACUniformCtgConnected G d := by
  simp only [isACUniformCtgConnected_iff, shiftBaseAngles_u]

end ACUniformPredicate

section PostContingencyFeasible

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

/-- Post-contingency lossless DC flow equations, system real-power slack mismatch definition, and
nodal post-contingency real-power balance equations. -/
def IsPostContingencyFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ t : Fin nTime, ∀ k : Contingency, ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
    d.pCtg j t k =
      -(d.u j t : ℝ) * G.bSeries j *
        (d.thetaCtg (G.fromBus j) t k - d.thetaCtg (G.toBus j) t k - d.phi j t)) ∧
    (∀ t : Fin nTime,
      d.pSlack t =
        (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) -
          (∑ j ∈ G.shDevs, d.pDev j t)) ∧
    (∀ i : Bus, ∀ t : Fin nTime, ∀ k : Contingency,
      (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pCtg j t k) -
        (∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pCtg j t k) +
        G.slackFactor i * d.pSlack t =
        (∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t) -
          (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t) -
          (∑ j ∈ G.dcDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pFr j t) -
          (∑ j ∈ G.dcDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pTo j t))

/-- Definitional unfolding of `IsPostContingencyFeasible`. -/
lemma isPostContingencyFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsPostContingencyFeasible G d =
      ((∀ t : Fin nTime, ∀ k : Contingency, ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
        d.pCtg j t k =
          -(d.u j t : ℝ) * G.bSeries j *
            (d.thetaCtg (G.fromBus j) t k - d.thetaCtg (G.toBus j) t k - d.phi j t)) ∧
        (∀ t : Fin nTime,
          d.pSlack t =
            (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) -
              (∑ j ∈ G.shDevs, d.pDev j t)) ∧
        (∀ i : Bus, ∀ t : Fin nTime, ∀ k : Contingency,
          (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pCtg j t k) -
            (∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pCtg j t k) +
            G.slackFactor i * d.pSlack t =
            (∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t) -
              (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t) -
              (∑ j ∈ G.dcDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pFr j t) -
              (∑ j ∈ G.dcDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pTo j t))) := rfl

/-- Characterization of `IsPostContingencyFeasible`. -/
@[simp, grind =]
theorem isPostContingencyFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsPostContingencyFeasible G d ↔
      (∀ t : Fin nTime, ∀ k : Contingency, ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
        d.pCtg j t k =
          -(d.u j t : ℝ) * G.bSeries j *
            (d.thetaCtg (G.fromBus j) t k - d.thetaCtg (G.toBus j) t k - d.phi j t)) ∧
        (∀ t : Fin nTime,
          d.pSlack t =
            (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) -
              (∑ j ∈ G.shDevs, d.pDev j t)) ∧
        (∀ i : Bus, ∀ t : Fin nTime, ∀ k : Contingency,
          (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pCtg j t k) -
            (∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pCtg j t k) +
            G.slackFactor i * d.pSlack t =
            (∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t) -
              (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t) -
              (∑ j ∈ G.dcDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pFr j t) -
              (∑ j ∈ G.dcDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pTo j t)) := Iff.rfl

/-- `IsPostContingencyFeasible` is invariant under base-case voltage-angle gauge shifts. -/
theorem isPostContingencyFeasible_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ) :
    IsPostContingencyFeasible G (shiftBaseAngles d α) ↔ IsPostContingencyFeasible G d := by
  simp only [isPostContingencyFeasible_iff, shiftBaseAngles_pCtg, shiftBaseAngles_u,
    shiftBaseAngles_thetaCtg, shiftBaseAngles_phi, shiftBaseAngles_pSlack, shiftBaseAngles_pDev,
    shiftBaseAngles_pFr, shiftBaseAngles_pTo]

end PostContingencyFeasible

/-! ### Post-Contingency Angle Shift Invariance and Global Slack Conservation -/

section CtgAngleShift

section DefProj

variable {Bus Device Contingency Zone : Type*} {nTime : ℕ}

/-- Global post-contingency voltage-angle shift adding `β t k` to `d.thetaCtg i t k` across
all buses `i` at interval `t` and contingency `k`, leaving all other decision fields fixed. -/
def shiftCtgAngles
    (d : GridDecision Bus Device Contingency Zone nTime)
    (β : Fin nTime → Contingency → ℝ) :
    GridDecision Bus Device Contingency Zone nTime :=
  { d with thetaCtg := fun i t k ↦ d.thetaCtg i t k + β t k }

/-- Definitional unfolding of `shiftCtgAngles`. -/
lemma shiftCtgAngles_def
    (d : GridDecision Bus Device Contingency Zone nTime)
    (β : Fin nTime → Contingency → ℝ) :
    shiftCtgAngles d β = { d with thetaCtg := fun i t k ↦ d.thetaCtg i t k + β t k } := rfl

section SimpProjections

variable (d : GridDecision Bus Device Contingency Zone nTime)
variable (β : Fin nTime → Contingency → ℝ)

/-- Voltage magnitudes are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_v : (shiftCtgAngles d β).v = d.v := rfl
/-- Base-case voltage angles are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_θ : (shiftCtgAngles d β).θ = d.θ := rfl
/-- Complex bus voltages are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_w : (shiftCtgAngles d β).w = d.w := rfl
/-- Bus real imbalances are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pBus : (shiftCtgAngles d β).pBus = d.pBus := rfl
/-- Bus reactive imbalances are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_qBus : (shiftCtgAngles d β).qBus = d.qBus := rfl
/-- Bus complex imbalances are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_sBus : (shiftCtgAngles d β).sBus = d.sBus := rfl
/-- Device real powers are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pDev : (shiftCtgAngles d β).pDev = d.pDev := rfl
/-- Device reactive powers are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_qDev : (shiftCtgAngles d β).qDev = d.qDev := rfl
/-- Device complex powers are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_sDev : (shiftCtgAngles d β).sDev = d.sDev := rfl
/-- Branch from-end real flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pFr : (shiftCtgAngles d β).pFr = d.pFr := rfl
/-- Branch from-end reactive flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_qFr : (shiftCtgAngles d β).qFr = d.qFr := rfl
/-- Branch to-end real flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pTo : (shiftCtgAngles d β).pTo = d.pTo := rfl
/-- Branch to-end reactive flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_qTo : (shiftCtgAngles d β).qTo = d.qTo := rfl
/-- Branch from-end complex flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_sFr : (shiftCtgAngles d β).sFr = d.sFr := rfl
/-- Branch to-end complex flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_sTo : (shiftCtgAngles d β).sTo = d.sTo := rfl
/-- AC branch winding ratios are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_tau : (shiftCtgAngles d β).tau = d.tau := rfl
/-- AC branch phase shifts are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_phi : (shiftCtgAngles d β).phi = d.phi := rfl
/-- AC branch complex winding ratios are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_nu : (shiftCtgAngles d β).nu = d.nu := rfl
/-- Discrete device settings are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_u : (shiftCtgAngles d β).u = d.u := rfl
/-- Startup indicators are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_uSu : (shiftCtgAngles d β).uSu = d.uSu := rfl
/-- Shutdown indicators are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_uSd : (shiftCtgAngles d β).uSd = d.uSd := rfl
/-- Reserve provisions are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pRsv : (shiftCtgAngles d β).pRsv = d.pRsv := rfl
/-- Zonal reserve requirements are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pRsvReq : (shiftCtgAngles d β).pRsvReq = d.pRsvReq := rfl
/-- Zonal reserve shortages are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pRsvShort : (shiftCtgAngles d β).pRsvShort = d.pRsvShort := rfl
/-- Post-contingency angles shift additively by `β t k` under `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_thetaCtg (i : Bus) (t : Fin nTime) (k : Contingency) :
    (shiftCtgAngles d β).thetaCtg i t k = d.thetaCtg i t k + β t k := rfl
/-- Post-contingency flows are unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pCtg : (shiftCtgAngles d β).pCtg = d.pCtg := rfl
/-- Post-contingency system slack is unchanged by `shiftCtgAngles`. -/
@[simp] theorem shiftCtgAngles_pSlack : (shiftCtgAngles d β).pSlack = d.pSlack := rfl

end SimpProjections

end DefProj

section Invariance

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}

/-- `IsConnectedFeasible` is invariant under post-contingency voltage-angle shifts. -/
theorem isConnectedFeasible_shiftCtgAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (β : Fin nTime → Contingency → ℝ) :
    IsConnectedFeasible G (shiftCtgAngles d β) ↔ IsConnectedFeasible G d := by
  simp only [isConnectedFeasible_iff, shiftCtgAngles_u]

variable [Fintype Device] [DecidableEq Device]

/-- `IsACUniformCtgConnected` is invariant under post-contingency voltage-angle shifts. -/
theorem isACUniformCtgConnected_shiftCtgAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (β : Fin nTime → Contingency → ℝ) :
    IsACUniformCtgConnected G (shiftCtgAngles d β) ↔ IsACUniformCtgConnected G d := by
  simp only [isACUniformCtgConnected_iff, shiftCtgAngles_u]

variable [DecidableEq Bus]

/-- Post-contingency DC feasibility is preserved by global contingency-angle shifts `β t k`. -/
theorem isPostContingencyFeasible_shiftCtgAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hfeas : IsPostContingencyFeasible G d) (β : Fin nTime → Contingency → ℝ) :
    IsPostContingencyFeasible G (shiftCtgAngles d β) := by
  rw [isPostContingencyFeasible_iff] at hfeas ⊢
  refine ⟨fun t k j hj ↦ ?_, ?_, ?_⟩
  · simp only [shiftCtgAngles_pCtg, shiftCtgAngles_u, shiftCtgAngles_thetaCtg, shiftCtgAngles_phi]
    rw [hfeas.1 t k j hj]
    ring
  · simpa only [shiftCtgAngles_pSlack, shiftCtgAngles_pDev] using hfeas.2.1
  · simpa only [shiftCtgAngles_pCtg, shiftCtgAngles_pSlack, shiftCtgAngles_pDev,
      shiftCtgAngles_pFr, shiftCtgAngles_pTo] using hfeas.2.2

end Invariance

end CtgAngleShift

section SlackConservation

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Bus] [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

/-- Summing the right-hand side of the post-contingency nodal power balance equation over all
buses yields `d.pSlack t` whenever DC branches are lossless and `d.pSlack t` satisfies the
system-wide real-power mismatch definition. -/
theorem sum_postContingency_rhs_eq_pSlack
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (t : Fin nTime) (k : Contingency)
    (hpSlack : d.pSlack t =
      (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) -
        (∑ j ∈ G.shDevs, d.pDev j t))
    (hdc : ∀ j ∈ G.dcDevs, d.pFr j t + d.pTo j t = 0) :
    ∑ i : Bus,
      ((∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t) -
        (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t) -
        (∑ j ∈ G.dcDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pFr j t) -
        (∑ j ∈ G.dcDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pTo j t)) =
      d.pSlack t := by
  simp only [Finset.sum_sub_distrib]
  have hpr_inter : G.prDevs ∩ G.nonBranchDevs = G.prDevs := by
    ext j
    simp only [Finset.mem_inter, mem_prDevs, mem_nonBranchDevs]
    tauto
  have hcssh_inter : (G.csDevs ∪ G.shDevs) ∩ G.nonBranchDevs = G.csDevs ∪ G.shDevs := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_union, mem_csDevs, mem_shDevs, mem_nonBranchDevs]
    tauto
  have hdc_fr_set : ∀ i : Bus,
      G.dcDevs ∩ G.fromBranches i ∩ G.inServiceDevs k =
        (G.dcDevs ∩ G.inServiceDevs k) ∩ G.fromBranches i := fun i ↦
    Finset.inter_right_comm G.dcDevs (G.fromBranches i) (G.inServiceDevs k)
  have hdc_to_set : ∀ i : Bus,
      G.dcDevs ∩ G.toBranches i ∩ G.inServiceDevs k =
        (G.dcDevs ∩ G.inServiceDevs k) ∩ G.toBranches i := fun i ↦
    Finset.inter_right_comm G.dcDevs (G.toBranches i) (G.inServiceDevs k)
  have hdc_inter : (G.dcDevs ∩ G.inServiceDevs k) ∩ G.branchDevs =
      G.dcDevs ∩ G.inServiceDevs k := by
    ext j
    simp only [Finset.mem_inter, mem_dcDevs, mem_inServiceDevs, mem_branchDevs]
    tauto
  simp_rw [hdc_fr_set, hdc_to_set]
  rw [sum_busDevs_inter_eq_sum_nonBranch G G.prDevs (fun j ↦ d.pDev j t),
    sum_busDevs_inter_eq_sum_nonBranch G (G.csDevs ∪ G.shDevs) (fun j ↦ d.pDev j t),
    sum_fromBranches_inter_eq_sum_branch G (G.dcDevs ∩ G.inServiceDevs k) (fun j ↦ d.pFr j t),
    sum_toBranches_inter_eq_sum_branch G (G.dcDevs ∩ G.inServiceDevs k) (fun j ↦ d.pTo j t),
    hpr_inter, hcssh_inter, hdc_inter, Finset.sum_union (disjoint_csDevs_shDevs G)]
  have hdc_zero :
      (∑ j ∈ G.dcDevs ∩ G.inServiceDevs k, d.pFr j t) +
        (∑ j ∈ G.dcDevs ∩ G.inServiceDevs k, d.pTo j t) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j hj ↦ hdc j (Finset.mem_inter.mp hj).1
  linarith

end SlackConservation

/-! ### Weighted-Graph Laplacian Reduction and Post-Contingency Solvability -/

section LaplacianReduction

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

/-- Net post-contingency AC phase-shifter injection term at bus `i` in interval `t` under
contingency `k`. -/
def phaseTerm
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime)
    (t : Fin nTime) (k : Contingency) (i : Bus) : ℝ :=
  (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k,
      (d.u j t : ℝ) * G.bSeries j * d.phi j t) -
    ∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k,
      (d.u j t : ℝ) * G.bSeries j * d.phi j t

/-- Definitional unfolding of `phaseTerm`. -/
lemma phaseTerm_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime)
    (t : Fin nTime) (k : Contingency) (i : Bus) :
    phaseTerm G d t k i =
      (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k,
          (d.u j t : ℝ) * G.bSeries j * d.phi j t) -
        ∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k,
          (d.u j t : ℝ) * G.bSeries j * d.phi j t := rfl

/-- Total phase-shifter injection across all buses sums to zero. -/
theorem sum_phaseTerm_eq_zero [Fintype Bus]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime)
    (t : Fin nTime) (k : Contingency) :
    ∑ i : Bus, phaseTerm G d t k i = 0 := by
  simp only [phaseTerm_def, Finset.sum_sub_distrib]
  have hfr_set : ∀ i : Bus,
      G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k =
        (G.acDevs ∩ G.inServiceDevs k) ∩ G.fromBranches i := fun i ↦
    Finset.inter_right_comm G.acDevs (G.fromBranches i) (G.inServiceDevs k)
  have hto_set : ∀ i : Bus,
      G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k =
        (G.acDevs ∩ G.inServiceDevs k) ∩ G.toBranches i := fun i ↦
    Finset.inter_right_comm G.acDevs (G.toBranches i) (G.inServiceDevs k)
  simp_rw [hfr_set, hto_set]
  rw [sum_fromBranches_inter_eq_sum_branch G (G.acDevs ∩ G.inServiceDevs k)
      (fun j ↦ (d.u j t : ℝ) * G.bSeries j * d.phi j t),
    sum_toBranches_inter_eq_sum_branch G (G.acDevs ∩ G.inServiceDevs k)
      (fun j ↦ (d.u j t : ℝ) * G.bSeries j * d.phi j t),
    sub_self]

private lemma ac_inter_from_eq_filter
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (k : Contingency) (i : Bus) :
    G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k =
      (G.acDevs ∩ G.inServiceDevs k).filter fun j ↦ G.fromBus j = i := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_filter, mem_acDevs, mem_fromBranches, mem_inServiceDevs]
  tauto

private lemma ac_inter_to_eq_filter
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (k : Contingency) (i : Bus) :
    G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k =
      (G.acDevs ∩ G.inServiceDevs k).filter fun j ↦ G.toBus j = i := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_filter, mem_acDevs, mem_toBranches, mem_inServiceDevs]
  tauto

/-- Algebraic reduction of post-contingency nodal AC branch flow balance to the weighted-graph
Laplacian `WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)` plus `phaseTerm`. -/
theorem acCtgBalance_eq_neg_smul_graphLaplacian_add_phaseTerm [Fintype Bus]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime)
    (t : Fin nTime) (k : Contingency) (i : Bus)
    (sgn : ℝ) (θ : Bus → ℝ) (pFlow : Device → ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hu : ∀ j ∈ G.acDevs, d.u j t = 0 ∨ d.u j t = 1)
    (hp : ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
      pFlow j = -(d.u j t : ℝ) * G.bSeries j *
        (θ (G.fromBus j) - θ (G.toBus j) - d.phi j t)) :
    (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, pFlow j) -
      (∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k, pFlow j) =
      -sgn * WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn) θ i +
        phaseTerm G d t k i := by
  let S : Finset Device := G.acDevs ∩ G.inServiceDevs k
  have hfr_rew :
      ∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, pFlow j =
        (∑ j ∈ S.filter (fun j ↦ G.fromBus j = i),
          (d.u j t : ℝ) * G.bSeries j * (θ (G.toBus j) - θ i)) +
          ∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k,
            (d.u j t : ℝ) * G.bSeries j * d.phi j t := by
    rw [ac_inter_from_eq_filter]
    nth_rw 2 [← ac_inter_from_eq_filter]
    rw [ac_inter_from_eq_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter] at hj
    rw [hp j hj.1, hj.2]
    ring
  have hto_rew :
      ∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k, pFlow j =
        -(∑ j ∈ S.filter (fun j ↦ G.toBus j = i),
          (d.u j t : ℝ) * G.bSeries j * (θ (G.fromBus j) - θ i)) +
          ∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k,
            (d.u j t : ℝ) * G.bSeries j * d.phi j t := by
    rw [ac_inter_to_eq_filter]
    nth_rw 2 [← ac_inter_to_eq_filter]
    rw [ac_inter_to_eq_filter, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter] at hj
    rw [hp j hj.1, hj.2]
    ring
  rw [hfr_rew, hto_rew, phaseTerm_def]
  have hsplit :
      (∑ j ∈ S.filter (fun j ↦ G.fromBus j = i),
          (d.u j t : ℝ) * G.bSeries j * (θ (G.toBus j) - θ i)) +
        ∑ j ∈ S.filter (fun j ↦ G.toBus j = i),
          (d.u j t : ℝ) * G.bSeries j * (θ (G.fromBus j) - θ i) =
        -sgn * WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn) θ i := by
    let Ffr : Finset Device :=
      S.filter fun j ↦ G.fromBus j = i ∧ d.u j t = 1 ∧ G.toBus j ≠ i
    let Fto : Finset Device :=
      S.filter fun j ↦ G.toBus j = i ∧ d.u j t = 1 ∧ G.fromBus j ≠ i
    have hFfr :
        ∑ j ∈ S.filter (fun j ↦ G.fromBus j = i),
            (d.u j t : ℝ) * G.bSeries j * (θ (G.toBus j) - θ i) =
          ∑ j ∈ Ffr, G.bSeries j * (θ (G.toBus j) - θ i) := by
      simp only [Ffr, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ac : j ∈ G.acDevs := (Finset.mem_inter.mp hj).1
      rcases hu j hj_ac with hu0 | hu1
      · simp [hu0]
      · by_cases hfr : G.fromBus j = i <;> by_cases hto : G.toBus j = i <;>
          simp [hu1, hfr, hto]
    have hFto :
        ∑ j ∈ S.filter (fun j ↦ G.toBus j = i),
            (d.u j t : ℝ) * G.bSeries j * (θ (G.fromBus j) - θ i) =
          ∑ j ∈ Fto, G.bSeries j * (θ (G.fromBus j) - θ i) := by
      simp only [Fto, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ac : j ∈ G.acDevs := (Finset.mem_inter.mp hj).1
      rcases hu j hj_ac with hu0 | hu1
      · simp [hu0]
      · by_cases hto : G.toBus j = i <;> by_cases hfr : G.fromBus j = i <;>
          simp [hu1, hto, hfr]
    have hfib_fr :
        ∑ j ∈ Ffr, G.bSeries j * (θ (G.toBus j) - θ i) =
          ∑ i' : Bus, ∑ j ∈ Ffr.filter (fun j ↦ G.toBus j = i'),
            G.bSeries j * (θ i' - θ i) := by
      rw [← Finset.sum_fiberwise Ffr G.toBus (fun j ↦ G.bSeries j * (θ (G.toBus j) - θ i))]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter] at hj
      rw [hj.2]
    have hfib_to :
        ∑ j ∈ Fto, G.bSeries j * (θ (G.fromBus j) - θ i) =
          ∑ i' : Bus, ∑ j ∈ Fto.filter (fun j ↦ G.fromBus j = i'),
            G.bSeries j * (θ i' - θ i) := by
      rw [← Finset.sum_fiberwise Fto G.fromBus (fun j ↦ G.bSeries j * (θ (G.fromBus j) - θ i))]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter] at hj
      rw [hj.2]
    rw [hFfr, hFto, hfib_fr, hfib_to, ← Finset.sum_add_distrib,
      WeightedGraph.graphLaplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hii' : i = i'
    · subst hii'
      have h1 : Ffr.filter (fun j ↦ G.toBus j = i) = ∅ := by
        ext j; simp [Ffr]
      have h2 : Fto.filter (fun j ↦ G.fromBus j = i) = ∅ := by
        ext j; simp [Fto]
      simp [h1, h2, ctgACWeight_self]
    · rw [ctgACWeight_of_ne G d.u t k sgn hii', Finset.sum_mul, Finset.mul_sum]
      have hdisj : Disjoint (Ffr.filter (fun j ↦ G.toBus j = i'))
          (Fto.filter (fun j ↦ G.fromBus j = i')) := by
        refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
        simp only [Finset.mem_filter, Ffr, Fto] at hj1 hj2
        exact hii' (hj1.1.2.1.symm.trans hj2.2)
      have hunion :
          Ffr.filter (fun j ↦ G.toBus j = i') ∪ Fto.filter (fun j ↦ G.fromBus j = i') =
            S.filter fun j ↦ d.u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(i, i') := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Ffr, Fto, Sym2.eq_iff]
        constructor
        · rintro (⟨⟨hjS, hfr, hu1, -⟩, hto⟩ | ⟨⟨hjS, hto, hu1, -⟩, hfr⟩)
          · exact ⟨hjS, hu1, Or.inl ⟨hfr, hto⟩⟩
          · exact ⟨hjS, hu1, Or.inr ⟨hfr, hto⟩⟩
        · rintro ⟨hjS, hu1, ⟨hfr, hto⟩ | ⟨hfr, hto⟩⟩
          · exact Or.inl ⟨⟨hjS, hfr, hu1, by rw [hto]; exact Ne.symm hii'⟩, hto⟩
          · exact Or.inr ⟨⟨hjS, hto, hu1, by rw [hfr]; exact Ne.symm hii'⟩, hfr⟩
      rw [← Finset.sum_union hdisj, hunion]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hsgn with rfl | rfl <;> ring
  linarith

private lemma ctgACWeight_graph_connected
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hconn : (ctgActiveACGraph G u t k).Connected)
    (hnonneg : ∀ j ∈ G.acDevs ∩ G.inServiceDevs k, u j t = 1 → 0 ≤ sgn * (-G.bSeries j)) :
    ∃ hω : WeightedGraph.IsGraphWeight (ctgACWeight G u t k sgn),
      (WeightedGraph.supportGraph (ctgACWeight G u t k sgn) hω).Connected := by
  have hω : WeightedGraph.IsGraphWeight (ctgACWeight G u t k sgn) :=
    isGraphWeight_ctgACWeight G u t k sgn hnonneg
  have hpos : ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
      u j t = 1 → G.bSeries j ≠ 0 → 0 < sgn * (-G.bSeries j) := by
    intro j hj hu hb0
    have hle := hnonneg j hj hu
    have hne : sgn * (-G.bSeries j) ≠ 0 := by
      rcases hsgn with rfl | rfl <;> simp [hb0]
    exact lt_of_le_of_ne hle hne.symm
  have hsupp : WeightedGraph.supportGraph (ctgACWeight G u t k sgn) hω =
      ctgActiveACGraph G u t k :=
    supportGraph_ctgACWeight_eq_ctgActiveACGraph G u t k sgn hpos
  refine ⟨hω, ?_⟩
  rw [hsupp]
  exact hconn

/-- Post-contingency DC solvability theorem: on a finite nonempty grid with uniform slack factors,
binary AC branch statuses, lossless DC branches, and uniform-sign AC post-contingency
connectivity (`IsACUniformCtgConnected`), there exist post-contingency bus angles `thetaCtg'`,
AC branch flows `pCtg'`, and system slack `pSlack'` satisfying `IsPostContingencyFeasible`, and
any two post-contingency solutions sharing `(pDev, pFr, pTo, u, phi)` differ on each `(t, k)`
only by a global additive shift on `thetaCtg` and have identical AC branch flows `pCtg`. -/
theorem existsUniqueShift_postContingencyDC [Fintype Bus] [Nonempty Bus]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hslack : IsUniformSlack G)
    (hu : ∀ j ∈ G.acDevs, ∀ t : Fin nTime, d.u j t = 0 ∨ d.u j t = 1)
    (hdc : ∀ j ∈ G.dcDevs, ∀ t : Fin nTime, d.pFr j t + d.pTo j t = 0)
    (hconn : IsACUniformCtgConnected G d) :
    (∃ (thetaCtg' : Bus → Fin nTime → Contingency → ℝ)
        (pCtg' : Device → Fin nTime → Contingency → ℝ)
        (pSlack' : Fin nTime → ℝ),
      IsPostContingencyFeasible G
        { d with thetaCtg := thetaCtg', pCtg := pCtg', pSlack := pSlack' }) ∧
    (∀ d₁ d₂ : GridDecision Bus Device Contingency Zone nTime,
      d₁.pDev = d.pDev → d₁.pFr = d.pFr → d₁.pTo = d.pTo → d₁.u = d.u → d₁.phi = d.phi →
      d₂.pDev = d.pDev → d₂.pFr = d.pFr → d₂.pTo = d.pTo → d₂.u = d.u → d₂.phi = d.phi →
      IsPostContingencyFeasible G d₁ → IsPostContingencyFeasible G d₂ →
      ∀ t : Fin nTime, ∀ k : Contingency,
        (∃ c : ℝ, ∀ i : Bus, d₂.thetaCtg i t k = d₁.thetaCtg i t k + c) ∧
        ∀ j ∈ G.acDevs ∩ G.inServiceDevs k, d₂.pCtg j t k = d₁.pCtg j t k) := by
  classical
  let pSlack' : Fin nTime → ℝ := fun t ↦
    (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) - (∑ j ∈ G.shDevs, d.pDev j t)
  let rhs : Fin nTime → Contingency → Bus → ℝ := fun t k i ↦
    (∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t) -
      (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t) -
      (∑ j ∈ G.dcDevs ∩ G.fromBranches i ∩ G.inServiceDevs k, d.pFr j t) -
      (∑ j ∈ G.dcDevs ∩ G.toBranches i ∩ G.inServiceDevs k, d.pTo j t)
  have hθ_ex : ∀ t : Fin nTime, ∀ k : Contingency,
      ∃ θ : Bus → ℝ, ∀ i : Bus,
        (∑ j ∈ G.acDevs ∩ G.fromBranches i ∩ G.inServiceDevs k,
            -(d.u j t : ℝ) * G.bSeries j *
              (θ (G.fromBus j) - θ (G.toBus j) - d.phi j t)) -
          (∑ j ∈ G.acDevs ∩ G.toBranches i ∩ G.inServiceDevs k,
            -(d.u j t : ℝ) * G.bSeries j *
              (θ (G.fromBus j) - θ (G.toBus j) - d.phi j t)) +
          G.slackFactor i * pSlack' t = rhs t k i := by
    intro t k
    obtain ⟨hconn_ac, sgn, hsgn, hnonneg⟩ := (isACUniformCtgConnected_iff G d).mp hconn t k
    obtain ⟨hω, hconn_supp⟩ := ctgACWeight_graph_connected G d.u t k sgn hsgn hconn_ac hnonneg
    let b : Bus → ℝ := fun i ↦
      sgn * (phaseTerm G d t k i + G.slackFactor i * pSlack' t - rhs t k i)
    have hb_sum : ∑ i : Bus, b i = 0 := by
      simp only [b, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hslack_sum : ∑ i : Bus, G.slackFactor i * pSlack' t = pSlack' t := by
        rw [← Finset.sum_mul, sum_slackFactor_eq_one_of_isUniformSlack G hslack, one_mul]
      have hrhs_sum : ∑ i : Bus, rhs t k i = pSlack' t := by
        let d_aux : GridDecision Bus Device Contingency Zone nTime := { d with pSlack := pSlack' }
        exact sum_postContingency_rhs_eq_pSlack t k (d := d_aux) rfl (fun j hj ↦ hdc j hj t)
      rw [sum_phaseTerm_eq_zero, hslack_sum, hrhs_sum]
      ring
    obtain ⟨θ, hθ, -⟩ := WeightedGraph.existsUniqueShift_graphLaplacian_eq hω hconn_supp hb_sum
    refine ⟨θ, fun i ↦ ?_⟩
    have hlap_i : WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn) θ i = b i :=
      congrFun hθ i
    let pFlow : Device → ℝ := fun j ↦
      -(d.u j t : ℝ) * G.bSeries j * (θ (G.fromBus j) - θ (G.toBus j) - d.phi j t)
    have hred := acCtgBalance_eq_neg_smul_graphLaplacian_add_phaseTerm
      G d t k i sgn θ pFlow hsgn (fun j hj ↦ hu j hj t) (fun _ _ ↦ rfl)
    rw [hred, hlap_i]
    dsimp only [b]
    rcases hsgn with rfl | rfl <;> ring
  let thetaCtg' : Bus → Fin nTime → Contingency → ℝ := fun i t k ↦
    Classical.choose (hθ_ex t k) i
  let pCtg' : Device → Fin nTime → Contingency → ℝ := fun j t k ↦
    -(d.u j t : ℝ) * G.bSeries j *
      (thetaCtg' (G.fromBus j) t k - thetaCtg' (G.toBus j) t k - d.phi j t)
  refine ⟨⟨thetaCtg', pCtg', pSlack', ?_⟩, ?_⟩
  · rw [isPostContingencyFeasible_iff]
    refine ⟨fun t k j _ ↦ rfl, fun t ↦ rfl, fun i t k ↦ ?_⟩
    exact Classical.choose_spec (hθ_ex t k) i
  · intro d₁ d₂ hp1 hfr1 hto1 hu1 hphi1 hp2 hfr2 hto2 hu2 hphi2 hfeas1 hfeas2 t k
    rw [isPostContingencyFeasible_iff] at hfeas1 hfeas2
    obtain ⟨hconn_ac, sgn, hsgn, hnonneg⟩ := (isACUniformCtgConnected_iff G d).mp hconn t k
    obtain ⟨hω, hconn_supp⟩ := ctgACWeight_graph_connected G d.u t k sgn hsgn hconn_ac hnonneg
    have hslack_eq : d₁.pSlack t = d₂.pSlack t := by
      rw [hfeas1.2.1 t, hfeas2.2.1 t, hp1, hp2]
    have hphase_eq : ∀ i : Bus, phaseTerm G d₁ t k i = phaseTerm G d₂ t k i := fun i ↦ by
      simp only [phaseTerm_def, hu1, hu2, hphi1, hphi2]
    have hlap_eq :
        WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)
          (fun i ↦ d₂.thetaCtg i t k - d₁.thetaCtg i t k) = 0 := by
      ext i
      change WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)
          ((fun i ↦ d₂.thetaCtg i t k) - (fun i ↦ d₁.thetaCtg i t k)) i = 0
      rw [WeightedGraph.graphLaplacian_sub (ctgACWeight G d.u t k sgn)
        (fun i ↦ d₂.thetaCtg i t k) (fun i ↦ d₁.thetaCtg i t k)]
      have h1 := acCtgBalance_eq_neg_smul_graphLaplacian_add_phaseTerm
        G d₁ t k i sgn (fun i ↦ d₁.thetaCtg i t k) (fun j ↦ d₁.pCtg j t k)
        hsgn (fun j hj ↦ by rw [hu1]; exact hu j hj t) (hfeas1.1 t k)
      have h2 := acCtgBalance_eq_neg_smul_graphLaplacian_add_phaseTerm
        G d₂ t k i sgn (fun i ↦ d₂.thetaCtg i t k) (fun j ↦ d₂.pCtg j t k)
        hsgn (fun j hj ↦ by rw [hu2]; exact hu j hj t) (hfeas2.1 t k)
      have hbal1 := hfeas1.2.2 i t k
      have hbal2 := hfeas2.2.2 i t k
      rw [h1] at hbal1
      rw [h2] at hbal2
      rw [hu1] at hbal1
      rw [hu2] at hbal2
      have hrhs_eq :
          -sgn * WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)
              (fun i ↦ d₁.thetaCtg i t k) i +
            phaseTerm G d₁ t k i + G.slackFactor i * d₁.pSlack t =
          -sgn * WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)
              (fun i ↦ d₂.thetaCtg i t k) i +
            phaseTerm G d₂ t k i + G.slackFactor i * d₂.pSlack t := by
        rw [hbal1, hbal2, hp1, hp2, hfr1, hfr2, hto1, hto2]
      rw [hphase_eq i, hslack_eq] at hrhs_eq
      change WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)
          (fun i ↦ d₂.thetaCtg i t k) i -
        WeightedGraph.graphLaplacian (ctgACWeight G d.u t k sgn)
          (fun i ↦ d₁.thetaCtg i t k) i = 0
      rcases hsgn with rfl | rfl <;> linarith
    obtain ⟨c, hc⟩ :=
      (WeightedGraph.graphLaplacian_eq_zero_iff_exists_const hω hconn_supp
        (fun i ↦ d₂.thetaCtg i t k - d₁.thetaCtg i t k)).mp hlap_eq
    have hshift : ∃ c : ℝ, ∀ i : Bus, d₂.thetaCtg i t k = d₁.thetaCtg i t k + c :=
      ⟨c, fun i ↦ by linarith [hc i]⟩
    refine ⟨hshift, fun j hj ↦ ?_⟩
    rw [hfeas2.1 t k j hj, hfeas1.1 t k j hj, hu1, hu2, hphi1, hphi2]
    rcases hshift with ⟨c', hc'⟩
    rw [hc' (G.fromBus j), hc' (G.toBus j)]
    ring

end LaplacianReduction

/-! ### Counterexamples to Literal Post-Contingency Connectivity Uniqueness -/

section Erratum4Counterexamples

private noncomputable def twoBusCounterGrid {nDev : ℕ}
    (kind : Fin nDev → DeviceKind) (bSer : Fin nDev → ℝ) (outage : Fin 1 → Fin nDev) :
    GridNetwork (Fin 2) (Fin nDev) (Fin 1) (Fin 1) (Fin 1) 1 where
  deviceKind := kind
  busOf := fun _ ↦ 0
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1
  outagedBranch := outage
  inZoneDevs := fun _ ↦ Finset.univ
  mustRun := fun _ ↦ ∅
  forcedOutage := fun _ ↦ ∅
  downtimeWindow := fun _ _ ↦ ∅
  uptimeWindow := fun _ _ ↦ ∅
  suConstraints := fun _ ↦ ∅
  sdConstraints := fun _ ↦ ∅
  enConstraints := fun _ ↦ ∅
  suWindow := fun _ ↦ ∅
  sdWindow := fun _ ↦ ∅
  initStatus := fun _ ↦ 1
  shuntMin := fun _ ↦ 0
  shuntMax := fun _ ↦ 0
  tauMin := fun _ ↦ 1
  tauMax := fun _ ↦ 1
  phiMin := fun _ ↦ 0
  phiMax := fun _ ↦ 0
  dcPMax := fun _ ↦ 10
  dcQMinFr := fun _ ↦ -10
  dcQMaxFr := fun _ ↦ 10
  dcQMinTo := fun _ ↦ -10
  dcQMaxTo := fun _ ↦ 10
  vMin := fun _ ↦ 1
  vMax := fun _ ↦ 1
  suMax := fun _ _ ↦ 0
  sdMax := fun _ _ ↦ 0
  pMin := fun _ _ ↦ 0
  pMax := fun _ _ ↦ 0
  qMin := fun _ _ ↦ 0
  qMax := fun _ _ ↦ 0
  rsvMax := fun _ _ ↦ 0
  initPower := fun _ ↦ 0
  rampUp := fun _ ↦ 0
  rampDown := fun _ ↦ 0
  rampSu := fun _ ↦ 0
  rampSd := fun _ ↦ 0
  yShunt := fun _ ↦ 0
  ySeries := fun j ↦ (1 : ℂ) + (bSer j : ℂ) * Complex.I
  yFrom := fun _ ↦ 0
  yTo := fun _ ↦ 0
  bSeries := bSer
  slackFactor := uniformSlackFactor (Fin 2)
  duration := fun _ ↦ 1
  rsvCost := fun _ ↦ 0
  suCost := fun _ ↦ 0
  sdCost := fun _ ↦ 0
  onCost := fun _ ↦ 0
  pPenalty := 0
  qPenalty := 0
  sPenalty := 0
  swCost := 0
  enPenalty := 0
  zoneRsvPenalty := fun _ ↦ 0
  reserveFactor := fun _ ↦ 0
  sMax := fun _ ↦ 10
  sMaxCtg := fun _ ↦ 10
  enConst := fun _ _ ↦ 0
  enCoeff := fun _ _ _ ↦ 0
  energyFn := fun _ _ _ ↦ 0
  energyDomMin := fun _ _ ↦ 0
  energyDomMax := fun _ _ ↦ 0

private def twoBusFlatDecision (nDev : ℕ)
    (thetaVal : Fin 2 → Fin 1 → Fin 1 → ℝ)
    (pCtgVal : Fin nDev → Fin 1 → Fin 1 → ℝ) :
    GridDecision (Fin 2) (Fin nDev) (Fin 1) (Fin 1) 1 where
  v := fun _ _ ↦ 1
  θ := fun _ _ ↦ 0
  w := fun _ _ ↦ 1
  pBus := fun _ _ ↦ 0
  qBus := fun _ _ ↦ 0
  sBus := fun _ _ ↦ 0
  pDev := fun _ _ ↦ 0
  qDev := fun _ _ ↦ 0
  sDev := fun _ _ ↦ 0
  pFr := fun _ _ ↦ 0
  qFr := fun _ _ ↦ 0
  pTo := fun _ _ ↦ 0
  qTo := fun _ _ ↦ 0
  sFr := fun _ _ ↦ 0
  sTo := fun _ _ ↦ 0
  tau := fun _ _ ↦ 1
  phi := fun _ _ ↦ 0
  nu := fun _ _ ↦ 1
  u := fun _ _ ↦ 1
  uSu := fun _ _ ↦ 0
  uSd := fun _ _ ↦ 0
  pRsv := fun _ _ ↦ 0
  pRsvReq := fun _ _ ↦ 0
  pRsvShort := fun _ _ ↦ 0
  thetaCtg := thetaVal
  pCtg := pCtgVal
  pSlack := fun _ ↦ 0

private lemma twoBusCounter_baseProps {nDev : ℕ}
    (kind : Fin nDev → DeviceKind) (bSer : Fin nDev → ℝ) (outage : Fin 1 → Fin nDev)
    (thetaVal : Fin 2 → Fin 1 → Fin 1 → ℝ) (pCtgVal : Fin nDev → Fin 1 → Fin 1 → ℝ) :
    let G := twoBusCounterGrid kind bSer outage
    let d := twoBusFlatDecision nDev thetaVal pCtgVal
    IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsPassiveNetwork G ∧
      IsCoordinateFeasible G d ∧ IsPowerFlowFeasible G d ∧
      (∀ j t, d.u j t = 0 ∨ d.u j t = 1) ∧
      (∀ j ∈ G.dcDevs, ∀ t, d.pFr j t + d.pTo j t = 0) := by
  intro G d
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_, ?_, fun _ _ ↦ Or.inr rfl,
    fun _ _ _ ↦ by simp [d, twoBusFlatDecision]⟩
  · intro j _
    simp [G, twoBusCounterGrid]
  · rw [isPassiveNetwork_iff]
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ⟨?_, ?_, ?_⟩⟩ <;>
      · dsimp [G, twoBusCounterGrid]; norm_num
  · rw [isCoordinateFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun j _ t ↦ ?_, fun j _ t ↦ ?_, fun j _ t ↦ ?_⟩ <;>
      simp [d, twoBusFlatDecision]
  · rw [isPowerFlowFeasible_iff]
    refine ⟨fun j _ t ↦ ?_, fun j _ t ↦ ?_, fun i t ↦ ?_⟩
    · simp [G, d, twoBusCounterGrid, twoBusFlatDecision, shuntPower_def]
    · refine ⟨by norm_num [d, twoBusFlatDecision], ?_, ?_⟩ <;>
        simp [G, d, twoBusCounterGrid, twoBusFlatDecision, acBranchFlow_self]
    · simp [d, twoBusFlatDecision]

private lemma twoBusCounter_isConnectedFeasible {nDev : ℕ}
    (kind : Fin nDev → DeviceKind) (bSer : Fin nDev → ℝ) (outage : Fin 1 → Fin nDev)
    (thetaVal : Fin 2 → Fin 1 → Fin 1 → ℝ) (pCtgVal : Fin nDev → Fin 1 → Fin 1 → ℝ)
    (jBase jCtg : Fin nDev)
    (hjBase : kind jBase = .dcBranch ∨ kind jBase = .acBranch)
    (hjCtg : kind jCtg = .dcBranch ∨ kind jCtg = .acBranch)
    (hserv : jCtg ≠ outage 0) :
    IsConnectedFeasible (twoBusCounterGrid kind bSer outage)
      (twoBusFlatDecision nDev thetaVal pCtgVal) := by
  rw [isConnectedFeasible_iff]
  have hbase_adj :
      (baseActiveGraph (twoBusCounterGrid kind bSer outage)
        (twoBusFlatDecision nDev thetaVal pCtgVal).u 0).Adj 0 1 := by
    rw [baseActiveGraph_adj]
    refine ⟨by decide, jBase, ?_, rfl⟩
    rcases hjBase with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, rfl⟩
  have hctg_adj :
      (ctgActiveGraph (twoBusCounterGrid kind bSer outage)
        (twoBusFlatDecision nDev thetaVal pCtgVal).u 0 0).Adj 0 1 := by
    rw [ctgActiveGraph_adj]
    refine ⟨by decide, jCtg, ?_, hserv, rfl⟩
    rcases hjCtg with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, rfl⟩
  constructor
  · intro t
    fin_cases t
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact SimpleGraph.Reachable.refl 0
    · exact hbase_adj.reachable
    · exact hbase_adj.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
  · intro t k
    fin_cases t; fin_cases k
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact SimpleGraph.Reachable.refl 0
    · exact hctg_adj.reachable
    · exact hctg_adj.symm.reachable
    · exact SimpleGraph.Reachable.refl 1

private lemma twoBusCounter_isPostContingencyFeasible {nDev : ℕ}
    (kind : Fin nDev → DeviceKind) (bSer : Fin nDev → ℝ) (outage : Fin 1 → Fin nDev)
    (thetaVal : Fin 2 → Fin 1 → Fin 1 → ℝ) (pCtgVal : Fin nDev → Fin 1 → Fin 1 → ℝ)
    (hflow : ∀ j ∈ (twoBusCounterGrid kind bSer outage).acDevs ∩
        (twoBusCounterGrid kind bSer outage).inServiceDevs 0,
      pCtgVal j 0 0 = -bSer j * (thetaVal 0 0 0 - thetaVal 1 0 0))
    (hsum : ∑ j ∈ (twoBusCounterGrid kind bSer outage).acDevs ∩
        (twoBusCounterGrid kind bSer outage).inServiceDevs 0,
      pCtgVal j 0 0 = 0) :
    IsPostContingencyFeasible (twoBusCounterGrid kind bSer outage)
      (twoBusFlatDecision nDev thetaVal pCtgVal) := by
  rw [isPostContingencyFeasible_iff]
  refine ⟨fun t k j hj ↦ ?_, fun t ↦ ?_, fun i t k ↦ ?_⟩
  · obtain rfl : t = 0 := Subsingleton.elim t 0
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simpa [twoBusCounterGrid, twoBusFlatDecision] using hflow j hj
  · simp [twoBusFlatDecision]
  · obtain rfl : t = 0 := Subsingleton.elim t 0
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hfr_set : ∀ i' : Fin 2,
        (twoBusCounterGrid kind bSer outage).acDevs ∩
            (twoBusCounterGrid kind bSer outage).fromBranches i' ∩
            (twoBusCounterGrid kind bSer outage).inServiceDevs 0 =
          if i' = 0 then
            (twoBusCounterGrid kind bSer outage).acDevs ∩
              (twoBusCounterGrid kind bSer outage).inServiceDevs 0
          else ∅ := fun i' ↦ by
      ext j
      simp only [Finset.mem_inter, mem_acDevs, mem_fromBranches, mem_inServiceDevs]
      fin_cases i'
      · simp [twoBusCounterGrid]; tauto
      · simp [twoBusCounterGrid]
    have hto_set : ∀ i' : Fin 2,
        (twoBusCounterGrid kind bSer outage).acDevs ∩
            (twoBusCounterGrid kind bSer outage).toBranches i' ∩
            (twoBusCounterGrid kind bSer outage).inServiceDevs 0 =
          if i' = 1 then
            (twoBusCounterGrid kind bSer outage).acDevs ∩
              (twoBusCounterGrid kind bSer outage).inServiceDevs 0
          else ∅ := fun i' ↦ by
      ext j
      simp only [Finset.mem_inter, mem_acDevs, mem_toBranches, mem_inServiceDevs]
      fin_cases i'
      · simp [twoBusCounterGrid]
      · simp [twoBusCounterGrid]; tauto
    rw [hfr_set i, hto_set i]
    fin_cases i <;> simp [hsum, twoBusFlatDecision]

private lemma twoBusCounter_nonShiftEquivalent (nDev : ℕ)
    (pCtg₁ pCtg₂ : Fin nDev → Fin 1 → Fin 1 → ℝ) :
    ¬ ∃ c : ℝ, ∀ i : Fin 2,
      (twoBusFlatDecision nDev (fun i' _ _ ↦ if i' = 0 then 0 else 1) pCtg₂).thetaCtg i 0 0 =
        (twoBusFlatDecision nDev (fun _ _ _ ↦ 0) pCtg₁).thetaCtg i 0 0 + c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  simp [twoBusFlatDecision] at h0 h1
  linarith

/-- Erratum 4 counterexample 1 (DC bridge): a 2-bus grid satisfying `IsUniformSlack`,
`IsBranchOutage`, `IsConnectedFeasible`, binary `u`, zero DC losses, and base-case AC power
flow feasibility, where contingency `k = 0` outages the sole AC branch so connectivity is
maintained only by a DC branch, admitting non-shift-equivalent `IsPostContingencyFeasible`
solutions. -/
theorem exists_ctgConnected_dcBridge_nonunique_angles :
    ∃ (G : GridNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) (Fin 1) 1)
      (d₁ d₂ : GridDecision (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsBranchOutage G ∧ IsConsistentSusceptance G ∧ IsPassiveNetwork G ∧
      IsCoordinateFeasible G d₁ ∧ IsPowerFlowFeasible G d₁ ∧
      (∀ j t, d₁.u j t = 0 ∨ d₁.u j t = 1) ∧
      (∀ j ∈ G.dcDevs, ∀ t, d₁.pFr j t + d₁.pTo j t = 0) ∧
      d₂ = { d₁ with thetaCtg := d₂.thetaCtg, pCtg := d₂.pCtg } ∧
      IsConnectedFeasible G d₁ ∧
      (∀ j ∈ G.acDevs, j ∉ G.inServiceDevs 0) ∧
      IsPostContingencyFeasible G d₁ ∧
      IsPostContingencyFeasible G d₂ ∧
      ¬ ∃ c : ℝ, ∀ i : Fin 2, d₂.thetaCtg i 0 0 = d₁.thetaCtg i 0 0 + c := by
  let kind : Fin 2 → DeviceKind := ![.acBranch, .dcBranch]
  let bSer : Fin 2 → ℝ := ![-1, 0]
  let outage : Fin 1 → Fin 2 := ![0]
  let G := twoBusCounterGrid kind bSer outage
  let d₁ := twoBusFlatDecision 2 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  let d₂ := twoBusFlatDecision 2 (fun i _ _ ↦ if i = 0 then 0 else 1) (fun _ _ _ ↦ 0)
  obtain ⟨hslack, hsusc, hpass, hcoord, hpf, hu, hdc⟩ :=
    twoBusCounter_baseProps kind bSer outage (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  have hno_ac : ∀ j ∈ G.acDevs, j ∉ G.inServiceDevs 0 := by
    intro j hj
    rw [mem_acDevs] at hj
    fin_cases j
    · simp [G, twoBusCounterGrid, outage]
    · simp [G, twoBusCounterGrid, kind] at hj
  have hempty :
      (twoBusCounterGrid kind bSer outage).acDevs ∩
        (twoBusCounterGrid kind bSer outage).inServiceDevs 0 = ∅ := by
    ext j
    simpa using fun h1 h2 ↦ hno_ac j h1 h2
  refine ⟨G, d₁, d₂, hslack, fun k ↦ ?_, hsusc, hpass, hcoord, hpf, hu, hdc, rfl, ?_, hno_ac,
    ?_, ?_, twoBusCounter_nonShiftEquivalent 2 _ _⟩
  · fin_cases k; left; rfl
  · exact twoBusCounter_isConnectedFeasible kind bSer outage _ _ 1 1 (Or.inl rfl) (Or.inl rfl)
      (by decide)
  · exact twoBusCounter_isPostContingencyFeasible kind bSer outage _ _
      (fun j hj ↦ by rw [hempty] at hj; simp at hj) (by rw [hempty]; simp)
  · exact twoBusCounter_isPostContingencyFeasible kind bSer outage _ _
      (fun j hj ↦ by rw [hempty] at hj; simp at hj) (by rw [hempty]; simp)

/-- Erratum 4 counterexample 2 (zero susceptance): a 2-bus grid satisfying `IsUniformSlack`,
`IsBranchOutage`, `IsConnectedFeasible`, binary `u`, and base-case AC power flow feasibility,
where the sole surviving AC branch in contingency `k = 0` has `bSeries = 0`, admitting
non-shift-equivalent `IsPostContingencyFeasible` solutions. -/
theorem exists_ctgConnected_zeroSusceptance_nonunique_angles :
    ∃ (G : GridNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) (Fin 1) 1)
      (d₁ d₂ : GridDecision (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsBranchOutage G ∧ IsConsistentSusceptance G ∧ IsPassiveNetwork G ∧
      IsCoordinateFeasible G d₁ ∧ IsPowerFlowFeasible G d₁ ∧
      (∀ j t, d₁.u j t = 0 ∨ d₁.u j t = 1) ∧
      (∀ j ∈ G.dcDevs, ∀ t, d₁.pFr j t + d₁.pTo j t = 0) ∧
      d₂ = { d₁ with thetaCtg := d₂.thetaCtg, pCtg := d₂.pCtg } ∧
      IsConnectedFeasible G d₁ ∧
      (∀ j ∈ G.acDevs ∩ G.inServiceDevs 0, G.bSeries j = 0) ∧
      IsPostContingencyFeasible G d₁ ∧
      IsPostContingencyFeasible G d₂ ∧
      ¬ ∃ c : ℝ, ∀ i : Fin 2, d₂.thetaCtg i 0 0 = d₁.thetaCtg i 0 0 + c := by
  let kind : Fin 2 → DeviceKind := ![.acBranch, .acBranch]
  let bSer : Fin 2 → ℝ := ![0, -1]
  let outage : Fin 1 → Fin 2 := ![1]
  let G := twoBusCounterGrid kind bSer outage
  let d₁ := twoBusFlatDecision 2 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  let d₂ := twoBusFlatDecision 2 (fun i _ _ ↦ if i = 0 then 0 else 1) (fun _ _ _ ↦ 0)
  obtain ⟨hslack, hsusc, hpass, hcoord, hpf, hu, hdc⟩ :=
    twoBusCounter_baseProps kind bSer outage (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  have hb0 : ∀ j ∈ G.acDevs ∩ G.inServiceDevs 0, G.bSeries j = 0 := by
    intro j hj
    rw [Finset.mem_inter, mem_inServiceDevs] at hj
    fin_cases j
    · rfl
    · exact (hj.2 (by decide)).elim
  refine ⟨G, d₁, d₂, hslack, fun k ↦ ?_, hsusc, hpass, hcoord, hpf, hu, hdc, rfl, ?_, hb0,
    ?_, ?_, twoBusCounter_nonShiftEquivalent 2 _ _⟩
  · fin_cases k; left; rfl
  · exact twoBusCounter_isConnectedFeasible kind bSer outage _ _ 0 0 (Or.inr rfl) (Or.inr rfl)
      (by decide)
  · exact twoBusCounter_isPostContingencyFeasible kind bSer outage _ _
      (fun j hj ↦ by have hb := hb0 j hj; dsimp [G, twoBusCounterGrid] at hb; simp [hb])
      (by simp)
  · exact twoBusCounter_isPostContingencyFeasible kind bSer outage _ _
      (fun j hj ↦ by have hb := hb0 j hj; dsimp [G, twoBusCounterGrid] at hb; simp [hb])
      (by simp)

/-- Erratum 4 counterexample 3 (canceling parallel AC branches): a 2-bus grid satisfying
`IsUniformSlack`, `IsBranchOutage`, `IsConnectedFeasible`, and
`(ctgActiveACGraph G d₁.u 0 0).Connected`, where the surviving AC branches in contingency `k = 0`
susceptances `bSeries 0 = -1` and `bSeries 1 = 1`, admitting non-shift-equivalent
`IsPostContingencyFeasible` solutions. -/
theorem exists_ctgConnected_cancelingParallel_nonunique_angles :
    ∃ (G : GridNetwork (Fin 2) (Fin 3) (Fin 1) (Fin 1) (Fin 1) 1)
      (d₁ d₂ : GridDecision (Fin 2) (Fin 3) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsBranchOutage G ∧ IsConsistentSusceptance G ∧ IsPassiveNetwork G ∧
      IsCoordinateFeasible G d₁ ∧ IsPowerFlowFeasible G d₁ ∧
      (∀ j t, d₁.u j t = 0 ∨ d₁.u j t = 1) ∧
      (∀ j ∈ G.dcDevs, ∀ t, d₁.pFr j t + d₁.pTo j t = 0) ∧
      d₂ = { d₁ with thetaCtg := d₂.thetaCtg, pCtg := d₂.pCtg } ∧
      IsConnectedFeasible G d₁ ∧
      (ctgActiveACGraph G d₁.u 0 0).Connected ∧
      G.bSeries 0 = -1 ∧ G.bSeries 1 = 1 ∧
      IsPostContingencyFeasible G d₁ ∧
      IsPostContingencyFeasible G d₂ ∧
      ¬ ∃ c : ℝ, ∀ i : Fin 2, d₂.thetaCtg i 0 0 = d₁.thetaCtg i 0 0 + c := by
  let kind : Fin 3 → DeviceKind := ![.acBranch, .acBranch, .acBranch]
  let bSer : Fin 3 → ℝ := ![-1, 1, -1]
  let outage : Fin 1 → Fin 3 := ![2]
  let G := twoBusCounterGrid kind bSer outage
  let d₁ := twoBusFlatDecision 3 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  let pCtg₂ : Fin 3 → Fin 1 → Fin 1 → ℝ := fun j _ _ ↦
    if j = 0 then -1 else if j = 1 then 1 else 0
  let d₂ := twoBusFlatDecision 3 (fun i _ _ ↦ if i = 0 then 0 else 1) pCtg₂
  obtain ⟨hslack, hsusc, hpass, hcoord, hpf, hu, hdc⟩ :=
    twoBusCounter_baseProps kind bSer outage (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  have hserv_eq : G.acDevs ∩ G.inServiceDevs 0 = {0, 1} := by
    ext j
    simp only [Finset.mem_inter, mem_acDevs, mem_inServiceDevs, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> simp [G, twoBusCounterGrid, kind, outage]
  have hconn_ac : (ctgActiveACGraph G d₁.u 0 0).Connected := by
    have hadj : (ctgActiveACGraph G d₁.u 0 0).Adj 0 1 := by
      rw [ctgActiveACGraph_adj]
      refine ⟨by decide, 0, rfl, by decide, rfl, by norm_num [G, twoBusCounterGrid, bSer], rfl⟩
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
  refine ⟨G, d₁, d₂, hslack, fun k ↦ ?_, hsusc, hpass, hcoord, hpf, hu, hdc, rfl, ?_, hconn_ac,
    rfl, rfl, ?_, ?_, twoBusCounter_nonShiftEquivalent 3 _ _⟩
  · fin_cases k; left; rfl
  · exact twoBusCounter_isConnectedFeasible kind bSer outage _ _ 0 0 (Or.inr rfl) (Or.inr rfl)
      (by decide)
  · exact twoBusCounter_isPostContingencyFeasible kind bSer outage _ _
      (fun j _ ↦ by simp) (by simp)
  · exact twoBusCounter_isPostContingencyFeasible kind bSer outage _ _
      (fun j hj ↦ by
        rw [hserv_eq] at hj
        fin_cases j <;> simp [pCtg₂, bSer] at hj ⊢)
      (by
        rw [hserv_eq]
        norm_num [pCtg₂])

end Erratum4Counterexamples

end Papers.arxiv_2411_12033
