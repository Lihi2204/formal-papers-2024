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

public import Papers.arxiv_2411_12033.NetworkGrid
public import Papers.arxiv_2411_12033.ACFlow

/-!
# Grid Decision Variables, AC Power Balance, Gauge Shift, and Conservation

Formalization of the base-case and post-contingency decision variable record, the polar and
Cartesian coordinate feasibility equations, the AC power flow and nodal Kirchhoff complex-power
balance constraints, global base-case voltage-angle gauge invariance, global real-power
conservation with passive transmission-loss bounds, and a concrete 3-bus AC+DC+shunt witness
for `arXiv:2411.12033`.

## Main declarations

- **Decision variable record**: `Papers.arxiv_2411_12033.GridDecision`.
- **Complex coordinate laws**: `Papers.arxiv_2411_12033.IsCoordinateFeasible`,
  `isCoordinateFeasible_def`, `isCoordinateFeasible_iff`, `w_normSq_eq`, `sBus_re`, `sBus_im`,
  `sDev_re`, `sDev_im`, `sFr_re`, `sFr_im`, `sTo_re`, `sTo_im`.
- **AC power flow and nodal balance**: `Papers.arxiv_2411_12033.IsPowerFlowFeasible`,
  `isPowerFlowFeasible_def`, `isPowerFlowFeasible_iff`, `nu_ne_zero`,
  `nodal_real_balance_eq`, `nodal_imag_balance_eq`.
- **Base-case voltage-angle gauge shift invariance**:
  `Papers.arxiv_2411_12033.shiftBaseAngles`, projection lemmas `shiftBaseAngles_*`,
  `isCoordinateFeasible_shiftBaseAngles`, `isPowerFlowFeasible_shiftBaseAngles`.
- **Global Kirchhoff conservation and passive loss bounds**:
  `Papers.arxiv_2411_12033.sum_sBus_eq_global_balance`,
  `Papers.arxiv_2411_12033.sum_pBus_eq_global_real_balance`,
  `Papers.arxiv_2411_12033.shunt_pDev_nonneg`, `Papers.arxiv_2411_12033.acBranch_loss_nonneg`,
  `Papers.arxiv_2411_12033.sum_producer_sub_consumer_ge_of_passive`,
  `Papers.arxiv_2411_12033.sum_consumer_le_sum_producer_of_zero_imbalance`.
- **Non-degenerate finite witness**:
  `Papers.arxiv_2411_12033.exists_fin3_acDcShunt_powerBalance_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12033`):
- Section "Nomenclature" ("Decision variables") and Sections "Device settings and feasible regions"
  through "Components of objective terms": `GridDecision`.
- Section "State variables and complex coordinates": `IsCoordinateFeasible` and coordinate
  projection identities.
- Section "AC power flow and balance": `IsPowerFlowFeasible` (with `d.tau j t ≠ 0` explicitly
  guarding `d.w (G.fromBus j) t / d.nu j t` away from zero winding ratio), nodal real/reactive
  balance extraction, gauge-shift invariance (`shiftBaseAngles`), and global active-power
  conservation with passive network loss bounds. Also note that `IsCoordinateFeasible` quantifies
  the branch flow coordinate relations over `G.branchDevs` ($J^{ac} \cup J^{dc}$), matching the
  introductory prose in Section "State variables and complex coordinates" and the nodal balance
  summation over $J^{fr}_i$ and $J^{to}_i$.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Grid Decision Variables -/

/-- Complete collection of base-case continuous, discrete, reserve, and post-contingency decision
variables over `Bus`, `Device`, `Contingency`, `Zone`, and `nTime` intervals. -/
@[ext]
structure GridDecision (Bus Device Contingency Zone : Type*) (nTime : ℕ) where
  /-- Bus voltage magnitude $v_{it}$. -/
  v : Bus → Fin nTime → ℝ
  /-- Bus voltage angle $\theta_{it}$. -/
  θ : Bus → Fin nTime → ℝ
  /-- Complex bus voltage $w_{it}$. -/
  w : Bus → Fin nTime → ℂ
  /-- Net real power imbalance (excess withdrawal) $p_{it}$ at bus $i$ in interval $t$. -/
  pBus : Bus → Fin nTime → ℝ
  /-- Net reactive power imbalance $q_{it}$ at bus $i$ in interval $t$. -/
  qBus : Bus → Fin nTime → ℝ
  /-- Net complex power imbalance $s_{it}$ at bus $i$ in interval $t$. -/
  sBus : Bus → Fin nTime → ℂ
  /-- Real power injection (producer) or withdrawal (consumer/shunt) $p_{jt}$. -/
  pDev : Device → Fin nTime → ℝ
  /-- Reactive power injection (producer) or withdrawal (consumer/shunt) $q_{jt}$. -/
  qDev : Device → Fin nTime → ℝ
  /-- Complex power injection (producer) or withdrawal (consumer/shunt) $s_{jt}$. -/
  sDev : Device → Fin nTime → ℂ
  /-- Real power flow $p^{fr}_{jt}$ into branch $j$ at its from bus. -/
  pFr : Device → Fin nTime → ℝ
  /-- Reactive power flow $q^{fr}_{jt}$ into branch $j$ at its from bus. -/
  qFr : Device → Fin nTime → ℝ
  /-- Real power flow $p^{to}_{jt}$ into branch $j$ at its to bus. -/
  pTo : Device → Fin nTime → ℝ
  /-- Reactive power flow $q^{to}_{jt}$ into branch $j$ at its to bus. -/
  qTo : Device → Fin nTime → ℝ
  /-- Complex power flow $s^{fr}_{jt}$ into branch $j$ at its from bus. -/
  sFr : Device → Fin nTime → ℂ
  /-- Complex power flow $s^{to}_{jt}$ into branch $j$ at its to bus. -/
  sTo : Device → Fin nTime → ℂ
  /-- AC branch winding ratio magnitude $\tau_{jt}$. -/
  tau : Device → Fin nTime → ℝ
  /-- AC branch phase shift $\phi_{jt}$. -/
  phi : Device → Fin nTime → ℝ
  /-- AC branch complex winding ratio $\nu_{jt}$. -/
  nu : Device → Fin nTime → ℂ
  /-- Integer discrete setting $u_{jt}$ (commitment, branch connection, or shunt steps). -/
  u : Device → Fin nTime → ℤ
  /-- Binary startup or reconnection indicator $u^{su}_{jt}$. -/
  uSu : Device → Fin nTime → ℤ
  /-- Binary shutdown or disconnection indicator $u^{sd}_{jt}$. -/
  uSd : Device → Fin nTime → ℤ
  /-- Synchronized spinning reserve provision $p^{rsv}_{jt}$ of device $j$ in interval $t$. -/
  pRsv : Device → Fin nTime → ℝ
  /-- Zonal reserve requirement $p^{rsv,req}_{nt}$ in reserve zone $n$ in interval $t$. -/
  pRsvReq : Zone → Fin nTime → ℝ
  /-- Zonal reserve shortage $p^{rsv}_{nt}$ in reserve zone $n$ in interval $t$. -/
  pRsvShort : Zone → Fin nTime → ℝ
  /-- Post-contingency bus voltage angle $\theta_{itk}$ under contingency $k$. -/
  thetaCtg : Bus → Fin nTime → Contingency → ℝ
  /-- Post-contingency DC-model real power flow $p_{jtk}$ on AC branch $j$ under contingency $k$. -/
  pCtg : Device → Fin nTime → Contingency → ℝ
  /-- System-wide post-contingency lossless DC real power mismatch $p^{sl}_t$. -/
  pSlack : Fin nTime → ℝ

/-! ### Complex and Polar Coordinate Laws -/

section Coordinates

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Complex-coordinate consistency predicate linking polar voltage and winding-ratio coordinates
to Cartesian bus, device, and branch power coordinates. -/
def IsCoordinateFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ i : Bus, ∀ t : Fin nTime, d.w i t = polarComplex (d.v i t) (d.θ i t)) ∧
    (∀ i : Bus, ∀ t : Fin nTime,
      d.sBus i t = (d.pBus i t : ℂ) + Complex.I * (d.qBus i t : ℂ)) ∧
    (∀ j ∈ G.nonBranchDevs, ∀ t : Fin nTime,
      d.sDev j t = (d.pDev j t : ℂ) + Complex.I * (d.qDev j t : ℂ)) ∧
    (∀ j ∈ G.branchDevs, ∀ t : Fin nTime,
      d.sFr j t = (d.pFr j t : ℂ) + Complex.I * (d.qFr j t : ℂ) ∧
        d.sTo j t = (d.pTo j t : ℂ) + Complex.I * (d.qTo j t : ℂ)) ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
      d.nu j t = polarComplex (d.tau j t) (d.phi j t))

/-- Definitional unfolding of `IsCoordinateFeasible`. -/
lemma isCoordinateFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsCoordinateFeasible G d =
      ((∀ i : Bus, ∀ t : Fin nTime, d.w i t = polarComplex (d.v i t) (d.θ i t)) ∧
        (∀ i : Bus, ∀ t : Fin nTime,
          d.sBus i t = (d.pBus i t : ℂ) + Complex.I * (d.qBus i t : ℂ)) ∧
        (∀ j ∈ G.nonBranchDevs, ∀ t : Fin nTime,
          d.sDev j t = (d.pDev j t : ℂ) + Complex.I * (d.qDev j t : ℂ)) ∧
        (∀ j ∈ G.branchDevs, ∀ t : Fin nTime,
          d.sFr j t = (d.pFr j t : ℂ) + Complex.I * (d.qFr j t : ℂ) ∧
            d.sTo j t = (d.pTo j t : ℂ) + Complex.I * (d.qTo j t : ℂ)) ∧
        (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
          d.nu j t = polarComplex (d.tau j t) (d.phi j t))) := rfl

/-- Characterization of `IsCoordinateFeasible`. -/
@[simp, grind =]
theorem isCoordinateFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsCoordinateFeasible G d ↔
      (∀ i : Bus, ∀ t : Fin nTime, d.w i t = polarComplex (d.v i t) (d.θ i t)) ∧
        (∀ i : Bus, ∀ t : Fin nTime,
          d.sBus i t = (d.pBus i t : ℂ) + Complex.I * (d.qBus i t : ℂ)) ∧
        (∀ j ∈ G.nonBranchDevs, ∀ t : Fin nTime,
          d.sDev j t = (d.pDev j t : ℂ) + Complex.I * (d.qDev j t : ℂ)) ∧
        (∀ j ∈ G.branchDevs, ∀ t : Fin nTime,
          d.sFr j t = (d.pFr j t : ℂ) + Complex.I * (d.qFr j t : ℂ) ∧
            d.sTo j t = (d.pTo j t : ℂ) + Complex.I * (d.qTo j t : ℂ)) ∧
        (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
          d.nu j t = polarComplex (d.tau j t) (d.phi j t)) := Iff.rfl

section Extraction

variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
variable {d : GridDecision Bus Device Contingency Zone nTime}

/-- Squared complex bus voltage modulus equals `v ^ 2` under coordinate feasibility. -/
theorem w_normSq_eq (hcoord : IsCoordinateFeasible G d) (i : Bus) (t : Fin nTime) :
    Complex.normSq (d.w i t) = d.v i t ^ 2 := by
  rw [((isCoordinateFeasible_iff G d).mp hcoord).1 i t, normSq_polarComplex]

/-- Real part of the bus complex power imbalance equals `d.pBus i t`. -/
theorem sBus_re (hcoord : IsCoordinateFeasible G d) (i : Bus) (t : Fin nTime) :
    (d.sBus i t).re = d.pBus i t := by
  rw [((isCoordinateFeasible_iff G d).mp hcoord).2.1 i t]
  simp

/-- Imaginary part of the bus complex power imbalance equals `d.qBus i t`. -/
theorem sBus_im (hcoord : IsCoordinateFeasible G d) (i : Bus) (t : Fin nTime) :
    (d.sBus i t).im = d.qBus i t := by
  rw [((isCoordinateFeasible_iff G d).mp hcoord).2.1 i t]
  simp

/-- Real part of a non-branch device complex power equals `d.pDev j t`. -/
theorem sDev_re (hcoord : IsCoordinateFeasible G d) {j : Device} (hj : j ∈ G.nonBranchDevs)
    (t : Fin nTime) : (d.sDev j t).re = d.pDev j t := by
  rw [((isCoordinateFeasible_iff G d).mp hcoord).2.2.1 j hj t]
  simp

/-- Imaginary part of a non-branch device complex power equals `d.qDev j t`. -/
theorem sDev_im (hcoord : IsCoordinateFeasible G d) {j : Device} (hj : j ∈ G.nonBranchDevs)
    (t : Fin nTime) : (d.sDev j t).im = d.qDev j t := by
  rw [((isCoordinateFeasible_iff G d).mp hcoord).2.2.1 j hj t]
  simp

/-- Real part of a branch from-end complex power flow equals `d.pFr j t`. -/
theorem sFr_re (hcoord : IsCoordinateFeasible G d) {j : Device} (hj : j ∈ G.branchDevs)
    (t : Fin nTime) : (d.sFr j t).re = d.pFr j t := by
  rw [(((isCoordinateFeasible_iff G d).mp hcoord).2.2.2.1 j hj t).1]
  simp

/-- Imaginary part of a branch from-end complex power flow equals `d.qFr j t`. -/
theorem sFr_im (hcoord : IsCoordinateFeasible G d) {j : Device} (hj : j ∈ G.branchDevs)
    (t : Fin nTime) : (d.sFr j t).im = d.qFr j t := by
  rw [(((isCoordinateFeasible_iff G d).mp hcoord).2.2.2.1 j hj t).1]
  simp

/-- Real part of a branch to-end complex power flow equals `d.pTo j t`. -/
theorem sTo_re (hcoord : IsCoordinateFeasible G d) {j : Device} (hj : j ∈ G.branchDevs)
    (t : Fin nTime) : (d.sTo j t).re = d.pTo j t := by
  rw [(((isCoordinateFeasible_iff G d).mp hcoord).2.2.2.1 j hj t).2]
  simp

/-- Imaginary part of a branch to-end complex power flow equals `d.qTo j t`. -/
theorem sTo_im (hcoord : IsCoordinateFeasible G d) {j : Device} (hj : j ∈ G.branchDevs)
    (t : Fin nTime) : (d.sTo j t).im = d.qTo j t := by
  rw [(((isCoordinateFeasible_iff G d).mp hcoord).2.2.2.1 j hj t).2]
  simp

end Extraction

end Coordinates

/-! ### AC Power Flow Equations and Nodal Complex Balance -/

section PowerFlow

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

/-- Base-case AC power flow and Kirchhoff nodal complex power balance feasibility.

For every AC branch `j ∈ G.acDevs` and interval `t`, the non-degeneracy condition `d.tau j t ≠ 0`
ensures `d.nu j t ≠ 0` under `IsCoordinateFeasible`, so the transformer-scaled terminal voltage
`d.w (G.fromBus j) t / d.nu j t` is well-defined away from zero winding ratio. -/
def IsPowerFlowFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ j ∈ G.shDevs, ∀ t : Fin nTime,
    d.sDev j t = shuntPower (G.yShunt j) (d.u j t) (d.v (G.busOf j) t)) ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
      d.tau j t ≠ 0 ∧
        d.sFr j t = (d.u j t : ℂ) *
          acBranchFlow (d.w (G.fromBus j) t / d.nu j t) (d.w (G.toBus j) t)
            (G.ySeries j) (G.yFrom j) ∧
        d.sTo j t = (d.u j t : ℂ) *
          acBranchFlow (d.w (G.toBus j) t) (d.w (G.fromBus j) t / d.nu j t)
            (G.ySeries j) (G.yTo j)) ∧
    (∀ i : Bus, ∀ t : Fin nTime,
      (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.sDev j t) -
        (∑ j ∈ G.prDevs ∩ G.busDevs i, d.sDev j t) +
        (∑ j ∈ G.fromBranches i, d.sFr j t) +
        (∑ j ∈ G.toBranches i, d.sTo j t) = d.sBus i t)

/-- Definitional unfolding of `IsPowerFlowFeasible`. -/
lemma isPowerFlowFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsPowerFlowFeasible G d =
      ((∀ j ∈ G.shDevs, ∀ t : Fin nTime,
        d.sDev j t = shuntPower (G.yShunt j) (d.u j t) (d.v (G.busOf j) t)) ∧
        (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
          d.tau j t ≠ 0 ∧
            d.sFr j t = (d.u j t : ℂ) *
              acBranchFlow (d.w (G.fromBus j) t / d.nu j t) (d.w (G.toBus j) t)
                (G.ySeries j) (G.yFrom j) ∧
            d.sTo j t = (d.u j t : ℂ) *
              acBranchFlow (d.w (G.toBus j) t) (d.w (G.fromBus j) t / d.nu j t)
                (G.ySeries j) (G.yTo j)) ∧
        (∀ i : Bus, ∀ t : Fin nTime,
          (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.sDev j t) -
            (∑ j ∈ G.prDevs ∩ G.busDevs i, d.sDev j t) +
            (∑ j ∈ G.fromBranches i, d.sFr j t) +
            (∑ j ∈ G.toBranches i, d.sTo j t) = d.sBus i t)) := rfl

/-- Characterization of `IsPowerFlowFeasible`. -/
@[simp, grind =]
theorem isPowerFlowFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsPowerFlowFeasible G d ↔
      (∀ j ∈ G.shDevs, ∀ t : Fin nTime,
        d.sDev j t = shuntPower (G.yShunt j) (d.u j t) (d.v (G.busOf j) t)) ∧
        (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
          d.tau j t ≠ 0 ∧
            d.sFr j t = (d.u j t : ℂ) *
              acBranchFlow (d.w (G.fromBus j) t / d.nu j t) (d.w (G.toBus j) t)
                (G.ySeries j) (G.yFrom j) ∧
            d.sTo j t = (d.u j t : ℂ) *
              acBranchFlow (d.w (G.toBus j) t) (d.w (G.fromBus j) t / d.nu j t)
                (G.ySeries j) (G.yTo j)) ∧
        (∀ i : Bus, ∀ t : Fin nTime,
          (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.sDev j t) -
            (∑ j ∈ G.prDevs ∩ G.busDevs i, d.sDev j t) +
            (∑ j ∈ G.fromBranches i, d.sFr j t) +
            (∑ j ∈ G.toBranches i, d.sTo j t) = d.sBus i t) := Iff.rfl

private lemma mem_nonBranchDevs_of_mem_busDevs
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {i : Bus} {j : Device} (hj : j ∈ G.busDevs i) : j ∈ G.nonBranchDevs := by
  rw [mem_busDevs] at hj
  exact mem_nonBranchDevs.mpr hj.1

private lemma mem_branchDevs_of_mem_fromBranches
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {i : Bus} {j : Device} (hj : j ∈ G.fromBranches i) : j ∈ G.branchDevs := by
  rw [mem_fromBranches] at hj
  exact mem_branchDevs.mpr hj.1

private lemma mem_branchDevs_of_mem_toBranches
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {i : Bus} {j : Device} (hj : j ∈ G.toBranches i) : j ∈ G.branchDevs := by
  rw [mem_toBranches] at hj
  exact mem_branchDevs.mpr hj.1

/-- Nonzero winding ratio magnitude in `IsPowerFlowFeasible` ensures the complex winding ratio
`d.nu j t` is nonzero under `IsCoordinateFeasible`, guarding `d.w (G.fromBus j) t / d.nu j t`. -/
theorem nu_ne_zero {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    {j : Device} (hj : j ∈ G.acDevs) (t : Fin nTime) :
    d.nu j t ≠ 0 := by
  rw [((isCoordinateFeasible_iff G d).mp hcoord).2.2.2.2 j hj t]
  exact polarComplex_ne_zero (((isPowerFlowFeasible_iff G d).mp hpf).2.1 j hj t).1

/-- Nodal real power balance extracted from complex nodal balance and coordinate laws. -/
theorem nodal_real_balance_eq
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (i : Bus) (t : Fin nTime) :
    (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t) -
      (∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t) +
      (∑ j ∈ G.fromBranches i, d.pFr j t) +
      (∑ j ∈ G.toBranches i, d.pTo j t) = d.pBus i t := by
  have hbal := congrArg Complex.re (((isPowerFlowFeasible_iff G d).mp hpf).2.2 i t)
  simp only [Complex.add_re, Complex.sub_re, Complex.re_sum] at hbal
  rw [sBus_re hcoord i t] at hbal
  have h1 : ∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, (d.sDev j t).re =
      ∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.pDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_re hcoord (mem_nonBranchDevs_of_mem_busDevs (Finset.mem_inter.mp hj).2) t
  have h2 : ∑ j ∈ G.prDevs ∩ G.busDevs i, (d.sDev j t).re =
      ∑ j ∈ G.prDevs ∩ G.busDevs i, d.pDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_re hcoord (mem_nonBranchDevs_of_mem_busDevs (Finset.mem_inter.mp hj).2) t
  have h3 : ∑ j ∈ G.fromBranches i, (d.sFr j t).re = ∑ j ∈ G.fromBranches i, d.pFr j t :=
    Finset.sum_congr rfl fun j hj ↦ sFr_re hcoord (mem_branchDevs_of_mem_fromBranches hj) t
  have h4 : ∑ j ∈ G.toBranches i, (d.sTo j t).re = ∑ j ∈ G.toBranches i, d.pTo j t :=
    Finset.sum_congr rfl fun j hj ↦ sTo_re hcoord (mem_branchDevs_of_mem_toBranches hj) t
  rw [h1, h2, h3, h4] at hbal
  exact hbal

/-- Nodal reactive power balance extracted from complex nodal balance and coordinate laws. -/
theorem nodal_imag_balance_eq
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (i : Bus) (t : Fin nTime) :
    (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.qDev j t) -
      (∑ j ∈ G.prDevs ∩ G.busDevs i, d.qDev j t) +
      (∑ j ∈ G.fromBranches i, d.qFr j t) +
      (∑ j ∈ G.toBranches i, d.qTo j t) = d.qBus i t := by
  have hbal := congrArg Complex.im (((isPowerFlowFeasible_iff G d).mp hpf).2.2 i t)
  simp only [Complex.add_im, Complex.sub_im, Complex.im_sum] at hbal
  rw [sBus_im hcoord i t] at hbal
  have h1 : ∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, (d.sDev j t).im =
      ∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.qDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_im hcoord (mem_nonBranchDevs_of_mem_busDevs (Finset.mem_inter.mp hj).2) t
  have h2 : ∑ j ∈ G.prDevs ∩ G.busDevs i, (d.sDev j t).im =
      ∑ j ∈ G.prDevs ∩ G.busDevs i, d.qDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_im hcoord (mem_nonBranchDevs_of_mem_busDevs (Finset.mem_inter.mp hj).2) t
  have h3 : ∑ j ∈ G.fromBranches i, (d.sFr j t).im = ∑ j ∈ G.fromBranches i, d.qFr j t :=
    Finset.sum_congr rfl fun j hj ↦ sFr_im hcoord (mem_branchDevs_of_mem_fromBranches hj) t
  have h4 : ∑ j ∈ G.toBranches i, (d.sTo j t).im = ∑ j ∈ G.toBranches i, d.qTo j t :=
    Finset.sum_congr rfl fun j hj ↦ sTo_im hcoord (mem_branchDevs_of_mem_toBranches hj) t
  rw [h1, h2, h3, h4] at hbal
  exact hbal

end PowerFlow

/-! ### Base-Case Voltage-Angle Gauge Shift Invariance -/

section GaugeShift

section DefProj

variable {Bus Device Contingency Zone : Type*} {nTime : ℕ}

/-- Global base-case voltage-angle gauge shift rotating `d.θ i t` by `α t` and multiplying
`d.w i t` by `polarComplex 1 (α t)` at each time interval `t`, leaving all other fields fixed. -/
noncomputable def shiftBaseAngles
    (d : GridDecision Bus Device Contingency Zone nTime) (α : Fin nTime → ℝ) :
    GridDecision Bus Device Contingency Zone nTime :=
  { d with
    θ := fun i t ↦ d.θ i t + α t
    w := fun i t ↦ polarComplex 1 (α t) * d.w i t }

/-- Definitional unfolding of `shiftBaseAngles`. -/
lemma shiftBaseAngles_def (d : GridDecision Bus Device Contingency Zone nTime)
    (α : Fin nTime → ℝ) :
    shiftBaseAngles d α =
      { d with
        θ := fun i t ↦ d.θ i t + α t
        w := fun i t ↦ polarComplex 1 (α t) * d.w i t } := rfl

section SimpProjections

variable (d : GridDecision Bus Device Contingency Zone nTime) (α : Fin nTime → ℝ)

/-- Voltage magnitudes are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_v : (shiftBaseAngles d α).v = d.v := rfl
/-- Voltage angles shift additively by `α t` under `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_θ (i : Bus) (t : Fin nTime) :
    (shiftBaseAngles d α).θ i t = d.θ i t + α t := rfl
/-- Complex bus voltages rotate by `polarComplex 1 (α t)` under `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_w (i : Bus) (t : Fin nTime) :
    (shiftBaseAngles d α).w i t = polarComplex 1 (α t) * d.w i t := rfl
/-- Bus real imbalances are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pBus : (shiftBaseAngles d α).pBus = d.pBus := rfl
/-- Bus reactive imbalances are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_qBus : (shiftBaseAngles d α).qBus = d.qBus := rfl
/-- Bus complex imbalances are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_sBus : (shiftBaseAngles d α).sBus = d.sBus := rfl
/-- Device real powers are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pDev : (shiftBaseAngles d α).pDev = d.pDev := rfl
/-- Device reactive powers are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_qDev : (shiftBaseAngles d α).qDev = d.qDev := rfl
/-- Device complex powers are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_sDev : (shiftBaseAngles d α).sDev = d.sDev := rfl
/-- Branch from-end real flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pFr : (shiftBaseAngles d α).pFr = d.pFr := rfl
/-- Branch from-end reactive flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_qFr : (shiftBaseAngles d α).qFr = d.qFr := rfl
/-- Branch to-end real flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pTo : (shiftBaseAngles d α).pTo = d.pTo := rfl
/-- Branch to-end reactive flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_qTo : (shiftBaseAngles d α).qTo = d.qTo := rfl
/-- Branch from-end complex flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_sFr : (shiftBaseAngles d α).sFr = d.sFr := rfl
/-- Branch to-end complex flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_sTo : (shiftBaseAngles d α).sTo = d.sTo := rfl
/-- AC branch winding ratios are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_tau : (shiftBaseAngles d α).tau = d.tau := rfl
/-- AC branch phase shifts are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_phi : (shiftBaseAngles d α).phi = d.phi := rfl
/-- AC branch complex winding ratios are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_nu : (shiftBaseAngles d α).nu = d.nu := rfl
/-- Discrete device settings are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_u : (shiftBaseAngles d α).u = d.u := rfl
/-- Startup indicators are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_uSu : (shiftBaseAngles d α).uSu = d.uSu := rfl
/-- Shutdown indicators are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_uSd : (shiftBaseAngles d α).uSd = d.uSd := rfl
/-- Reserve provisions are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pRsv : (shiftBaseAngles d α).pRsv = d.pRsv := rfl
/-- Zonal reserve requirements are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pRsvReq : (shiftBaseAngles d α).pRsvReq = d.pRsvReq := rfl
/-- Zonal reserve shortages are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pRsvShort : (shiftBaseAngles d α).pRsvShort = d.pRsvShort := rfl
/-- Post-contingency angles are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_thetaCtg : (shiftBaseAngles d α).thetaCtg = d.thetaCtg := rfl
/-- Post-contingency flows are unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pCtg : (shiftBaseAngles d α).pCtg = d.pCtg := rfl
/-- Post-contingency system slack is unchanged by `shiftBaseAngles`. -/
@[simp] theorem shiftBaseAngles_pSlack : (shiftBaseAngles d α).pSlack = d.pSlack := rfl

end SimpProjections

end DefProj

section Invariance

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Complex and polar coordinate feasibility is invariant under base-case voltage-angle shifts. -/
theorem isCoordinateFeasible_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ)
    (hcoord : IsCoordinateFeasible G d) :
    IsCoordinateFeasible G (shiftBaseAngles d α) := by
  rw [isCoordinateFeasible_iff] at hcoord ⊢
  refine ⟨fun i t ↦ ?_, hcoord.2.1, hcoord.2.2.1, hcoord.2.2.2.1, hcoord.2.2.2.2⟩
  simp only [shiftBaseAngles_w, shiftBaseAngles_v, shiftBaseAngles_θ]
  rw [hcoord.1 i t, ← polarComplex_shift]

/-- AC power flow and nodal complex balance feasibility is invariant under base-case
voltage-angle gauge shifts. -/
theorem isPowerFlowFeasible_shiftBaseAngles [DecidableEq Bus]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ)
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d) :
    IsPowerFlowFeasible G (shiftBaseAngles d α) := by
  rw [isCoordinateFeasible_iff] at hcoord
  rw [isPowerFlowFeasible_iff] at hpf ⊢
  refine ⟨?_, fun j hj t ↦ ?_, ?_⟩
  · simpa using hpf.1
  · obtain ⟨htau, hsfr, hsto⟩ := hpf.2.1 j hj t
    have hnu := hcoord.2.2.2.2 j hj t
    have hfrom := hcoord.1 (G.fromBus j) t
    have hdiv :
        (polarComplex 1 (α t) * d.w (G.fromBus j) t) / d.nu j t =
          polarComplex 1 (α t) * (d.w (G.fromBus j) t / d.nu j t) := by
      rw [hfrom, hnu, ← polarComplex_shift, polarComplex_div_of_ne_zero htau,
        add_sub_right_comm, polarComplex_shift, ← polarComplex_div_of_ne_zero htau]
    refine ⟨htau, ?_, ?_⟩
    · simp only [shiftBaseAngles_sFr, shiftBaseAngles_u, shiftBaseAngles_w, shiftBaseAngles_nu]
      rw [hdiv, acBranchFlow_phase_shift_invariant, hsfr]
    · simp only [shiftBaseAngles_sTo, shiftBaseAngles_u, shiftBaseAngles_w, shiftBaseAngles_nu]
      rw [hdiv, acBranchFlow_phase_shift_invariant, hsto]
  · simpa using hpf.2.2

end Invariance

end GaugeShift

/-! ### Global Kirchhoff Conservation and Passive Transmission Loss Bounds -/

section GlobalBalance

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Bus] [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

/-- Global complex power conservation across all buses: the total nodal complex power imbalance
equals consumer plus shunt withdrawals minus producer injections plus total AC and DC branch
dissipation/absorption. -/
theorem sum_sBus_eq_global_balance
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hpf : IsPowerFlowFeasible G d) (t : Fin nTime) :
    ∑ i : Bus, d.sBus i t =
      (∑ j ∈ G.csDevs, d.sDev j t) + (∑ j ∈ G.shDevs, d.sDev j t) -
        (∑ j ∈ G.prDevs, d.sDev j t) +
        (∑ j ∈ G.acDevs, (d.sFr j t + d.sTo j t)) +
        (∑ j ∈ G.dcDevs, (d.sFr j t + d.sTo j t)) := by
  have hnodal : ∀ i ∈ (Finset.univ : Finset Bus),
      d.sBus i t =
        (∑ j ∈ (G.csDevs ∪ G.shDevs) ∩ G.busDevs i, d.sDev j t) -
          (∑ j ∈ G.prDevs ∩ G.busDevs i, d.sDev j t) +
          (∑ j ∈ G.fromBranches i, d.sFr j t) +
          (∑ j ∈ G.toBranches i, d.sTo j t) :=
    fun i _ ↦ (((isPowerFlowFeasible_iff G d).mp hpf).2.2 i t).symm
  rw [Finset.sum_congr rfl hnodal]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_busDevs_inter_eq_sum_nonBranch G (G.csDevs ∪ G.shDevs) (fun j ↦ d.sDev j t),
    sum_busDevs_inter_eq_sum_nonBranch G G.prDevs (fun j ↦ d.sDev j t),
    sum_fromBranches_eq_sum_branch G (fun j ↦ d.sFr j t),
    sum_toBranches_eq_sum_branch G (fun j ↦ d.sTo j t)]
  have hcsSh : (G.csDevs ∪ G.shDevs) ∩ G.nonBranchDevs = G.csDevs ∪ G.shDevs := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_union, mem_csDevs, mem_shDevs, mem_nonBranchDevs]
    tauto
  have hpr : G.prDevs ∩ G.nonBranchDevs = G.prDevs := by
    ext j
    simp only [Finset.mem_inter, mem_prDevs, mem_nonBranchDevs]
    tauto
  have hbr : G.branchDevs = G.acDevs ∪ G.dcDevs := by
    ext j
    simp only [Finset.mem_union, mem_branchDevs, mem_acDevs, mem_dcDevs]
  rw [hcsSh, hpr, hbr, Finset.sum_union (disjoint_csDevs_shDevs G),
    Finset.sum_union (disjoint_acDevs_dcDevs G), Finset.sum_union (disjoint_acDevs_dcDevs G)]
  ring

/-- Global real-power conservation when every DC branch is lossless (`pFr + pTo = 0`). -/
theorem sum_pBus_eq_global_real_balance
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (t : Fin nTime) (hdc : ∀ j ∈ G.dcDevs, d.pFr j t + d.pTo j t = 0) :
    ∑ i : Bus, d.pBus i t =
      (∑ j ∈ G.csDevs, d.pDev j t) + (∑ j ∈ G.shDevs, d.pDev j t) -
        (∑ j ∈ G.prDevs, d.pDev j t) +
        ∑ j ∈ G.acDevs, (d.pFr j t + d.pTo j t) := by
  have hre := congrArg Complex.re (sum_sBus_eq_global_balance hpf t)
  simp only [Complex.add_re, Complex.sub_re, Complex.re_sum] at hre
  have hbus : ∑ i : Bus, (d.sBus i t).re = ∑ i : Bus, d.pBus i t :=
    Finset.sum_congr rfl fun i _ ↦ sBus_re hcoord i t
  have hcs : ∑ j ∈ G.csDevs, (d.sDev j t).re = ∑ j ∈ G.csDevs, d.pDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_re hcoord (mem_nonBranchDevs.mpr (Or.inr (Or.inl (mem_csDevs.mp hj)))) t
  have hsh : ∑ j ∈ G.shDevs, (d.sDev j t).re = ∑ j ∈ G.shDevs, d.pDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_re hcoord (mem_nonBranchDevs.mpr (Or.inr (Or.inr (mem_shDevs.mp hj)))) t
  have hpr : ∑ j ∈ G.prDevs, (d.sDev j t).re = ∑ j ∈ G.prDevs, d.pDev j t :=
    Finset.sum_congr rfl fun j hj ↦
      sDev_re hcoord (mem_nonBranchDevs.mpr (Or.inl (mem_prDevs.mp hj))) t
  have hac : ∑ j ∈ G.acDevs, ((d.sFr j t).re + (d.sTo j t).re) =
      ∑ j ∈ G.acDevs, (d.pFr j t + d.pTo j t) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjbr : j ∈ G.branchDevs := mem_branchDevs.mpr (Or.inl (mem_acDevs.mp hj))
    rw [sFr_re hcoord hjbr t, sTo_re hcoord hjbr t]
  have hdc_zero : ∑ j ∈ G.dcDevs, ((d.sFr j t).re + (d.sTo j t).re) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjbr : j ∈ G.branchDevs := mem_branchDevs.mpr (Or.inr (mem_dcDevs.mp hj))
    rw [sFr_re hcoord hjbr t, sTo_re hcoord hjbr t]
    exact hdc j hj
  rw [hbus, hcs, hsh, hpr, hac, hdc_zero, add_zero] at hre
  exact hre

end GlobalBalance

section PassiveBounds

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

/-- Every passive shunt with nonnegative activated step count has nonnegative real power
withdrawal. -/
theorem shunt_pDev_nonneg
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (hpass : IsPassiveNetwork G) {j : Device} (hj : j ∈ G.shDevs)
    (t : Fin nTime) (hu : 0 ≤ d.u j t) :
    0 ≤ d.pDev j t := by
  have hjnb : j ∈ G.nonBranchDevs := mem_nonBranchDevs.mpr (Or.inr (Or.inr (mem_shDevs.mp hj)))
  rw [← sDev_re hcoord hjnb t, ((isPowerFlowFeasible_iff G d).mp hpf).1 j hj t]
  exact shuntPower_re_nonneg (((isPassiveNetwork_iff G).mp hpass).1 j (mem_shDevs.mp hj)) hu

/-- Every passive AC branch with nonnegative status has nonnegative total active power loss
`d.pFr j t + d.pTo j t`. -/
theorem acBranch_loss_nonneg
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (hpass : IsPassiveNetwork G) {j : Device} (hj : j ∈ G.acDevs)
    (t : Fin nTime) (hu : 0 ≤ d.u j t) :
    0 ≤ d.pFr j t + d.pTo j t := by
  have hjbr : j ∈ G.branchDevs := mem_branchDevs.mpr (Or.inl (mem_acDevs.mp hj))
  obtain ⟨-, hsfr, hsto⟩ := ((isPowerFlowFeasible_iff G d).mp hpf).2.1 j hj t
  rw [← sFr_re hcoord hjbr t, ← sTo_re hcoord hjbr t, hsfr, hsto]
  have hmul_re : ∀ (k : ℤ) (z : ℂ), ((k : ℂ) * z).re = (k : ℝ) * z.re := by
    intro k z
    rw [← Complex.ofReal_intCast k, Complex.re_ofReal_mul]
  rw [hmul_re, hmul_re, ← mul_add]
  obtain ⟨hYsr, hYfr, hYto⟩ := ((isPassiveNetwork_iff G).mp hpass).2 j (mem_acDevs.mp hj)
  have hloss := acBranchFlow_loss_re_nonneg (w := d.w (G.fromBus j) t / d.nu j t)
    (w' := d.w (G.toBus j) t) hYsr hYfr hYto
  have hu' : (0 : ℝ) ≤ (d.u j t : ℝ) := by exact_mod_cast hu
  exact mul_nonneg hu' hloss

/-- Passive network transmission loss bound: on a passive network with lossless DC branches and
nonnegative AC/shunt discrete settings, total producer generation minus total consumer withdrawal
is bounded below by the negative total bus imbalance. -/
theorem sum_producer_sub_consumer_ge_of_passive [Fintype Bus]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (hpass : IsPassiveNetwork G) (t : Fin nTime)
    (hdc : ∀ j ∈ G.dcDevs, d.pFr j t + d.pTo j t = 0)
    (huAc : ∀ j ∈ G.acDevs, 0 ≤ d.u j t)
    (huSh : ∀ j ∈ G.shDevs, 0 ≤ d.u j t) :
    -∑ i : Bus, d.pBus i t ≤
      (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) := by
  have hbal := sum_pBus_eq_global_real_balance hcoord hpf t hdc
  have hsh : 0 ≤ ∑ j ∈ G.shDevs, d.pDev j t :=
    Finset.sum_nonneg fun j hj ↦ shunt_pDev_nonneg hcoord hpf hpass hj t (huSh j hj)
  have hac : 0 ≤ ∑ j ∈ G.acDevs, (d.pFr j t + d.pTo j t) :=
    Finset.sum_nonneg fun j hj ↦ acBranch_loss_nonneg hcoord hpf hpass hj t (huAc j hj)
  linarith

/-- On a passive network with zero nodal real-power imbalance across all buses, total consumer
real-power withdrawal cannot exceed total producer real-power injection. -/
theorem sum_consumer_le_sum_producer_of_zero_imbalance [Finite Bus]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hcoord : IsCoordinateFeasible G d) (hpf : IsPowerFlowFeasible G d)
    (hpass : IsPassiveNetwork G) (t : Fin nTime)
    (hbal : ∀ i : Bus, d.pBus i t = 0)
    (hdc : ∀ j ∈ G.dcDevs, d.pFr j t + d.pTo j t = 0)
    (huAc : ∀ j ∈ G.acDevs, 0 ≤ d.u j t)
    (huSh : ∀ j ∈ G.shDevs, 0 ≤ d.u j t) :
    ∑ j ∈ G.csDevs, d.pDev j t ≤ ∑ j ∈ G.prDevs, d.pDev j t := by
  let fBus : Fintype Bus := Fintype.ofFinite Bus
  have hbound := @sum_producer_sub_consumer_ge_of_passive
    Bus Device Contingency Zone Constraint nTime _ _ _ fBus G d hcoord hpf hpass t hdc huAc huSh
  have hzero : @Finset.sum Bus ℝ _ (@Finset.univ Bus fBus) (fun i ↦ d.pBus i t) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hbal i
  linarith

end PassiveBounds

/-! ### Non-Degenerate Fin 3 AC+DC+Shunt Power-Balance Witness -/

section Witness

private def witnessKind : Fin 5 → DeviceKind
  | 0 => .producer
  | 1 => .consumer
  | 2 => .shunt
  | 3 => .acBranch
  | 4 => .dcBranch

private def witnessBusOf : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 2
  | _ => 1

private def witnessFromBus : Fin 5 → Fin 3
  | 3 => 0
  | 4 => 1
  | _ => 0

private def witnessToBus : Fin 5 → Fin 3
  | 3 => 1
  | 4 => 2
  | _ => 1

private noncomputable def fin3BalanceGrid :
    GridNetwork (Fin 3) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1 where
  deviceKind := witnessKind
  busOf := witnessBusOf
  fromBus := witnessFromBus
  toBus := witnessToBus
  outagedBranch := fun _ ↦ 3
  inZoneDevs := fun _ ↦ {0, 1}
  mustRun := fun _ ↦ {0}
  forcedOutage := fun _ ↦ ∅
  downtimeWindow := fun _ _ ↦ ∅
  uptimeWindow := fun _ _ ↦ ∅
  suConstraints := fun _ ↦ {0}
  sdConstraints := fun _ ↦ {0}
  enConstraints := fun _ ↦ {0}
  suWindow := fun _ ↦ Finset.univ
  sdWindow := fun _ ↦ Finset.univ
  initStatus := fun _ ↦ 1
  shuntMin := fun _ ↦ 0
  shuntMax := fun _ ↦ 2
  tauMin := fun _ ↦ 0.9
  tauMax := fun _ ↦ 1.1
  phiMin := fun _ ↦ -0.2
  phiMax := fun _ ↦ 0.2
  dcPMax := fun _ ↦ 10
  dcQMinFr := fun _ ↦ -10
  dcQMaxFr := fun _ ↦ 10
  dcQMinTo := fun _ ↦ -10
  dcQMaxTo := fun _ ↦ 10
  vMin := fun _ ↦ 0.9
  vMax := fun _ ↦ 1.1
  suMax := fun _ _ ↦ 1
  sdMax := fun _ _ ↦ 1
  pMin := fun _ _ ↦ 0
  pMax := fun _ _ ↦ 10
  qMin := fun _ _ ↦ -10
  qMax := fun _ _ ↦ 10
  rsvMax := fun _ _ ↦ 5
  initPower := fun _ ↦ 1
  rampUp := fun _ ↦ 10
  rampDown := fun _ ↦ 10
  rampSu := fun _ ↦ 10
  rampSd := fun _ ↦ 10
  yShunt := fun _ ↦ (1 / 10 : ℂ) + (-1 / 2 : ℂ) * Complex.I
  ySeries := fun _ ↦ (1 : ℂ) + (-2 : ℂ) * Complex.I
  yFrom := fun _ ↦ (1 / 10 : ℂ) + (1 / 5 : ℂ) * Complex.I
  yTo := fun _ ↦ (1 / 10 : ℂ) + (1 / 5 : ℂ) * Complex.I
  bSeries := fun _ ↦ -2
  slackFactor := fun _ ↦ 1 / 3
  duration := fun _ ↦ 1
  rsvCost := fun _ ↦ 1
  suCost := fun _ ↦ 10
  sdCost := fun _ ↦ 5
  onCost := fun _ ↦ 2
  pPenalty := 1000
  qPenalty := 1000
  sPenalty := 1000
  swCost := 10
  enPenalty := 500
  zoneRsvPenalty := fun _ ↦ 500
  reserveFactor := fun _ ↦ 0.1
  sMax := fun _ ↦ 20
  sMaxCtg := fun _ ↦ 25
  enConst := fun _ _ ↦ 0
  enCoeff := fun _ _ _ ↦ 1
  energyFn := fun _ _ p ↦ 20 * p
  energyDomMin := fun _ _ ↦ 0
  energyDomMax := fun _ _ ↦ 10

private noncomputable def fin3BalanceDecision :
    GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 1 where
  v := fun _ _ ↦ 1
  θ := fun i _ ↦ match i with
    | 0 => Real.pi
    | 1 => Real.pi / 2
    | 2 => -(Real.pi / 2)
  w := fun i _ ↦ match i with
    | 0 => -1
    | 1 => Complex.I
    | 2 => -Complex.I
  pBus := fun _ _ ↦ 0
  qBus := fun _ _ ↦ 0
  sBus := fun _ _ ↦ 0
  pDev := fun j _ ↦ match j with
    | 0 => 31 / 10
    | 1 => 4 / 5
    | 2 => 1 / 10
    | _ => 0
  qDev := fun j _ ↦ match j with
    | 0 => 4 / 5
    | 1 => 0
    | 2 => 1 / 2
    | _ => 0
  sDev := fun j _ ↦ match j with
    | 0 => (31 / 10 : ℂ) + (4 / 5 : ℂ) * Complex.I
    | 1 => (4 / 5 : ℂ)
    | 2 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I
    | _ => 0
  pFr := fun j _ ↦ match j with
    | 3 => 31 / 10
    | 4 => 4 / 5
    | _ => 0
  qFr := fun j _ ↦ match j with
    | 3 => 4 / 5
    | 4 => -(33 / 10)
    | _ => 0
  pTo := fun j _ ↦ match j with
    | 3 => -(9 / 10)
    | 4 => -(4 / 5)
    | _ => 0
  qTo := fun j _ ↦ match j with
    | 3 => 14 / 5
    | 4 => 0
    | _ => 0
  sFr := fun j _ ↦ match j with
    | 3 => (31 / 10 : ℂ) + (4 / 5 : ℂ) * Complex.I
    | 4 => (4 / 5 : ℂ) - (33 / 10 : ℂ) * Complex.I
    | _ => 0
  sTo := fun j _ ↦ match j with
    | 3 => -(9 / 10 : ℂ) + (14 / 5 : ℂ) * Complex.I
    | 4 => -(4 / 5 : ℂ)
    | _ => 0
  tau := fun _ _ ↦ 1
  phi := fun _ _ ↦ 0
  nu := fun _ _ ↦ 1
  u := fun _ _ ↦ 1
  uSu := fun _ _ ↦ 0
  uSd := fun _ _ ↦ 0
  pRsv := fun _ _ ↦ 0
  pRsvReq := fun _ _ ↦ 0
  pRsvShort := fun _ _ ↦ 0
  thetaCtg := fun _ _ _ ↦ 0
  pCtg := fun _ _ _ ↦ 0
  pSlack := fun _ ↦ 0

private lemma fin3BalanceGrid_busDevs (i : Fin 3) :
    fin3BalanceGrid.busDevs i = match i with | 0 => {0} | 1 => {2} | 2 => {1} := by
  ext j
  rw [mem_busDevs]
  fin_cases i <;> fin_cases j <;> simp [fin3BalanceGrid, witnessKind, witnessBusOf]

private lemma fin3BalanceGrid_fromBranches (i : Fin 3) :
    fin3BalanceGrid.fromBranches i = match i with | 0 => {3} | 1 => {4} | 2 => ∅ := by
  ext j
  rw [mem_fromBranches]
  fin_cases i <;> fin_cases j <;> simp [fin3BalanceGrid, witnessKind, witnessFromBus]

private lemma fin3BalanceGrid_toBranches (i : Fin 3) :
    fin3BalanceGrid.toBranches i = match i with | 0 => ∅ | 1 => {3} | 2 => {4} := by
  ext j
  rw [mem_toBranches]
  fin_cases i <;> fin_cases j <;> simp [fin3BalanceGrid, witnessKind, witnessToBus]

/-- Non-degenerate 3-bus AC+DC+shunt power-balance witness at `t = 0`: 1 producer, 1 consumer,
1 passive shunt, 1 resistive pi-model AC branch, and 1 lossless DC branch with nonzero bus angles,
zero nodal imbalance, and strictly positive AC loss `11 / 5` making `pDev producer > pDev consumer`.
-/
theorem exists_fin3_acDcShunt_powerBalance_witness :
    ∃ (G : GridNetwork (Fin 3) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1)
      (d : GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 1),
      G.prDevs = {0} ∧ G.csDevs = {1} ∧ G.shDevs = {2} ∧
      G.acDevs = {3} ∧ G.dcDevs = {4} ∧
      IsPassiveNetwork G ∧
      IsCoordinateFeasible G d ∧
      IsPowerFlowFeasible G d ∧
      (∀ i : Fin 3, d.θ i 0 ≠ 0) ∧
      (∀ j ∈ G.dcDevs, d.pFr j 0 + d.pTo j 0 = 0) ∧
      (∀ i : Fin 3, d.pBus i 0 = 0 ∧ d.qBus i 0 = 0) ∧
      0 < ∑ j ∈ G.acDevs, (d.pFr j 0 + d.pTo j 0) ∧
      0 < d.pDev 1 0 ∧ d.pDev 1 0 < d.pDev 0 0 := by
  have hpr : fin3BalanceGrid.prDevs = {0} := by
    ext j; rw [mem_prDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hcs : fin3BalanceGrid.csDevs = {1} := by
    ext j; rw [mem_csDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hsh : fin3BalanceGrid.shDevs = {2} := by
    ext j; rw [mem_shDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hac : fin3BalanceGrid.acDevs = {3} := by
    ext j; rw [mem_acDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hdcSet : fin3BalanceGrid.dcDevs = {4} := by
    ext j; rw [mem_dcDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hpass : IsPassiveNetwork fin3BalanceGrid := by
    rw [isPassiveNetwork_iff]
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ⟨?_, ?_, ?_⟩⟩ <;>
      · dsimp [fin3BalanceGrid]; norm_num
  have hcoord : IsCoordinateFeasible fin3BalanceGrid fin3BalanceDecision := by
    rw [isCoordinateFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
    · fin_cases t
      fin_cases i <;>
        · apply Complex.ext <;> simp [fin3BalanceDecision]
    · fin_cases t; fin_cases i <;> simp [fin3BalanceDecision]
    · fin_cases t
      rw [mem_nonBranchDevs] at hj
      fin_cases j
      · simp [fin3BalanceDecision, mul_comm]
      · simp [fin3BalanceDecision]
      · simp [fin3BalanceDecision, mul_comm]
      · simp [fin3BalanceGrid, witnessKind] at hj
      · simp [fin3BalanceGrid, witnessKind] at hj
    · fin_cases t
      rw [mem_branchDevs] at hj
      fin_cases j
      · simp [fin3BalanceGrid, witnessKind] at hj
      · simp [fin3BalanceGrid, witnessKind] at hj
      · simp [fin3BalanceGrid, witnessKind] at hj
      · constructor <;>
          · apply Complex.ext <;> simp [fin3BalanceDecision]
      · constructor <;>
          · apply Complex.ext <;> simp [fin3BalanceDecision]
    · fin_cases t
      rw [mem_acDevs] at hj
      fin_cases j <;> simp [fin3BalanceGrid, witnessKind] at hj
      simp [fin3BalanceDecision]
  have hpf : IsPowerFlowFeasible fin3BalanceGrid fin3BalanceDecision := by
    rw [isPowerFlowFeasible_iff]
    refine ⟨fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
    · fin_cases t
      rw [hsh, Finset.mem_singleton] at hj
      subst hj
      rw [shuntPower_def]
      apply Complex.ext
      · simp [fin3BalanceGrid, fin3BalanceDecision, witnessBusOf]
      · simp [fin3BalanceGrid, fin3BalanceDecision, witnessBusOf]
        norm_num
    · fin_cases t
      rw [hac, Finset.mem_singleton] at hj
      subst hj
      refine ⟨by norm_num [fin3BalanceDecision], ?_, ?_⟩
      · rw [acBranchFlow_def]
        apply Complex.ext <;>
          · simp [fin3BalanceGrid, fin3BalanceDecision, witnessFromBus, witnessToBus]
            norm_num
      · rw [acBranchFlow_def]
        apply Complex.ext
        · simp [fin3BalanceGrid, fin3BalanceDecision, witnessFromBus, witnessToBus]
          norm_num
        · simp [fin3BalanceGrid, fin3BalanceDecision, witnessFromBus, witnessToBus]
          norm_num
    · fin_cases t
      rw [hcs, hsh, hpr, fin3BalanceGrid_busDevs, fin3BalanceGrid_fromBranches,
        fin3BalanceGrid_toBranches]
      fin_cases i
      · apply Complex.ext <;> simp [fin3BalanceDecision]
      · apply Complex.ext
        · simp [fin3BalanceDecision]
          norm_num
        · simp [fin3BalanceDecision]
          norm_num
      · apply Complex.ext
        · simp [fin3BalanceDecision]
        · simp [fin3BalanceDecision]
  refine ⟨fin3BalanceGrid, fin3BalanceDecision, hpr, hcs, hsh, hac, hdcSet,
    hpass, hcoord, hpf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [fin3BalanceDecision, Real.pi_ne_zero]
  · intro j hj
    rw [hdcSet, Finset.mem_singleton] at hj
    subst hj
    norm_num [fin3BalanceDecision]
  · intro i
    fin_cases i <;> simp [fin3BalanceDecision]
  · rw [hac, Finset.sum_singleton]
    norm_num [fin3BalanceDecision]
  · norm_num [fin3BalanceDecision]
  · norm_num [fin3BalanceDecision]

end Witness

end Papers.arxiv_2411_12033
