module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Silva, Alexandre Moreira, Miguel
   Heleno, Andre Luis Marcato, "Boundary Technology Costs for Economic Viability of
   Long-Duration Energy Storage Systems", arXiv:2401.13163 (v1), https://arxiv.org/abs/2401.13163v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Power System Parameters, Decision Space, and Baseline Expenditure Objective

This module defines the power system asset sets and physical/economic parameters, standing physical
regularity conditions, the investment and hourly dispatch decision vector space, and the baseline
annual expenditure objective from Nomenclature and Section II-A of Silva, Moreira, Heleno, and
Marcato (`arXiv:2401.13163v1`).

## Main declarations

- `Papers.arxiv_2401_13163.PowerGrid`, `Papers.arxiv_2401_13163.IsWellFormedGrid`: power system
  parameters, derived asset subsets (`firmFixedGen`, `renewFixedGen`, `renewCandGen`, `firmCandGen`,
  `shortFixedSt`, `longCandSt`, `shortCandSt`), and standing physical regularity conditions.
- `Papers.arxiv_2401_13163.DispatchPlan`, `Papers.arxiv_2401_13163.PlanCoord`: decision vector
  space with `AddCommGroup` and `Module ℝ` instances and coordinate linear equivalence
  `DispatchPlan.equivPi`.
- `Papers.arxiv_2401_13163.fixedFomCost`, `Papers.arxiv_2401_13163.baselineCost`,
  `Papers.arxiv_2401_13163.variableCostLM`, `Papers.arxiv_2401_13163.baselineCost_combo`:
  baseline expenditure objective and its exact affine decomposition.

## Source correspondence

- `arXiv:2401.13163v1`, Nomenclature and Section II-A: `PowerGrid`, `IsWellFormedGrid`,
  `DispatchPlan`.
- `\label{BaselineModel_v1_1}`: `fixedFomCost`, `baselineCost`, `variableCostLM`,
  `baselineCost_eq_variableCostLM_add_fixedFomCost`, `baselineCost_combo`.

## Formalization Notes

- Equation `\eqref{BaselineModel_v1_1}` sums $C^{\mathrm{up}}_{gt} r^{\mathrm{up}}_{gt}$ over all
  $g \in G$, whereas the generator reserve bounds constrain $r^{\mathrm{up}}_{gt}$ only on
  $G^{\mathrm{firm}} \cup (G^{\mathrm{renew}} \cap G^{\mathrm{res,providers}})$; see
  `README.md#formalization-notes` for details and counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13163

/-! ### Power grid parameters, asset subsets, and standing regularity -/

/-- Physical and economic parameters of a power system over generator index type `G`, storage index
type `H`, and `T` time periods. -/
@[ext]
structure PowerGrid (G H : Type*) (T : ℕ) where
  /-- Candidate generators eligible for capacity investment ($G^{\mathrm{cand}}$). -/
  candGen : Finset G
  /-- Fixed existing generators ($G^{\mathrm{fixed}}$). -/
  fixedGen : Finset G
  /-- Dispatchable firm generators ($G^{\mathrm{firm}}$). -/
  firmGen : Finset G
  /-- Renewable generators ($G^{\mathrm{renew}}$). -/
  renewGen : Finset G
  /-- Generators eligible to provide upward reserve ($G^{\mathrm{res,providers}}$). -/
  resProviders : Finset G
  /-- Candidate storage systems eligible for capacity investment ($H^{\mathrm{cand}}$). -/
  candSt : Finset H
  /-- Fixed existing storage systems ($H^{\mathrm{fixed}}$). -/
  fixedSt : Finset H
  /-- Long-duration energy storage systems ($H^{\mathrm{long}}$). -/
  longSt : Finset H
  /-- Short-duration energy storage systems ($H^{\mathrm{short}}$). -/
  shortSt : Finset H
  /-- Round-trip efficiency $\eta_h$. -/
  eta : H → ℝ
  /-- System power imbalance penalty cost $C^I$. -/
  cImbalance : ℝ
  /-- System upward reserve shortage penalty cost $C^{\mathrm{short}}$. -/
  cShortage : ℝ
  /-- Equivalent annual investment cost of candidate generator $C^{\mathrm{inv,gen}}_g$. -/
  cInvGen : G → ℝ
  /-- Annual fixed operation and maintenance cost of generator $C^{\mathrm{fom,gen}}_g$. -/
  cFomGen : G → ℝ
  /-- Annual fixed operation and maintenance power cost of storage $C^{\mathrm{fom,st,power}}_h$. -/
  cFomStPower : H → ℝ
  /-- Variable generation cost $C^p_{gt}$. -/
  cGen : G → Fin T → ℝ
  /-- Equivalent annual energy capacity investment cost of storage $C^{\mathrm{st,energy}}_h$. -/
  cStEnergy : H → ℝ
  /-- Equivalent annual power capacity investment cost of storage $C^{\mathrm{st,power}}_h$. -/
  cStPower : H → ℝ
  /-- Upward reserve provision cost $C^{\mathrm{up}}_{gt}$. -/
  cUp : G → Fin T → ℝ
  /-- Renewable capacity availability factor $f^{\mathrm{available}}_{gt}$. -/
  fAvailable : G → Fin T → ℝ
  /-- System demand $D_t$. -/
  demand : Fin T → ℝ
  /-- Installed generation capacity $\overline{P}_g$ of existing generator $g$. -/
  pMax : G → ℝ
  /-- Maximum charging and discharging power $\overline{P}^{\mathrm{st,power}}_h$ of existing
  storage $h$. -/
  pStMax : H → ℝ
  /-- Initial maximum charging and discharging power $\overline{P}^{\mathrm{st,power,ini}}_h$ of
  candidate storage $h$. -/
  pStIni : H → ℝ
  /-- Maximum upward reserve fraction $\overline{R}^{\mathrm{up,factor}}_g$. -/
  rUpFactor : G → ℝ
  /-- Minimum system upward reserve requirement $r^{\mathrm{up,min}}_t$. -/
  rUpMin : Fin T → ℝ
  /-- Ramp-down capability fraction $\mathrm{RD}^{\mathrm{factor}}_g$. -/
  rdFactor : G → ℝ
  /-- Ramp-up capability fraction $\mathrm{RU}^{\mathrm{factor}}_g$. -/
  ruFactor : G → ℝ
  /-- Storage energy-to-power duration $\overline{S}_h$. -/
  duration : H → ℝ
  /-- Minimum state-of-charge bound $\underline{V}_h$. -/
  vMin : H → ℝ
  /-- Maximum state-of-charge bound $\overline{V}_h$ of existing storage $h$. -/
  vMax : H → ℝ
  /-- Pre-investment maximum state-of-charge bound $\overline{V}^{\mathrm{ini}}_h$ of candidate
  storage $h$. -/
  vIniMax : H → ℝ
  /-- Maximum generation capacity investment limit $\overline{x}^{\mathrm{inv,gen}}_g$. -/
  xInvGenMax : G → ℝ
  /-- Minimum capacity retirement fraction $\underline{x}^{\mathrm{ret,gen}}_g$. -/
  xRetGenMin : G → ℝ
  /-- Maximum capacity retirement fraction $\overline{x}^{\mathrm{ret,gen}}_g$. -/
  xRetGenMax : G → ℝ
  /-- Maximum energy capacity investment limit $\overline{x}^{\mathrm{st,energy}}_h$. -/
  xStEnergyMax : H → ℝ
  /-- Maximum power capacity investment limit $\overline{x}^{\mathrm{st,power}}_h$. -/
  xStPowerMax : H → ℝ

section GridSubsets
variable {G H : Type*} {T : ℕ}

/-- Existing firm generators $G^{\mathrm{firm,fixed}} = G^{\mathrm{firm}} \cap G^{\mathrm{fixed}}$.
-/
def PowerGrid.firmFixedGen (grid : PowerGrid G H T) : Finset G :=
  @Finset.filter G (· ∈ grid.fixedGen) (fun _ ↦ Classical.propDecidable _) grid.firmGen
lemma PowerGrid.firmFixedGen_def (grid : PowerGrid G H T) : grid.firmFixedGen =
    @Finset.filter G (· ∈ grid.fixedGen) (fun _ ↦ Classical.propDecidable _) grid.firmGen := by rfl
@[simp, grind =] lemma PowerGrid.mem_firmFixedGen {grid : PowerGrid G H T} {g : G} :
    g ∈ grid.firmFixedGen ↔ g ∈ grid.firmGen ∧ g ∈ grid.fixedGen := by
  simp [PowerGrid.firmFixedGen_def]

/-- Existing renewable generators $G^{\mathrm{renew,fixed}} = G^{\mathrm{renew}} \cap
G^{\mathrm{fixed}}$. -/
def PowerGrid.renewFixedGen (grid : PowerGrid G H T) : Finset G :=
  @Finset.filter G (· ∈ grid.fixedGen) (fun _ ↦ Classical.propDecidable _) grid.renewGen
lemma PowerGrid.renewFixedGen_def (grid : PowerGrid G H T) : grid.renewFixedGen =
    @Finset.filter G (· ∈ grid.fixedGen) (fun _ ↦ Classical.propDecidable _) grid.renewGen := by rfl
@[simp, grind =] lemma PowerGrid.mem_renewFixedGen {grid : PowerGrid G H T} {g : G} :
    g ∈ grid.renewFixedGen ↔ g ∈ grid.renewGen ∧ g ∈ grid.fixedGen := by
  simp [PowerGrid.renewFixedGen_def]

/-- Candidate renewable generators $G^{\mathrm{renew,cand}} = G^{\mathrm{renew}} \cap
G^{\mathrm{cand}}$. -/
def PowerGrid.renewCandGen (grid : PowerGrid G H T) : Finset G :=
  @Finset.filter G (· ∈ grid.candGen) (fun _ ↦ Classical.propDecidable _) grid.renewGen
lemma PowerGrid.renewCandGen_def (grid : PowerGrid G H T) : grid.renewCandGen =
    @Finset.filter G (· ∈ grid.candGen) (fun _ ↦ Classical.propDecidable _) grid.renewGen := by rfl
@[simp, grind =] lemma PowerGrid.mem_renewCandGen {grid : PowerGrid G H T} {g : G} :
    g ∈ grid.renewCandGen ↔ g ∈ grid.renewGen ∧ g ∈ grid.candGen := by
  simp [PowerGrid.renewCandGen_def]

/-- Candidate firm generators $G^{\mathrm{firm,cand}} = G^{\mathrm{firm}} \cap G^{\mathrm{cand}}$.
-/
def PowerGrid.firmCandGen (grid : PowerGrid G H T) : Finset G :=
  @Finset.filter G (· ∈ grid.candGen) (fun _ ↦ Classical.propDecidable _) grid.firmGen
lemma PowerGrid.firmCandGen_def (grid : PowerGrid G H T) : grid.firmCandGen =
    @Finset.filter G (· ∈ grid.candGen) (fun _ ↦ Classical.propDecidable _) grid.firmGen := by rfl
@[simp, grind =] lemma PowerGrid.mem_firmCandGen {grid : PowerGrid G H T} {g : G} :
    g ∈ grid.firmCandGen ↔ g ∈ grid.firmGen ∧ g ∈ grid.candGen := by
  simp [PowerGrid.firmCandGen_def]

/-- Existing short-duration storage systems $H^{\mathrm{short,fixed}} = H^{\mathrm{short}} \cap
H^{\mathrm{fixed}}$. -/
def PowerGrid.shortFixedSt (grid : PowerGrid G H T) : Finset H :=
  @Finset.filter H (· ∈ grid.fixedSt) (fun _ ↦ Classical.propDecidable _) grid.shortSt
lemma PowerGrid.shortFixedSt_def (grid : PowerGrid G H T) : grid.shortFixedSt =
    @Finset.filter H (· ∈ grid.fixedSt) (fun _ ↦ Classical.propDecidable _) grid.shortSt := by rfl
@[simp, grind =] lemma PowerGrid.mem_shortFixedSt {grid : PowerGrid G H T} {h : H} :
    h ∈ grid.shortFixedSt ↔ h ∈ grid.shortSt ∧ h ∈ grid.fixedSt := by
  simp [PowerGrid.shortFixedSt_def]

/-- Candidate long-duration storage systems $H^{\mathrm{long,cand}} = H^{\mathrm{long}} \cap
H^{\mathrm{cand}}$. -/
def PowerGrid.longCandSt (grid : PowerGrid G H T) : Finset H :=
  @Finset.filter H (· ∈ grid.candSt) (fun _ ↦ Classical.propDecidable _) grid.longSt
lemma PowerGrid.longCandSt_def (grid : PowerGrid G H T) : grid.longCandSt =
    @Finset.filter H (· ∈ grid.candSt) (fun _ ↦ Classical.propDecidable _) grid.longSt := by rfl
@[simp, grind =] lemma PowerGrid.mem_longCandSt {grid : PowerGrid G H T} {h : H} :
    h ∈ grid.longCandSt ↔ h ∈ grid.longSt ∧ h ∈ grid.candSt := by
  simp [PowerGrid.longCandSt_def]

/-- Candidate short-duration storage systems $H^{\mathrm{short,cand}} = H^{\mathrm{short}} \cap
H^{\mathrm{cand}}$. -/
def PowerGrid.shortCandSt (grid : PowerGrid G H T) : Finset H :=
  @Finset.filter H (· ∈ grid.candSt) (fun _ ↦ Classical.propDecidable _) grid.shortSt
lemma PowerGrid.shortCandSt_def (grid : PowerGrid G H T) : grid.shortCandSt =
    @Finset.filter H (· ∈ grid.candSt) (fun _ ↦ Classical.propDecidable _) grid.shortSt := by rfl
@[simp, grind =] lemma PowerGrid.mem_shortCandSt {grid : PowerGrid G H T} {h : H} :
    h ∈ grid.shortCandSt ↔ h ∈ grid.shortSt ∧ h ∈ grid.candSt := by
  simp [PowerGrid.shortCandSt_def]

end GridSubsets

section WellFormedGrid
variable {G H : Type*} {T : ℕ}

/-- Standing physical parameter bounds and asset-set partition conditions for a power grid. -/
def IsWellFormedGrid (grid : PowerGrid G H T) : Prop :=
  (∀ g : G, g ∈ grid.candGen ↔ g ∉ grid.fixedGen) ∧
    (∀ g : G, g ∈ grid.firmGen ↔ g ∉ grid.renewGen) ∧
    (∀ h : H, h ∈ grid.candSt ↔ h ∉ grid.fixedSt) ∧
    (∀ h : H, h ∈ grid.longSt ↔ h ∉ grid.shortSt) ∧
    (∀ h : H, 0 ≤ grid.eta h ∧ grid.eta h ≤ 1) ∧
    (∀ (g : G) (t : Fin T), 0 ≤ grid.fAvailable g t ∧ grid.fAvailable g t ≤ 1) ∧
    (∀ g : G, 0 ≤ grid.rUpFactor g ∧ grid.rUpFactor g ≤ 1) ∧
    (∀ g : G, 0 ≤ grid.rdFactor g ∧ grid.rdFactor g ≤ 1) ∧
    (∀ g : G, 0 ≤ grid.ruFactor g ∧ grid.ruFactor g ≤ 1) ∧
    (∀ h ∈ grid.candSt, 0 < grid.duration h) ∧
    (∀ h ∈ grid.fixedSt, grid.vMin h ≤ grid.vMax h) ∧
    (∀ h ∈ grid.candSt, grid.vMin h ≤ grid.vIniMax h) ∧
    (∀ g ∈ grid.fixedGen, 0 ≤ grid.pMax g) ∧
    (∀ h ∈ grid.fixedSt, 0 ≤ grid.pStMax h) ∧
    (∀ h ∈ grid.candSt, 0 ≤ grid.pStIni h) ∧
    (∀ g ∈ grid.candGen, 0 ≤ grid.xInvGenMax g) ∧
    (∀ g ∈ grid.firmFixedGen, 0 ≤ grid.xRetGenMin g ∧
      grid.xRetGenMin g ≤ grid.xRetGenMax g ∧ grid.xRetGenMax g ≤ 1) ∧
    (∀ h ∈ grid.candSt, 0 ≤ grid.xStPowerMax h) ∧
    (∀ h ∈ grid.candSt, 0 ≤ grid.xStEnergyMax h) ∧
    0 ≤ grid.cImbalance ∧ 0 ≤ grid.cShortage

lemma isWellFormedGrid_def (grid : PowerGrid G H T) :
    IsWellFormedGrid grid =
      ((∀ g : G, g ∈ grid.candGen ↔ g ∉ grid.fixedGen) ∧
        (∀ g : G, g ∈ grid.firmGen ↔ g ∉ grid.renewGen) ∧
        (∀ h : H, h ∈ grid.candSt ↔ h ∉ grid.fixedSt) ∧
        (∀ h : H, h ∈ grid.longSt ↔ h ∉ grid.shortSt) ∧
        (∀ h : H, 0 ≤ grid.eta h ∧ grid.eta h ≤ 1) ∧
        (∀ (g : G) (t : Fin T), 0 ≤ grid.fAvailable g t ∧ grid.fAvailable g t ≤ 1) ∧
        (∀ g : G, 0 ≤ grid.rUpFactor g ∧ grid.rUpFactor g ≤ 1) ∧
        (∀ g : G, 0 ≤ grid.rdFactor g ∧ grid.rdFactor g ≤ 1) ∧
        (∀ g : G, 0 ≤ grid.ruFactor g ∧ grid.ruFactor g ≤ 1) ∧
        (∀ h ∈ grid.candSt, 0 < grid.duration h) ∧
        (∀ h ∈ grid.fixedSt, grid.vMin h ≤ grid.vMax h) ∧
        (∀ h ∈ grid.candSt, grid.vMin h ≤ grid.vIniMax h) ∧
        (∀ g ∈ grid.fixedGen, 0 ≤ grid.pMax g) ∧
        (∀ h ∈ grid.fixedSt, 0 ≤ grid.pStMax h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ grid.pStIni h) ∧
        (∀ g ∈ grid.candGen, 0 ≤ grid.xInvGenMax g) ∧
        (∀ g ∈ grid.firmFixedGen, 0 ≤ grid.xRetGenMin g ∧
          grid.xRetGenMin g ≤ grid.xRetGenMax g ∧ grid.xRetGenMax g ≤ 1) ∧
        (∀ h ∈ grid.candSt, 0 ≤ grid.xStPowerMax h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ grid.xStEnergyMax h) ∧
        0 ≤ grid.cImbalance ∧ 0 ≤ grid.cShortage) := by rfl

@[simp, grind =] lemma isWellFormedGrid_iff {grid : PowerGrid G H T} :
    IsWellFormedGrid grid ↔
      (∀ g : G, g ∈ grid.candGen ↔ g ∉ grid.fixedGen) ∧
        (∀ g : G, g ∈ grid.firmGen ↔ g ∉ grid.renewGen) ∧
        (∀ h : H, h ∈ grid.candSt ↔ h ∉ grid.fixedSt) ∧
        (∀ h : H, h ∈ grid.longSt ↔ h ∉ grid.shortSt) ∧
        (∀ h : H, 0 ≤ grid.eta h ∧ grid.eta h ≤ 1) ∧
        (∀ (g : G) (t : Fin T), 0 ≤ grid.fAvailable g t ∧ grid.fAvailable g t ≤ 1) ∧
        (∀ g : G, 0 ≤ grid.rUpFactor g ∧ grid.rUpFactor g ≤ 1) ∧
        (∀ g : G, 0 ≤ grid.rdFactor g ∧ grid.rdFactor g ≤ 1) ∧
        (∀ g : G, 0 ≤ grid.ruFactor g ∧ grid.ruFactor g ≤ 1) ∧
        (∀ h ∈ grid.candSt, 0 < grid.duration h) ∧
        (∀ h ∈ grid.fixedSt, grid.vMin h ≤ grid.vMax h) ∧
        (∀ h ∈ grid.candSt, grid.vMin h ≤ grid.vIniMax h) ∧
        (∀ g ∈ grid.fixedGen, 0 ≤ grid.pMax g) ∧
        (∀ h ∈ grid.fixedSt, 0 ≤ grid.pStMax h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ grid.pStIni h) ∧
        (∀ g ∈ grid.candGen, 0 ≤ grid.xInvGenMax g) ∧
        (∀ g ∈ grid.firmFixedGen, 0 ≤ grid.xRetGenMin g ∧
          grid.xRetGenMin g ≤ grid.xRetGenMax g ∧ grid.xRetGenMax g ≤ 1) ∧
        (∀ h ∈ grid.candSt, 0 ≤ grid.xStPowerMax h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ grid.xStEnergyMax h) ∧
        0 ≤ grid.cImbalance ∧ 0 ≤ grid.cShortage := by rfl

/-- Candidate and fixed generators partition `G`. -/
theorem IsWellFormedGrid.mem_candGen_iff {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : g ∈ grid.candGen ↔ g ∉ grid.fixedGen := hg.1 g
/-- Firm and renewable generators partition `G`. -/
theorem IsWellFormedGrid.mem_firmGen_iff {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : g ∈ grid.firmGen ↔ g ∉ grid.renewGen := hg.2.1 g
/-- Candidate and fixed storage units partition `H`. -/
theorem IsWellFormedGrid.mem_candSt_iff {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (h : H) : h ∈ grid.candSt ↔ h ∉ grid.fixedSt := hg.2.2.1 h
/-- Long-duration and short-duration storage units partition `H`. -/
theorem IsWellFormedGrid.mem_longSt_iff {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (h : H) : h ∈ grid.longSt ↔ h ∉ grid.shortSt := hg.2.2.2.1 h
/-- Round-trip storage efficiency is nonnegative. -/
theorem IsWellFormedGrid.eta_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid) (h : H) :
    0 ≤ grid.eta h := (hg.2.2.2.2.1 h).1
/-- Round-trip storage efficiency is at most `1`. -/
theorem IsWellFormedGrid.eta_le_one {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid) (h : H) :
    grid.eta h ≤ 1 := (hg.2.2.2.2.1 h).2
/-- Renewable availability is nonnegative. -/
theorem IsWellFormedGrid.fAvailable_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) (t : Fin T) : 0 ≤ grid.fAvailable g t := (hg.2.2.2.2.2.1 g t).1
/-- Renewable availability is at most `1`. -/
theorem IsWellFormedGrid.fAvailable_le_one {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) (t : Fin T) : grid.fAvailable g t ≤ 1 := (hg.2.2.2.2.2.1 g t).2
/-- Upward reserve factor is nonnegative. -/
theorem IsWellFormedGrid.rUpFactor_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : 0 ≤ grid.rUpFactor g := (hg.2.2.2.2.2.2.1 g).1
/-- Upward reserve factor is at most `1`. -/
theorem IsWellFormedGrid.rUpFactor_le_one {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : grid.rUpFactor g ≤ 1 := (hg.2.2.2.2.2.2.1 g).2
/-- Ramp-down factor is nonnegative. -/
theorem IsWellFormedGrid.rdFactor_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : 0 ≤ grid.rdFactor g := (hg.2.2.2.2.2.2.2.1 g).1
/-- Ramp-down factor is at most `1`. -/
theorem IsWellFormedGrid.rdFactor_le_one {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : grid.rdFactor g ≤ 1 := (hg.2.2.2.2.2.2.2.1 g).2
/-- Ramp-up factor is nonnegative. -/
theorem IsWellFormedGrid.ruFactor_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : 0 ≤ grid.ruFactor g := (hg.2.2.2.2.2.2.2.2.1 g).1
/-- Ramp-up factor is at most `1`. -/
theorem IsWellFormedGrid.ruFactor_le_one {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    (g : G) : grid.ruFactor g ≤ 1 := (hg.2.2.2.2.2.2.2.2.1 g).2
/-- Candidate storage duration is strictly positive. -/
theorem IsWellFormedGrid.duration_pos {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.candSt) : 0 < grid.duration h := hg.2.2.2.2.2.2.2.2.2.1 h hh
/-- Fixed storage state-of-charge bounds satisfy `vMin h ≤ vMax h`. -/
theorem IsWellFormedGrid.vMin_le_vMax {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.fixedSt) : grid.vMin h ≤ grid.vMax h := hg.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Candidate storage pre-investment bounds satisfy `vMin h ≤ vIniMax h`. -/
theorem IsWellFormedGrid.vMin_le_vIniMax {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.candSt) : grid.vMin h ≤ grid.vIniMax h :=
  hg.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Installed capacity `pMax g` of an existing generator is nonnegative. -/
theorem IsWellFormedGrid.pMax_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {g : G} (hgf : g ∈ grid.fixedGen) : 0 ≤ grid.pMax g := hg.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgf
/-- Power capacity `pStMax h` of an existing storage system is nonnegative. -/
theorem IsWellFormedGrid.pStMax_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.fixedSt) : 0 ≤ grid.pStMax h := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Initial power capacity `pStIni h` of a candidate storage system is nonnegative. -/
theorem IsWellFormedGrid.pStIni_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.candSt) : 0 ≤ grid.pStIni h := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Investment cap `xInvGenMax g` of a candidate generator is nonnegative. -/
theorem IsWellFormedGrid.xInvGenMax_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {g : G} (hgc : g ∈ grid.candGen) : 0 ≤ grid.xInvGenMax g :=
  hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgc
/-- Minimum retirement fraction `xRetGenMin g` of an existing firm generator is nonnegative. -/
theorem IsWellFormedGrid.xRetGenMin_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {g : G} (hgf : g ∈ grid.firmFixedGen) : 0 ≤ grid.xRetGenMin g :=
  (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgf).1
/-- Retirement fraction bounds of an existing firm generator satisfy `xRetGenMin g ≤ xRetGenMax g`.
-/
theorem IsWellFormedGrid.xRetGenMin_le_xRetGenMax {grid : PowerGrid G H T}
    (hg : IsWellFormedGrid grid) {g : G} (hgf : g ∈ grid.firmFixedGen) :
    grid.xRetGenMin g ≤ grid.xRetGenMax g :=
  (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgf).2.1
/-- Maximum retirement fraction `xRetGenMax g` of an existing firm generator is at most `1`. -/
theorem IsWellFormedGrid.xRetGenMax_le_one {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {g : G} (hgf : g ∈ grid.firmFixedGen) : grid.xRetGenMax g ≤ 1 :=
  (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgf).2.2
/-- Power capacity investment cap `xStPowerMax h` of a candidate storage system is nonnegative. -/
theorem IsWellFormedGrid.xStPowerMax_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.candSt) : 0 ≤ grid.xStPowerMax h :=
  hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Energy capacity investment cap `xStEnergyMax h` of a candidate storage system is nonnegative. -/
theorem IsWellFormedGrid.xStEnergyMax_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid)
    {h : H} (hh : h ∈ grid.candSt) : 0 ≤ grid.xStEnergyMax h :=
  hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Power imbalance penalty cost `cImbalance` is nonnegative. -/
theorem IsWellFormedGrid.cImbalance_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid) :
    0 ≤ grid.cImbalance := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Reserve shortage penalty cost `cShortage` is nonnegative. -/
theorem IsWellFormedGrid.cShortage_nonneg {grid : PowerGrid G H T} (hg : IsWellFormedGrid grid) :
    0 ≤ grid.cShortage := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end WellFormedGrid

/-! ### Dispatch and investment decision vector space -/

/-- Investment, retirement, and hourly operational dispatch decision vector for a power grid over
`G`, `H`, and `T` time periods. -/
@[ext]
structure DispatchPlan (G H : Type*) (T : ℕ) where
  /-- Negative power imbalance $\Delta^-_t$. -/
  deltaNeg : Fin T → ℝ
  /-- Positive power imbalance $\Delta^+_t$. -/
  deltaPos : Fin T → ℝ
  /-- Upward reserve shortage $\delta^{\mathrm{up,short}}_t$. -/
  deltaUpShort : Fin T → ℝ
  /-- Power generation $p_{gt}$. -/
  p : G → Fin T → ℝ
  /-- Generator upward reserve $r^{\mathrm{up}}_{gt}$. -/
  rUp : G → Fin T → ℝ
  /-- Storage charging power $p^{\mathrm{st,ch}}_{ht}$. -/
  pStCh : H → Fin T → ℝ
  /-- Storage discharging power $p^{\mathrm{st,dis}}_{ht}$. -/
  pStDis : H → Fin T → ℝ
  /-- Storage upward reserve $r^{\mathrm{st,up}}_{ht}$. -/
  rStUp : H → Fin T → ℝ
  /-- Storage state of charge $v_{ht}$. -/
  v : H → Fin T → ℝ
  /-- Initial storage state of charge $v_{h,t^{\mathrm{ini}}}$. -/
  vIni : H → ℝ
  /-- Remaining firm generation capacity $\overline{p}^{\mathrm{rem}}_g$. -/
  pRem : G → ℝ
  /-- Candidate generator capacity investment $x^{\mathrm{inv,gen}\dagger}_g$. -/
  xInvGen : G → ℝ
  /-- Existing generator capacity retirement $x^{\mathrm{ret,gen}\dagger}_g$. -/
  xRetGen : G → ℝ
  /-- Candidate storage energy capacity investment $x^{\mathrm{st,energy}\dagger}_h$. -/
  xStEnergy : H → ℝ
  /-- Candidate storage power capacity investment $x^{\mathrm{st,power}\dagger}_h$. -/
  xStPower : H → ℝ

section DispatchPlanModule
variable {G H : Type*} {T : ℕ}

/-- Coordinatewise zero dispatch plan. -/
instance DispatchPlan.instZero : Zero (DispatchPlan G H T) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Coordinatewise addition of dispatch plans. -/
instance DispatchPlan.instAdd : Add (DispatchPlan G H T) :=
  ⟨fun s₁ s₂ ↦ ⟨s₁.deltaNeg + s₂.deltaNeg, s₁.deltaPos + s₂.deltaPos,
    s₁.deltaUpShort + s₂.deltaUpShort, s₁.p + s₂.p, s₁.rUp + s₂.rUp, s₁.pStCh + s₂.pStCh,
    s₁.pStDis + s₂.pStDis, s₁.rStUp + s₂.rStUp, s₁.v + s₂.v, s₁.vIni + s₂.vIni,
    s₁.pRem + s₂.pRem, s₁.xInvGen + s₂.xInvGen, s₁.xRetGen + s₂.xRetGen,
    s₁.xStEnergy + s₂.xStEnergy, s₁.xStPower + s₂.xStPower⟩⟩

/-- Coordinatewise negation of dispatch plans. -/
instance DispatchPlan.instNeg : Neg (DispatchPlan G H T) :=
  ⟨fun s ↦ ⟨-s.deltaNeg, -s.deltaPos, -s.deltaUpShort, -s.p, -s.rUp, -s.pStCh, -s.pStDis,
    -s.rStUp, -s.v, -s.vIni, -s.pRem, -s.xInvGen, -s.xRetGen, -s.xStEnergy, -s.xStPower⟩⟩

/-- Coordinatewise subtraction of dispatch plans. -/
instance DispatchPlan.instSub : Sub (DispatchPlan G H T) :=
  ⟨fun s₁ s₂ ↦ ⟨s₁.deltaNeg - s₂.deltaNeg, s₁.deltaPos - s₂.deltaPos,
    s₁.deltaUpShort - s₂.deltaUpShort, s₁.p - s₂.p, s₁.rUp - s₂.rUp, s₁.pStCh - s₂.pStCh,
    s₁.pStDis - s₂.pStDis, s₁.rStUp - s₂.rStUp, s₁.v - s₂.v, s₁.vIni - s₂.vIni,
    s₁.pRem - s₂.pRem, s₁.xInvGen - s₂.xInvGen, s₁.xRetGen - s₂.xRetGen,
    s₁.xStEnergy - s₂.xStEnergy, s₁.xStPower - s₂.xStPower⟩⟩

/-- Coordinatewise real scalar multiplication of dispatch plans. -/
instance DispatchPlan.instSMulReal : SMul ℝ (DispatchPlan G H T) :=
  ⟨fun c s ↦ ⟨c • s.deltaNeg, c • s.deltaPos, c • s.deltaUpShort, c • s.p, c • s.rUp,
    c • s.pStCh, c • s.pStDis, c • s.rStUp, c • s.v, c • s.vIni, c • s.pRem, c • s.xInvGen,
    c • s.xRetGen, c • s.xStEnergy, c • s.xStPower⟩⟩

@[simp] lemma DispatchPlan.zero_deltaNeg : (0 : DispatchPlan G H T).deltaNeg = 0 := by rfl
@[simp] lemma DispatchPlan.zero_deltaPos : (0 : DispatchPlan G H T).deltaPos = 0 := by rfl
@[simp] lemma DispatchPlan.zero_deltaUpShort : (0 : DispatchPlan G H T).deltaUpShort = 0 := by rfl
@[simp] lemma DispatchPlan.zero_p : (0 : DispatchPlan G H T).p = 0 := by rfl
@[simp] lemma DispatchPlan.zero_rUp : (0 : DispatchPlan G H T).rUp = 0 := by rfl
@[simp] lemma DispatchPlan.zero_pStCh : (0 : DispatchPlan G H T).pStCh = 0 := by rfl
@[simp] lemma DispatchPlan.zero_pStDis : (0 : DispatchPlan G H T).pStDis = 0 := by rfl
@[simp] lemma DispatchPlan.zero_rStUp : (0 : DispatchPlan G H T).rStUp = 0 := by rfl
@[simp] lemma DispatchPlan.zero_v : (0 : DispatchPlan G H T).v = 0 := by rfl
@[simp] lemma DispatchPlan.zero_vIni : (0 : DispatchPlan G H T).vIni = 0 := by rfl
@[simp] lemma DispatchPlan.zero_pRem : (0 : DispatchPlan G H T).pRem = 0 := by rfl
@[simp] lemma DispatchPlan.zero_xInvGen : (0 : DispatchPlan G H T).xInvGen = 0 := by rfl
@[simp] lemma DispatchPlan.zero_xRetGen : (0 : DispatchPlan G H T).xRetGen = 0 := by rfl
@[simp] lemma DispatchPlan.zero_xStEnergy : (0 : DispatchPlan G H T).xStEnergy = 0 := by rfl
@[simp] lemma DispatchPlan.zero_xStPower : (0 : DispatchPlan G H T).xStPower = 0 := by rfl

@[simp] lemma DispatchPlan.add_deltaNeg (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).deltaNeg = s₁.deltaNeg + s₂.deltaNeg := by rfl
@[simp] lemma DispatchPlan.add_deltaPos (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).deltaPos = s₁.deltaPos + s₂.deltaPos := by rfl
@[simp] lemma DispatchPlan.add_deltaUpShort (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).deltaUpShort = s₁.deltaUpShort + s₂.deltaUpShort := by rfl
@[simp] lemma DispatchPlan.add_p (s₁ s₂ : DispatchPlan G H T) : (s₁ + s₂).p = s₁.p + s₂.p := by rfl
@[simp] lemma DispatchPlan.add_rUp (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).rUp = s₁.rUp + s₂.rUp := by rfl
@[simp] lemma DispatchPlan.add_pStCh (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).pStCh = s₁.pStCh + s₂.pStCh := by rfl
@[simp] lemma DispatchPlan.add_pStDis (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).pStDis = s₁.pStDis + s₂.pStDis := by rfl
@[simp] lemma DispatchPlan.add_rStUp (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).rStUp = s₁.rStUp + s₂.rStUp := by rfl
@[simp] lemma DispatchPlan.add_v (s₁ s₂ : DispatchPlan G H T) : (s₁ + s₂).v = s₁.v + s₂.v := by rfl
@[simp] lemma DispatchPlan.add_vIni (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).vIni = s₁.vIni + s₂.vIni := by rfl
@[simp] lemma DispatchPlan.add_pRem (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).pRem = s₁.pRem + s₂.pRem := by rfl
@[simp] lemma DispatchPlan.add_xInvGen (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).xInvGen = s₁.xInvGen + s₂.xInvGen := by rfl
@[simp] lemma DispatchPlan.add_xRetGen (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).xRetGen = s₁.xRetGen + s₂.xRetGen := by rfl
@[simp] lemma DispatchPlan.add_xStEnergy (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).xStEnergy = s₁.xStEnergy + s₂.xStEnergy := by rfl
@[simp] lemma DispatchPlan.add_xStPower (s₁ s₂ : DispatchPlan G H T) :
    (s₁ + s₂).xStPower = s₁.xStPower + s₂.xStPower := by rfl

@[simp] lemma DispatchPlan.smul_deltaNeg (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).deltaNeg = c • s.deltaNeg := by rfl
@[simp] lemma DispatchPlan.smul_deltaPos (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).deltaPos = c • s.deltaPos := by rfl
@[simp] lemma DispatchPlan.smul_deltaUpShort (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).deltaUpShort = c • s.deltaUpShort := by rfl
@[simp] lemma DispatchPlan.smul_p (c : ℝ) (s : DispatchPlan G H T) : (c • s).p = c • s.p := by rfl
@[simp] lemma DispatchPlan.smul_rUp (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).rUp = c • s.rUp := by rfl
@[simp] lemma DispatchPlan.smul_pStCh (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).pStCh = c • s.pStCh := by rfl
@[simp] lemma DispatchPlan.smul_pStDis (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).pStDis = c • s.pStDis := by rfl
@[simp] lemma DispatchPlan.smul_rStUp (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).rStUp = c • s.rStUp := by rfl
@[simp] lemma DispatchPlan.smul_v (c : ℝ) (s : DispatchPlan G H T) : (c • s).v = c • s.v := by rfl
@[simp] lemma DispatchPlan.smul_vIni (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).vIni = c • s.vIni := by rfl
@[simp] lemma DispatchPlan.smul_pRem (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).pRem = c • s.pRem := by rfl
@[simp] lemma DispatchPlan.smul_xInvGen (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).xInvGen = c • s.xInvGen := by rfl
@[simp] lemma DispatchPlan.smul_xRetGen (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).xRetGen = c • s.xRetGen := by rfl
@[simp] lemma DispatchPlan.smul_xStEnergy (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).xStEnergy = c • s.xStEnergy := by rfl
@[simp] lemma DispatchPlan.smul_xStPower (c : ℝ) (s : DispatchPlan G H T) :
    (c • s).xStPower = c • s.xStPower := by rfl

/-- Coordinatewise additive commutative group structure on `DispatchPlan G H T`. -/
instance DispatchPlan.instAddCommGroup : AddCommGroup (DispatchPlan G H T) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Coordinatewise real vector space structure on `DispatchPlan G H T`. -/
instance DispatchPlan.instModuleReal : Module ℝ (DispatchPlan G H T) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul a b _ := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a _ _ := by ext <;> exact smul_add a _ _
  add_smul a b _ := by ext <;> exact add_smul a b _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

/-- Disjoint-union coordinate index type enumerating all scalar decision variables of a
`DispatchPlan G H T`. -/
abbrev PlanCoord (G H : Type*) (T : ℕ) :=
  (Fin 3 × Fin T) ⊕ (Fin 2 × G × Fin T) ⊕ (Fin 4 × H × Fin T) ⊕ (Fin 3 × G) ⊕ (Fin 3 × H)

/-- Real linear equivalence identifying `DispatchPlan G H T` with `PlanCoord G H T → ℝ`. -/
def DispatchPlan.equivPi : DispatchPlan G H T ≃ₗ[ℝ] (PlanCoord G H T → ℝ) where
  toFun s c := match c with
    | .inl (i, t) => match i.val with
      | 0 => s.deltaNeg t | 1 => s.deltaPos t | _ => s.deltaUpShort t
    | .inr (.inl (i, g, t)) => match i.val with | 0 => s.p g t | _ => s.rUp g t
    | .inr (.inr (.inl (i, h, t))) => match i.val with
      | 0 => s.pStCh h t | 1 => s.pStDis h t | 2 => s.rStUp h t | _ => s.v h t
    | .inr (.inr (.inr (.inl (i, g)))) => match i.val with
      | 0 => s.pRem g | 1 => s.xInvGen g | _ => s.xRetGen g
    | .inr (.inr (.inr (.inr (i, h)))) => match i.val with
      | 0 => s.vIni h | 1 => s.xStEnergy h | _ => s.xStPower h
  map_add' _ _ := by
    funext c
    rcases c with ⟨⟨i, hi⟩, t⟩ | ⟨⟨i, hi⟩, g, t⟩ | ⟨⟨i, hi⟩, h, t⟩ | ⟨⟨i, hi⟩, g⟩ | ⟨⟨i, hi⟩, h⟩ <;>
      rcases i with _ | _ | _ | _ <;> rfl
  map_smul' _ _ := by
    funext c
    rcases c with ⟨⟨i, hi⟩, t⟩ | ⟨⟨i, hi⟩, g, t⟩ | ⟨⟨i, hi⟩, h, t⟩ | ⟨⟨i, hi⟩, g⟩ | ⟨⟨i, hi⟩, h⟩ <;>
      rcases i with _ | _ | _ | _ <;> rfl
  invFun z :=
    ⟨fun t ↦ z (.inl (0, t)), fun t ↦ z (.inl (1, t)), fun t ↦ z (.inl (2, t)),
      fun g t ↦ z (.inr (.inl (0, g, t))), fun g t ↦ z (.inr (.inl (1, g, t))),
      fun h t ↦ z (.inr (.inr (.inl (0, h, t)))), fun h t ↦ z (.inr (.inr (.inl (1, h, t)))),
      fun h t ↦ z (.inr (.inr (.inl (2, h, t)))), fun h t ↦ z (.inr (.inr (.inl (3, h, t)))),
      fun h ↦ z (.inr (.inr (.inr (.inr (0, h))))), fun g ↦ z (.inr (.inr (.inr (.inl (0, g))))),
      fun g ↦ z (.inr (.inr (.inr (.inl (1, g))))), fun g ↦ z (.inr (.inr (.inr (.inl (2, g))))),
      fun h ↦ z (.inr (.inr (.inr (.inr (1, h))))), fun h ↦ z (.inr (.inr (.inr (.inr (2, h)))))⟩
  left_inv s := by cases s; rfl
  right_inv z := by
    funext c
    rcases c with ⟨⟨i, hi⟩, t⟩ | ⟨⟨i, hi⟩, g, t⟩ | ⟨⟨i, hi⟩, h, t⟩ | ⟨⟨i, hi⟩, g⟩ | ⟨⟨i, hi⟩, h⟩
    · rcases i with _ | _ | _ | i <;> first | rfl | omega
    · rcases i with _ | _ | i <;> first | rfl | omega
    · rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    · rcases i with _ | _ | _ | i <;> first | rfl | omega
    · rcases i with _ | _ | _ | i <;> first | rfl | omega

@[simp, grind =] lemma DispatchPlan.equivPi_deltaNeg (s : DispatchPlan G H T) (t : Fin T) :
    DispatchPlan.equivPi s (.inl (0, t)) = s.deltaNeg t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_deltaPos (s : DispatchPlan G H T) (t : Fin T) :
    DispatchPlan.equivPi s (.inl (1, t)) = s.deltaPos t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_deltaUpShort (s : DispatchPlan G H T) (t : Fin T) :
    DispatchPlan.equivPi s (.inl (2, t)) = s.deltaUpShort t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_p (s : DispatchPlan G H T) (g : G) (t : Fin T) :
    DispatchPlan.equivPi s (.inr (.inl (0, g, t))) = s.p g t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_rUp (s : DispatchPlan G H T) (g : G) (t : Fin T) :
    DispatchPlan.equivPi s (.inr (.inl (1, g, t))) = s.rUp g t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_pStCh (s : DispatchPlan G H T) (h : H) (t : Fin T) :
    DispatchPlan.equivPi s (.inr (.inr (.inl (0, h, t)))) = s.pStCh h t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_pStDis (s : DispatchPlan G H T) (h : H) (t : Fin T) :
    DispatchPlan.equivPi s (.inr (.inr (.inl (1, h, t)))) = s.pStDis h t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_rStUp (s : DispatchPlan G H T) (h : H) (t : Fin T) :
    DispatchPlan.equivPi s (.inr (.inr (.inl (2, h, t)))) = s.rStUp h t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_v (s : DispatchPlan G H T) (h : H) (t : Fin T) :
    DispatchPlan.equivPi s (.inr (.inr (.inl (3, h, t)))) = s.v h t := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_pRem (s : DispatchPlan G H T) (g : G) :
    DispatchPlan.equivPi s (.inr (.inr (.inr (.inl (0, g))))) = s.pRem g := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_xInvGen (s : DispatchPlan G H T) (g : G) :
    DispatchPlan.equivPi s (.inr (.inr (.inr (.inl (1, g))))) = s.xInvGen g := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_xRetGen (s : DispatchPlan G H T) (g : G) :
    DispatchPlan.equivPi s (.inr (.inr (.inr (.inl (2, g))))) = s.xRetGen g := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_vIni (s : DispatchPlan G H T) (h : H) :
    DispatchPlan.equivPi s (.inr (.inr (.inr (.inr (0, h))))) = s.vIni h := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_xStEnergy (s : DispatchPlan G H T) (h : H) :
    DispatchPlan.equivPi s (.inr (.inr (.inr (.inr (1, h))))) = s.xStEnergy h := by rfl
@[simp, grind =] lemma DispatchPlan.equivPi_xStPower (s : DispatchPlan G H T) (h : H) :
    DispatchPlan.equivPi s (.inr (.inr (.inr (.inr (2, h))))) = s.xStPower h := by rfl

end DispatchPlanModule

/-! ### Baseline objective function and affine decomposition -/

section Objective
variable {G H : Type*} {T : ℕ}

/-- Constant annual fixed O&M cost of existing renewable generators and existing/initial storage
capacities. -/
def fixedFomCost (grid : PowerGrid G H T) : ℝ :=
  (∑ g ∈ grid.renewFixedGen, grid.cFomGen g * grid.pMax g) +
    (∑ h ∈ grid.fixedSt, grid.cFomStPower h * grid.pStMax h) +
    (∑ h ∈ grid.candSt, grid.cFomStPower h * grid.pStIni h)

lemma fixedFomCost_def (grid : PowerGrid G H T) :
    fixedFomCost grid = (∑ g ∈ grid.renewFixedGen, grid.cFomGen g * grid.pMax g) +
      (∑ h ∈ grid.fixedSt, grid.cFomStPower h * grid.pStMax h) +
      (∑ h ∈ grid.candSt, grid.cFomStPower h * grid.pStIni h) := by rfl

variable [Fintype G]

/-- Total annual investment, operational, and fixed O&M expenditure objective of the baseline
model. -/
def baselineCost (grid : PowerGrid G H T) (s : DispatchPlan G H T) : ℝ :=
  (∑ g ∈ grid.candGen, grid.cInvGen g * s.xInvGen g) +
    (∑ h ∈ grid.shortCandSt, (grid.cStEnergy h * s.xStEnergy h + grid.cStPower h * s.xStPower h)) +
    (∑ t : Fin T, ((∑ g : G, (grid.cGen g t * s.p g t + grid.cUp g t * s.rUp g t)) +
      grid.cImbalance * (s.deltaNeg t + s.deltaPos t) + grid.cShortage * s.deltaUpShort t)) +
    ((∑ g ∈ grid.firmFixedGen, grid.cFomGen g * s.pRem g) +
      (∑ g ∈ grid.renewFixedGen, grid.cFomGen g * grid.pMax g)) +
    (∑ g ∈ grid.candGen, grid.cFomGen g * s.xInvGen g) +
    (∑ h ∈ grid.fixedSt, grid.cFomStPower h * grid.pStMax h) +
    (∑ h ∈ grid.candSt, grid.cFomStPower h * (grid.pStIni h + s.xStPower h))

lemma baselineCost_def (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    baselineCost grid s =
      (∑ g ∈ grid.candGen, grid.cInvGen g * s.xInvGen g) +
        (∑ h ∈ grid.shortCandSt,
          (grid.cStEnergy h * s.xStEnergy h + grid.cStPower h * s.xStPower h)) +
        (∑ t : Fin T, ((∑ g : G, (grid.cGen g t * s.p g t + grid.cUp g t * s.rUp g t)) +
          grid.cImbalance * (s.deltaNeg t + s.deltaPos t) + grid.cShortage * s.deltaUpShort t)) +
        ((∑ g ∈ grid.firmFixedGen, grid.cFomGen g * s.pRem g) +
          (∑ g ∈ grid.renewFixedGen, grid.cFomGen g * grid.pMax g)) +
        (∑ g ∈ grid.candGen, grid.cFomGen g * s.xInvGen g) +
        (∑ h ∈ grid.fixedSt, grid.cFomStPower h * grid.pStMax h) +
        (∑ h ∈ grid.candSt, grid.cFomStPower h * (grid.pStIni h + s.xStPower h)) := by rfl

/-- Linear functional mapping a `DispatchPlan` to its decision-dependent annual expenditure. -/
def variableCostLM (grid : PowerGrid G H T) : DispatchPlan G H T →ₗ[ℝ] ℝ where
  toFun s := (∑ g ∈ grid.candGen, grid.cInvGen g * s.xInvGen g) +
    (∑ h ∈ grid.shortCandSt, (grid.cStEnergy h * s.xStEnergy h + grid.cStPower h * s.xStPower h)) +
    (∑ t : Fin T, ((∑ g : G, (grid.cGen g t * s.p g t + grid.cUp g t * s.rUp g t)) +
      grid.cImbalance * (s.deltaNeg t + s.deltaPos t) + grid.cShortage * s.deltaUpShort t)) +
    (∑ g ∈ grid.firmFixedGen, grid.cFomGen g * s.pRem g) +
    (∑ g ∈ grid.candGen, grid.cFomGen g * s.xInvGen g) +
    (∑ h ∈ grid.candSt, grid.cFomStPower h * s.xStPower h)
  map_add' s₁ s₂ := by
    simp only [DispatchPlan.add_xInvGen, DispatchPlan.add_xStEnergy, DispatchPlan.add_xStPower,
      DispatchPlan.add_p, DispatchPlan.add_rUp, DispatchPlan.add_deltaNeg,
      DispatchPlan.add_deltaPos, DispatchPlan.add_deltaUpShort, DispatchPlan.add_pRem,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' a s := by
    simp only [DispatchPlan.smul_xInvGen, DispatchPlan.smul_xStEnergy, DispatchPlan.smul_xStPower,
      DispatchPlan.smul_p, DispatchPlan.smul_rUp, DispatchPlan.smul_deltaNeg,
      DispatchPlan.smul_deltaPos, DispatchPlan.smul_deltaUpShort, DispatchPlan.smul_pRem,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_left_comm _ a,
      Finset.sum_add_distrib, ← Finset.mul_sum]

@[simp]
lemma variableCostLM_apply (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    variableCostLM grid s = (∑ g ∈ grid.candGen, grid.cInvGen g * s.xInvGen g) +
      (∑ h ∈ grid.shortCandSt,
        (grid.cStEnergy h * s.xStEnergy h + grid.cStPower h * s.xStPower h)) +
      (∑ t : Fin T, ((∑ g : G, (grid.cGen g t * s.p g t + grid.cUp g t * s.rUp g t)) +
        grid.cImbalance * (s.deltaNeg t + s.deltaPos t) + grid.cShortage * s.deltaUpShort t)) +
      (∑ g ∈ grid.firmFixedGen, grid.cFomGen g * s.pRem g) +
      (∑ g ∈ grid.candGen, grid.cFomGen g * s.xInvGen g) +
      (∑ h ∈ grid.candSt, grid.cFomStPower h * s.xStPower h) := by rfl

/-- Exact affine decomposition of `baselineCost` into `variableCostLM` plus `fixedFomCost`. -/
theorem baselineCost_eq_variableCostLM_add_fixedFomCost (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) :
    baselineCost grid s = variableCostLM grid s + fixedFomCost grid := by
  simp only [baselineCost_def, variableCostLM_apply, fixedFomCost_def, mul_add,
    Finset.sum_add_distrib]; ring

@[simp]
lemma baselineCost_zero (grid : PowerGrid G H T) : baselineCost grid 0 = fixedFomCost grid := by
  rw [baselineCost_eq_variableCostLM_add_fixedFomCost, map_zero, zero_add]

/-- Exact affine combination law for `baselineCost` along any scalar weight `θ : ℝ`. -/
theorem baselineCost_combo (grid : PowerGrid G H T) (s₁ s₂ : DispatchPlan G H T) (θ : ℝ) :
    baselineCost grid ((1 - θ) • s₁ + θ • s₂) =
      (1 - θ) * baselineCost grid s₁ + θ * baselineCost grid s₂ := by
  simp only [baselineCost_eq_variableCostLM_add_fixedFomCost, LinearMap.map_add,
    LinearMap.map_smul, smul_eq_mul]; ring

end Objective

end Papers.arxiv_2401_13163
