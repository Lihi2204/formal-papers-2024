module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Defective-Helper Betacoronavirus Epidemiological-Like Model

This module defines the six-dimensional autonomous ODE system modelling within-passage infection
dynamics of a wild-type helper virus (HV) and defective viral genomes (DVGs) in cell cultures,
together with its parameter structure, biological orthant, equilibrium planes, explicit Jacobian
matrix, and Fréchet derivative verification.

## Main declarations

* `Papers.arxiv_2402_08620.Params`: admissible biological parameters
  $(B, \beta, \delta, \iota, \alpha)$ with $B > 0$, $\beta \in [0, 1]$, $\delta > 1$, $\iota > 0$,
  and $\alpha > 0$, along with derived burst-size and penalty constants $\eta = B / (1 + \beta)$
  and $\kappa = 1 + \delta / (1 + \beta)$.
* `Papers.arxiv_2402_08620.State`: six-component state carrier `EuclideanSpace ℝ (Fin 6)`
  representing $(C, C_V, C_D, C_{DV}, V, D)$, with coordinate accessors and constructor `mkState`.
* `Papers.arxiv_2402_08620.vectorField`: the autonomous vector field $F \colon \mathbb{R}^6 \to
  \mathbb{R}^6$ of the mass-action ODE system.
* `Papers.arxiv_2402_08620.jacobianMatrix`: the explicit $6 \times 6$ Jacobian matrix $DF(x)$ at
  any state $x \in \mathbb{R}^6$, together with `hasFDerivAt_vectorField` proving that the Fréchet
  derivative of `vectorField` equals `jacobianCLM`.
* `Papers.arxiv_2402_08620.origin`, `Papers.arxiv_2402_08620.planeCCD`,
  `Papers.arxiv_2402_08620.planeCDD`, `Papers.arxiv_2402_08620.planeVD`: the origin equilibrium
  and the three biological equilibrium planes $\Pi_{C C_D}$, $\Pi_{C_D D}$, and $\Pi_{V D}$.
* `Papers.arxiv_2402_08620.isEquilibrium_nonneg_iff`: complete classification of equilibria in the
  biological nonnegative orthant as precisely $\{0\} \cup \Pi_{C C_D} \cup \Pi_{C_D D} \cup
  \Pi_{V D}$.
* `Papers.arxiv_2402_08620.IsSolutionOn`: predicate for a $C^1$ integral curve solving
  $\dot{x} = F(x)$, together with dimensionless scaling invariance `isSolutionOn_smul_inv`.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`):
* Section 3, Eqs. `\label{eq:1}`–`\label{eq:6}`, and Table
  `\label{tab:paramdefs}`: `Params`, `Params.eta`, `Params.kappa`, `State`, `vectorField`,
  `Params.scaleInfection`, `isSolutionOn_smul_inv`.
* Section 4.1, Lemma (The origin and its local stability) and Proposition `\label{lem:equilibria}`:
  `origin`, `planeCCD`, `planeCDD`, `planeVD`, `vectorField_origin`, `vectorField_eq_zero_of_mem_*`,
  and `isEquilibrium_nonneg_iff`.

## Formalization Notes

None in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

open Set

/-- Admissible biological parameters of the defective-helper betacoronavirus cell-culture model:
burst size $B > 0$, DVG production fraction $\beta \in [0, 1]$, DVG replicative advantage
$\delta > 1$, infection rate $\iota > 0$, and virus-induced cell lysis rate $\alpha > 0$. -/
@[ext]
structure Params where
  /-- Total burst size $B > 0$ (particles released per lysed cell). -/
  B : ℝ
  /-- Fraction $\beta \in [0, 1]$ of DVGs produced per HV during replication. -/
  β : ℝ
  /-- Replicative advantage $\delta > 1$ of DVGs over HV in coinfected cells. -/
  δ : ℝ
  /-- Infection rate $\iota > 0$. -/
  ι : ℝ
  /-- Virus-induced cell death (lysis) rate $\alpha > 0$. -/
  α : ℝ
  /-- Positivity of burst size: $B > 0$. -/
  B_pos : 0 < B
  /-- Nonnegativity of DVG production fraction: $0 \le \beta$. -/
  β_nonneg : 0 ≤ β
  /-- Upper bound on DVG production fraction: $\beta \le 1$. -/
  β_le_one : β ≤ 1
  /-- Replicative advantage strictly exceeds unity: $1 < \delta$. -/
  one_lt_δ : 1 < δ
  /-- Positivity of infection rate: $\iota > 0$. -/
  ι_pos : 0 < ι
  /-- Positivity of lysis rate: $\alpha > 0$. -/
  α_pos : 0 < α

namespace Params

variable (p : Params)

/-- Number of HVs produced per lysed singly-infected cell: $\eta = B / (1 + \beta)$. -/
noncomputable def eta : ℝ := p.B / (1 + p.β)

/-- Definitional equation for `Params.eta`. -/
lemma eta_def : p.eta = p.B / (1 + p.β) := rfl

/-- Replication penalty for HV in coinfected cells: $\kappa = 1 + \delta / (1 + \beta)$. -/
noncomputable def kappa : ℝ := 1 + p.δ / (1 + p.β)

/-- Definitional equation for `Params.kappa`. -/
lemma kappa_def : p.kappa = 1 + p.δ / (1 + p.β) := rfl

/-- Positivity of $1 + \beta$. -/
lemma one_add_β_pos : 0 < 1 + p.β := by linarith [p.β_nonneg]

/-- Positivity of $1 + \beta + \delta$. -/
lemma one_add_β_add_δ_pos : 0 < 1 + p.β + p.δ := by linarith [p.β_nonneg, p.one_lt_δ]

/-- Positivity of $\delta$. -/
lemma δ_pos : 0 < p.δ := by linarith [p.one_lt_δ]

/-- Positivity of $\eta = B / (1 + \beta)$. -/
lemma eta_pos : 0 < p.eta := div_pos p.B_pos p.one_add_β_pos

/-- $\kappa = 1 + \delta / (1 + \beta) > 1$. -/
lemma one_lt_kappa : 1 < p.kappa := by
  rw [kappa_def]
  linarith [div_pos p.δ_pos p.one_add_β_pos]

/-- Positivity of $\kappa$. -/
lemma kappa_pos : 0 < p.kappa := by linarith [p.one_lt_kappa]

/-- Burst size identity $B = \eta (1 + \beta)$. -/
lemma eta_mul_one_add_β : p.eta * (1 + p.β) = p.B := by
  rw [eta_def]
  exact div_mul_cancel₀ p.B (ne_of_gt p.one_add_β_pos)

/-- Combined identity $\kappa (1 + \beta) = 1 + \beta + \delta$. -/
lemma kappa_mul_one_add_β : p.kappa * (1 + p.β) = 1 + p.β + p.δ := by
  rw [kappa_def]
  have h1 : (1 + p.β) ≠ 0 := ne_of_gt p.one_add_β_pos
  field_simp [h1]

/-- Ratio $\eta / \kappa = B / (1 + \beta + \delta)$. -/
lemma eta_div_kappa : p.eta / p.kappa = p.B / (1 + p.β + p.δ) := by
  rw [eta_def, kappa_def]
  have h1 : (1 + p.β) ≠ 0 := ne_of_gt p.one_add_β_pos
  have h2 : (1 + p.β + p.δ) ≠ 0 := ne_of_gt p.one_add_β_add_δ_pos
  field_simp [h1, h2]

/-- Total burst size of coinfected cells equals $B$:
$(1 + \beta + \delta) \eta / \kappa = B$. -/
lemma coinfected_burst_size : (1 + p.β + p.δ) * (p.eta / p.kappa) = p.B := by
  rw [eta_div_kappa]
  exact mul_div_cancel₀ p.B (ne_of_gt p.one_add_β_add_δ_pos)

/-- The canonical biological parameter example ($B = 100$, $\beta = 0.2$, $\delta = 2$,
$\iota = 10$, $\alpha = 1$) in the global-attractor regime $B > 1 + \beta + \delta$. -/
noncomputable def exampleGlobalAttractor : Params where
  B := 100
  β := 1 / 5
  δ := 2
  ι := 10
  α := 1
  B_pos := by norm_num
  β_nonneg := by norm_num
  β_le_one := by norm_num
  one_lt_δ := by norm_num
  ι_pos := by norm_num
  α_pos := by norm_num

/-- A concrete parameter witness ($B = 2$, $\beta = 1/2$, $\delta = 2$, $\iota = 2$, $\alpha = 1$)
in the intermediate tristability regime $1 + \beta < B < 1 + \beta + \delta$. -/
noncomputable def exampleIntermediateTristability : Params where
  B := 2
  β := 1 / 2
  δ := 2
  ι := 2
  α := 1
  B_pos := by norm_num
  β_nonneg := by norm_num
  β_le_one := by norm_num
  one_lt_δ := by norm_num
  ι_pos := by norm_num
  α_pos := by norm_num

/-- A concrete parameter witness ($B = 1$, $\beta = 1/2$, $\delta = 2$, $\iota = 2$, $\alpha = 1$)
in the low-burst tristability regime $0 < B < 1 + \beta$. -/
noncomputable def exampleLowBurstTristability : Params where
  B := 1
  β := 1 / 2
  δ := 2
  ι := 2
  α := 1
  B_pos := by norm_num
  β_nonneg := by norm_num
  β_le_one := by norm_num
  one_lt_δ := by norm_num
  ι_pos := by norm_num
  α_pos := by norm_num

@[simp] lemma exampleGlobalAttractor_B : exampleGlobalAttractor.B = 100 := rfl
@[simp] lemma exampleGlobalAttractor_β : exampleGlobalAttractor.β = 1 / 5 := rfl
@[simp] lemma exampleGlobalAttractor_δ : exampleGlobalAttractor.δ = 2 := rfl

@[simp] lemma exampleIntermediateTristability_B :
    exampleIntermediateTristability.B = 2 := rfl
@[simp] lemma exampleIntermediateTristability_β :
    exampleIntermediateTristability.β = 1 / 2 := rfl
@[simp] lemma exampleIntermediateTristability_δ :
    exampleIntermediateTristability.δ = 2 := rfl

@[simp] lemma exampleLowBurstTristability_B : exampleLowBurstTristability.B = 1 := rfl
@[simp] lemma exampleLowBurstTristability_β : exampleLowBurstTristability.β = 1 / 2 := rfl

end Params

/-- Six-dimensional Euclidean state space $\mathbb{R}^6$ for
$(C, C_V, C_D, C_{DV}, V, D)$. -/
abbrev State := EuclideanSpace ℝ (Fin 6)

/-- Construct a state vector $(C, C_V, C_D, C_{DV}, V, D) \in \mathbb{R}^6$. -/
noncomputable def mkState (c cv cd cdv v d : ℝ) : State :=
  (EuclideanSpace.equiv (Fin 6) ℝ).symm ![c, cv, cd, cdv, v, d]

/-- Coordinate accessor for susceptible cells $C$. -/
def stateC (x : State) : ℝ := x 0

/-- Coordinate accessor for HV-only infected cells $C_V$. -/
def stateCV (x : State) : ℝ := x 1

/-- Coordinate accessor for DVG-only infected cells $C_D$. -/
def stateCD (x : State) : ℝ := x 2

/-- Coordinate accessor for coinfected cells $C_{DV}$. -/
def stateCDV (x : State) : ℝ := x 3

/-- Coordinate accessor for free helper viruses $V$. -/
def stateV (x : State) : ℝ := x 4

/-- Coordinate accessor for free defective viral genomes $D$. -/
def stateD (x : State) : ℝ := x 5

/-- Definitional evaluation for `stateC`. -/
lemma stateC_eq (x : State) : stateC x = x 0 := rfl

/-- Definitional evaluation for `stateCV`. -/
lemma stateCV_eq (x : State) : stateCV x = x 1 := rfl

/-- Definitional evaluation for `stateCD`. -/
lemma stateCD_eq (x : State) : stateCD x = x 2 := rfl

/-- Definitional evaluation for `stateCDV`. -/
lemma stateCDV_eq (x : State) : stateCDV x = x 3 := rfl

/-- Definitional evaluation for `stateV`. -/
lemma stateV_eq (x : State) : stateV x = x 4 := rfl

/-- Definitional evaluation for `stateD`. -/
lemma stateD_eq (x : State) : stateD x = x 5 := rfl

/-- Total cell population $C_T = C + C_V + C_D + C_{DV}$. -/
def totalCells (x : State) : ℝ := stateC x + stateCV x + stateCD x + stateCDV x

/-- Definitional equation for `totalCells`. -/
lemma totalCells_def (x : State) :
    totalCells x = stateC x + stateCV x + stateCD x + stateCDV x := rfl

@[simp, grind =] lemma stateC_mkState (c cv cd cdv v d : ℝ) :
    stateC (mkState c cv cd cdv v d) = c := rfl

@[simp, grind =] lemma stateCV_mkState (c cv cd cdv v d : ℝ) :
    stateCV (mkState c cv cd cdv v d) = cv := rfl

@[simp, grind =] lemma stateCD_mkState (c cv cd cdv v d : ℝ) :
    stateCD (mkState c cv cd cdv v d) = cd := rfl

@[simp, grind =] lemma stateCDV_mkState (c cv cd cdv v d : ℝ) :
    stateCDV (mkState c cv cd cdv v d) = cdv := rfl

@[simp, grind =] lemma stateV_mkState (c cv cd cdv v d : ℝ) :
    stateV (mkState c cv cd cdv v d) = v := rfl

@[simp, grind =] lemma stateD_mkState (c cv cd cdv v d : ℝ) :
    stateD (mkState c cv cd cdv v d) = d := rfl

@[simp, grind =] lemma mkState_apply_zero (c cv cd cdv v d : ℝ) :
    mkState c cv cd cdv v d 0 = c := rfl

@[simp, grind =] lemma mkState_apply_one (c cv cd cdv v d : ℝ) :
    mkState c cv cd cdv v d 1 = cv := rfl

@[simp, grind =] lemma mkState_apply_two (c cv cd cdv v d : ℝ) :
    mkState c cv cd cdv v d 2 = cd := rfl

@[simp, grind =] lemma mkState_apply_three (c cv cd cdv v d : ℝ) :
    mkState c cv cd cdv v d 3 = cdv := rfl

@[simp, grind =] lemma mkState_apply_four (c cv cd cdv v d : ℝ) :
    mkState c cv cd cdv v d 4 = v := rfl

@[simp, grind =] lemma mkState_apply_five (c cv cd cdv v d : ℝ) :
    mkState c cv cd cdv v d 5 = d := rfl

/-- Extensionality for `State` via its six named coordinates. -/
lemma state_ext {x y : State} (hC : stateC x = stateC y) (hCV : stateCV x = stateCV y)
    (hCD : stateCD x = stateCD y) (hCDV : stateCDV x = stateCDV y)
    (hV : stateV x = stateV y) (hD : stateD x = stateD y) : x = y := by
  ext i
  fin_cases i
  · exact hC
  · exact hCV
  · exact hCD
  · exact hCDV
  · exact hV
  · exact hD

/-- Any state equals `mkState` of its six coordinates. -/
lemma mkState_eta (x : State) :
    mkState (stateC x) (stateCV x) (stateCD x) (stateCDV x) (stateV x) (stateD x) = x :=
  state_ext rfl rfl rfl rfl rfl rfl

/-- The closed nonnegative biological orthant $[0, \infty)^6 \subset \mathbb{R}^6$. -/
def nonnegOrthant : Set State := {x | ∀ i : Fin 6, 0 ≤ x i}

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
lemma mem_nonnegOrthant_iff (x : State) :
    x ∈ nonnegOrthant ↔
      0 ≤ stateC x ∧ 0 ≤ stateCV x ∧ 0 ≤ stateCD x ∧ 0 ≤ stateCDV x ∧
        0 ≤ stateV x ∧ 0 ≤ stateD x := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> assumption

/-- The autonomous vector field $F(C, C_V, C_D, C_{DV}, V, D)$ of system Eqs. (1)–(6). -/
noncomputable def vectorField (p : Params) (x : State) : State :=
  let c := stateC x
  let cv := stateCV x
  let cd := stateCD x
  let cdv := stateCDV x
  let v := stateV x
  let d := stateD x
  mkState
    (-p.ι * c * (v + d))
    (p.ι * c * v - cv * (p.ι * d + p.α))
    (p.ι * (c * d - cd * v))
    (p.ι * (cd * v + cv * d) - p.α * cdv)
    (p.α * p.eta * (cv + cdv / p.kappa) - p.ι * v * (c + cd))
    (p.α * p.β * p.eta * (cv + cdv / p.kappa) +
      p.α * p.δ * p.eta * (cdv / p.kappa) - p.ι * d * (c + cv))

/-- Definitional equation for `vectorField`. -/
lemma vectorField_def (p : Params) (x : State) :
    vectorField p x =
      mkState
        (-p.ι * stateC x * (stateV x + stateD x))
        (p.ι * stateC x * stateV x - stateCV x * (p.ι * stateD x + p.α))
        (p.ι * (stateC x * stateD x - stateCD x * stateV x))
        (p.ι * (stateCD x * stateV x + stateCV x * stateD x) - p.α * stateCDV x)
        (p.α * p.eta * (stateCV x + stateCDV x / p.kappa) -
          p.ι * stateV x * (stateC x + stateCD x))
        (p.α * p.β * p.eta * (stateCV x + stateCDV x / p.kappa) +
          p.α * p.δ * p.eta * (stateCDV x / p.kappa) -
          p.ι * stateD x * (stateC x + stateCV x)) := rfl

@[simp, grind =] lemma stateC_vectorField (p : Params) (x : State) :
    stateC (vectorField p x) = -p.ι * stateC x * (stateV x + stateD x) := rfl

@[simp, grind =] lemma stateCV_vectorField (p : Params) (x : State) :
    stateCV (vectorField p x) = p.ι * stateC x * stateV x - stateCV x * (p.ι * stateD x + p.α) :=
  rfl

@[simp, grind =] lemma stateCD_vectorField (p : Params) (x : State) :
    stateCD (vectorField p x) = p.ι * (stateC x * stateD x - stateCD x * stateV x) := rfl

@[simp, grind =] lemma stateCDV_vectorField (p : Params) (x : State) :
    stateCDV (vectorField p x) =
      p.ι * (stateCD x * stateV x + stateCV x * stateD x) - p.α * stateCDV x := rfl

@[simp, grind =] lemma stateV_vectorField (p : Params) (x : State) :
    stateV (vectorField p x) =
      p.α * p.eta * (stateCV x + stateCDV x / p.kappa) -
        p.ι * stateV x * (stateC x + stateCD x) := rfl

@[simp, grind =] lemma stateD_vectorField (p : Params) (x : State) :
    stateD (vectorField p x) =
      p.α * p.β * p.eta * (stateCV x + stateCDV x / p.kappa) +
        p.α * p.δ * p.eta * (stateCDV x / p.kappa) -
        p.ι * stateD x * (stateC x + stateCV x) := rfl

/-- Total cell derivative identity:
$\dot{C}_T = \dot{C} + \dot{C}_V + \dot{C}_D + \dot{C}_{DV} = -\alpha (C_V + C_{DV})$. -/
lemma totalCells_vectorField (p : Params) (x : State) :
    totalCells (vectorField p x) = -p.α * (stateCV x + stateCDV x) := by
  simp only [totalCells, stateC_vectorField, stateCV_vectorField, stateCD_vectorField,
    stateCDV_vectorField]
  ring

/-- The origin equilibrium $\mathcal{O} = (0, 0, 0, 0, 0, 0) \in \mathbb{R}^6$. -/
noncomputable def origin : State := mkState 0 0 0 0 0 0

/-- The origin equals `0 : State`. -/
lemma origin_eq_zero : origin = 0 := by
  apply state_ext <;> rfl

/-- Equilibrium plane
$\Pi_{C C_D} = \{(C, 0, C_D, 0, 0, 0) \mid C, C_D \ge 0,\ (C, C_D) \ne (0,0)\}$
representing persistence of non-infected and DVG-only infected cells. -/
def planeCCD : Set State :=
  {x | ∃ c cd : ℝ, 0 ≤ c ∧ 0 ≤ cd ∧ (c, cd) ≠ (0, 0) ∧ x = mkState c 0 cd 0 0 0}

/-- Definitional characterization of `planeCCD`. -/
@[simp, grind =]
lemma mem_planeCCD_iff (x : State) :
    x ∈ planeCCD ↔ ∃ c cd : ℝ, 0 ≤ c ∧ 0 ≤ cd ∧ (c, cd) ≠ (0, 0) ∧ x = mkState c 0 cd 0 0 0 :=
  Iff.rfl

/-- Equilibrium plane
$\Pi_{C_D D} = \{(0, 0, C_D, 0, 0, D) \mid C_D, D \ge 0,\ (C_D, D) \ne (0,0)\}$
representing persistence of DVG-only infected cells and free DVGs. -/
def planeCDD : Set State :=
  {x | ∃ cd d : ℝ, 0 ≤ cd ∧ 0 ≤ d ∧ (cd, d) ≠ (0, 0) ∧ x = mkState 0 0 cd 0 0 d}

/-- Definitional characterization of `planeCDD`. -/
@[simp, grind =]
lemma mem_planeCDD_iff (x : State) :
    x ∈ planeCDD ↔ ∃ cd d : ℝ, 0 ≤ cd ∧ 0 ≤ d ∧ (cd, d) ≠ (0, 0) ∧ x = mkState 0 0 cd 0 0 d :=
  Iff.rfl

/-- Equilibrium plane $\Pi_{V D} = \{(0, 0, 0, 0, V, D) \mid V, D \ge 0,\ (V, D) \ne (0,0)\}$
representing persistence of free HVs and free DVGs after total cell lysis. -/
def planeVD : Set State :=
  {x | ∃ v d : ℝ, 0 ≤ v ∧ 0 ≤ d ∧ (v, d) ≠ (0, 0) ∧ x = mkState 0 0 0 0 v d}

/-- Definitional characterization of `planeVD`. -/
@[simp, grind =]
lemma mem_planeVD_iff (x : State) :
    x ∈ planeVD ↔ ∃ v d : ℝ, 0 ≤ v ∧ 0 ≤ d ∧ (v, d) ≠ (0, 0) ∧ x = mkState 0 0 0 0 v d :=
  Iff.rfl

/-- The origin $\mathcal{O}$ is an equilibrium point for any parameters. -/
@[simp]
lemma vectorField_origin (p : Params) : vectorField p origin = 0 := by
  apply state_ext <;> simp [origin] <;> rfl

/-- Every point of $\Pi_{C C_D}$ is an equilibrium of the system. -/
lemma vectorField_eq_zero_of_mem_planeCCD (p : Params) {x : State} (hx : x ∈ planeCCD) :
    vectorField p x = 0 := by
  rcases hx with ⟨c, cd, -, -, -, rfl⟩
  apply state_ext <;> simp <;> rfl

/-- Every point of $\Pi_{C_D D}$ is an equilibrium of the system. -/
lemma vectorField_eq_zero_of_mem_planeCDD (p : Params) {x : State} (hx : x ∈ planeCDD) :
    vectorField p x = 0 := by
  rcases hx with ⟨cd, d, -, -, -, rfl⟩
  apply state_ext <;> simp <;> rfl

/-- Every point of $\Pi_{V D}$ is an equilibrium of the system. -/
lemma vectorField_eq_zero_of_mem_planeVD (p : Params) {x : State} (hx : x ∈ planeVD) :
    vectorField p x = 0 := by
  rcases hx with ⟨v, d, -, -, -, rfl⟩
  apply state_ext <;> simp <;> rfl

/-- Complete classification of equilibria in the biological nonnegative orthant:
a nonnegative state $x \in [0, \infty)^6$ satisfies $F(x) = 0$ if and only if
$x = \mathcal{O}$ or $x \in \Pi_{C C_D} \cup \Pi_{C_D D} \cup \Pi_{V D}$. -/
theorem isEquilibrium_nonneg_iff (p : Params) {x : State} (hx : x ∈ nonnegOrthant) :
    vectorField p x = 0 ↔ x = origin ∨ x ∈ planeCCD ∨ x ∈ planeCDD ∨ x ∈ planeVD := by
  constructor
  · intro hF
    rw [mem_nonnegOrthant_iff] at hx
    rcases hx with ⟨hc, hcv, hcd, hcdv, hv, hd⟩
    have h0 : -p.ι * stateC x * (stateV x + stateD x) = 0 := by
      have := congrArg stateC hF
      rw [stateC_vectorField] at this
      exact this
    have h1 : p.ι * stateC x * stateV x - stateCV x * (p.ι * stateD x + p.α) = 0 := by
      have := congrArg stateCV hF
      rw [stateCV_vectorField] at this
      exact this
    have h2 : p.ι * (stateC x * stateD x - stateCD x * stateV x) = 0 := by
      have := congrArg stateCD hF
      rw [stateCD_vectorField] at this
      exact this
    have h3 : p.ι * (stateCD x * stateV x + stateCV x * stateD x) - p.α * stateCDV x = 0 := by
      have := congrArg stateCDV hF
      rw [stateCDV_vectorField] at this
      exact this
    have hι : p.ι ≠ 0 := ne_of_gt p.ι_pos
    have hα : p.α ≠ 0 := ne_of_gt p.α_pos
    have hmul0 : stateC x * (stateV x + stateD x) = 0 := by
      have : -p.ι * (stateC x * (stateV x + stateD x)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hι)
    rcases mul_eq_zero.mp hmul0 with hC0 | hVD0
    · -- Case C = 0
      have hCV_coeff : 0 < p.ι * stateD x + p.α := by
        nlinarith [p.ι_pos, p.α_pos]
      have hCV0 : stateCV x = 0 := by
        rw [hC0, mul_zero, zero_mul, zero_sub, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt hCV_coeff)
      have hCDV_prod : stateCD x * stateV x = 0 := by
        rw [hC0, zero_mul, zero_sub, mul_neg, neg_eq_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left hι
      have hCDV0 : stateCDV x = 0 := by
        rw [hCDV_prod, hCV0, zero_mul, add_zero, mul_zero, zero_sub, neg_eq_zero] at h3
        exact (mul_eq_zero.mp h3).resolve_left hα
      rcases mul_eq_zero.mp hCDV_prod with hCD0 | hV0
      · -- Subcase CD = 0 => origin or Pi_VD
        by_cases hpair : (stateV x, stateD x) = (0, 0)
        · left
          rw [Prod.mk.injEq] at hpair
          apply state_ext <;> simp [origin, hC0, hCV0, hCD0, hCDV0, hpair.1, hpair.2]
        · right; right; right
          refine ⟨stateV x, stateD x, hv, hd, hpair, ?_⟩
          apply state_ext <;> simp [hC0, hCV0, hCD0, hCDV0]
      · -- Subcase V = 0 => origin or Pi_CDD
        by_cases hpair : (stateCD x, stateD x) = (0, 0)
        · left
          rw [Prod.mk.injEq] at hpair
          apply state_ext <;> simp [origin, hC0, hCV0, hV0, hCDV0, hpair.1, hpair.2]
        · right; right; left
          refine ⟨stateCD x, stateD x, hcd, hd, hpair, ?_⟩
          apply state_ext <;> simp [hC0, hCV0, hV0, hCDV0]
    · -- Case V + D = 0 => V = 0 and D = 0 => origin or Pi_CCD
      have hV0 : stateV x = 0 := by linarith
      have hD0 : stateD x = 0 := by linarith
      have hCV0 : stateCV x = 0 := by
        rw [hV0, hD0, mul_zero, mul_zero, zero_add, zero_sub, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hα
      have hCDV0 : stateCDV x = 0 := by
        rw [hV0, hD0, mul_zero, mul_zero, add_zero, mul_zero, zero_sub, neg_eq_zero] at h3
        exact (mul_eq_zero.mp h3).resolve_left hα
      by_cases hpair : (stateC x, stateCD x) = (0, 0)
      · left
        rw [Prod.mk.injEq] at hpair
        apply state_ext <;> simp [origin, hCV0, hCDV0, hV0, hD0, hpair.1, hpair.2]
      · right; left
        refine ⟨stateC x, stateCD x, hc, hcd, hpair, ?_⟩
        apply state_ext <;> simp [hCV0, hCDV0, hV0, hD0]
  · rintro (rfl | hx | hx | hx)
    · exact vectorField_origin p
    · exact vectorField_eq_zero_of_mem_planeCCD p hx
    · exact vectorField_eq_zero_of_mem_planeCDD p hx
    · exact vectorField_eq_zero_of_mem_planeVD p hx

/-- The explicit $6 \times 6$ Jacobian matrix $DF(x)$ of `vectorField p` at $x \in \mathbb{R}^6$,
ordered by coordinates $(C, C_V, C_D, C_{DV}, V, D)$. -/
noncomputable def jacobianMatrix (p : Params) (x : State) : Matrix (Fin 6) (Fin 6) ℝ :=
  let c := stateC x
  let cv := stateCV x
  let cd := stateCD x
  let v := stateV x
  let d := stateD x
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -p.ι * (v + d)
    | 0, 4 => -p.ι * c
    | 0, 5 => -p.ι * c
    | 1, 0 => p.ι * v
    | 1, 1 => -(p.ι * d + p.α)
    | 1, 4 => p.ι * c
    | 1, 5 => -p.ι * cv
    | 2, 0 => p.ι * d
    | 2, 2 => -p.ι * v
    | 2, 4 => -p.ι * cd
    | 2, 5 => p.ι * c
    | 3, 1 => p.ι * d
    | 3, 2 => p.ι * v
    | 3, 3 => -p.α
    | 3, 4 => p.ι * cd
    | 3, 5 => p.ι * cv
    | 4, 0 => -p.ι * v
    | 4, 1 => p.α * p.eta
    | 4, 2 => -p.ι * v
    | 4, 3 => p.α * p.eta / p.kappa
    | 4, 4 => -p.ι * (c + cd)
    | 5, 0 => -p.ι * d
    | 5, 1 => p.α * p.β * p.eta - p.ι * d
    | 5, 3 => p.α * (p.β + p.δ) * p.eta / p.kappa
    | 5, 5 => -p.ι * (c + cv)
    | _, _ => 0

/-- Entry-wise evaluation of `jacobianMatrix`. -/
lemma jacobianMatrix_apply (p : Params) (x : State) (i j : Fin 6) :
    jacobianMatrix p x i j =
      match i.val, j.val with
      | 0, 0 => -p.ι * (stateV x + stateD x)
      | 0, 4 => -p.ι * stateC x
      | 0, 5 => -p.ι * stateC x
      | 1, 0 => p.ι * stateV x
      | 1, 1 => -(p.ι * stateD x + p.α)
      | 1, 4 => p.ι * stateC x
      | 1, 5 => -p.ι * stateCV x
      | 2, 0 => p.ι * stateD x
      | 2, 2 => -p.ι * stateV x
      | 2, 4 => -p.ι * stateCD x
      | 2, 5 => p.ι * stateC x
      | 3, 1 => p.ι * stateD x
      | 3, 2 => p.ι * stateV x
      | 3, 3 => -p.α
      | 3, 4 => p.ι * stateCD x
      | 3, 5 => p.ι * stateCV x
      | 4, 0 => -p.ι * stateV x
      | 4, 1 => p.α * p.eta
      | 4, 2 => -p.ι * stateV x
      | 4, 3 => p.α * p.eta / p.kappa
      | 4, 4 => -p.ι * (stateC x + stateCD x)
      | 5, 0 => -p.ι * stateD x
      | 5, 1 => p.α * p.β * p.eta - p.ι * stateD x
      | 5, 3 => p.α * (p.β + p.δ) * p.eta / p.kappa
      | 5, 5 => -p.ι * (stateC x + stateCV x)
      | _, _ => 0 := rfl

/-- The Jacobian of `vectorField p` at $x$ viewed as a continuous linear map
`State →L[ℝ] State`. -/
noncomputable def jacobianCLM (p : Params) (x : State) : State →L[ℝ] State :=
  ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' (jacobianMatrix p x)).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap))

/-- Coordinate evaluation of `jacobianCLM p x h` via matrix-vector multiplication. -/
lemma jacobianCLM_apply (p : Params) (x h : State) (i : Fin 6) :
    jacobianCLM p x h i = ∑ j : Fin 6, jacobianMatrix p x i j * h j := by
  simp [jacobianCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Projection onto coordinate `i : Fin 6` of `State` as a continuous linear map. -/
private noncomputable def coordCLM (i : Fin 6) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap

private lemma hasFDerivAt_coord (i : Fin 6) (x : State) :
    HasFDerivAt (fun y : State => y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

/-- Each coordinate of `vectorField p` has Fréchet derivative equal to the corresponding row
of `jacobianMatrix p x`. -/
private lemma hasFDerivAt_vectorField_coord (p : Params) (x : State) (i : Fin 6) :
    HasFDerivAt (fun y : State => vectorField p y i)
      (∑ j : Fin 6, jacobianMatrix p x i j • coordCLM j) x := by
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have h2 := hasFDerivAt_coord 2 x
  have h3 := hasFDerivAt_coord 3 x
  have h4 := hasFDerivAt_coord 4 x
  have h5 := hasFDerivAt_coord 5 x
  fin_cases i
  · -- Coordinate 0: -ι * C * (V + D)
    have hd := (h0.const_mul (-p.ι)).mul (h4.add h5)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · change -p.ι * stateC y * (stateV y + stateD y) = (-p.ι * y 0) * (y 4 + y 5)
      rfl
    · ext h
      simp [Fin.sum_univ_six, jacobianMatrix, coordCLM, stateC, stateV, stateD]
      ring
  · -- Coordinate 1: ι * C * V - CV * (ι * D + α)
    have hd := ((h0.const_mul p.ι).mul h4).sub (h1.mul ((h5.const_mul p.ι).add_const p.α))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · change p.ι * stateC y * stateV y - stateCV y * (p.ι * stateD y + p.α) =
        p.ι * y 0 * y 4 - y 1 * (p.ι * y 5 + p.α)
      rfl
    · ext h
      simp [Fin.sum_univ_six, jacobianMatrix, coordCLM, stateC, stateCV, stateV, stateD]
      ring
  · -- Coordinate 2: ι * (C * D - CD * V)
    have hd := ((h0.mul h5).sub (h2.mul h4)).const_mul p.ι
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · change p.ι * (stateC y * stateD y - stateCD y * stateV y) = p.ι * (y 0 * y 5 - y 2 * y 4)
      rfl
    · ext h
      simp [Fin.sum_univ_six, jacobianMatrix, coordCLM, stateC, stateCD, stateV, stateD]
      ring
  · -- Coordinate 3: ι * (CD * V + CV * D) - α * CDV
    have hd := (((h2.mul h4).add (h1.mul h5)).const_mul p.ι).sub (h3.const_mul p.α)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · change p.ι * (stateCD y * stateV y + stateCV y * stateD y) - p.α * stateCDV y =
        p.ι * (y 2 * y 4 + y 1 * y 5) - p.α * y 3
      rfl
    · ext h
      simp [Fin.sum_univ_six, jacobianMatrix, coordCLM, stateCV, stateCD, stateV, stateD]
      ring
  · -- Coordinate 4: α * η * (CV + CDV / κ) - ι * V * (C + CD)
    have hd := ((h1.add (h3.mul_const p.kappa⁻¹)).const_mul (p.α * p.eta)).sub
      ((h4.const_mul p.ι).mul (h0.add h2))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · change p.α * p.eta * (stateCV y + stateCDV y / p.kappa) -
          p.ι * stateV y * (stateC y + stateCD y) =
        p.α * p.eta * (y 1 + y 3 * p.kappa⁻¹) - p.ι * y 4 * (y 0 + y 2)
      simp only [div_eq_mul_inv, stateC, stateCV, stateCD, stateCDV, stateV]
    · ext h
      simp [Fin.sum_univ_six, jacobianMatrix, coordCLM, stateC, stateCD, stateV, div_eq_mul_inv]
      ring
  · -- Coordinate 5: α * β * η * (CV + CDV / κ) + α * δ * η * (CDV / κ) - ι * D * (C + CV)
    have hd := (((h1.add (h3.mul_const p.kappa⁻¹)).const_mul (p.α * p.β * p.eta)).add
      ((h3.mul_const p.kappa⁻¹).const_mul (p.α * p.δ * p.eta))).sub
      ((h5.const_mul p.ι).mul (h0.add h1))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · change p.α * p.β * p.eta * (stateCV y + stateCDV y / p.kappa) +
          p.α * p.δ * p.eta * (stateCDV y / p.kappa) - p.ι * stateD y * (stateC y + stateCV y) =
        p.α * p.β * p.eta * (y 1 + y 3 * p.kappa⁻¹) +
          p.α * p.δ * p.eta * (y 3 * p.kappa⁻¹) - p.ι * y 5 * (y 0 + y 1)
      simp only [div_eq_mul_inv, stateC, stateCV, stateCDV, stateD]
    · ext h
      simp [Fin.sum_univ_six, jacobianMatrix, coordCLM, stateC, stateCV, stateD, div_eq_mul_inv]
      ring

/-- The vector field `vectorField p` is everywhere Fréchet differentiable on $\mathbb{R}^6$,
with derivative `jacobianCLM p x` represented by `jacobianMatrix p x`. -/
theorem hasFDerivAt_vectorField (p : Params) (x : State) :
    HasFDerivAt (vectorField p) (jacobianCLM p x) x := by
  have hpi : HasFDerivAt (fun y : State => (EuclideanSpace.equiv (Fin 6) ℝ) (vectorField p y))
      (ContinuousLinearMap.pi fun i => ∑ j : Fin 6, jacobianMatrix p x i j • coordCLM j) x :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_vectorField_coord p x i
  have hcomp := ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp
    x hpi
  convert hcomp using 1
  · ext y
    simp
  · ext h i
    simp [jacobianCLM_apply, coordCLM]

/-- The vector field is continuously differentiable ($C^\infty$-smooth polynomials) and in
particular everywhere differentiable on $\mathbb{R}^6$. -/
lemma differentiable_vectorField (p : Params) : Differentiable ℝ (vectorField p) :=
  fun x => (hasFDerivAt_vectorField p x).differentiableAt

/-- A curve $x \colon \mathbb{R} \to \mathbb{R}^6$ is a global solution of the autonomous ODE
system $\dot{x}(t) = F(x(t))$ on a time set $I \subseteq \mathbb{R}$. -/
def IsSolutionOn (p : Params) (x : ℝ → State) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (vectorField p (x t)) t

/-- Definitional characterization of `IsSolutionOn`. -/
@[simp, grind =]
lemma isSolutionOn_iff (p : Params) (x : ℝ → State) (I : Set ℝ) :
    IsSolutionOn p x I ↔ ∀ t ∈ I, HasDerivAt x (vectorField p (x t)) t :=
  Iff.rfl

/-- Coordinate-wise form of `HasDerivAt` for a solution of the ODE system. -/
lemma IsSolutionOn.hasDerivAt_coord {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) (i : Fin 6) :
    HasDerivAt (fun s => x s i) (vectorField p (x t) i) t :=
  HasFDerivAt.comp_hasDerivAt t (coordCLM i).hasFDerivAt (hx t ht)

/-- Component ODE (1): $\dot{C} = -\iota C (V + D)$. -/
lemma IsSolutionOn.hasDerivAt_C {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateC (x s))
      (-p.ι * stateC (x t) * (stateV (x t) + stateD (x t))) t :=
  hx.hasDerivAt_coord ht 0

/-- Component ODE (2): $\dot{C}_V = \iota C V - C_V (\iota D + \alpha)$. -/
lemma IsSolutionOn.hasDerivAt_CV {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateCV (x s))
      (p.ι * stateC (x t) * stateV (x t) - stateCV (x t) * (p.ι * stateD (x t) + p.α)) t :=
  hx.hasDerivAt_coord ht 1

/-- Component ODE (3): $\dot{C}_D = \iota (C D - C_D V)$. -/
lemma IsSolutionOn.hasDerivAt_CD {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateCD (x s))
      (p.ι * (stateC (x t) * stateD (x t) - stateCD (x t) * stateV (x t))) t :=
  hx.hasDerivAt_coord ht 2

/-- Component ODE (4): $\dot{C}_{DV} = \iota (C_D V + C_V D) - \alpha C_{DV}$. -/
lemma IsSolutionOn.hasDerivAt_CDV {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateCDV (x s))
      (p.ι * (stateCD (x t) * stateV (x t) + stateCV (x t) * stateD (x t)) -
        p.α * stateCDV (x t)) t :=
  hx.hasDerivAt_coord ht 3

/-- Component ODE (5): $\dot{V} = \alpha \eta (C_V + C_{DV}/\kappa) - \iota V (C + C_D)$. -/
lemma IsSolutionOn.hasDerivAt_V {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateV (x s))
      (p.α * p.eta * (stateCV (x t) + stateCDV (x t) / p.kappa) -
        p.ι * stateV (x t) * (stateC (x t) + stateCD (x t))) t :=
  hx.hasDerivAt_coord ht 4

/-- Component ODE (6):
$\dot{D} = \alpha \beta \eta (C_V + C_{DV}/\kappa) + \alpha \delta \eta (C_{DV}/\kappa)
- \iota D (C + C_V)$. -/
lemma IsSolutionOn.hasDerivAt_D {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateD (x s))
      (p.α * p.β * p.eta * (stateCV (x t) + stateCDV (x t) / p.kappa) +
        p.α * p.δ * p.eta * (stateCDV (x t) / p.kappa) -
        p.ι * stateD (x t) * (stateC (x t) + stateCV (x t))) t :=
  hx.hasDerivAt_coord ht 5

/-- Total cell derivative along any ODE solution:
$\frac{d}{dt} C_T(t) = -\alpha (C_V(t) + C_{DV}(t))$. -/
lemma IsSolutionOn.hasDerivAt_totalCells {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => totalCells (x s))
      (-p.α * (stateCV (x t) + stateCDV (x t))) t := by
  have hsum := (((hx.hasDerivAt_C ht).add (hx.hasDerivAt_CV ht)).add
    (hx.hasDerivAt_CD ht)).add (hx.hasDerivAt_CDV ht)
  exact hsum.congr_deriv (by ring)

/-- Rescaling the infection rate by a positive constant $c > 0$ ($\iota \mapsto c \iota$) while
keeping $(B, \beta, \delta, \alpha)$ fixed, matching the nondimensionalization $x \mapsto c^{-1} x$
by the initial cell count $c = C(0)$ in Section 3 (lines 298, 326). -/
def Params.scaleInfection (p : Params) {c : ℝ} (hc : 0 < c) : Params where
  B := p.B
  β := p.β
  δ := p.δ
  ι := c * p.ι
  α := p.α
  B_pos := p.B_pos
  β_nonneg := p.β_nonneg
  β_le_one := p.β_le_one
  one_lt_δ := p.one_lt_δ
  ι_pos := mul_pos hc p.ι_pos
  α_pos := p.α_pos

/-- Scaling invariance of the vector field under state nondimensionalization $y = c^{-1} x$:
$F(c^{-1} x; c\iota) = c^{-1} F(x; \iota)$ for any $c > 0$. -/
lemma vectorField_smul_inv (p : Params) {c : ℝ} (hc : 0 < c) (x : State) :
    vectorField (p.scaleInfection hc) (c⁻¹ • x) = c⁻¹ • vectorField p x := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hsc : ∀ (a : ℝ) (z : State),
      stateC (a • z) = a * stateC z ∧ stateCV (a • z) = a * stateCV z ∧
      stateCD (a • z) = a * stateCD z ∧ stateCDV (a • z) = a * stateCDV z ∧
      stateV (a • z) = a * stateV z ∧ stateD (a • z) = a * stateD z := fun a z =>
    ⟨by simp [stateC_eq, PiLp.smul_apply, smul_eq_mul],
     by simp [stateCV_eq, PiLp.smul_apply, smul_eq_mul],
     by simp [stateCD_eq, PiLp.smul_apply, smul_eq_mul],
     by simp [stateCDV_eq, PiLp.smul_apply, smul_eq_mul],
     by simp [stateV_eq, PiLp.smul_apply, smul_eq_mul],
     by simp [stateD_eq, PiLp.smul_apply, smul_eq_mul]⟩
  have hι : (p.scaleInfection hc).ι = c * p.ι := rfl
  have hα : (p.scaleInfection hc).α = p.α := rfl
  have hβ : (p.scaleInfection hc).β = p.β := rfl
  have hδ : (p.scaleInfection hc).δ = p.δ := rfl
  have heta : (p.scaleInfection hc).eta = p.eta := rfl
  have hkappa : (p.scaleInfection hc).kappa = p.kappa := rfl
  have h1 := hsc c⁻¹ x
  have h2 := hsc c⁻¹ (vectorField p x)
  apply state_ext <;>
    simp only [stateC_vectorField, stateCV_vectorField, stateCD_vectorField,
      stateCDV_vectorField, stateV_vectorField, stateD_vectorField,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2,
      hι, hα, hβ, hδ, heta, hkappa] <;>
    field_simp [hc_ne]

/-- Section 3 (lines 298, 326): rescaling all state variables by $c^{-1}$ ($c > 0$, typically
$c = C(0)$) yields a solution of the same ODE system with $\iota$ replaced by $c\iota$ and all
other parameters $(B, \beta, \delta, \alpha)$ unchanged. -/
theorem isSolutionOn_smul_inv {p : Params} {x : ℝ → State} {I : Set ℝ} {c : ℝ} (hc : 0 < c)
    (hx : IsSolutionOn p x I) :
    IsSolutionOn (p.scaleInfection hc) (fun t => c⁻¹ • x t) I := by
  intro t ht
  rw [vectorField_smul_inv p hc (x t)]
  exact HasDerivAt.const_smul c⁻¹ (hx t ht)

end Papers.arxiv_2402_08620
