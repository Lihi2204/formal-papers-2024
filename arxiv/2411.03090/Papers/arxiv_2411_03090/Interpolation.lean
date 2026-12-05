module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.LatticeBoltzmann
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Field

/-!
# Density Relaxation, RAMP Material Interpolation, and Thermal Fluid PDEs

Formalizes the topology optimization formulation, RAMP material interpolation functions, induced
LKS diffusivity parameter, Boussinesq buoyancy force, fictitious solid heat source, and continuous
incompressible thermal fluid governing equations from Tanabe, Yaji, and Ushijima (arXiv:2411.03090,
Sections 2.1–2.2 and 3.3–3.4).

## Main declarations

* `Papers.arxiv_2411_03090.charIndicator`, `Papers.arxiv_2411_03090.IsAdmissibleDensity`,
  `Papers.arxiv_2411_03090.AnalysisDomainSplit`,
  `Papers.arxiv_2411_03090.IsFeasibleDensity`, `Papers.arxiv_2411_03090.IsOptimalDensity`:
  characteristic indicator, density-method `[0, 1]` relaxation, disjoint design/non-design domain
  split, and constrained optimization problem.
* `Papers.arxiv_2411_03090.rampWeight`: canonical RAMP weight `q * (1 - γ) / (q + γ)` with
  endpoint values, strict antitonicity, convexity on `[0, 1]`, derivative, and `q → +∞` limit.
* `Papers.arxiv_2411_03090.brinkmanAlpha`,
  `Papers.arxiv_2411_03090.thermalDiffusivityInterp`,
  `Papers.arxiv_2411_03090.lksDiffusivityParam`, `Papers.arxiv_2411_03090.heatSourceCoeff`,
  `Papers.arxiv_2411_03090.fictitiousHeatSource`, `Papers.arxiv_2411_03090.boussinesqForce`:
  RAMP Brinkman impermeability, thermal diffusivity, induced LKS parameter `B_γ`, fictitious solid
  heat source `Q = β_γ (1 - T)`, and Boussinesq buoyancy force `G_α`.
* `Papers.arxiv_2411_03090.SatisfiesContinuityAt`,
  `Papers.arxiv_2411_03090.SatisfiesBrinkmanNSAt`,
  `Papers.arxiv_2411_03090.SatisfiesThermalEnergyAt`: pointwise continuity,
  Brinkman–Navier–Stokes, and thermal energy PDE predicates on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2411_03090.poiseuilleVelocity`, `Papers.arxiv_2411_03090.poiseuillePressure`,
  `Papers.arxiv_2411_03090.poiseuille_constTemp_satisfiesThermalFluidSystem`: analytic steady 2D
  parabolic Poiseuille flow with constant temperature solving the coupled thermal fluid system.

## Source correspondence

* `main.tex`:
  * `\label{sec21}`, `\label{eq:obj}`: `charIndicator`, `IsAdmissibleDensity`,
    `AnalysisDomainSplit`, `IsFeasibleDensity`, `IsOptimalDensity`,
    `exists_isOptimalDensity_sample`.
  * `\label{eq:cont}`, `\label{eq:energy}`: `SatisfiesContinuityAt`,
    `SatisfiesBrinkmanNSAt`, `SatisfiesThermalEnergyAt`.
  * `\label{eq:brinkman}`, `\label{eq:B}`: `rampWeight`,
    `brinkmanAlpha`, `thermalDiffusivityInterp`, `lksDiffusivityParam`.
  * `\label{eq:betagamma}`, `\label{eq:boussinesqforce}`:
    `heatSourceCoeff`, `fictitiousHeatSource`, `boussinesqForce`.
  * `\label{sec33}` (`q_α` continuation): `tendsto_rampWeight_atTop`, `tendsto_brinkmanAlpha_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open Filter NumericalAnalysis.LatticeBoltzmann
open scoped Topology

/-! ### 1. Characteristic Function and Density-Method Topology Optimization -/

section TopologyOptimization

variable {d : ℕ}

/-- Characteristic function `χ_Ω : ℝ^d → {0, 1}` taking value `1` on `Ω` and `0` outside `Ω`. -/
noncomputable def charIndicator (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Set.indicator Ω (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `charIndicator`. -/
theorem charIndicator_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    charIndicator Ω x = Set.indicator Ω (fun _ ↦ (1 : ℝ)) x := rfl

/-- Evaluation of `charIndicator Ω` inside `Ω`. -/
@[simp]
theorem charIndicator_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : charIndicator Ω x = 1 := Set.indicator_of_mem hx _

/-- Evaluation of `charIndicator Ω` outside `Ω`. -/
@[simp]
theorem charIndicator_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ Ω) : charIndicator Ω x = 0 := Set.indicator_of_notMem hx _

/-- Every value of `charIndicator Ω` lies in `[0, 1]`. -/
theorem charIndicator_mem_Icc (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : charIndicator Ω x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- Every value of `charIndicator Ω` is either `0` or `1`. -/
theorem charIndicator_eq_zero_or_one (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : charIndicator Ω x = 0 ∨ charIndicator Ω x = 1 := by
  by_cases hx : x ∈ Ω
  · exact Or.inr (charIndicator_of_mem hx)
  · exact Or.inl (charIndicator_of_notMem hx)

/-- Relaxed density-method admissibility requiring `0 ≤ γ(x) ≤ 1` for every `x ∈ D`. -/
def IsAdmissibleDensity (D : Set (EuclideanSpace ℝ (Fin d)))
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop := ∀ x ∈ D, γ x ∈ Set.Icc (0 : ℝ) 1

/-- Definitional characterization of `IsAdmissibleDensity`. -/
theorem isAdmissibleDensity_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleDensity D γ ↔ ∀ x ∈ D, γ x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Simp characterization of `IsAdmissibleDensity`. -/
@[simp]
theorem isAdmissibleDensity_iff (D : Set (EuclideanSpace ℝ (Fin d)))
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleDensity D γ ↔ ∀ x ∈ D, γ x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Every crisp design subdomain `Ω` embeds into the relaxed density space via `charIndicator Ω`.
-/
theorem isAdmissibleDensity_charIndicator (D Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleDensity D (charIndicator Ω) := fun x _ ↦ charIndicator_mem_Icc Ω x

/-- A constant density field with value in `[0, 1]` is admissible on any design domain `D`. -/
theorem isAdmissibleDensity_const (D : Set (EuclideanSpace ℝ (Fin d))) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : IsAdmissibleDensity D (fun _ ↦ c) := fun _ _ ↦ hc

/-- Disjoint decomposition `O = D ∪ Ωnon` of the analysis domain into design and non-design
regions. -/
def AnalysisDomainSplit (O D Ωnon : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  O = D ∪ Ωnon ∧ Disjoint D Ωnon

/-- Definitional characterization of `AnalysisDomainSplit`. -/
theorem analysisDomainSplit_def (O D Ωnon : Set (EuclideanSpace ℝ (Fin d))) :
    AnalysisDomainSplit O D Ωnon ↔ O = D ∪ Ωnon ∧ Disjoint D Ωnon := Iff.rfl

/-- Equational characterization of `AnalysisDomainSplit`. -/
theorem analysisDomainSplit_iff (O D Ωnon : Set (EuclideanSpace ℝ (Fin d))) :
    AnalysisDomainSplit O D Ωnon ↔ O = D ∪ Ωnon ∧ Disjoint D Ωnon := Iff.rfl

/-- Any point in the design domain `D` belongs to the full analysis domain `O`. -/
theorem AnalysisDomainSplit.mem_of_mem_design {O D Ωnon : Set (EuclideanSpace ℝ (Fin d))}
    (h : AnalysisDomainSplit O D Ωnon) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) : x ∈ O := by
  rw [h.1]; exact Set.mem_union_left Ωnon hx

/-- Any point in the non-design domain `Ωnon` belongs to the full analysis domain `O`. -/
theorem AnalysisDomainSplit.mem_of_mem_nonDesign {O D Ωnon : Set (EuclideanSpace ℝ (Fin d))}
    (h : AnalysisDomainSplit O D Ωnon) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ωnon) :
    x ∈ O := by rw [h.1]; exact Set.mem_union_right D hx

/-- The design and non-design domains have empty intersection (`D ∩ Ωnon = ∅`). -/
theorem AnalysisDomainSplit.inter_eq_empty {O D Ωnon : Set (EuclideanSpace ℝ (Fin d))}
    (h : AnalysisDomainSplit O D Ωnon) : D ∩ Ωnon = ∅ := h.2.inter_eq

/-- Feasibility of a density field `γ` for the constrained topology optimization problem:
`γ` is admissible on `D` and satisfies `G γ (U γ) ≤ 0`. -/
def IsFeasibleDensity {State : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop := IsAdmissibleDensity D γ ∧ G γ (U γ) ≤ 0

/-- Definitional characterization of `IsFeasibleDensity`. -/
theorem isFeasibleDensity_def {State : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFeasibleDensity D U G γ ↔ IsAdmissibleDensity D γ ∧ G γ (U γ) ≤ 0 := Iff.rfl

/-- Equational characterization of `IsFeasibleDensity`. -/
theorem isFeasibleDensity_iff {State : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFeasibleDensity D U G γ ↔ IsAdmissibleDensity D γ ∧ G γ (U γ) ≤ 0 := Iff.rfl

/-- A characteristic indicator satisfying the inequality constraint `G` is feasible. -/
theorem isFeasibleDensity_charIndicator {State : Type*} (D Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ)
    (hG : G (charIndicator Ω) (U (charIndicator Ω)) ≤ 0) :
    IsFeasibleDensity D U G (charIndicator Ω) := ⟨isAdmissibleDensity_charIndicator D Ω, hG⟩

/-- Optimality of a density field `γStar` minimizing `J γ (U γ)` among all feasible densities. -/
def IsOptimalDensity {State : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State)
    (J G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ) (γStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  IsFeasibleDensity D U G γStar ∧
    ∀ γ : EuclideanSpace ℝ (Fin d) → ℝ, IsFeasibleDensity D U G γ → J γStar (U γStar) ≤ J γ (U γ)

/-- Definitional characterization of `IsOptimalDensity`. -/
theorem isOptimalDensity_def {State : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State)
    (J G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ) (γStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOptimalDensity D U J G γStar ↔ IsFeasibleDensity D U G γStar ∧
      ∀ γ : EuclideanSpace ℝ (Fin d) → ℝ,
        IsFeasibleDensity D U G γ → J γStar (U γStar) ≤ J γ (U γ) := Iff.rfl

/-- Equational characterization of `IsOptimalDensity`. -/
theorem isOptimalDensity_iff {State : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : (EuclideanSpace ℝ (Fin d) → ℝ) → State)
    (J G : (EuclideanSpace ℝ (Fin d) → ℝ) → State → ℝ) (γStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOptimalDensity D U J G γStar ↔ IsFeasibleDensity D U G γStar ∧
      ∀ γ : EuclideanSpace ℝ (Fin d) → ℝ,
        IsFeasibleDensity D U G γ → J γStar (U γStar) ≤ J γ (U γ) := Iff.rfl

/-- Non-vacuity witness for `IsFeasibleDensity` and `IsOptimalDensity` on a 2D thermal fluid
state space `(p, u, T)` with a non-trivial inequality constraint `1 / 2 - γ(0) ≤ 0`. -/
theorem exists_isOptimalDensity_sample :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let U : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        (EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :=
      fun γ x ↦ (0, EuclideanSpace.single 0 1, γ x)
    let G : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        (EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ :=
      fun γ _ ↦ (1 / 2 : ℝ) - γ 0
    let J : (EuclideanSpace ℝ (Fin 2) → ℝ) →
        (EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ :=
      fun _ state ↦ 1 - (state 0).2.2
    ∃ γStar : EuclideanSpace ℝ (Fin 2) → ℝ, IsOptimalDensity D U J G γStar := by
  refine ⟨fun _ ↦ 1, ⟨isAdmissibleDensity_const Set.univ ⟨by norm_num, le_rfl⟩, by norm_num⟩, ?_⟩
  intro γ hγ
  have hle : γ 0 ≤ 1 := (hγ.1 0 (Set.mem_univ 0)).2
  simp only; linarith

end TopologyOptimization

/-! ### 2. RAMP Material Interpolation Functions -/

section RAMPWeight

/-- Canonical RAMP rational interpolation weight `q * (1 - γ) / (q + γ)`. -/
noncomputable def rampWeight (q γ : ℝ) : ℝ := q * (1 - γ) / (q + γ)

/-- Definitional unfolding of `rampWeight`. -/
theorem rampWeight_def (q γ : ℝ) : rampWeight q γ = q * (1 - γ) / (q + γ) := rfl

/-- In the solid limit `γ = 0`, `rampWeight q 0 = 1` whenever `q ≠ 0`. -/
@[simp]
theorem rampWeight_zero {q : ℝ} (hq : q ≠ 0) : rampWeight q 0 = 1 := by
  rw [rampWeight_def, sub_zero, mul_one, add_zero, div_self hq]

/-- In the fluid limit `γ = 1`, `rampWeight q 1 = 0`. -/
@[simp]
theorem rampWeight_one (q : ℝ) : rampWeight q 1 = 0 := by
  rw [rampWeight_def, sub_self, mul_zero, zero_div]

/-- For `q > 0` and `γ ∈ [0, 1)`, `rampWeight q γ` is strictly positive. -/
theorem rampWeight_pos_of_mem_Ico {q γ : ℝ} (hq : 0 < q) (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    0 < rampWeight q γ :=
  div_pos (mul_pos hq (sub_pos.2 hγ.2)) (add_pos_of_pos_of_nonneg hq hγ.1)

/-- For `q > 0` and `γ ∈ [0, 1]`, `rampWeight q γ` is nonnegative. -/
theorem rampWeight_nonneg {q γ : ℝ} (hq : 0 < q) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ rampWeight q γ :=
  div_nonneg (mul_nonneg hq.le (sub_nonneg.2 hγ.2)) (add_pos_of_pos_of_nonneg hq hγ.1).le

/-- For `q > 0` and `γ ∈ [0, 1]`, `rampWeight q γ ≤ 1`. -/
theorem rampWeight_le_one {q γ : ℝ} (hq : 0 < q) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    rampWeight q γ ≤ 1 := by
  rw [rampWeight_def, div_le_one (add_pos_of_pos_of_nonneg hq hγ.1)]
  nlinarith [hγ.1, hq]

/-- For `q > 0` and `γ ∈ [0, 1]`, `rampWeight q γ` lies in `[0, 1]`. -/
theorem rampWeight_mem_Icc {q γ : ℝ} (hq : 0 < q) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    rampWeight q γ ∈ Set.Icc (0 : ℝ) 1 := ⟨rampWeight_nonneg hq hγ, rampWeight_le_one hq hγ⟩

/-- Exact derivative of `rampWeight q` whenever `q + γ ≠ 0`. -/
theorem hasDerivAt_rampWeight {q γ : ℝ} (hqγ : q + γ ≠ 0) :
    HasDerivAt (rampWeight q) (-q * (q + 1) / (q + γ) ^ 2) γ := by
  have hnum : HasDerivAt (fun x ↦ q * (1 - x)) (-q) γ := by
    simpa only [mul_neg, mul_one] using ((hasDerivAt_id' γ).const_sub 1).const_mul q
  have hdiv := hnum.div ((hasDerivAt_id' γ).const_add q) hqγ
  rw [show rampWeight q = fun x ↦ q * (1 - x) / (q + x) from funext (rampWeight_def q)]
  convert hdiv using 1; ring

/-- `deriv` evaluation for `rampWeight q` whenever `q + γ ≠ 0`. -/
theorem deriv_rampWeight {q γ : ℝ} (hqγ : q + γ ≠ 0) :
    deriv (rampWeight q) γ = -q * (q + 1) / (q + γ) ^ 2 := (hasDerivAt_rampWeight hqγ).deriv

/-- For `q > 0`, `rampWeight q` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_rampWeight {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (rampWeight q) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hqx : 0 < q + x := add_pos_of_pos_of_nonneg hq hx.1
  have hqy : 0 < q + y := add_pos_of_pos_of_nonneg hq hy.1
  have hdiff : rampWeight q x - rampWeight q y =
      q * (q + 1) * (y - x) / ((q + x) * (q + y)) := by
    rw [rampWeight_def, rampWeight_def]; field_simp [hqx.ne', hqy.ne']; ring
  have hpos : 0 < rampWeight q x - rampWeight q y := by
    rw [hdiff]; exact div_pos (mul_pos (mul_pos hq (by linarith)) (sub_pos.2 hxy)) (mul_pos hqx hqy)
  linarith

/-- For `q > 0`, `rampWeight q` is convex on `[0, 1]`. -/
theorem convexOn_rampWeight {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (rampWeight q) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hqx : 0 < q + x := add_pos_of_pos_of_nonneg hq hx.1
  have hqy : 0 < q + y := add_pos_of_pos_of_nonneg hq hy.1
  have hqxy : 0 < q + (a * x + b * y) :=
    add_pos_of_pos_of_nonneg hq (add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1))
  have hid : a * rampWeight q x + b * rampWeight q y - rampWeight q (a * x + b * y) =
      q * (q + 1) * a * b * (x - y) ^ 2 / ((q + x) * (q + y) * (q + (a * x + b * y))) := by
    rw [rampWeight_def, rampWeight_def, rampWeight_def]
    field_simp [hqx.ne', hqy.ne', hqxy.ne']
    have hb1 : b = 1 - a := by linarith
    rw [hb1]; ring
  have hnonneg : 0 ≤ a * rampWeight q x + b * rampWeight q y - rampWeight q (a * x + b * y) := by
    rw [hid]; exact div_nonneg (by positivity) (mul_pos (mul_pos hqx hqy) hqxy).le
  simp only [smul_eq_mul]; linarith

/-- Continuation limit: as `q → +∞`, `rampWeight q γ → 1 - γ`, making the RAMP curve linear. -/
theorem tendsto_rampWeight_atTop (γ : ℝ) :
    Tendsto (fun q ↦ rampWeight q γ) atTop (𝓝 (1 - γ)) := by
  have hlim : Tendsto (fun q : ℝ ↦ (1 - γ) / (1 + γ * q⁻¹)) atTop (𝓝 ((1 - γ) / (1 + γ * 0))) :=
    tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by norm_num)
  rw [mul_zero, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 - γ))] with q hq
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hq)
  have hqγ : q + γ ≠ 0 := by linarith [le_trans (le_max_right 1 (1 - γ)) hq]
  rw [rampWeight_def]; field_simp [hqpos.ne', hqγ]

end RAMPWeight

section MaterialInterpolations

/-- Brinkman impermeability interpolation `α_γ = αBar * q_α * (1 - γ) / (q_α + γ)`. -/
noncomputable def brinkmanAlpha (αBar qα γ : ℝ) : ℝ := αBar * rampWeight qα γ

/-- Definitional unfolding of `brinkmanAlpha`. -/
theorem brinkmanAlpha_def (αBar qα γ : ℝ) :
    brinkmanAlpha αBar qα γ = αBar * rampWeight qα γ := rfl

/-- In the solid region `γ = 0`, `brinkmanAlpha αBar qα 0 = αBar` when `qα ≠ 0`. -/
@[simp]
theorem brinkmanAlpha_zero (αBar : ℝ) {qα : ℝ} (hq : qα ≠ 0) :
    brinkmanAlpha αBar qα 0 = αBar := by rw [brinkmanAlpha_def, rampWeight_zero hq, mul_one]

/-- In the fluid region `γ = 1`, `brinkmanAlpha αBar qα 1 = 0`. -/
@[simp]
theorem brinkmanAlpha_one (αBar qα : ℝ) : brinkmanAlpha αBar qα 1 = 0 := by
  rw [brinkmanAlpha_def, rampWeight_one, mul_zero]

/-- For `0 ≤ αBar`, `0 < qα`, and `γ ∈ [0, 1]`, `0 ≤ brinkmanAlpha αBar qα γ`. -/
theorem brinkmanAlpha_nonneg {αBar qα γ : ℝ} (hα : 0 ≤ αBar) (hq : 0 < qα)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ brinkmanAlpha αBar qα γ :=
  mul_nonneg hα (rampWeight_nonneg hq hγ)

/-- For `0 ≤ αBar`, `0 < qα`, and `γ ∈ [0, 1]`, `brinkmanAlpha αBar qα γ ≤ αBar`. -/
theorem brinkmanAlpha_le {αBar qα γ : ℝ} (hα : 0 ≤ αBar) (hq : 0 < qα)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : brinkmanAlpha αBar qα γ ≤ αBar := by
  simpa only [brinkmanAlpha_def, mul_one] using
    mul_le_mul_of_nonneg_left (rampWeight_le_one hq hγ) hα

/-- Exact derivative of Brinkman impermeability `dα_γ / dγ`. -/
theorem hasDerivAt_brinkmanAlpha (αBar : ℝ) {qα γ : ℝ} (hqγ : qα + γ ≠ 0) :
    HasDerivAt (brinkmanAlpha αBar qα) (-αBar * qα * (qα + 1) / (qα + γ) ^ 2) γ := by
  have h := (hasDerivAt_rampWeight hqγ).const_mul αBar
  rw [show brinkmanAlpha αBar qα = fun x ↦ αBar * rampWeight qα x from
    funext (brinkmanAlpha_def αBar qα)]
  convert h using 1; ring

/-- For `αBar > 0` and `qα > 0`, `brinkmanAlpha αBar qα` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_brinkmanAlpha {αBar qα : ℝ} (hα : 0 < αBar) (hq : 0 < qα) :
    StrictAntiOn (brinkmanAlpha αBar qα) (Set.Icc (0 : ℝ) 1) := fun _ hx _ hy hxy ↦
  mul_lt_mul_of_pos_left (strictAntiOn_rampWeight hq hx hy hxy) hα

/-- For `αBar ≥ 0` and `qα > 0`, `brinkmanAlpha αBar qα` is convex on `[0, 1]`. -/
theorem convexOn_brinkmanAlpha {αBar qα : ℝ} (hα : 0 ≤ αBar) (hq : 0 < qα) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (brinkmanAlpha αBar qα) := (convexOn_rampWeight hq).smul hα

/-- Continuation limit: as `qα → +∞`, `brinkmanAlpha αBar qα γ → αBar * (1 - γ)`. -/
theorem tendsto_brinkmanAlpha_atTop (αBar γ : ℝ) :
    Tendsto (fun qα ↦ brinkmanAlpha αBar qα γ) atTop (𝓝 (αBar * (1 - γ))) :=
  tendsto_const_nhds.mul (tendsto_rampWeight_atTop γ)

/-- Thermal diffusivity RAMP interpolation `K_γ = Kf + (Ks - Kf) * q_K * (1 - γ) / (q_K + γ)`. -/
noncomputable def thermalDiffusivityInterp (Kf Ks qK γ : ℝ) : ℝ :=
  Kf + (Ks - Kf) * rampWeight qK γ

/-- Definitional unfolding of `thermalDiffusivityInterp`. -/
theorem thermalDiffusivityInterp_def (Kf Ks qK γ : ℝ) :
    thermalDiffusivityInterp Kf Ks qK γ = Kf + (Ks - Kf) * rampWeight qK γ := rfl

/-- In the solid region `γ = 0`, `thermalDiffusivityInterp Kf Ks qK 0 = Ks` when `qK ≠ 0`. -/
@[simp]
theorem thermalDiffusivityInterp_zero (Kf Ks : ℝ) {qK : ℝ} (hq : qK ≠ 0) :
    thermalDiffusivityInterp Kf Ks qK 0 = Ks := by
  rw [thermalDiffusivityInterp_def, rampWeight_zero hq]; ring

/-- In the fluid region `γ = 1`, `thermalDiffusivityInterp Kf Ks qK 1 = Kf`. -/
@[simp]
theorem thermalDiffusivityInterp_one (Kf Ks qK : ℝ) :
    thermalDiffusivityInterp Kf Ks qK 1 = Kf := by
  rw [thermalDiffusivityInterp_def, rampWeight_one]; ring

/-- For `0 < Kf`, `0 < Ks`, `0 < qK`, and `γ ∈ [0, 1]`, `thermalDiffusivityInterp` is strictly
positive. -/
theorem thermalDiffusivityInterp_pos {Kf Ks qK γ : ℝ} (hKf : 0 < Kf) (hKs : 0 < Ks)
    (hq : 0 < qK) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : 0 < thermalDiffusivityInterp Kf Ks qK γ := by
  have hw := rampWeight_mem_Icc hq hγ
  have hsplit : thermalDiffusivityInterp Kf Ks qK γ =
      (1 - rampWeight qK γ) * Kf + rampWeight qK γ * Ks := by
    rw [thermalDiffusivityInterp_def]; ring
  rw [hsplit]
  calc
    0 < min Kf Ks := lt_min hKf hKs
    _ = (1 - rampWeight qK γ) * min Kf Ks + rampWeight qK γ * min Kf Ks := by ring
    _ ≤ (1 - rampWeight qK γ) * Kf + rampWeight qK γ * Ks :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left Kf Ks) (sub_nonneg.2 hw.2))
        (mul_le_mul_of_nonneg_left (min_le_right Kf Ks) hw.1)

/-- Exact derivative of interpolated thermal diffusivity `dK_γ / dγ`. -/
theorem hasDerivAt_thermalDiffusivityInterp (Kf Ks : ℝ) {qK γ : ℝ} (hqγ : qK + γ ≠ 0) :
    HasDerivAt (thermalDiffusivityInterp Kf Ks qK)
      (-(Ks - Kf) * qK * (qK + 1) / (qK + γ) ^ 2) γ := by
  have h := ((hasDerivAt_rampWeight hqγ).const_mul (Ks - Kf)).const_add Kf
  rw [show thermalDiffusivityInterp Kf Ks qK = fun x ↦ Kf + (Ks - Kf) * rampWeight qK x from
    funext (thermalDiffusivityInterp_def Kf Ks qK)]
  convert h using 1; ring

/-- Induced LKS thermal diffusivity parameter `B_γ = 1 / 2 - 3 * K_γ / Δx`. -/
noncomputable def lksDiffusivityParam (dx Kf Ks qK γ : ℝ) : ℝ :=
  1 / 2 - 3 * thermalDiffusivityInterp Kf Ks qK γ / dx

/-- Definitional unfolding of `lksDiffusivityParam`. -/
theorem lksDiffusivityParam_def (dx Kf Ks qK γ : ℝ) :
    lksDiffusivityParam dx Kf Ks qK γ = 1 / 2 - 3 * thermalDiffusivityInterp Kf Ks qK γ / dx := rfl

/-- For nonzero lattice spacing `Δx ≠ 0`, `lksThermalDiffusivity Δx (lksDiffusivityParam ...)`
recovers the interpolated thermal diffusivity `K_γ`. -/
theorem lksThermalDiffusivity_lksDiffusivityParam {dx : ℝ} (hdx : dx ≠ 0) (Kf Ks qK γ : ℝ) :
    lksThermalDiffusivity dx (lksDiffusivityParam dx Kf Ks qK γ) =
      thermalDiffusivityInterp Kf Ks qK γ := (lksThermalDiffusivity_eq_iff hdx _ _).2 rfl

/-- Exact derivative of the induced LKS diffusivity parameter `dB_γ / dγ`. -/
theorem hasDerivAt_lksDiffusivityParam (dx Kf Ks : ℝ) {qK γ : ℝ} (hqγ : qK + γ ≠ 0) :
    HasDerivAt (lksDiffusivityParam dx Kf Ks qK)
      (3 * (Ks - Kf) * qK * (qK + 1) / (dx * (qK + γ) ^ 2)) γ := by
  have h1 := (((hasDerivAt_thermalDiffusivityInterp Kf Ks hqγ).const_mul 3).div_const dx).const_sub
    (1 / 2 : ℝ)
  rw [show lksDiffusivityParam dx Kf Ks qK =
    fun x ↦ 1 / 2 - 3 * thermalDiffusivityInterp Kf Ks qK x / dx from
      funext (lksDiffusivityParam_def dx Kf Ks qK)]
  convert h1 using 1; simp only [div_eq_mul_inv, mul_inv]; ring

/-- For `Δx > 0`, `Kf > 0`, `Ks > 0`, `qK > 0`, and `γ ∈ [0, 1]`, `lksDiffusivityParam < 1 / 2`. -/
theorem lksDiffusivityParam_lt_half {dx Kf Ks qK γ : ℝ} (hdx : 0 < dx) (hKf : 0 < Kf)
    (hKs : 0 < Ks) (hq : 0 < qK) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    lksDiffusivityParam dx Kf Ks qK γ < 1 / 2 := by
  rw [lksDiffusivityParam_def]
  have hpos : 0 < 3 * thermalDiffusivityInterp Kf Ks qK γ / dx :=
    div_pos (mul_pos (by norm_num) (thermalDiffusivityInterp_pos hKf hKs hq hγ)) hdx
  linarith

/-- Fictitious solid heat source coefficient `β_γ = βBar * q_β * (1 - γ) / (q_β + γ)`. -/
noncomputable def heatSourceCoeff (βBar qβ γ : ℝ) : ℝ := βBar * rampWeight qβ γ

/-- Definitional unfolding of `heatSourceCoeff`. -/
theorem heatSourceCoeff_def (βBar qβ γ : ℝ) :
    heatSourceCoeff βBar qβ γ = βBar * rampWeight qβ γ := rfl

/-- In the solid region `γ = 0`, `heatSourceCoeff βBar qβ 0 = βBar` when `qβ ≠ 0`. -/
@[simp]
theorem heatSourceCoeff_zero (βBar : ℝ) {qβ : ℝ} (hq : qβ ≠ 0) :
    heatSourceCoeff βBar qβ 0 = βBar := by rw [heatSourceCoeff_def, rampWeight_zero hq, mul_one]

/-- In the fluid region `γ = 1`, `heatSourceCoeff βBar qβ 1 = 0`. -/
@[simp]
theorem heatSourceCoeff_one (βBar qβ : ℝ) : heatSourceCoeff βBar qβ 1 = 0 := by
  rw [heatSourceCoeff_def, rampWeight_one, mul_zero]

/-- Exact derivative of the heat source coefficient `dβ_γ / dγ`. -/
theorem hasDerivAt_heatSourceCoeff (βBar : ℝ) {qβ γ : ℝ} (hqγ : qβ + γ ≠ 0) :
    HasDerivAt (heatSourceCoeff βBar qβ) (-βBar * qβ * (qβ + 1) / (qβ + γ) ^ 2) γ := by
  have h := (hasDerivAt_rampWeight hqγ).const_mul βBar
  rw [show heatSourceCoeff βBar qβ = fun x ↦ βBar * rampWeight qβ x from
    funext (heatSourceCoeff_def βBar qβ)]
  convert h using 1; ring

/-- Fictitious solid heat source `Q(γ, T) = β_γ * (1 - T)`. -/
noncomputable def fictitiousHeatSource (βBar qβ γ T : ℝ) : ℝ :=
  heatSourceCoeff βBar qβ γ * (1 - T)

/-- Definitional unfolding of `fictitiousHeatSource`. -/
theorem fictitiousHeatSource_def (βBar qβ γ T : ℝ) :
    fictitiousHeatSource βBar qβ γ T = heatSourceCoeff βBar qβ γ * (1 - T) := rfl

/-- At reference temperature `T = 1`, the fictitious heat source vanishes. -/
@[simp]
theorem fictitiousHeatSource_one_temp (βBar qβ γ : ℝ) :
    fictitiousHeatSource βBar qβ γ 1 = 0 := by
  rw [fictitiousHeatSource_def, sub_self, mul_zero]

/-- In the fluid region `γ = 1`, the fictitious heat source vanishes. -/
@[simp]
theorem fictitiousHeatSource_one_gamma (βBar qβ T : ℝ) :
    fictitiousHeatSource βBar qβ 1 T = 0 := by
  rw [fictitiousHeatSource_def, heatSourceCoeff_one, zero_mul]

/-- Partial derivative of `fictitiousHeatSource` with respect to density `γ`. -/
theorem hasDerivAt_fictitiousHeatSource_gamma (βBar qβ T : ℝ) {γ : ℝ} (hqγ : qβ + γ ≠ 0) :
    HasDerivAt (fun g ↦ fictitiousHeatSource βBar qβ g T)
      ((-βBar * qβ * (qβ + 1) / (qβ + γ) ^ 2) * (1 - T)) γ :=
  (hasDerivAt_heatSourceCoeff βBar hqγ).mul_const (1 - T)

/-- Partial derivative of `fictitiousHeatSource` with respect to temperature `T`: `∂Q/∂T = -β_γ`.
-/
theorem hasDerivAt_fictitiousHeatSource_temp (βBar qβ γ T : ℝ) :
    HasDerivAt (fictitiousHeatSource βBar qβ γ) (-heatSourceCoeff βBar qβ γ) T := by
  have h := ((hasDerivAt_id' T).const_sub 1).const_mul (heatSourceCoeff βBar qβ γ)
  rw [show fictitiousHeatSource βBar qβ γ = fun temp ↦ heatSourceCoeff βBar qβ γ * (1 - temp) from
    funext (fictitiousHeatSource_def βBar qβ γ)]
  simpa only [mul_neg, mul_one] using h

/-- Boussinesq buoyancy body force `G = β * (T - Tref) • g ∈ EuclideanSpace ℝ (Fin d)`. -/
def boussinesqForce {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (β Tref T : ℝ) :
    EuclideanSpace ℝ (Fin d) := (β * (T - Tref)) • g

/-- Definitional unfolding of `boussinesqForce`. -/
theorem boussinesqForce_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (β Tref T : ℝ) :
    boussinesqForce g β Tref T = (β * (T - Tref)) • g := rfl

/-- Componentwise evaluation of `boussinesqForce`. -/
@[simp]
theorem boussinesqForce_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (β Tref T : ℝ) (α : Fin d) :
    boussinesqForce g β Tref T α = β * (T - Tref) * g α := by
  rw [boussinesqForce_def, PiLp.smul_apply, smul_eq_mul]

/-- At the reference temperature `T = Tref`, the Boussinesq buoyancy force vanishes. -/
@[simp]
theorem boussinesqForce_at_ref {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (β Tref : ℝ) :
    boussinesqForce g β Tref Tref = 0 := by simp [boussinesqForce_def]

/-- Exact derivative of `boussinesqForce` component `α` with respect to temperature `T`:
`∂G_α / ∂T = g_α * β`. -/
theorem hasDerivAt_boussinesqForce_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (β Tref T : ℝ) (α : Fin d) :
    HasDerivAt (fun temp ↦ boussinesqForce g β Tref temp α) (g α * β) T := by
  have hlin := (((hasDerivAt_id' T).sub_const Tref).const_mul β).mul_const (g α)
  simpa only [boussinesqForce_apply, mul_one, mul_comm] using hlin

end MaterialInterpolations

/-! ### 3. Continuous Thermal Fluid PDE Predicates and Poiseuille Solution -/

section GoverningPDEs

variable {d : ℕ}

/-- Pointwise continuity equation `∇ · u(x) = 0` on `EuclideanSpace ℝ (Fin d)`, guarded by
componentwise spatial differentiability `HasCoordPartialsAt u x`. -/
def SatisfiesContinuityAt (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  HasCoordPartialsAt u x ∧ spatialDiv u x = 0

/-- Definitional characterization of `SatisfiesContinuityAt`. -/
theorem satisfiesContinuityAt_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesContinuityAt u x ↔ HasCoordPartialsAt u x ∧ spatialDiv u x = 0 := Iff.rfl

/-- Equational characterization of `SatisfiesContinuityAt`. -/
theorem satisfiesContinuityAt_iff (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesContinuityAt u x ↔ HasCoordPartialsAt u x ∧ spatialDiv u x = 0 := Iff.rfl

/-- Pointwise Brinkman–Navier–Stokes momentum equation at `(t, x)` (guarded by temporal and
spatial differentiability):
`∂_t u_α + ∑_β u_β ∂_β u_α = -∂_α p + ν ∑_β ∂_β^2 u_α - alpha(x) u_α + G_α`. -/
def SatisfiesBrinkmanNSAt (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (alpha : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  DifferentiableAt ℝ (p t) x ∧
    HasCoordPartialsAt (u t) x ∧
    (∀ α : Fin d, DifferentiableAt ℝ (fun s ↦ u s x α) t) ∧
    (∀ α β : Fin d, DifferentiableAt ℝ (fun y ↦ coordPartial (fun z ↦ u t z α) β y) x) ∧
    ∀ α : Fin d, deriv (fun s ↦ u s x α) t +
        ∑ β : Fin d, u t x β * coordPartial (fun y ↦ u t y α) β x =
      -coordPartial (p t) α x +
        ν * ∑ β : Fin d, coordPartial (fun y ↦ coordPartial (fun z ↦ u t z α) β y) β x -
        alpha x * u t x α + G t x α

/-- Definitional characterization of `SatisfiesBrinkmanNSAt`. -/
theorem satisfiesBrinkmanNSAt_def (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (alpha : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesBrinkmanNSAt p u ν alpha G t x ↔
      DifferentiableAt ℝ (p t) x ∧
        HasCoordPartialsAt (u t) x ∧
        (∀ α : Fin d, DifferentiableAt ℝ (fun s ↦ u s x α) t) ∧
        (∀ α β : Fin d, DifferentiableAt ℝ (fun y ↦ coordPartial (fun z ↦ u t z α) β y) x) ∧
        ∀ α : Fin d,
          deriv (fun s ↦ u s x α) t + ∑ β : Fin d, u t x β * coordPartial (fun y ↦ u t y α) β x =
          -coordPartial (p t) α x +
            ν * ∑ β : Fin d, coordPartial (fun y ↦ coordPartial (fun z ↦ u t z α) β y) β x -
            alpha x * u t x α + G t x α := Iff.rfl

/-- Equational characterization of `SatisfiesBrinkmanNSAt`. -/
theorem satisfiesBrinkmanNSAt_iff (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ν : ℝ)
    (alpha : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesBrinkmanNSAt p u ν alpha G t x ↔
      DifferentiableAt ℝ (p t) x ∧
        HasCoordPartialsAt (u t) x ∧
        (∀ α : Fin d, DifferentiableAt ℝ (fun s ↦ u s x α) t) ∧
        (∀ α β : Fin d, DifferentiableAt ℝ (fun y ↦ coordPartial (fun z ↦ u t z α) β y) x) ∧
        ∀ α : Fin d,
          deriv (fun s ↦ u s x α) t + ∑ β : Fin d, u t x β * coordPartial (fun y ↦ u t y α) β x =
          -coordPartial (p t) α x +
            ν * ∑ β : Fin d, coordPartial (fun y ↦ coordPartial (fun z ↦ u t z α) β y) β x -
            alpha x * u t x α + G t x α := Iff.rfl

/-- Pointwise thermal energy equation at `(t, x)` (guarded by temporal, spatial, and diffusive-flux
differentiability):
`∂_t T + ∑_α u_α ∂_α T = ∑_α ∂_α (K ∂_α T) + Q`. -/
def SatisfiesThermalEnergyAt (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  DifferentiableAt ℝ (fun s ↦ T s x) t ∧
    DifferentiableAt ℝ (T t) x ∧
    (∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ K y * coordPartial (T t) α y) x) ∧
    deriv (fun s ↦ T s x) t + ∑ α : Fin d, u t x α * coordPartial (T t) α x =
      ∑ α : Fin d, coordPartial (fun y ↦ K y * coordPartial (T t) α y) α x + Q t x

/-- Definitional characterization of `SatisfiesThermalEnergyAt`. -/
theorem satisfiesThermalEnergyAt_def (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesThermalEnergyAt u T K Q t x ↔
      DifferentiableAt ℝ (fun s ↦ T s x) t ∧
        DifferentiableAt ℝ (T t) x ∧
        (∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ K y * coordPartial (T t) α y) x) ∧
        deriv (fun s ↦ T s x) t + ∑ α : Fin d, u t x α * coordPartial (T t) α x =
          ∑ α : Fin d, coordPartial (fun y ↦ K y * coordPartial (T t) α y) α x + Q t x := Iff.rfl

/-- Equational characterization of `SatisfiesThermalEnergyAt`. -/
theorem satisfiesThermalEnergyAt_iff (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesThermalEnergyAt u T K Q t x ↔
      DifferentiableAt ℝ (fun s ↦ T s x) t ∧
        DifferentiableAt ℝ (T t) x ∧
        (∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ K y * coordPartial (T t) α y) x) ∧
        deriv (fun s ↦ T s x) t + ∑ α : Fin d, u t x α * coordPartial (T t) α x =
          ∑ α : Fin d, coordPartial (fun y ↦ K y * coordPartial (T t) α y) α x + Q t x := Iff.rfl

end GoverningPDEs

section PoiseuilleSolution

/-- Steady 2D parabolic Poiseuille velocity field `u(t, (x, y)) = (u0 * (y - a) * (y - b), 0)`. -/
def poiseuilleVelocity (u0 a b _t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun α : Fin 2 ↦ if α = 0 then u0 * (x 1 - a) * (x 1 - b) else 0)

/-- Definitional unfolding of `poiseuilleVelocity`. -/
theorem poiseuilleVelocity_def (u0 a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVelocity u0 a b t x =
      WithLp.toLp 2 (fun α : Fin 2 ↦ if α = 0 then u0 * (x 1 - a) * (x 1 - b) else 0) := rfl

/-- Component `0` (`x`-velocity) of `poiseuilleVelocity`. -/
@[simp]
theorem poiseuilleVelocity_apply_zero (u0 a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVelocity u0 a b t x 0 = u0 * (x 1 - a) * (x 1 - b) := rfl

/-- Component `1` (`y`-velocity) of `poiseuilleVelocity`. -/
@[simp]
theorem poiseuilleVelocity_apply_one (u0 a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVelocity u0 a b t x 1 = 0 := rfl

/-- At `u0 = 0`, `poiseuilleVelocity` vanishes identically. -/
@[simp]
theorem poiseuilleVelocity_zero (a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVelocity 0 a b t x = 0 := by ext α; fin_cases α <;> simp

/-- Steady 2D linear Poiseuille pressure field `p(t, (x, y)) = 2 * ν * u0 * x`. -/
def poiseuillePressure (ν u0 _t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * ν * u0 * x 0

/-- Definitional unfolding of `poiseuillePressure`. -/
theorem poiseuillePressure_def (ν u0 t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuillePressure ν u0 t x = 2 * ν * u0 * x 0 := rfl

/-- At `u0 = 0`, `poiseuillePressure` vanishes identically. -/
@[simp]
theorem poiseuillePressure_zero_vel (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuillePressure ν 0 t x = 0 := by simp [poiseuillePressure]

private lemma differentiableAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x := by
  have h : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) =
      ⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    funext fun y ↦ (PiLp.proj_apply 2 (fun _ : Fin d ↦ ℝ) i y).symm
  rw [h]; exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt

private lemma hasCoordPartialsAt_poiseuilleVelocity (u0 a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasCoordPartialsAt (poiseuilleVelocity u0 a b t) x := by
  rw [hasCoordPartialsAt_iff, Fin.forall_fin_two]
  refine ⟨?_, differentiableAt_const 0⟩
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ poiseuilleVelocity u0 a b t y 0) =
      fun y ↦ u0 * ((y 1 - a) * (y 1 - b)) := funext fun y ↦ by simp [mul_assoc]
  have hda : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - a) x :=
    (differentiableAt_coord 1 x).fun_sub (differentiableAt_const a)
  have hdb : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - b) x :=
    (differentiableAt_coord 1 x).fun_sub (differentiableAt_const b)
  rw [hfun]
  exact (differentiableAt_const u0).fun_mul (hda.fun_mul hdb)

private lemma coordPartial_poiseuilleVelocity_zero (u0 a b t : ℝ) (β : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartial (fun y ↦ poiseuilleVelocity u0 a b t y 0) β x =
      if β = 1 then u0 * ((x 1 - b) + (x 1 - a)) else 0 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ poiseuilleVelocity u0 a b t y 0) =
      fun y ↦ u0 * ((y 1 - a) * (y 1 - b)) := funext fun y ↦ by simp [mul_assoc]
  have hda : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - a) x :=
    (differentiableAt_coord 1 x).fun_sub (differentiableAt_const a)
  have hdb : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - b) x :=
    (differentiableAt_coord 1 x).fun_sub (differentiableAt_const b)
  rw [hfun, coordPartial_const_mul u0 β (hda.fun_mul hdb), coordPartial_mul β hda hdb,
    coordPartial_sub β (differentiableAt_coord 1 x) (differentiableAt_const a),
    coordPartial_sub β (differentiableAt_coord 1 x) (differentiableAt_const b),
    coordPartial_const, coordPartial_const, coordPartial_coord]
  fin_cases β <;> simp

/-- Analytic 2D parabolic Poiseuille velocity is differentiable and divergence-free everywhere. -/
theorem poiseuilleVelocity_satisfiesContinuityAt (u0 a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : SatisfiesContinuityAt (poiseuilleVelocity u0 a b t) x := by
  rw [satisfiesContinuityAt_def]
  refine ⟨hasCoordPartialsAt_poiseuilleVelocity u0 a b t x, ?_⟩
  rw [spatialDiv_def, Fin.sum_univ_two, coordPartial_poiseuilleVelocity_zero]
  simp

/-- Analytic 2D parabolic Poiseuille flow with linear pressure satisfies the steady Brinkman–
Navier–Stokes momentum equation everywhere when `alpha = 0` and `G = 0`. -/
theorem poiseuille_satisfiesBrinkmanNSAt (ν u0 a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesBrinkmanNSAt (poiseuillePressure ν u0) (poiseuilleVelocity u0 a b)
      ν (fun _ ↦ 0) (fun _ _ ↦ 0) t x := by
  rw [satisfiesBrinkmanNSAt_def]
  have hp_diff : DifferentiableAt ℝ (poiseuillePressure ν u0 t) x := by
    have hpf : poiseuillePressure ν u0 t = fun y ↦ (2 * ν * u0) * y 0 :=
      funext fun y ↦ poiseuillePressure_def ν u0 t y
    rw [hpf]
    exact (differentiableAt_const (2 * ν * u0)).fun_mul (differentiableAt_coord 0 x)
  have ht_diff : ∀ α : Fin 2,
      DifferentiableAt ℝ (fun s ↦ poiseuilleVelocity u0 a b s x α) t := by
    rw [Fin.forall_fin_two]
    exact ⟨differentiableAt_const _, differentiableAt_const 0⟩
  have h00 : (fun y ↦ coordPartial (fun z ↦ poiseuilleVelocity u0 a b t z 0) 0 y) =
      fun _ ↦ 0 := funext fun y ↦ by rw [coordPartial_poiseuilleVelocity_zero]; simp
  have h01 : (fun y ↦ coordPartial (fun z ↦ poiseuilleVelocity u0 a b t z 0) 1 y) =
      fun y ↦ u0 * ((y 1 - b) + (y 1 - a)) :=
    funext fun y ↦ by rw [coordPartial_poiseuilleVelocity_zero]; simp
  have hda := (differentiableAt_coord 1 x).fun_sub (differentiableAt_const a)
  have hdb := (differentiableAt_coord 1 x).fun_sub (differentiableAt_const b)
  have h2_diff : ∀ α β : Fin 2,
      DifferentiableAt ℝ
        (fun y ↦ coordPartial (fun z ↦ poiseuilleVelocity u0 a b t z α) β y) x := by
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [h00]; exact differentiableAt_const 0
    · rw [h01]; exact (differentiableAt_const u0).fun_mul (hdb.fun_add hda)
    · simp only [poiseuilleVelocity_apply_one, coordPartial_const]
      exact differentiableAt_const 0
    · simp only [poiseuilleVelocity_apply_one, coordPartial_const]
      exact differentiableAt_const 0
  have hp : ∀ α : Fin 2, coordPartial (poiseuillePressure ν u0 t) α x =
      if α = 0 then 2 * ν * u0 else 0 := fun α ↦ by
    have hpf : poiseuillePressure ν u0 t = fun y ↦ (2 * ν * u0) * y 0 :=
      funext fun y ↦ poiseuillePressure_def ν u0 t y
    rw [hpf, coordPartial_const_mul _ α (differentiableAt_coord 0 x), coordPartial_coord]
    fin_cases α <;> simp
  have hlap0 : (∑ β : Fin 2,
      coordPartial (fun y ↦ coordPartial (fun z ↦ poiseuilleVelocity u0 a b t z 0) β y) β x) =
      2 * u0 := by
    rw [Fin.sum_univ_two, h00, h01, coordPartial_const, zero_add,
      coordPartial_const_mul u0 1 (hdb.fun_add hda), coordPartial_add 1 hdb hda,
      coordPartial_sub 1 (differentiableAt_coord 1 x) (differentiableAt_const b),
      coordPartial_sub 1 (differentiableAt_coord 1 x) (differentiableAt_const a),
      coordPartial_const, coordPartial_const, coordPartial_coord]
    simp only [↓reduceIte, sub_zero]; ring
  refine ⟨hp_diff, hasCoordPartialsAt_poiseuilleVelocity u0 a b t x, ht_diff, h2_diff, ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have hdt : deriv (fun s ↦ poiseuilleVelocity u0 a b s x 0) t = 0 := deriv_const t _
    have hconv : (∑ β : Fin 2, poiseuilleVelocity u0 a b t x β *
        coordPartial (fun y ↦ poiseuilleVelocity u0 a b t y 0) β x) = 0 := by
      rw [Fin.sum_univ_two, coordPartial_poiseuilleVelocity_zero,
        coordPartial_poiseuilleVelocity_zero, poiseuilleVelocity_apply_one]; simp
    rw [hdt, hconv, zero_add, hp 0, hlap0]
    simp only [↓reduceIte, zero_mul, sub_zero, PiLp.zero_apply, add_zero]; ring
  · simp [deriv_const t, hp 1]

/-- A spatially and temporally constant temperature field `T(t, x) = T0` satisfies the thermal
energy equation for any velocity field `u` and spatial diffusivity `K` when `Q = 0`. -/
theorem constTemp_satisfiesThermalEnergyAt {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (T0 : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesThermalEnergyAt u (fun _ _ ↦ T0) K (fun _ _ ↦ 0) t x := by
  rw [satisfiesThermalEnergyAt_def]
  refine ⟨differentiableAt_const T0, differentiableAt_const T0, fun α ↦ ?_, ?_⟩
  · simp only [coordPartial_const, mul_zero]
    exact differentiableAt_const 0
  · have hdt : deriv (fun _ : ℝ ↦ T0) t = 0 := deriv_const t T0
    simp only [hdt, coordPartial_const, mul_zero, Finset.sum_const_zero, add_zero]

/-- Combined non-vacuity check: in the pure fluid domain `γ ≡ 1` with constant temperature
`T ≡ 1 = Tref`, steady 2D Poiseuille flow satisfies continuity, Brinkman–Navier–Stokes with
RAMP-interpolated impermeability `brinkmanAlpha` and `boussinesqForce`, and thermal energy with
RAMP-interpolated diffusivity `thermalDiffusivityInterp` and `fictitiousHeatSource`. -/
theorem poiseuille_constTemp_satisfiesThermalFluidSystem
    (αBar qα Kf Ks qK βBar qβ ν u0 a b : ℝ) (g : EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let alpha : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ brinkmanAlpha αBar qα (γ y)
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ thermalDiffusivityInterp Kf Ks qK (γ y)
    let T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s y ↦ boussinesqForce g β 1 (T s y)
    let Q : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s y ↦ fictitiousHeatSource βBar qβ (γ y) (T s y)
    SatisfiesContinuityAt (poiseuilleVelocity u0 a b t) x ∧
      SatisfiesBrinkmanNSAt (poiseuillePressure ν u0) (poiseuilleVelocity u0 a b)
        ν alpha G t x ∧
      SatisfiesThermalEnergyAt (poiseuilleVelocity u0 a b) T K Q t x := by
  refine ⟨poiseuilleVelocity_satisfiesContinuityAt u0 a b t x, ?_, ?_⟩
  · simpa only [brinkmanAlpha_one, boussinesqForce_at_ref] using
      poiseuille_satisfiesBrinkmanNSAt ν u0 a b t x
  · simpa only [fictitiousHeatSource_one_temp] using
      constTemp_satisfiesThermalEnergyAt (poiseuilleVelocity u0 a b)
        (fun y ↦ thermalDiffusivityInterp Kf Ks qK 1) 1 t x

end PoiseuilleSolution

end Papers.arxiv_2411_03090

end
