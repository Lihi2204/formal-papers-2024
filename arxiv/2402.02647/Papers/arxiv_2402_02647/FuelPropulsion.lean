module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Venkateshwaran, Indu Kant Deo, Jasmin
   Jelovica, Rajeev K. Jaiman, "A multi-objective optimization framework for reducing the impact
   of ship noise on marine mammals", arXiv:2402.02647 (v1), https://arxiv.org/abs/2402.02647v1.
   Original paper copyright (c) 2024 Akash Venkateshwaran, Indu Kant Deo, Jasmin Jelovica,
   Rajeev K. Jaiman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lap–Keller Hull Resistance, Propulsion Power, and Voyage Fuel Consumption

This module formalizes under standard Lean axioms the ship hull resistance, propulsion power,
specific fuel oil consumption, sailing arrival time, voyage fuel consumption objective, vessel
hull geometry, case-study route specifications, and model-verification error metrics from
`arXiv:2402.02647v1`.

## Main declarations

* `Papers.arxiv_2402_02647.ShipResistanceParams`, `frictionalResistance`,
  `residuaryResistance`, `incrementalResistance`, `totalWaterResistance`,
  `variableWaterResistance`: Lap–Keller still-water resistance decomposition, quadratic speed
  scaling, and strict convexity.
* `Papers.arxiv_2402_02647.effectivePower`, `brakePower`, `fuelConsumptionRate`,
  `maxPowerSpeedBound`: propulsion power chain, cubic speed scaling of effective and brake power,
  and exact inversion of the maximum engine brake-power bound.
* `Papers.arxiv_2402_02647.engineLoadFraction`, `quadraticSfoc`, `optimalLoadSpeed`,
  `speedSfoc`: U-shaped specific fuel oil consumption as a strictly convex function of engine load
  fraction, demonstrating why excessive slow-steaming into low engine loads raises specific fuel
  oil consumption.
* `Papers.arxiv_2402_02647.legSailingTime`, `voyageArrivalTime`, `slownessProfile`,
  `voyageFuelObjective`, `lapKellerVoyageFuel`, `lapKellerSlownessFuel`: leg transit times, total
  voyage arrival time (strictly antitone and strictly convex in leg speeds, linear in slowness
  coordinates), the leg-velocity cancellation identity, and strict convexity of quadratic-drag
  voyage fuel both in leg velocities and in slowness coordinates.
* `Papers.arxiv_2402_02647.constantVoyageSpeed`, `constantVoyageSpeed_fuel_dominant_optimal`,
  `IsVoyageFeasible`, `constantVoyageSpeed_unique_constrained_minimizer`: closed-form proof via
  strict Jensen inequality on $t \mapsto t^{-2}$ that the constant-speed profile
  $v_i = (\sum_j d_j) / \mathrm{ETA}$ saturates the arrival-time constraint and is the unique
  global minimizer of quadratic-drag voyage fuel consumption across all feasible speed profiles.
* `Papers.arxiv_2402_02647.ShipHullGeometry`, `containership6900TEU`, `VoyageRouteSpec`,
  `caseTRoute`, `caseARoute`, `caseBRoute`, `relativePercentError`, `maxRelativePercentError`:
  hull geometry of the 6900 TEU containership, route parameters and nominal fuel-dominant speeds
  for Cases T, A, and B, and relative percentage error metrics for Lap–Keller validation.

## Source correspondence

* `main.tex` (`arXiv:2402.02647v1`), Section 2 (line 194) and
  Section 3 (lines 230–237): route discretization into sailing legs, leg transit times, and
  low-load fuel-rate trade-off.
* `main.tex`, Section 3.2 (lines 475–505, and lines 498–502): voyage fuel objective
  $\mathcal{J}_2$, hourly fuel
  consumption rate $F(v_i;\phi)$, brake power $P_B$, effective power $P_E$, and Lap–Keller
  resistance $R_{\mathrm{total}} = R_f + R_r + R_i = (C_f + C_r + C_a)\frac{1}{2}\rho v^2 S$.
* `main.tex`, Section 4 (lines 526–539), Section 5 (lines
  648–662), and Section 6 (lines 679, 736, 749): arrival-time, speed-box, and maximum brake-power
  constraints; Case T, Case A, and Case B route parameters; and constant-speed behavior of the
  fuel-dominant profile.
* `main.tex`, Appendix A (`\label{sec_lap_verif}`, lines 796–806)
  and Appendix B (`\label{sec_props_ship_env}`,
  lines 810–842): Lap–Keller verification error criterion ($\le 0.18\%$), SFOC-versus-load curve,
  and 6900 TEU containership geometry (Table 2).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2402_02647

/-! ### Convexity helpers -/

/-- Internal helper: positive scalar multiple of a strictly convex real-valued function. -/
private lemma strictConvexOn_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun x ↦ c * f x) where
  left := hf.1
  right := by
    intro x hx y hy hxy a b ha hb hab
    simp only [smul_eq_mul]
    have hlt := hf.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hlt
    nlinarith

/-- Internal helper: a finite sum of coordinatewise strictly convex real functions on a product
domain in `Fin L → ℝ` is strictly convex. -/
private lemma strictConvexOn_pi_sum {L : ℕ} {s : Fin L → Set ℝ} {f : Fin L → ℝ → ℝ}
    (hf : ∀ i, StrictConvexOn ℝ (s i) (f i)) :
    StrictConvexOn ℝ {v : Fin L → ℝ | ∀ i, v i ∈ s i} (fun v ↦ ∑ i, f i (v i)) where
  left := fun _ hx _ hy _ _ ha hb hab i ↦ (hf i).1 (hx i) (hy i) ha hb hab
  right := by
    intro x hx y hy hxy a b ha hb hab
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    have hle : ∀ i ∈ Finset.univ,
        f i (a * x i + b * y i) ≤ a * f i (x i) + b * f i (y i) :=
      fun i _ ↦ (hf i).convexOn.2 (hx i) (hy i) ha.le hb.le hab
    have hlt : f i₀ (a * x i₀ + b * y i₀) < a * f i₀ (x i₀) + b * f i₀ (y i₀) :=
      (hf i₀).2 (hx i₀) (hy i₀) hi₀ ha hb hab
    calc
      ∑ i, f i (a * x i + b * y i) < ∑ i, (a * f i (x i) + b * f i (y i)) :=
        Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
      _ = a * ∑ i, f i (x i) + b * ∑ i, f i (y i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ### Lap–Keller still-water hull resistance and component decomposition -/

/-- Hydrodynamic resistance coefficients and hull wetted-surface parameters for the Lap–Keller
still-water resistance model. -/
@[ext]
structure ShipResistanceParams where
  /-- Specific frictional resistance coefficient $C_f$. -/
  cf : ℝ
  /-- Specific residuary resistance coefficient $C_r$. -/
  cr : ℝ
  /-- Specific incremental resistance coefficient $C_a$ accounting for hull roughness. -/
  ca : ℝ
  /-- Seawater density $\rho$ ($\mathrm{kg}/\mathrm{m}^3$). -/
  rho : ℝ
  /-- Wetted hull surface area $S$ ($\mathrm{m}^2$). -/
  wetArea : ℝ

/-- Combined total resistance coefficient $C_f + C_r + C_a$. -/
def ShipResistanceParams.totalCoeff (p : ShipResistanceParams) : ℝ :=
  p.cf + p.cr + p.ca

@[simp, grind =]
theorem ShipResistanceParams.totalCoeff_def (p : ShipResistanceParams) :
    p.totalCoeff = p.cf + p.cr + p.ca := rfl

/-- Quadratic hydrodynamic drag factor $(C_f + C_r + C_a)\frac{1}{2}\rho S$ relating $v^2$ to
total still-water resistance. -/
noncomputable def ShipResistanceParams.dragFactor (p : ShipResistanceParams) : ℝ :=
  (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * p.wetArea

@[simp, grind =]
theorem ShipResistanceParams.dragFactor_def (p : ShipResistanceParams) :
    p.dragFactor = (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * p.wetArea := rfl

theorem ShipResistanceParams.dragFactor_nonneg (p : ShipResistanceParams)
    (hc : 0 ≤ p.cf + p.cr + p.ca) (hrho : 0 ≤ p.rho) (hS : 0 ≤ p.wetArea) :
    0 ≤ p.dragFactor := by
  rw [ShipResistanceParams.dragFactor_def]; positivity

theorem ShipResistanceParams.dragFactor_pos (p : ShipResistanceParams)
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) :
    0 < p.dragFactor := by
  rw [ShipResistanceParams.dragFactor_def]; positivity

/-- Frictional hull resistance $R_f(v) = C_f \frac{1}{2} \rho v^2 S$. -/
noncomputable def frictionalResistance (p : ShipResistanceParams) (v : ℝ) : ℝ :=
  p.cf * (1 / 2) * p.rho * v ^ 2 * p.wetArea

/-- Residuary hull resistance $R_r(v) = C_r \frac{1}{2} \rho v^2 S$. -/
noncomputable def residuaryResistance (p : ShipResistanceParams) (v : ℝ) : ℝ :=
  p.cr * (1 / 2) * p.rho * v ^ 2 * p.wetArea

/-- Incremental (roughness) hull resistance $R_i(v) = C_a \frac{1}{2} \rho v^2 S$. -/
noncomputable def incrementalResistance (p : ShipResistanceParams) (v : ℝ) : ℝ :=
  p.ca * (1 / 2) * p.rho * v ^ 2 * p.wetArea

/-- Total still-water resistance $R_{\mathrm{total}}(v) = (C_f + C_r + C_a)\frac{1}{2}\rho v^2 S$
in the Lap–Keller model. -/
noncomputable def totalWaterResistance (p : ShipResistanceParams) (v : ℝ) : ℝ :=
  (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * v ^ 2 * p.wetArea

/-- Still-water resistance $C_{\mathrm{total}}(v)\frac{1}{2}\rho v^2 S$ with a speed-dependent
total resistance coefficient $C_{\mathrm{total}}(v)$. -/
noncomputable def variableWaterResistance (cTotal : ℝ → ℝ) (rho wetArea v : ℝ) : ℝ :=
  cTotal v * (1 / 2) * rho * v ^ 2 * wetArea

theorem frictionalResistance_def (p : ShipResistanceParams) (v : ℝ) :
    frictionalResistance p v = p.cf * (1 / 2) * p.rho * v ^ 2 * p.wetArea := rfl

theorem residuaryResistance_def (p : ShipResistanceParams) (v : ℝ) :
    residuaryResistance p v = p.cr * (1 / 2) * p.rho * v ^ 2 * p.wetArea := rfl

theorem incrementalResistance_def (p : ShipResistanceParams) (v : ℝ) :
    incrementalResistance p v = p.ca * (1 / 2) * p.rho * v ^ 2 * p.wetArea := rfl

theorem totalWaterResistance_def (p : ShipResistanceParams) (v : ℝ) :
    totalWaterResistance p v = (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * v ^ 2 * p.wetArea := rfl

theorem variableWaterResistance_def (cTotal : ℝ → ℝ) (rho wetArea v : ℝ) :
    variableWaterResistance cTotal rho wetArea v = cTotal v * (1 / 2) * rho * v ^ 2 * wetArea :=
  rfl

@[simp, grind =]
theorem totalWaterResistance_zero (p : ShipResistanceParams) : totalWaterResistance p 0 = 0 := by
  simp [totalWaterResistance]

/-- Total Lap–Keller still-water resistance equals the sum of frictional, residuary, and
incremental hull resistance components. -/
theorem totalWaterResistance_eq_sum_components (p : ShipResistanceParams) (v : ℝ) :
    totalWaterResistance p v =
      frictionalResistance p v + residuaryResistance p v + incrementalResistance p v := by
  unfold totalWaterResistance frictionalResistance residuaryResistance incrementalResistance; ring

theorem totalWaterResistance_eq_dragFactor_mul_sq (p : ShipResistanceParams) (v : ℝ) :
    totalWaterResistance p v = p.dragFactor * v ^ 2 := by
  unfold totalWaterResistance ShipResistanceParams.dragFactor; ring

/-- Speed-dependent water resistance reduces to `totalWaterResistance` when the total resistance
coefficient is constant and equal to $C_f + C_r + C_a$. -/
@[simp, grind =]
theorem variableWaterResistance_const (p : ShipResistanceParams) (v : ℝ) :
    variableWaterResistance (fun _ ↦ p.cf + p.cr + p.ca) p.rho p.wetArea v =
      totalWaterResistance p v := rfl

@[simp, grind =]
theorem totalWaterResistance_neg (p : ShipResistanceParams) (v : ℝ) :
    totalWaterResistance p (-v) = totalWaterResistance p v := by
  unfold totalWaterResistance; ring

/-- Quadratic speed scaling of Lap–Keller still-water resistance:
$R_{\mathrm{total}}(c v) = c^2 R_{\mathrm{total}}(v)$. -/
theorem totalWaterResistance_smul (p : ShipResistanceParams) (c v : ℝ) :
    totalWaterResistance p (c * v) = c ^ 2 * totalWaterResistance p v := by
  unfold totalWaterResistance; ring

theorem frictionalResistance_nonneg (p : ShipResistanceParams) (v : ℝ)
    (hcf : 0 ≤ p.cf) (hrho : 0 ≤ p.rho) (hS : 0 ≤ p.wetArea) :
    0 ≤ frictionalResistance p v := by
  unfold frictionalResistance; positivity

theorem residuaryResistance_nonneg (p : ShipResistanceParams) (v : ℝ)
    (hcr : 0 ≤ p.cr) (hrho : 0 ≤ p.rho) (hS : 0 ≤ p.wetArea) :
    0 ≤ residuaryResistance p v := by
  unfold residuaryResistance; positivity

theorem incrementalResistance_nonneg (p : ShipResistanceParams) (v : ℝ)
    (hca : 0 ≤ p.ca) (hrho : 0 ≤ p.rho) (hS : 0 ≤ p.wetArea) :
    0 ≤ incrementalResistance p v := by
  unfold incrementalResistance; positivity

theorem totalWaterResistance_nonneg (p : ShipResistanceParams) (v : ℝ)
    (hc : 0 ≤ p.cf + p.cr + p.ca) (hrho : 0 ≤ p.rho) (hS : 0 ≤ p.wetArea) :
    0 ≤ totalWaterResistance p v := by
  rw [totalWaterResistance_eq_dragFactor_mul_sq]
  have hd := p.dragFactor_nonneg hc hrho hS
  positivity

theorem totalWaterResistance_pos (p : ShipResistanceParams) {v : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) (hv : 0 < v) :
    0 < totalWaterResistance p v := by
  rw [totalWaterResistance_eq_dragFactor_mul_sq]
  have hd := p.dragFactor_pos hc hrho hS
  positivity

/-- Lap–Keller still-water resistance is strictly increasing on $[0, \infty)$ under positive
hydrodynamic drag parameters. -/
theorem strictMonoOn_totalWaterResistance (p : ShipResistanceParams)
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) :
    StrictMonoOn (totalWaterResistance p) (Set.Ici 0) := by
  intro v₁ hv₁ v₂ _ hvlt
  rw [totalWaterResistance_eq_dragFactor_mul_sq, totalWaterResistance_eq_dragFactor_mul_sq]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hvlt hv₁ (by decide))
    (p.dragFactor_pos hc hrho hS)

/-- Lap–Keller still-water resistance is strictly convex on the entire real line under positive
hydrodynamic drag parameters. -/
theorem strictConvexOn_univ_totalWaterResistance (p : ShipResistanceParams)
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) :
    StrictConvexOn ℝ Set.univ (totalWaterResistance p) := by
  have hsq : StrictConvexOn ℝ Set.univ (fun v : ℝ ↦ v ^ 2) :=
    Even.strictConvexOn_pow (by decide) (by decide)
  have hfun : totalWaterResistance p = fun v ↦ p.dragFactor * v ^ 2 :=
    funext (totalWaterResistance_eq_dragFactor_mul_sq p)
  rw [hfun]
  exact strictConvexOn_const_mul (p.dragFactor_pos hc hrho hS) hsq

/-- Lap–Keller still-water resistance is strictly convex on $[0, \infty)$ under positive
hydrodynamic drag parameters. -/
theorem strictConvexOn_totalWaterResistance (p : ShipResistanceParams)
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) :
    StrictConvexOn ℝ (Set.Ici 0) (totalWaterResistance p) :=
  (strictConvexOn_univ_totalWaterResistance p hc hrho hS).subset
    (Set.subset_univ _) (convex_Ici 0)

/-! ### Effective power, brake power, cubic speed law, and SFOC curve -/

/-- Effective hull towing power $P_E(v) = R_{\mathrm{total}}(v) v$. -/
def effectivePower (rTotal : ℝ → ℝ) (v : ℝ) : ℝ :=
  rTotal v * v

/-- Required engine brake power $P_B(v) = P_E(v) / \eta_D(v)$. -/
noncomputable def brakePower (rTotal etaD : ℝ → ℝ) (v : ℝ) : ℝ :=
  effectivePower rTotal v / etaD v

/-- Hourly fuel mass consumption rate $F(v) = P_B(v) \Psi_{\mathrm{SFOC}}(v)$. -/
noncomputable def fuelConsumptionRate (rTotal etaD sfoc : ℝ → ℝ) (v : ℝ) : ℝ :=
  brakePower rTotal etaD v * sfoc v

/-- Cubic brake-power coefficient $(C_f + C_r + C_a)\frac{1}{2}\rho S / \eta_D$ under constant
propulsion efficiency $\eta_D$. -/
noncomputable def ShipResistanceParams.brakePowerCoeff
    (p : ShipResistanceParams) (etaD : ℝ) : ℝ :=
  (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * p.wetArea / etaD

/-- Fuel-per-distance quadratic drag coefficient
$(C_f + C_r + C_a)\frac{1}{2}\rho S \Psi_{\mathrm{SFOC}} / \eta_D$ under constant propulsion
efficiency and specific fuel oil consumption. -/
noncomputable def ShipResistanceParams.fuelCoeff
    (p : ShipResistanceParams) (etaD sfoc : ℝ) : ℝ :=
  (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * p.wetArea * sfoc / etaD

theorem effectivePower_def (rTotal : ℝ → ℝ) (v : ℝ) : effectivePower rTotal v = rTotal v * v := rfl

theorem brakePower_def (rTotal etaD : ℝ → ℝ) (v : ℝ) :
    brakePower rTotal etaD v = effectivePower rTotal v / etaD v := rfl

theorem fuelConsumptionRate_def (rTotal etaD sfoc : ℝ → ℝ) (v : ℝ) :
    fuelConsumptionRate rTotal etaD sfoc v = brakePower rTotal etaD v * sfoc v := rfl

@[simp, grind =]
theorem effectivePower_zero (rTotal : ℝ → ℝ) : effectivePower rTotal 0 = 0 := by
  simp [effectivePower]

@[simp, grind =]
theorem brakePower_zero (rTotal etaD : ℝ → ℝ) : brakePower rTotal etaD 0 = 0 := by
  simp [brakePower]

@[simp, grind =]
theorem fuelConsumptionRate_zero (rTotal etaD sfoc : ℝ → ℝ) :
    fuelConsumptionRate rTotal etaD sfoc 0 = 0 := by
  simp [fuelConsumptionRate]

theorem ShipResistanceParams.brakePowerCoeff_pos (p : ShipResistanceParams) {etaD : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) (heta : 0 < etaD) :
    0 < p.brakePowerCoeff etaD := by
  unfold ShipResistanceParams.brakePowerCoeff; positivity

theorem ShipResistanceParams.fuelCoeff_pos (p : ShipResistanceParams) {etaD sfoc : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea)
    (heta : 0 < etaD) (hsfoc : 0 < sfoc) :
    0 < p.fuelCoeff etaD sfoc := by
  unfold ShipResistanceParams.fuelCoeff; positivity

/-- Cubic speed law for effective power under Lap–Keller still-water resistance:
$P_E(v) = (C_f + C_r + C_a)\frac{1}{2}\rho S v^3$. -/
theorem effectivePower_totalWaterResistance (p : ShipResistanceParams) (v : ℝ) :
    effectivePower (totalWaterResistance p) v =
      (p.cf + p.cr + p.ca) * (1 / 2) * p.rho * p.wetArea * v ^ 3 := by
  unfold effectivePower totalWaterResistance; ring

theorem effectivePower_smul (p : ShipResistanceParams) (c v : ℝ) :
    effectivePower (totalWaterResistance p) (c * v) =
      c ^ 3 * effectivePower (totalWaterResistance p) v := by
  rw [effectivePower_totalWaterResistance, effectivePower_totalWaterResistance]; ring

theorem effectivePower_nonneg (p : ShipResistanceParams) {v : ℝ}
    (hc : 0 ≤ p.cf + p.cr + p.ca) (hrho : 0 ≤ p.rho) (hS : 0 ≤ p.wetArea) (hv : 0 ≤ v) :
    0 ≤ effectivePower (totalWaterResistance p) v := by
  rw [effectivePower_totalWaterResistance]; positivity

theorem effectivePower_pos (p : ShipResistanceParams) {v : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) (hv : 0 < v) :
    0 < effectivePower (totalWaterResistance p) v := by
  rw [effectivePower_totalWaterResistance]; positivity

/-- Effective power under Lap–Keller resistance is strictly increasing on $\mathbb{R}$ when
$(C_f + C_r + C_a)$, $\rho$, and $S$ are positive. -/
theorem strictMono_effectivePower (p : ShipResistanceParams)
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) :
    StrictMono (effectivePower (totalWaterResistance p)) := by
  have hd := p.dragFactor_pos hc hrho hS
  have hodd : Odd (3 : ℕ) := by decide
  intro v₁ v₂ hv
  rw [effectivePower_totalWaterResistance, effectivePower_totalWaterResistance]
  change p.dragFactor * v₁ ^ 3 < p.dragFactor * v₂ ^ 3
  exact mul_lt_mul_of_pos_left (hodd.strictMono_pow hv) hd

/-- Effective power under Lap–Keller resistance is strictly convex on $[0, \infty)$ when
$(C_f + C_r + C_a)$, $\rho$, and $S$ are positive. -/
theorem strictConvexOn_effectivePower (p : ShipResistanceParams)
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) :
    StrictConvexOn ℝ (Set.Ici 0) (effectivePower (totalWaterResistance p)) := by
  have hpow : StrictConvexOn ℝ (Set.Ici 0) (fun v : ℝ ↦ v ^ 3) := strictConvexOn_pow (by decide)
  have hfun : effectivePower (totalWaterResistance p) = fun v ↦ p.dragFactor * v ^ 3 := by
    ext v; rw [effectivePower_totalWaterResistance]; rfl
  rw [hfun]
  exact strictConvexOn_const_mul (p.dragFactor_pos hc hrho hS) hpow

/-- Under constant propulsion efficiency $\eta_D$, Lap–Keller brake power scales cubically with
speed: $P_B(v) = c_0 v^3$. -/
theorem brakePower_const_etaD (p : ShipResistanceParams) (etaD v : ℝ) :
    brakePower (totalWaterResistance p) (fun _ ↦ etaD) v =
      p.brakePowerCoeff etaD * v ^ 3 := by
  unfold brakePower ShipResistanceParams.brakePowerCoeff
  rw [effectivePower_totalWaterResistance]; ring

theorem brakePower_const_smul (p : ShipResistanceParams) (etaD c v : ℝ) :
    brakePower (totalWaterResistance p) (fun _ ↦ etaD) (c * v) =
      c ^ 3 * brakePower (totalWaterResistance p) (fun _ ↦ etaD) v := by
  rw [brakePower_const_etaD, brakePower_const_etaD]; ring

theorem brakePower_pos {rTotal etaD : ℝ → ℝ} {v : ℝ}
    (hr : 0 < rTotal v) (hv : 0 < v) (heta : 0 < etaD v) :
    0 < brakePower rTotal etaD v := by
  unfold brakePower effectivePower; positivity

/-- Under constant positive propulsion efficiency $\eta_D$, Lap–Keller brake power is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_brakePower_const (p : ShipResistanceParams) {etaD : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) (heta : 0 < etaD) :
    StrictMono (brakePower (totalWaterResistance p) (fun _ ↦ etaD)) := by
  have hcoeff := p.brakePowerCoeff_pos hc hrho hS heta
  have hodd : Odd (3 : ℕ) := by decide
  intro v₁ v₂ hv
  rw [brakePower_const_etaD, brakePower_const_etaD]
  exact mul_lt_mul_of_pos_left (hodd.strictMono_pow hv) hcoeff

/-- Under constant positive propulsion efficiency $\eta_D$, Lap–Keller brake power is strictly
convex on $[0, \infty)$. -/
theorem strictConvexOn_brakePower_const (p : ShipResistanceParams) {etaD : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea) (heta : 0 < etaD) :
    StrictConvexOn ℝ (Set.Ici 0) (brakePower (totalWaterResistance p) (fun _ ↦ etaD)) := by
  have hpow : StrictConvexOn ℝ (Set.Ici 0) (fun v : ℝ ↦ v ^ 3) := strictConvexOn_pow (by decide)
  have hfun : brakePower (totalWaterResistance p) (fun _ ↦ etaD) =
      fun v ↦ p.brakePowerCoeff etaD * v ^ 3 :=
    funext (brakePower_const_etaD p etaD)
  rw [hfun]
  exact strictConvexOn_const_mul (p.brakePowerCoeff_pos hc hrho hS heta) hpow

/-- Maximum speed $(P_{\max} / c_0)^{1/3}$ permitted by a cubic brake-power law
$c_0 v^3 \le P_{\max}$. -/
noncomputable def maxPowerSpeedBound (c₀ pMax : ℝ) : ℝ :=
  (pMax / c₀) ^ ((1 : ℝ) / 3)

theorem maxPowerSpeedBound_def (c₀ pMax : ℝ) :
    maxPowerSpeedBound c₀ pMax = (pMax / c₀) ^ ((1 : ℝ) / 3) := rfl

theorem maxPowerSpeedBound_pos {c₀ pMax : ℝ} (hc₀ : 0 < c₀) (hpMax : 0 < pMax) :
    0 < maxPowerSpeedBound c₀ pMax :=
  Real.rpow_pos_of_pos (div_pos hpMax hc₀) _

/-- Exact inversion of a cubic brake-power upper bound on $[0, \infty)$: for $c_0 > 0$,
$P_{\max} \ge 0$, and $v \ge 0$, $c_0 v^3 \le P_{\max}$ holds if and only if
$v \le (P_{\max} / c_0)^{1/3}$. -/
theorem cubic_power_le_iff {c₀ pMax v : ℝ}
    (hc₀ : 0 < c₀) (hpMax : 0 ≤ pMax) (hv : 0 ≤ v) :
    c₀ * v ^ 3 ≤ pMax ↔ v ≤ (pMax / c₀) ^ ((1 : ℝ) / 3) := by
  have hdiv_nonneg : 0 ≤ pMax / c₀ := div_nonneg hpMax hc₀.le
  have hrpow_nonneg : 0 ≤ (pMax / c₀) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hdiv_nonneg _
  have hcube : ((pMax / c₀) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = pMax / c₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_nonneg]; norm_num
  rw [mul_comm, ← le_div_iff₀ hc₀]
  constructor
  · intro hle
    have hpow_le : v ^ (3 : ℕ) ≤ ((pMax / c₀) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by rwa [hcube]
    by_contra hgt
    push Not at hgt
    linarith [pow_lt_pow_left₀ hgt hrpow_nonneg (by decide : 3 ≠ 0)]
  · intro hle
    exact (pow_le_pow_left₀ hv hle 3).trans_eq hcube

/-- Exact speed-bound equivalence for the maximum engine brake-power constraint under constant
propulsion efficiency: on $v \ge 0$, $P_B(v) \le P_{\max}$ holds if and only if
$v \le (P_{\max} / c_0)^{1/3}$. -/
theorem brakePower_const_le_iff (p : ShipResistanceParams) {etaD pMax v : ℝ}
    (hc : 0 < p.cf + p.cr + p.ca) (hrho : 0 < p.rho) (hS : 0 < p.wetArea)
    (heta : 0 < etaD) (hpMax : 0 ≤ pMax) (hv : 0 ≤ v) :
    brakePower (totalWaterResistance p) (fun _ ↦ etaD) v ≤ pMax ↔
      v ≤ (pMax / p.brakePowerCoeff etaD) ^ ((1 : ℝ) / 3) := by
  rw [brakePower_const_etaD]
  exact cubic_power_le_iff (p.brakePowerCoeff_pos hc hrho hS heta) hpMax hv

/-- Hourly fuel consumption rate under constant Lap–Keller resistance coefficients, constant
propulsion efficiency, and constant specific fuel oil consumption scales cubically with speed. -/
theorem fuelConsumptionRate_const (p : ShipResistanceParams) (etaD sfoc v : ℝ) :
    fuelConsumptionRate (totalWaterResistance p) (fun _ ↦ etaD) (fun _ ↦ sfoc) v =
      p.fuelCoeff etaD sfoc * v ^ 3 := by
  unfold fuelConsumptionRate ShipResistanceParams.fuelCoeff
  rw [brakePower_const_etaD]
  unfold ShipResistanceParams.brakePowerCoeff; ring

theorem fuelConsumptionRate_pos {rTotal etaD sfoc : ℝ → ℝ} {v : ℝ}
    (hr : 0 < rTotal v) (hv : 0 < v) (heta : 0 < etaD v) (hsfoc : 0 < sfoc v) :
    0 < fuelConsumptionRate rTotal etaD sfoc v :=
  mul_pos (brakePower_pos hr hv heta) hsfoc

/-- Engine load fraction $L = P_B / P_{\max}$ relative to rated maximum engine power. -/
noncomputable def engineLoadFraction (pBrake pMax : ℝ) : ℝ :=
  pBrake / pMax

@[simp, grind =]
theorem engineLoadFraction_def (pBrake pMax : ℝ) :
    engineLoadFraction pBrake pMax = pBrake / pMax := rfl

/-- U-shaped quadratic specific fuel oil consumption curve
$\Psi_{\mathrm{SFOC}}(L) = \Psi_{\min} + \kappa (L - L_{\mathrm{opt}})^2$ as a function of engine
load fraction $L$. -/
def quadraticSfoc (sfocMin loadOpt curvature load : ℝ) : ℝ :=
  sfocMin + curvature * (load - loadOpt) ^ 2

theorem quadraticSfoc_def (sfocMin loadOpt curvature load : ℝ) :
    quadraticSfoc sfocMin loadOpt curvature load = sfocMin + curvature * (load - loadOpt) ^ 2 :=
  rfl

@[simp, grind =]
theorem quadraticSfoc_at_opt (sfocMin loadOpt curvature : ℝ) :
    quadraticSfoc sfocMin loadOpt curvature loadOpt = sfocMin := by
  simp [quadraticSfoc]

theorem sfocMin_le_quadraticSfoc (sfocMin loadOpt : ℝ) {curvature : ℝ} (hcurv : 0 ≤ curvature)
    (load : ℝ) :
    sfocMin ≤ quadraticSfoc sfocMin loadOpt curvature load := by
  unfold quadraticSfoc
  have hsq : 0 ≤ curvature * (load - loadOpt) ^ 2 := by positivity
  linarith

/-- The quadratic SFOC curve attains its minimum $\Psi_{\min}$ uniquely at the optimal engine load
$L_{\mathrm{opt}}$ when $\kappa > 0$. -/
theorem quadraticSfoc_eq_min_iff {sfocMin loadOpt curvature load : ℝ} (hcurv : 0 < curvature) :
    quadraticSfoc sfocMin loadOpt curvature load = sfocMin ↔ load = loadOpt := by
  unfold quadraticSfoc
  constructor
  · intro h
    have hmul : curvature * (load - loadOpt) ^ 2 = 0 := by linarith
    have hsq : (load - loadOpt) ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hcurv.ne'
    rw [sq, mul_self_eq_zero] at hsq
    linarith
  · rintro rfl; ring

/-- Strict convexity of the U-shaped quadratic SFOC curve in engine load fraction when
$\kappa > 0$. -/
theorem strictConvexOn_quadraticSfoc (sfocMin loadOpt : ℝ) {curvature : ℝ}
    (hcurv : 0 < curvature) :
    StrictConvexOn ℝ Set.univ (quadraticSfoc sfocMin loadOpt curvature) where
  left := convex_univ
  right := by
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    unfold quadraticSfoc
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hpos : 0 < curvature * a * b * (x - y) ^ 2 := by positivity
    have hb_eq : b = 1 - a := by linarith
    have hid :
        a * (sfocMin + curvature * (x - loadOpt) ^ 2) +
            b * (sfocMin + curvature * (y - loadOpt) ^ 2) -
          (sfocMin + curvature * (a * x + b * y - loadOpt) ^ 2) =
        curvature * a * b * (x - y) ^ 2 := by
      rw [hb_eq]; ring
    linarith

/-- Below the optimal engine load $L_{\mathrm{opt}}$, specific fuel oil consumption strictly
decreases with load (so reducing engine load raises SFOC). -/
theorem strictAntiOn_quadraticSfoc_Iic (sfocMin loadOpt : ℝ) {curvature : ℝ}
    (hcurv : 0 < curvature) :
    StrictAntiOn (quadraticSfoc sfocMin loadOpt curvature) (Set.Iic loadOpt) := by
  intro l₁ _ l₂ hl₂ hlt
  unfold quadraticSfoc
  have hd₁ : 0 < l₂ - l₁ := sub_pos.mpr hlt
  have hd₂ : 0 < 2 * loadOpt - l₁ - l₂ := by rw [Set.mem_Iic] at hl₂; linarith
  have hprod : 0 < curvature * (l₂ - l₁) * (2 * loadOpt - l₁ - l₂) := by positivity
  linarith [show (sfocMin + curvature * (l₁ - loadOpt) ^ 2) -
      (sfocMin + curvature * (l₂ - loadOpt) ^ 2) =
    curvature * (l₂ - l₁) * (2 * loadOpt - l₁ - l₂) by ring]

/-- Above the optimal engine load $L_{\mathrm{opt}}$, specific fuel oil consumption strictly
increases with load. -/
theorem strictMonoOn_quadraticSfoc_Ici (sfocMin loadOpt : ℝ) {curvature : ℝ}
    (hcurv : 0 < curvature) :
    StrictMonoOn (quadraticSfoc sfocMin loadOpt curvature) (Set.Ici loadOpt) := by
  intro l₁ hl₁ l₂ _ hlt
  unfold quadraticSfoc
  have hd₁ : 0 < l₂ - l₁ := sub_pos.mpr hlt
  have hd₂ : 0 < l₁ + l₂ - 2 * loadOpt := by rw [Set.mem_Ici] at hl₁; linarith
  have hprod : 0 < curvature * (l₂ - l₁) * (l₁ + l₂ - 2 * loadOpt) := by positivity
  linarith [show (sfocMin + curvature * (l₂ - loadOpt) ^ 2) -
      (sfocMin + curvature * (l₁ - loadOpt) ^ 2) =
    curvature * (l₂ - l₁) * (l₁ + l₂ - 2 * loadOpt) by ring]

/-- Vessel speed $(L_{\mathrm{opt}} P_{\max} / c_0)^{1/3}$ at which cubic brake power $c_0 v^3$
matches the optimal engine load fraction $L_{\mathrm{opt}}$. -/
noncomputable def optimalLoadSpeed (loadOpt c₀ pMax : ℝ) : ℝ :=
  (loadOpt * pMax / c₀) ^ ((1 : ℝ) / 3)

theorem optimalLoadSpeed_def (loadOpt c₀ pMax : ℝ) :
    optimalLoadSpeed loadOpt c₀ pMax = (loadOpt * pMax / c₀) ^ ((1 : ℝ) / 3) := rfl

theorem optimalLoadSpeed_cube {loadOpt c₀ pMax : ℝ}
    (hload : 0 ≤ loadOpt) (hc₀ : 0 < c₀) (hpMax : 0 ≤ pMax) :
    optimalLoadSpeed loadOpt c₀ pMax ^ (3 : ℕ) = loadOpt * pMax / c₀ := by
  unfold optimalLoadSpeed
  have hbase : 0 ≤ loadOpt * pMax / c₀ := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]; norm_num

/-- Specific fuel oil consumption as a function of vessel speed $v$ under a cubic brake-power law
$P_B(v) = c_0 v^3$ and quadratic-in-load SFOC curve. -/
noncomputable def speedSfoc (sfocMin loadOpt curvature c₀ pMax v : ℝ) : ℝ :=
  quadraticSfoc sfocMin loadOpt curvature (engineLoadFraction (c₀ * v ^ 3) pMax)

theorem speedSfoc_def (sfocMin loadOpt curvature c₀ pMax v : ℝ) :
    speedSfoc sfocMin loadOpt curvature c₀ pMax v =
      quadraticSfoc sfocMin loadOpt curvature (engineLoadFraction (c₀ * v ^ 3) pMax) := rfl

/-- At `optimalLoadSpeed`, the speed-dependent SFOC curve attains its minimum value
$\Psi_{\min}$. -/
theorem speedSfoc_at_optimalLoadSpeed (sfocMin curvature : ℝ) {loadOpt c₀ pMax : ℝ}
    (hload : 0 ≤ loadOpt) (hc₀ : 0 < c₀) (hpMax : 0 < pMax) :
    speedSfoc sfocMin loadOpt curvature c₀ pMax (optimalLoadSpeed loadOpt c₀ pMax) = sfocMin := by
  unfold speedSfoc engineLoadFraction
  rw [optimalLoadSpeed_cube hload hc₀ hpMax.le]
  have hload_eq : c₀ * (loadOpt * pMax / c₀) / pMax = loadOpt := by
    field_simp [hc₀.ne', hpMax.ne']
  rw [hload_eq, quadraticSfoc_at_opt]

/-- In the low-load regime $v \le (L_{\mathrm{opt}} P_{\max} / c_0)^{1/3}$, specific fuel oil
consumption strictly decreases with speed — equivalently, slowing down into lower engine loads
strictly increases $\Psi_{\mathrm{SFOC}}$. -/
theorem strictAntiOn_speedSfoc_below_optimalLoadSpeed (sfocMin : ℝ)
    {loadOpt curvature c₀ pMax : ℝ}
    (hload : 0 ≤ loadOpt) (hcurv : 0 < curvature) (hc₀ : 0 < c₀) (hpMax : 0 < pMax) :
    StrictAntiOn (speedSfoc sfocMin loadOpt curvature c₀ pMax)
      (Set.Iic (optimalLoadSpeed loadOpt c₀ pMax)) := by
  have hodd : Odd (3 : ℕ) := by decide
  have hpow : StrictMono (fun v : ℝ ↦ v ^ 3) := hodd.strictMono_pow
  intro v₁ _ v₂ hv₂ hvlt
  unfold speedSfoc engineLoadFraction
  have hv₂_cube_le : v₂ ^ 3 ≤ loadOpt * pMax / c₀ :=
    (hpow.monotone hv₂).trans_eq (optimalLoadSpeed_cube hload hc₀ hpMax.le)
  have hl_lt : c₀ * v₁ ^ 3 / pMax < c₀ * v₂ ^ 3 / pMax :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hpow hvlt) hc₀) hpMax
  have hl₂_le : c₀ * v₂ ^ 3 / pMax ≤ loadOpt := by
    rw [div_le_iff₀ hpMax]
    exact (mul_le_mul_of_nonneg_left hv₂_cube_le hc₀.le).trans_eq (mul_div_cancel₀ _ hc₀.ne')
  exact strictAntiOn_quadraticSfoc_Iic sfocMin loadOpt hcurv
    (hl_lt.le.trans hl₂_le) hl₂_le hl_lt

/-- Explicit slow-steaming SFOC penalty below the optimal engine load speed: if
$v_1 < v_2 \le (L_{\mathrm{opt}} P_{\max} / c_0)^{1/3}$, slowing down from $v_2$ to $v_1$ strictly
raises specific fuel oil consumption. -/
theorem speedSfoc_lt_of_slow_steaming (sfocMin : ℝ)
    {loadOpt curvature c₀ pMax v₁ v₂ : ℝ}
    (hload : 0 ≤ loadOpt) (hcurv : 0 < curvature) (hc₀ : 0 < c₀) (hpMax : 0 < pMax)
    (hvlt : v₁ < v₂) (hv₂ : v₂ ≤ optimalLoadSpeed loadOpt c₀ pMax) :
    speedSfoc sfocMin loadOpt curvature c₀ pMax v₂ <
      speedSfoc sfocMin loadOpt curvature c₀ pMax v₁ :=
  strictAntiOn_speedSfoc_below_optimalLoadSpeed sfocMin hload hcurv hc₀ hpMax
    (hvlt.le.trans hv₂) hv₂ hvlt

/-! ### Leg sailing time, arrival time, slowness coordinates, and voyage fuel objective -/

/-- Transit time $t = d / v$ required to sail a leg of distance $d$ at speed $v$. -/
noncomputable def legSailingTime (d v : ℝ) : ℝ :=
  d / v

/-- Total voyage arrival time $\sum_i d_i / v_i$ across $L$ sailing legs. -/
noncomputable def voyageArrivalTime {L : ℕ} (d v : Fin L → ℝ) : ℝ :=
  ∑ i, legSailingTime (d i) (v i)

/-- Slowness coordinate profile $u_i = 1 / v_i$ (hours per nautical mile) across $L$ sailing
legs. -/
noncomputable def slownessProfile {L : ℕ} (v : Fin L → ℝ) : Fin L → ℝ :=
  fun i ↦ 1 / v i

theorem legSailingTime_def (d v : ℝ) : legSailingTime d v = d / v := rfl

theorem voyageArrivalTime_def {L : ℕ} (d v : Fin L → ℝ) :
    voyageArrivalTime d v = ∑ i, legSailingTime (d i) (v i) := rfl

@[simp, grind =]
theorem slownessProfile_apply {L : ℕ} (v : Fin L → ℝ) (i : Fin L) :
    slownessProfile v i = 1 / v i := rfl

@[simp, grind =]
theorem slownessProfile_involutive {L : ℕ} (v : Fin L → ℝ) :
    slownessProfile (slownessProfile v) = v := by
  ext i; simp [slownessProfile]

theorem legSailingTime_pos {d v : ℝ} (hd : 0 < d) (hv : 0 < v) : 0 < legSailingTime d v :=
  div_pos hd hv

theorem voyageArrivalTime_pos {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ}
    (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i) :
    0 < voyageArrivalTime d v :=
  Finset.sum_pos (fun i _ ↦ legSailingTime_pos (hd i) (hv i)) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- Specialization of `voyageArrivalTime` to equidistant sailing legs $d_i = d_0$. -/
theorem voyageArrivalTime_equidistant {L : ℕ} (d₀ : ℝ) (v : Fin L → ℝ) :
    voyageArrivalTime (fun _ ↦ d₀) v = d₀ * ∑ i, (1 / v i) := by
  unfold voyageArrivalTime legSailingTime
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- In slowness coordinates $u_i = 1 / v_i$, total voyage arrival time is an exact linear
functional $\sum_i d_i u_i$. -/
theorem voyageArrivalTime_eq_linear_slowness {L : ℕ} (d v : Fin L → ℝ) :
    voyageArrivalTime d v = ∑ i, d i * slownessProfile v i := by
  unfold voyageArrivalTime legSailingTime slownessProfile
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Leg sailing time is strictly decreasing in speed on $(0, \infty)$ when leg distance $d > 0$. -/
theorem strictAntiOn_legSailingTime {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (legSailingTime d) (Set.Ioi 0) :=
  fun _ hv₁ _ _ hvlt ↦ div_lt_div_of_pos_left hd hv₁ hvlt

/-- Increasing leg speeds (strictly on at least one leg) strictly reduces total voyage arrival
time. -/
theorem voyageArrivalTime_lt_of_le_of_ne {L : ℕ} {d v₁ v₂ : Fin L → ℝ}
    (hd : ∀ i, 0 < d i) (hv₁ : ∀ i, 0 < v₁ i) (hle : ∀ i, v₁ i ≤ v₂ i) (hne : v₁ ≠ v₂) :
    voyageArrivalTime d v₂ < voyageArrivalTime d v₁ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact div_le_div_of_nonneg_left (hd i).le (hv₁ i) (hle i)
  · exact div_lt_div_of_pos_left (hd i₀) (hv₁ i₀) (lt_of_le_of_ne (hle i₀) hi₀)

/-- Leg sailing time $v \mapsto d / v$ is strictly convex on $(0, \infty)$ when $d > 0$. -/
theorem strictConvexOn_legSailingTime {d : ℝ} (hd : 0 < d) :
    StrictConvexOn ℝ (Set.Ioi 0) (legSailingTime d) := by
  have hinv : StrictConvexOn ℝ (Set.Ioi 0) (fun v : ℝ ↦ v ^ (-1 : ℤ)) :=
    strictConvexOn_zpow (by decide) (by decide)
  have hfun : legSailingTime d = fun v ↦ d * v ^ (-1 : ℤ) := by
    ext v; simp [legSailingTime, div_eq_mul_inv]
  rw [hfun]
  exact strictConvexOn_const_mul hd hinv

/-- Total voyage arrival time is strictly convex on the positive velocity orthant
$\{v : \mathrm{Fin}\,L \to \mathbb{R} \mid \forall i,\, 0 < v_i\}$ when every leg has positive
distance $d_i > 0$. -/
theorem strictConvexOn_voyageArrivalTime {L : ℕ} {d : Fin L → ℝ} (hd : ∀ i, 0 < d i) :
    StrictConvexOn ℝ {v : Fin L → ℝ | ∀ i, 0 < v i} (voyageArrivalTime d) :=
  strictConvexOn_pi_sum (s := fun _ ↦ Set.Ioi 0) (f := fun i v ↦ legSailingTime (d i) v)
    fun i ↦ strictConvexOn_legSailingTime (hd i)

/-- Voyage fuel consumption objective $\mathcal{J}_2(v) = \sum_i (d_i / v_i) F(v_i)$ across $L$
sailing legs. -/
noncomputable def voyageFuelObjective {L : ℕ}
    (d : Fin L → ℝ) (fuelRate : ℝ → ℝ) (v : Fin L → ℝ) : ℝ :=
  ∑ i, (d i / v i) * fuelRate (v i)

theorem voyageFuelObjective_def {L : ℕ}
    (d : Fin L → ℝ) (fuelRate : ℝ → ℝ) (v : Fin L → ℝ) :
    voyageFuelObjective d fuelRate v = ∑ i, (d i / v i) * fuelRate (v i) := rfl

theorem voyageFuelObjective_equidistant {L : ℕ} (d₀ : ℝ) (fuelRate : ℝ → ℝ) (v : Fin L → ℝ) :
    voyageFuelObjective (fun _ ↦ d₀) fuelRate v = ∑ i, (d₀ / v i) * fuelRate (v i) := rfl

/-- Velocity cancellation identity on a single sailing leg: because $P_E(v) = R_{\mathrm{total}}(v)
v$, the transit-time factor $1 / v$ cancels the velocity factor in effective power, yielding fuel
consumption $d R_{\mathrm{total}}(v) \Psi_{\mathrm{SFOC}}(v) / \eta_D(v)$ for $v > 0$. -/
theorem leg_fuel_velocity_cancellation (d : ℝ) (rTotal etaD sfoc : ℝ → ℝ) {v : ℝ}
    (hv : 0 < v) :
    (d / v) * fuelConsumptionRate rTotal etaD sfoc v =
      d * rTotal v * sfoc v / etaD v := by
  unfold fuelConsumptionRate brakePower effectivePower
  calc
    (d / v) * (rTotal v * v / etaD v * sfoc v)
        = (v * v⁻¹) * (d * rTotal v * sfoc v / etaD v) := by ring
    _ = d * rTotal v * sfoc v / etaD v := by rw [mul_inv_cancel₀ hv.ne', one_mul]

/-- Voyage-level velocity cancellation identity: for positive leg velocities $v_i > 0$, total
voyage fuel consumption equals $\sum_i d_i R_{\mathrm{total}}(v_i) \Psi_{\mathrm{SFOC}}(v_i) /
\eta_D(v_i)$. -/
theorem voyageFuelObjective_velocity_cancellation {L : ℕ} (d : Fin L → ℝ)
    (rTotal etaD sfoc : ℝ → ℝ) {v : Fin L → ℝ} (hv : ∀ i, 0 < v i) :
    voyageFuelObjective d (fuelConsumptionRate rTotal etaD sfoc) v =
      ∑ i, d i * rTotal (v i) * sfoc (v i) / etaD (v i) :=
  Finset.sum_congr rfl fun i _ ↦ leg_fuel_velocity_cancellation (d i) rTotal etaD sfoc (hv i)

/-! ### Quadratic-drag Lap–Keller voyage fuel, slowness convexity, and constant-speed optimality -/

/-- Lap–Keller quadratic-drag voyage fuel consumption $\sum_i k_{\mathrm{fuel}} d_i v_i^2$ under
constant resistance coefficients, constant propulsion efficiency, and constant SFOC. -/
def lapKellerVoyageFuel {L : ℕ} (d : Fin L → ℝ) (kFuel : ℝ) (v : Fin L → ℝ) : ℝ :=
  ∑ i, kFuel * d i * v i ^ 2

/-- Lap–Keller voyage fuel consumption expressed in slowness coordinates $u_i = 1 / v_i$:
$\sum_i k_{\mathrm{fuel}} d_i u_i^{-2}$. -/
noncomputable def lapKellerSlownessFuel {L : ℕ} (d : Fin L → ℝ) (kFuel : ℝ) (u : Fin L → ℝ) : ℝ :=
  ∑ i, kFuel * d i * u i ^ (-2 : ℤ)

theorem lapKellerVoyageFuel_def {L : ℕ} (d : Fin L → ℝ) (kFuel : ℝ) (v : Fin L → ℝ) :
    lapKellerVoyageFuel d kFuel v = ∑ i, kFuel * d i * v i ^ 2 := rfl

theorem lapKellerSlownessFuel_def {L : ℕ} (d : Fin L → ℝ) (kFuel : ℝ) (u : Fin L → ℝ) :
    lapKellerSlownessFuel d kFuel u = ∑ i, kFuel * d i * u i ^ (-2 : ℤ) := rfl

/-- Specialization of `voyageFuelObjective` to constant-coefficient Lap–Keller resistance,
constant propulsion efficiency $\eta_D$, and constant specific fuel oil consumption
$\Psi_{\mathrm{SFOC}}$ on positive leg speeds. -/
theorem voyageFuelObjective_eq_lapKellerVoyageFuel {L : ℕ} (d : Fin L → ℝ)
    (p : ShipResistanceParams) (etaD sfoc : ℝ) {v : Fin L → ℝ} (hv : ∀ i, 0 < v i) :
    voyageFuelObjective d
        (fuelConsumptionRate (totalWaterResistance p) (fun _ ↦ etaD) (fun _ ↦ sfoc)) v =
      lapKellerVoyageFuel d (p.fuelCoeff etaD sfoc) v := by
  rw [voyageFuelObjective_velocity_cancellation d _ _ _ hv]
  unfold lapKellerVoyageFuel totalWaterResistance ShipResistanceParams.fuelCoeff
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem lapKellerVoyageFuel_eq_mul_sum {L : ℕ} (d : Fin L → ℝ) (kFuel : ℝ) (v : Fin L → ℝ) :
    lapKellerVoyageFuel d kFuel v = kFuel * ∑ i, d i * v i ^ 2 := by
  unfold lapKellerVoyageFuel; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem lapKellerVoyageFuel_smul {L : ℕ} (d : Fin L → ℝ) (kFuel c : ℝ) (v : Fin L → ℝ) :
    lapKellerVoyageFuel d kFuel (fun i ↦ c * v i) = c ^ 2 * lapKellerVoyageFuel d kFuel v := by
  unfold lapKellerVoyageFuel; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem lapKellerVoyageFuel_nonneg {L : ℕ} {d : Fin L → ℝ} {kFuel : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hk : 0 ≤ kFuel) (v : Fin L → ℝ) :
    0 ≤ lapKellerVoyageFuel d kFuel v :=
  Finset.sum_nonneg fun i _ ↦ by have := hd i; positivity

theorem lapKellerVoyageFuel_pos {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ} {kFuel : ℝ}
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) (hv : ∀ i, 0 < v i) :
    0 < lapKellerVoyageFuel d kFuel v :=
  Finset.sum_pos (fun i _ ↦ by have := hd i; have := hv i; positivity)
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- Exact agreement between `lapKellerSlownessFuel` along `slownessProfile v` and
`lapKellerVoyageFuel` along `v`. -/
@[simp, grind =]
theorem lapKellerSlownessFuel_slownessProfile {L : ℕ} (d : Fin L → ℝ) (kFuel : ℝ)
    (v : Fin L → ℝ) :
    lapKellerSlownessFuel d kFuel (slownessProfile v) = lapKellerVoyageFuel d kFuel v := by
  unfold lapKellerSlownessFuel lapKellerVoyageFuel slownessProfile
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]; ring

/-- Strict convexity of `lapKellerVoyageFuel` on the full velocity space `Fin L → ℝ` whenever all
leg distances $d_i > 0$ and $k_{\mathrm{fuel}} > 0$. -/
theorem strictConvexOn_lapKellerVoyageFuel {L : ℕ} {d : Fin L → ℝ} {kFuel : ℝ}
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) :
    StrictConvexOn ℝ Set.univ (lapKellerVoyageFuel d kFuel) := by
  have hsq : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
    Even.strictConvexOn_pow (by decide) (by decide)
  have hpi := strictConvexOn_pi_sum (L := L) (s := fun _ ↦ Set.univ)
    (f := fun i x ↦ kFuel * d i * x ^ 2) fun i ↦
      strictConvexOn_const_mul (mul_pos hk (hd i)) hsq
  have hset : {v : Fin L → ℝ | ∀ i, v i ∈ (Set.univ : Set ℝ)} = Set.univ := by ext v; simp
  rwa [hset] at hpi

/-- Strict convexity of `lapKellerVoyageFuel` on the positive velocity orthant
$\{v : \mathrm{Fin}\,L \to \mathbb{R} \mid \forall i,\, 0 < v_i\}$. -/
theorem strictConvexOn_pos_lapKellerVoyageFuel {L : ℕ} {d : Fin L → ℝ} {kFuel : ℝ}
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) :
    StrictConvexOn ℝ {v : Fin L → ℝ | ∀ i, 0 < v i} (lapKellerVoyageFuel d kFuel) := by
  have hsq : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ 2) :=
    (Even.strictConvexOn_pow (by decide) (by decide)).subset (Set.subset_univ _) (convex_Ioi 0)
  exact strictConvexOn_pi_sum (L := L) (s := fun _ ↦ Set.Ioi 0)
    (f := fun i x ↦ kFuel * d i * x ^ 2) fun i ↦
      strictConvexOn_const_mul (mul_pos hk (hd i)) hsq

/-- Strict convexity of Lap–Keller voyage fuel in slowness coordinates $u_i = 1 / v_i > 0$:
because $u \mapsto u^{-2}$ is strictly convex on $(0, \infty)$, `lapKellerSlownessFuel` is
strictly convex on $\{u : \mathrm{Fin}\,L \to \mathbb{R} \mid \forall i,\, 0 < u_i\}$. -/
theorem strictConvexOn_lapKellerSlownessFuel {L : ℕ} {d : Fin L → ℝ} {kFuel : ℝ}
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) :
    StrictConvexOn ℝ {u : Fin L → ℝ | ∀ i, 0 < u i} (lapKellerSlownessFuel d kFuel) := by
  have hzpow : StrictConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ u ^ (-2 : ℤ)) :=
    strictConvexOn_zpow (by decide) (by decide)
  exact strictConvexOn_pi_sum (L := L) (s := fun _ ↦ Set.Ioi 0)
    (f := fun i u ↦ kFuel * d i * u ^ (-2 : ℤ)) fun i ↦
      strictConvexOn_const_mul (mul_pos hk (hd i)) hzpow

/-- Total route distance $D = \sum_i d_i$ across all $L$ sailing legs. -/
def totalRouteDistance {L : ℕ} (d : Fin L → ℝ) : ℝ :=
  ∑ i, d i

theorem totalRouteDistance_def {L : ℕ} (d : Fin L → ℝ) : totalRouteDistance d = ∑ i, d i := rfl

theorem totalRouteDistance_pos {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} (hd : ∀ i, 0 < d i) :
    0 < totalRouteDistance d :=
  Finset.sum_pos (fun i _ ↦ hd i) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- Constant-speed profile $v_i = (\sum_j d_j) / \mathrm{ETA}$ sailing every leg at the uniform
average voyage speed required to meet arrival deadline `eta`. -/
noncomputable def constantVoyageSpeed {L : ℕ} (d : Fin L → ℝ) (eta : ℝ) : Fin L → ℝ :=
  fun _ ↦ (∑ j, d j) / eta

@[simp, grind =]
theorem constantVoyageSpeed_apply {L : ℕ} (d : Fin L → ℝ) (eta : ℝ) (i : Fin L) :
    constantVoyageSpeed d eta i = (∑ j, d j) / eta := rfl

theorem constantVoyageSpeed_pos {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} {eta : ℝ}
    (hd : ∀ i, 0 < d i) (heta : 0 < eta) (i : Fin L) :
    0 < constantVoyageSpeed d eta i :=
  div_pos (totalRouteDistance_pos hL hd) heta

/-- The uniform-speed profile `constantVoyageSpeed d eta` saturates the arrival-time constraint
with exact equality `voyageArrivalTime d (constantVoyageSpeed d eta) = eta`. -/
theorem voyageArrivalTime_constantVoyageSpeed {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} {eta : ℝ}
    (hd : ∀ i, 0 < d i) :
    voyageArrivalTime d (constantVoyageSpeed d eta) = eta := by
  have hD : 0 < ∑ j, d j := totalRouteDistance_pos hL hd
  unfold voyageArrivalTime legSailingTime constantVoyageSpeed
  rw [← Finset.sum_div, div_div_eq_mul_div, mul_div_cancel_left₀ eta hD.ne']

/-- Closed-form Lap–Keller voyage fuel consumption of the constant-speed profile:
`lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) = kFuel * (∑ i, d i) ^ 3 / eta ^ 2`. -/
theorem lapKellerVoyageFuel_constantVoyageSpeed {L : ℕ} (d : Fin L → ℝ) (kFuel eta : ℝ) :
    lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) =
      kFuel * (∑ i, d i) ^ 3 / eta ^ 2 := by
  unfold lapKellerVoyageFuel constantVoyageSpeed
  calc
    ∑ i, kFuel * d i * ((∑ j, d j) / eta) ^ 2
        = (∑ i, d i) * (kFuel * ((∑ j, d j) / eta) ^ 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = kFuel * (∑ i, d i) ^ 3 / eta ^ 2 := by ring

/-- Internal combined strict-Jensen engine for $t \mapsto t^{-2}$ on $(0, \infty)$ with leg-length
probability weights $w_i = d_i / D$ and slowness points $p_i = 1 / v_i$. -/
private lemma jensen_inv_sq_arrival {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ}
    (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i) :
    (∑ i, d i) ^ 3 / voyageArrivalTime d v ^ 2 ≤ ∑ i, d i * v i ^ 2 ∧
      (∑ i, d i * v i ^ 2 = (∑ i, d i) ^ 3 / voyageArrivalTime d v ^ 2 ↔
        ∀ i, v i = (∑ j, d j) / voyageArrivalTime d v) := by
  set D : ℝ := ∑ i, d i
  set T : ℝ := voyageArrivalTime d v
  have hD : 0 < D := totalRouteDistance_pos hL hd
  let f : ℝ → ℝ := fun t ↦ t ^ (-2 : ℤ)
  have hf : StrictConvexOn ℝ (Set.Ioi 0) f := strictConvexOn_zpow (by decide) (by decide)
  let w : Fin L → ℝ := fun i ↦ d i / D
  let p : Fin L → ℝ := fun i ↦ 1 / v i
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 < w i := fun i _ ↦ div_pos (hd i) hD
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 ≤ w i := fun i hi ↦ (hw_pos i hi).le
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin L)), w i = 1 := by
    change ∑ i, d i / D = 1
    rw [← Finset.sum_div, div_self hD.ne']
  have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin L)), p i ∈ Set.Ioi (0 : ℝ) := fun i _ ↦
    one_div_pos.mpr (hv i)
  have h_avg : ∑ i : Fin L, w i • p i = T / D := by
    simp only [w, p, smul_eq_mul]
    have hsum : ∑ i : Fin L, d i / D * (1 / v i) = ∑ i : Fin L, (d i / v i) / D :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ← Finset.sum_div]; rfl
  have h_f_avg : f (T / D) = D ^ 2 / T ^ 2 := by
    change (T / D) ^ (-2 : ℤ) = D ^ 2 / T ^ 2
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]
  have h_rhs : ∑ i : Fin L, w i • f (p i) = (∑ i : Fin L, d i * v i ^ 2) / D := by
    simp only [w, p, f, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]; ring
  have hjensen := hf.convexOn.map_sum_le hw_nonneg hw_sum hp_mem
  have hjensen_iff := hf.map_sum_eq_iff hw_pos hw_sum hp_mem
  rw [h_avg, h_f_avg, h_rhs] at hjensen hjensen_iff
  refine ⟨?_, ?_⟩
  · calc
      D ^ 3 / T ^ 2 = D * (D ^ 2 / T ^ 2) := by ring
      _ ≤ D * ((∑ i, d i * v i ^ 2) / D) := mul_le_mul_of_nonneg_left hjensen hD.le
      _ = ∑ i, d i * v i ^ 2 := mul_div_cancel₀ _ hD.ne'
  · constructor
    · intro heq
      have hdiv_eq : D ^ 2 / T ^ 2 = (∑ i, d i * v i ^ 2) / D := by
        rw [heq]; field_simp [hD.ne']
      have hp_const := hjensen_iff.mp hdiv_eq
      intro i
      have hpi : 1 / v i = T / D := hp_const i (Finset.mem_univ i)
      rw [← one_div_one_div (v i), hpi, one_div_div]
    · intro hconst
      have hp_const : ∀ j ∈ (Finset.univ : Finset (Fin L)), p j = T / D := fun j _ ↦ by
        change 1 / v j = T / D; rw [hconst j, one_div_div]
      have hdiv_eq := hjensen_iff.mpr hp_const
      calc
        ∑ i, d i * v i ^ 2 = D * ((∑ i, d i * v i ^ 2) / D) := (mul_div_cancel₀ _ hD.ne').symm
        _ = D * (D ^ 2 / T ^ 2) := by rw [← hdiv_eq]
        _ = D ^ 3 / T ^ 2 := by ring

/-- Exact harmonic–quadratic inequality for positive leg distances and velocities:
$(\sum_i d_i)^3 / (\sum_i d_i / v_i)^2 \le \sum_i d_i v_i^2$. -/
theorem sum_dist_mul_sq_ge_cube_div_arrival_sq {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ}
    (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i) :
    (∑ i, d i) ^ 3 / voyageArrivalTime d v ^ 2 ≤ ∑ i, d i * v i ^ 2 :=
  (jensen_inv_sq_arrival hL hd hv).1

/-- Equality characterization in the harmonic–quadratic inequality:
$\sum_i d_i v_i^2 = (\sum_i d_i)^3 / (\sum_i d_i / v_i)^2$ holds if and only if all sailing legs
share the identical speed $v_i = (\sum_j d_j) / \sum_j (d_j / v_j)$. -/
theorem sum_dist_mul_sq_eq_cube_div_arrival_sq_iff {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ}
    (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 < v i) :
    ∑ i, d i * v i ^ 2 = (∑ i, d i) ^ 3 / voyageArrivalTime d v ^ 2 ↔
      ∀ i, v i = (∑ j, d j) / voyageArrivalTime d v :=
  (jensen_inv_sq_arrival hL hd hv).2

/-- Constant-speed fuel-dominant optimality: for any positive velocity profile `v` meeting the
arrival deadline `voyageArrivalTime d v ≤ eta`, the uniform speed profile
`constantVoyageSpeed d eta` (`v_i = D / eta`) achieves less or equal Lap–Keller voyage fuel
consumption. -/
theorem constantVoyageSpeed_fuel_le {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ} {kFuel eta : ℝ}
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) (hv : ∀ i, 0 < v i)
    (hArr : voyageArrivalTime d v ≤ eta) :
    lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) ≤ lapKellerVoyageFuel d kFuel v := by
  set D : ℝ := ∑ i, d i
  set T : ℝ := voyageArrivalTime d v
  have hD : 0 < D := totalRouteDistance_pos hL hd
  have hT : 0 < T := voyageArrivalTime_pos hL hd hv
  have hdiv_le : D ^ 3 / eta ^ 2 ≤ D ^ 3 / T ^ 2 :=
    div_le_div_of_nonneg_left (pow_nonneg hD.le 3) (pow_pos hT 2) (pow_le_pow_left₀ hT.le hArr 2)
  have hsum_le : D ^ 3 / eta ^ 2 ≤ ∑ i, d i * v i ^ 2 :=
    hdiv_le.trans (sum_dist_mul_sq_ge_cube_div_arrival_sq hL hd hv)
  rw [lapKellerVoyageFuel_constantVoyageSpeed, lapKellerVoyageFuel_eq_mul_sum]
  calc
    kFuel * D ^ 3 / eta ^ 2 = kFuel * (D ^ 3 / eta ^ 2) := by ring
    _ ≤ kFuel * ∑ i, d i * v i ^ 2 := mul_le_mul_of_nonneg_left hsum_le hk.le

/-- Uniqueness in constant-speed fuel-dominant optimality: for any positive velocity profile `v`
with `voyageArrivalTime d v ≤ eta`, equality
`lapKellerVoyageFuel d kFuel v = lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta)` holds
if and only if `v = constantVoyageSpeed d eta` (forcing exact arrival-time saturation
`voyageArrivalTime d v = eta` and uniform speed `v i = D / eta` on every leg). -/
theorem lapKellerVoyageFuel_eq_constantVoyageSpeed_iff {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ}
    {kFuel eta : ℝ} (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) (hv : ∀ i, 0 < v i)
    (hArr : voyageArrivalTime d v ≤ eta) :
    lapKellerVoyageFuel d kFuel v = lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) ↔
      v = constantVoyageSpeed d eta := by
  constructor
  · intro heq
    set D : ℝ := ∑ i, d i
    set T : ℝ := voyageArrivalTime d v
    have hD : 0 < D := totalRouteDistance_pos hL hd
    have hT : 0 < T := voyageArrivalTime_pos hL hd hv
    have heta : 0 < eta := lt_of_lt_of_le hT hArr
    rw [lapKellerVoyageFuel_eq_mul_sum, lapKellerVoyageFuel_constantVoyageSpeed] at heq
    have hsum_eq : ∑ i, d i * v i ^ 2 = D ^ 3 / eta ^ 2 :=
      mul_left_cancel₀ hk.ne' (by linarith [show kFuel * D ^ 3 / eta ^ 2 =
        kFuel * (D ^ 3 / eta ^ 2) by ring])
    have hdiv_le : D ^ 3 / eta ^ 2 ≤ D ^ 3 / T ^ 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hD.le 3) (pow_pos hT 2)
        (pow_le_pow_left₀ hT.le hArr 2)
    have hjensen_le : D ^ 3 / T ^ 2 ≤ ∑ i, d i * v i ^ 2 :=
      sum_dist_mul_sq_ge_cube_div_arrival_sq hL hd hv
    have hdiv_eq : D ^ 3 / eta ^ 2 = D ^ 3 / T ^ 2 := le_antisymm hdiv_le (by linarith)
    have hjensen_eq : ∑ i, d i * v i ^ 2 = D ^ 3 / T ^ 2 := by linarith
    have hT_sq_eq : T ^ 2 = eta ^ 2 := by
      have hD3 : D ^ 3 ≠ 0 := (pow_pos hD 3).ne'
      have hT2 : T ^ 2 ≠ 0 := (pow_pos hT 2).ne'
      have heta2 : eta ^ 2 ≠ 0 := (pow_pos heta 2).ne'
      field_simp [hD3, hT2, heta2] at hdiv_eq
      linarith
    have hT_eq : T = eta := by nlinarith [hT, heta, hT_sq_eq]
    have hv_const := (sum_dist_mul_sq_eq_cube_div_arrival_sq_iff hL hd hv).mp hjensen_eq
    ext i
    rw [hv_const i, constantVoyageSpeed_apply]
    exact congrArg ((∑ j, d j) / ·) hT_eq
  · rintro rfl; rfl

/-- Combined flagship constant-speed fuel-dominant optimality theorem: for any positive velocity
profile `v` satisfying `voyageArrivalTime d v ≤ eta`, the constant-speed profile
`vConst = constantVoyageSpeed d eta` saturates `eta`, evaluates to `kFuel * D ^ 3 / eta ^ 2`,
bounds `lapKellerVoyageFuel d kFuel v` from below, and achieves equality if and only if
`v = vConst`. -/
theorem constantVoyageSpeed_fuel_dominant_optimal {L : ℕ} (hL : 0 < L) {d v : Fin L → ℝ}
    {kFuel eta : ℝ} (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) (hv : ∀ i, 0 < v i)
    (hArr : voyageArrivalTime d v ≤ eta) :
    voyageArrivalTime d (constantVoyageSpeed d eta) = eta ∧
      lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) =
        kFuel * (∑ i, d i) ^ 3 / eta ^ 2 ∧
      lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) ≤ lapKellerVoyageFuel d kFuel v ∧
      (lapKellerVoyageFuel d kFuel v =
          lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) ↔
        v = constantVoyageSpeed d eta) :=
  ⟨voyageArrivalTime_constantVoyageSpeed hL hd,
    lapKellerVoyageFuel_constantVoyageSpeed d kFuel eta,
    constantVoyageSpeed_fuel_le hL hd hk hv hArr,
    lapKellerVoyageFuel_eq_constantVoyageSpeed_iff hL hd hk hv hArr⟩

/-- Full operational voyage constraint predicate combining positive leg speeds, arrival-time
bound $\sum_i d_i / v_i \le \mathrm{ETA}$, speed box bounds $v_{\min} \le v_i \le v_{\max}$, and
engine brake-power limit $P_B(v_i) \le P_{\max}$. -/
def IsVoyageFeasible {L : ℕ} (d : Fin L → ℝ) (eta vMin vMax : ℝ)
    (pBrake : ℝ → ℝ) (pMax : ℝ) (v : Fin L → ℝ) : Prop :=
  (∀ i, 0 < v i) ∧
    voyageArrivalTime d v ≤ eta ∧
    (∀ i, vMin ≤ v i ∧ v i ≤ vMax) ∧
    (∀ i, pBrake (v i) ≤ pMax)

theorem IsVoyageFeasible_iff {L : ℕ} (d : Fin L → ℝ) (eta vMin vMax : ℝ)
    (pBrake : ℝ → ℝ) (pMax : ℝ) (v : Fin L → ℝ) :
    IsVoyageFeasible d eta vMin vMax pBrake pMax v ↔
      (∀ i, 0 < v i) ∧
        voyageArrivalTime d v ≤ eta ∧
        (∀ i, vMin ≤ v i ∧ v i ≤ vMax) ∧
        (∀ i, pBrake (v i) ≤ pMax) := Iff.rfl

/-- Whenever the average required voyage speed $D / \mathrm{ETA}$ lies in $[v_{\min}, v_{\max}]$
and satisfies the engine brake-power bound $P_B(D / \mathrm{ETA}) \le P_{\max}$, the constant-speed
profile `constantVoyageSpeed d eta` is voyage-feasible. -/
theorem isVoyageFeasible_constantVoyageSpeed {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ}
    {eta vMin vMax pMax : ℝ} {pBrake : ℝ → ℝ}
    (hd : ∀ i, 0 < d i) (heta : 0 < eta)
    (hvMin : vMin ≤ (∑ j, d j) / eta) (hvMax : (∑ j, d j) / eta ≤ vMax)
    (hpMax : pBrake ((∑ j, d j) / eta) ≤ pMax) :
    IsVoyageFeasible d eta vMin vMax pBrake pMax (constantVoyageSpeed d eta) :=
  ⟨constantVoyageSpeed_pos hL hd heta, (voyageArrivalTime_constantVoyageSpeed hL hd).le,
    fun _ ↦ ⟨hvMin, hvMax⟩, fun _ ↦ hpMax⟩

/-- Unique global fuel-dominant optimality on the full constrained voyage feasible set: whenever
$D / \mathrm{ETA} \in [v_{\min}, v_{\max}]$ and $P_B(D / \mathrm{ETA}) \le P_{\max}$,
`constantVoyageSpeed d eta` is feasible and strictly minimizes `lapKellerVoyageFuel d kFuel` over
every distinct feasible speed profile `v`. -/
theorem constantVoyageSpeed_unique_constrained_minimizer {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ}
    {kFuel eta vMin vMax pMax : ℝ} {pBrake : ℝ → ℝ}
    (hd : ∀ i, 0 < d i) (hk : 0 < kFuel) (heta : 0 < eta)
    (hvMin : vMin ≤ (∑ j, d j) / eta) (hvMax : (∑ j, d j) / eta ≤ vMax)
    (hpMax : pBrake ((∑ j, d j) / eta) ≤ pMax) :
    IsVoyageFeasible d eta vMin vMax pBrake pMax (constantVoyageSpeed d eta) ∧
      ∀ v, IsVoyageFeasible d eta vMin vMax pBrake pMax v →
        lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) ≤ lapKellerVoyageFuel d kFuel v ∧
          (lapKellerVoyageFuel d kFuel v =
              lapKellerVoyageFuel d kFuel (constantVoyageSpeed d eta) ↔
            v = constantVoyageSpeed d eta) :=
  ⟨isVoyageFeasible_constantVoyageSpeed hL hd heta hvMin hvMax hpMax,
    fun _ ⟨hv_pos, hv_arr, _, _⟩ ↦
      ⟨constantVoyageSpeed_fuel_le hL hd hk hv_pos hv_arr,
        lapKellerVoyageFuel_eq_constantVoyageSpeed_iff hL hd hk hv_pos hv_arr⟩⟩

/-! ### 6900 TEU containership geometry and case-study route specifications -/

/-- Principal hull dimensions and hydrostatics coefficients of a displacement merchant vessel. -/
@[ext]
structure ShipHullGeometry where
  /-- Length between perpendiculars $L_{\mathrm{BP}}$ ($\mathrm{m}$). -/
  lengthBP : ℝ
  /-- Breadth on waterline $B$ ($\mathrm{m}$). -/
  breadth : ℝ
  /-- Design draft $T$ ($\mathrm{m}$). -/
  draft : ℝ
  /-- Block coefficient $C_B$. -/
  blockCoeff : ℝ
  /-- Midship section coefficient $C_M$. -/
  midshipCoeff : ℝ
  /-- Vessel deadweight tonnage ($\mathrm{t}$). -/
  deadweight : ℝ

/-- Underwater displaced hull volume $\nabla = C_B L_{\mathrm{BP}} B T$ ($\mathrm{m}^3$). -/
def ShipHullGeometry.displacedVolume (g : ShipHullGeometry) : ℝ :=
  g.blockCoeff * g.lengthBP * g.breadth * g.draft

/-- Immersed midship section area $A_M = C_M B T$ ($\mathrm{m}^2$). -/
def ShipHullGeometry.midshipArea (g : ShipHullGeometry) : ℝ :=
  g.midshipCoeff * g.breadth * g.draft

/-- Longitudinal prismatic coefficient $C_P = C_B / C_M$. -/
noncomputable def ShipHullGeometry.prismaticCoeff (g : ShipHullGeometry) : ℝ :=
  g.blockCoeff / g.midshipCoeff

@[simp, grind =]
theorem ShipHullGeometry.displacedVolume_def (g : ShipHullGeometry) :
    g.displacedVolume = g.blockCoeff * g.lengthBP * g.breadth * g.draft := rfl

@[simp, grind =]
theorem ShipHullGeometry.midshipArea_def (g : ShipHullGeometry) :
    g.midshipArea = g.midshipCoeff * g.breadth * g.draft := rfl

@[simp, grind =]
theorem ShipHullGeometry.prismaticCoeff_def (g : ShipHullGeometry) :
    g.prismaticCoeff = g.blockCoeff / g.midshipCoeff := rfl

/-- Displaced hull volume factors as prismatic coefficient times length between perpendiculars
times immersed midship area whenever $C_M \ne 0$. -/
theorem ShipHullGeometry.displacedVolume_eq_prismatic_mul_midship (g : ShipHullGeometry)
    (hcm : g.midshipCoeff ≠ 0) :
    g.displacedVolume = g.prismaticCoeff * g.lengthBP * g.midshipArea := by
  unfold ShipHullGeometry.displacedVolume ShipHullGeometry.prismaticCoeff
    ShipHullGeometry.midshipArea
  field_simp [hcm]

/-- Hull geometry of the 6900 TEU containership used across the voyage optimization case
studies. -/
def containership6900TEU : ShipHullGeometry where
  lengthBP := 258.4
  breadth := 42.8
  draft := 14.55
  blockCoeff := 0.6234
  midshipCoeff := 0.9750
  deadweight := 72294

theorem containership6900TEU_displacedVolume_pos :
    0 < containership6900TEU.displacedVolume := by
  unfold containership6900TEU ShipHullGeometry.displacedVolume; norm_num

theorem containership6900TEU_prismaticCoeff_in_unit_interval :
    0 < containership6900TEU.prismaticCoeff ∧ containership6900TEU.prismaticCoeff < 1 := by
  unfold containership6900TEU ShipHullGeometry.prismaticCoeff; norm_num

/-- Route distance, arrival deadline, and bathymetry summary for a shipping case study. -/
@[ext]
structure VoyageRouteSpec where
  /-- Total route distance ($\mathrm{NM}$). -/
  totalDistanceNM : ℝ
  /-- Estimated time of arrival limit $\mathrm{ETA}$ ($\mathrm{h}$). -/
  etaHours : ℝ
  /-- Maximum water depth along the route ($\mathrm{m}$). -/
  maxDepthM : ℝ
  /-- Average water depth along the route ($\mathrm{m}$). -/
  avgDepthM : ℝ

/-- Nominal fuel-dominant constant speed $D / \mathrm{ETA}$ ($\mathrm{kt}$) for a route
specification. -/
noncomputable def VoyageRouteSpec.nominalFuelSpeedKt (r : VoyageRouteSpec) : ℝ :=
  r.totalDistanceNM / r.etaHours

@[simp, grind =]
theorem VoyageRouteSpec.nominalFuelSpeedKt_def (r : VoyageRouteSpec) :
    r.nominalFuelSpeedKt = r.totalDistanceNM / r.etaHours := rfl

/-- Whenever leg distances sum to `r.totalDistanceNM`, `constantVoyageSpeed` on every leg equals
`r.nominalFuelSpeedKt`. -/
theorem constantVoyageSpeed_eq_nominalFuelSpeedKt {L : ℕ} (r : VoyageRouteSpec) (d : Fin L → ℝ)
    (hd : ∑ j, d j = r.totalDistanceNM) (i : Fin L) :
    constantVoyageSpeed d r.etaHours i = r.nominalFuelSpeedKt := by
  simp [constantVoyageSpeed, VoyageRouteSpec.nominalFuelSpeedKt, hd]

/-- Test route specification for Case T ($200\,\mathrm{NM}$, $\mathrm{ETA} = 16\,\mathrm{h}$,
shallow reference depth $200\,\mathrm{m}$). -/
def caseTRoute : VoyageRouteSpec where
  totalDistanceNM := 200
  etaHours := 16
  maxDepthM := 200
  avgDepthM := 200

/-- Shallow-water Salish Sea route specification for Case A (Port of Seattle to Roberts Bank Port:
$110.09\,\mathrm{NM}$, $\mathrm{ETA} = 10\,\mathrm{h}$, maximum depth $331.2\,\mathrm{m}$, average
depth $158.1\,\mathrm{m}$). -/
def caseARoute : VoyageRouteSpec where
  totalDistanceNM := 110.09
  etaHours := 10
  maxDepthM := 331.2
  avgDepthM := 158.1

/-- Deep-water Celtic Sea route specification for Case B (Port of Vigo to Port of Cork:
$641.68\,\mathrm{NM}$, $\mathrm{ETA} = 60\,\mathrm{h}$, maximum depth $5042.5\,\mathrm{m}$,
average depth $503.1\,\mathrm{m}$). -/
def caseBRoute : VoyageRouteSpec where
  totalDistanceNM := 641.68
  etaHours := 60
  maxDepthM := 5042.5
  avgDepthM := 503.1

/-- Case T fuel-dominant constant speed equals $200 / 16 = 12.5\,\mathrm{kt}$. -/
theorem caseTRoute_nominalFuelSpeedKt : caseTRoute.nominalFuelSpeedKt = 12.5 := by
  unfold caseTRoute VoyageRouteSpec.nominalFuelSpeedKt; norm_num

/-- Case A fuel-dominant constant speed equals $110.09 / 10 = 11.009\,\mathrm{kt}$ (averaging
around $11\,\mathrm{kt}$). -/
theorem caseARoute_nominalFuelSpeedKt : caseARoute.nominalFuelSpeedKt = 11.009 := by
  unfold caseARoute VoyageRouteSpec.nominalFuelSpeedKt; norm_num

theorem caseARoute_nominalFuelSpeedKt_near_eleven :
    |caseARoute.nominalFuelSpeedKt - 11| < 0.01 := by
  rw [caseARoute_nominalFuelSpeedKt]; norm_num

/-- Case B fuel-dominant constant speed $641.68 / 60 \approx 10.69\,\mathrm{kt}$ lies strictly
within $0.01\,\mathrm{kt}$ of $10.69\,\mathrm{kt}$. -/
theorem caseBRoute_nominalFuelSpeedKt_approx :
    |caseBRoute.nominalFuelSpeedKt - 10.69| < 0.01 := by
  unfold caseBRoute VoyageRouteSpec.nominalFuelSpeedKt; norm_num

/-! ### Lap–Keller resistance model verification relative error metrics -/

/-- Reported maximum relative percentage error bound ($0.18\%$) for Lap–Keller still-water
resistance verification against benchmark hull data across vessel speeds. -/
def lapKellerMaxVerificationErrorPct : ℝ := 0.18

/-- Pointwise relative percentage error $|x_{\mathrm{model}} - x_{\mathrm{ref}}| /
|x_{\mathrm{ref}}| \times 100$ between a modeled quantity and a reference benchmark value. -/
noncomputable def relativePercentError (modelVal refVal : ℝ) : ℝ :=
  |modelVal - refVal| / |refVal| * 100

/-- Maximum relative percentage error across a nonempty finite benchmark dataset `s`. -/
noncomputable def maxRelativePercentError {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (model ref : α → ℝ) : ℝ :=
  s.sup' hs fun x ↦ relativePercentError (model x) (ref x)

theorem relativePercentError_def (modelVal refVal : ℝ) :
    relativePercentError modelVal refVal = |modelVal - refVal| / |refVal| * 100 := rfl

@[simp, grind =]
theorem relativePercentError_self (refVal : ℝ) : relativePercentError refVal refVal = 0 := by
  simp [relativePercentError]

theorem relativePercentError_nonneg (modelVal refVal : ℝ) :
    0 ≤ relativePercentError modelVal refVal := by
  unfold relativePercentError; positivity

/-- For nonzero reference values, zero relative percentage error is equivalent to exact agreement
between model and reference values. -/
theorem relativePercentError_eq_zero_iff {modelVal refVal : ℝ} (href : refVal ≠ 0) :
    relativePercentError modelVal refVal = 0 ↔ modelVal = refVal := by
  unfold relativePercentError
  have habs_pos : 0 < |refVal| := abs_pos.mpr href
  constructor
  · intro h
    have hdiv : |modelVal - refVal| / |refVal| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right habs_pos.ne'))
  · rintro rfl; simp

/-- Unit/scale invariance of relative percentage error under any nonzero multiplicative unit
conversion factor $c \ne 0$ (e.g., $\mathrm{N}$ versus $\mathrm{kN}$). -/
theorem relativePercentError_smul_invariant {c : ℝ} (hc : c ≠ 0) (modelVal refVal : ℝ) :
    relativePercentError (c * modelVal) (c * refVal) = relativePercentError modelVal refVal := by
  unfold relativePercentError
  have hsub : c * modelVal - c * refVal = c * (modelVal - refVal) := by ring
  rw [hsub, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

theorem relativePercentError_le_maxRelativePercentError {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (model ref : α → ℝ) {x : α} (hx : x ∈ s) :
    relativePercentError (model x) (ref x) ≤ maxRelativePercentError s hs model ref :=
  Finset.le_sup' (fun y ↦ relativePercentError (model y) (ref y)) hx

theorem maxRelativePercentError_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (model ref : α → ℝ) :
    0 ≤ maxRelativePercentError s hs model ref := by
  have ⟨x, hx⟩ := hs
  exact (relativePercentError_nonneg (model x) (ref x)).trans
    (relativePercentError_le_maxRelativePercentError s hs model ref hx)

/-- Pointwise absolute-error guarantee from a `maxRelativePercentError` bound: for nonzero
reference values (`ref x ≠ 0`), if the maximum relative percentage error across `s` is at most
$\varepsilon$ (for example $\varepsilon = 0.18$), then
$|R_{\mathrm{model}}(x) - R_{\mathrm{ref}}(x)| \le (\varepsilon / 100)|R_{\mathrm{ref}}(x)|$ at
every sample $x \in s$. -/
theorem abs_sub_le_of_maxRelativePercentError_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (model ref : α → ℝ) {ε : ℝ} (hbound : maxRelativePercentError s hs model ref ≤ ε)
    {x : α} (hx : x ∈ s) (href : ref x ≠ 0) :
    |model x - ref x| ≤ (ε / 100) * |ref x| := by
  have hrel : relativePercentError (model x) (ref x) ≤ ε :=
    (relativePercentError_le_maxRelativePercentError s hs model ref hx).trans hbound
  unfold relativePercentError at hrel
  have hdiv_le : |model x - ref x| / |ref x| ≤ ε / 100 := by linarith
  exact (div_le_iff₀ (abs_pos.mpr href)).mp hdiv_le

/-- Equivalence between a uniform `maxRelativePercentError` bound $\le \varepsilon$ across `s` and
pointwise relative tolerance $|R_{\mathrm{model}}(x) - R_{\mathrm{ref}}(x)| \le (\varepsilon / 100)
|R_{\mathrm{ref}}(x)|$ when all reference measurements are nonzero. -/
theorem maxRelativePercentError_le_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (model ref : α → ℝ) (href : ∀ x ∈ s, ref x ≠ 0) (ε : ℝ) :
    maxRelativePercentError s hs model ref ≤ ε ↔
      ∀ x ∈ s, |model x - ref x| ≤ (ε / 100) * |ref x| := by
  constructor
  · intro hbound x hx
    exact abs_sub_le_of_maxRelativePercentError_le s hs model ref hbound hx (href x hx)
  · intro hpt
    refine Finset.sup'_le hs _ fun x hx ↦ ?_
    unfold relativePercentError
    have hdiv_le : |model x - ref x| / |ref x| ≤ ε / 100 :=
      (div_le_iff₀ (abs_pos.mpr (href x hx))).mpr (hpt x hx)
    linarith

end Papers.arxiv_2402_02647
