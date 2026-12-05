module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z.S. Boxonov, "Global Dynamics of a
   Discrete Mosquito Model with Allee Effect", arXiv:2407.01969 (v1),
   https://arxiv.org/abs/2407.01969v1. Original paper copyright (c) 2024 Z.S. Boxonov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Discrete Mosquito Model with Allee Effect: Core Operators, Equilibria, and Invariant Regions

This module defines the planar state space, discrete evolution operators, fixed-point quadratic
polynomial, birth-rate bifurcation thresholds, positive coexistence equilibria, absorbing rectangle,
and punctured invariant subrectangles for the discrete stage-structured mosquito model with
mate-finding Allee effect (`arXiv:2407.01969v1`).

## Main declarations

- `Papers.arxiv_2407_01969.nonnegQuadrant`, `Papers.arxiv_2407_01969.mosquitoEvolutionMap`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap`: the closed nonnegative quadrant
  $\mathbb{R}_+^2 \subseteq \mathbb{R} \times \mathbb{R}$, the general forward-Euler evolution
  operator $W$, and its $d_1 = 0$ specialization $W_0$, together with forward invariance
  (`Papers.arxiv_2407_01969.mapsTo_mosquitoEvolutionMap_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_nonnegQuadrant`), continuity on
  $\mathbb{R}_+^2$, and the extinction fixed point $(0, 0)$.
- `Papers.arxiv_2407_01969.alleeQuadA`, `Papers.arxiv_2407_01969.alleeQuadB`,
  `Papers.arxiv_2407_01969.alleeQuadC`, `Papers.arxiv_2407_01969.alleeQuadEval`,
  `Papers.arxiv_2407_01969.alleeDiscriminant`, `Papers.arxiv_2407_01969.alleeThreshold`,
  `Papers.arxiv_2407_01969.alleeSubThreshold`: the positive-equilibrium quadratic $A x^2 + B x + C$,
  its discriminant $D$, the Allee birth-rate threshold $\nu$ and companion root $\nu_-$, the exact
  discriminant factorization `Papers.arxiv_2407_01969.alleeDiscriminant_eq_factor`, and sign
  characterizations across $\beta < \nu$, $\beta = \nu$, and $\beta > \nu$.
- `Papers.arxiv_2407_01969.coexistenceCoordTan`, `Papers.arxiv_2407_01969.coexistenceCoordLower`,
  `Papers.arxiv_2407_01969.coexistenceCoordUpper`,
  `Papers.arxiv_2407_01969.adultEquilibriumOfLarvae`, `Papers.arxiv_2407_01969.coexistencePtTan`,
  `Papers.arxiv_2407_01969.coexistencePtLower`, `Papers.arxiv_2407_01969.coexistencePtUpper`:
  explicit positive equilibrium coordinates $(x_i^*, y_i^*)$, nullcline displacement identity
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub`, and full fixed-point
  reduction `Papers.arxiv_2407_01969.isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff`.
- `Papers.arxiv_2407_01969.absorbingUpperX`, `Papers.arxiv_2407_01969.absorbingUpperY`,
  `Papers.arxiv_2407_01969.absorbingBox`, `Papers.arxiv_2407_01969.IsMosquitoAbsorbingSet`,
  `Papers.arxiv_2407_01969.lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.upperInvariantRegion`: the compact absorbing box
  $\Omega = [0, \omega_1] \times [0, \omega_2]$, relative absorbing-set predicate on
  $\mathbb{R}_+^2$, punctured invariant subrectangles $\Omega_1(z^*)$ and $\Omega_2(z^*)$, and
  strict interior bounds `strictBounds_of_isFixedPt_mosquitoAlleeMap_ne_zero`
  for every nonzero fixed point in $\mathbb{R}_+^2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.01969v1`):

- Section 1, Equation (1.3); Section 2, Equations (2.2)–(2.3) and Lemma 1:
  `Papers.arxiv_2407_01969.nonnegQuadrant`, `Papers.arxiv_2407_01969.mosquitoEvolutionMap`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.mosquitoEvolutionMap_eq_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoEvolutionMap_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.iterate_mosquitoAlleeMap_mem_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.continuousOn_mosquitoAlleeMap_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.isFixedPt_mosquitoAlleeMap_zero`.
- Section 3, Equations (3.1)–(3.4):
  `Papers.arxiv_2407_01969.alleeQuadA`, `Papers.arxiv_2407_01969.alleeQuadB`,
  `Papers.arxiv_2407_01969.alleeQuadC`, `Papers.arxiv_2407_01969.alleeQuadEval`,
  `Papers.arxiv_2407_01969.alleeDiscriminant`,
  `Papers.arxiv_2407_01969.alleeDiscriminant_eq_sub_four_mul`,
  `Papers.arxiv_2407_01969.alleeThreshold`, `Papers.arxiv_2407_01969.alleeSubThreshold`,
  `Papers.arxiv_2407_01969.alleeDiscriminant_eq_factor`,
  `Papers.arxiv_2407_01969.alleeSubThreshold_lt_alleeThreshold`,
  `Papers.arxiv_2407_01969.alleeDiscriminant_eq_zero_of_eq`,
  `Papers.arxiv_2407_01969.alleeDiscriminant_pos_of_gt`,
  `Papers.arxiv_2407_01969.alleeQuadB_neg_of_ge`,
  `Papers.arxiv_2407_01969.alleeQuadEval_pos_of_lt`,
  `Papers.arxiv_2407_01969.coexistenceCoordTan`,
  `Papers.arxiv_2407_01969.coexistenceCoordLower`,
  `Papers.arxiv_2407_01969.coexistenceCoordUpper`,
  `Papers.arxiv_2407_01969.adultEquilibriumOfLarvae`,
  `Papers.arxiv_2407_01969.strictMonoOn_adultEquilibriumOfLarvae`,
  `Papers.arxiv_2407_01969.coexistencePtTan`, `Papers.arxiv_2407_01969.coexistencePtLower`,
  `Papers.arxiv_2407_01969.coexistencePtUpper`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_adultEquilibriumOfLarvae_snd`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub`,
  `Papers.arxiv_2407_01969.isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff`,
  `Papers.arxiv_2407_01969.coexistenceCoordTan_pos`,
  `Papers.arxiv_2407_01969.coexistenceCoordLower_pos`,
  `Papers.arxiv_2407_01969.coexistenceCoordUpper_pos`,
  `Papers.arxiv_2407_01969.coexistenceCoordLower_lt_coexistenceCoordUpper`,
  `Papers.arxiv_2407_01969.coexistenceCoordLower_mul_coexistenceCoordUpper`.
- Section 4, Equation (4.1), Definition 3, and Section 4.1 ($\Omega_1$, $\Omega_2$):
  `Papers.arxiv_2407_01969.absorbingUpperX`, `Papers.arxiv_2407_01969.absorbingUpperY`,
  `Papers.arxiv_2407_01969.absorbingBox`,
  `Papers.arxiv_2407_01969.absorbingBox_subset_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.IsMosquitoAbsorbingSet`,
  `Papers.arxiv_2407_01969.lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.lowerInvariantRegion_eq_of_mem`,
  `Papers.arxiv_2407_01969.upperInvariantRegion`,
  `Papers.arxiv_2407_01969.upperInvariantRegion_eq_of_mem`,
  `Papers.arxiv_2407_01969.strictBounds_of_isFixedPt_mosquitoAlleeMap_ne_zero`,
  `Papers.arxiv_2407_01969.mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap`.
-/

@[expose] public section

namespace Papers.arxiv_2407_01969

open PaperLib.Dynamics

/-! ### 1. Nonnegative Quadrant and Discrete Mosquito Evolution Operators -/

section EvolutionOperators

/-- The closed nonnegative quadrant $\mathbb{R}_+^2 = \{(x, y) \in \mathbb{R} \times \mathbb{R}
\mid 0 \le x \wedge 0 \le y\}$ representing biologically admissible larvae and adult mosquito
densities. -/
def nonnegQuadrant : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2}

/-- Explicit set-builder formula for `Papers.arxiv_2407_01969.nonnegQuadrant`. -/
theorem nonnegQuadrant_def : nonnegQuadrant = {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := rfl

@[simp, grind =] theorem mem_nonnegQuadrant_iff {z : ℝ × ℝ} :
    z ∈ nonnegQuadrant ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := Iff.rfl

/-- `Papers.arxiv_2407_01969.nonnegQuadrant` is the Cartesian product `Set.Ici 0 ×ˢ Set.Ici 0`. -/
theorem nonnegQuadrant_eq_prod : nonnegQuadrant = Set.Ici 0 ×ˢ Set.Ici 0 := by
  ext z
  simp [Prod.le_def]

/-- The extinction state `(0, 0)` belongs to `Papers.arxiv_2407_01969.nonnegQuadrant`. -/
theorem zero_mem_nonnegQuadrant : ((0 : ℝ), (0 : ℝ)) ∈ nonnegQuadrant := by
  simp

/-- `Papers.arxiv_2407_01969.nonnegQuadrant` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_nonnegQuadrant : IsClosed nonnegQuadrant := by
  rw [nonnegQuadrant_eq_prod]
  exact isClosed_Ici.prod isClosed_Ici

/-- Forward-Euler discrete stage-structured mosquito evolution operator
$W(x, y) = \left(\frac{\beta y^2}{\gamma + y} - \frac{\alpha x}{1 + x} - (d_0 + d_1 x) x + x,\;
\frac{\alpha x}{1 + x} - \mu y + y\right)$ with mate-finding Allee effect constant $\gamma$ and
linear larval mortality $d_0 + d_1 x$. -/
noncomputable def mosquitoEvolutionMap (α β γ μ d₀ d₁ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (β * z.2 ^ 2 / (γ + z.2) - α * z.1 / (1 + z.1) - (d₀ + d₁ * z.1) * z.1 + z.1,
    α * z.1 / (1 + z.1) - μ * z.2 + z.2)

/-- Function-level defining formula for `Papers.arxiv_2407_01969.mosquitoEvolutionMap`. -/
theorem mosquitoEvolutionMap_def (α β γ μ d₀ d₁ : ℝ) :
    mosquitoEvolutionMap α β γ μ d₀ d₁ = fun z ↦
      (β * z.2 ^ 2 / (γ + z.2) - α * z.1 / (1 + z.1) - (d₀ + d₁ * z.1) * z.1 + z.1,
        α * z.1 / (1 + z.1) - μ * z.2 + z.2) := rfl

@[simp, grind =] theorem mosquitoEvolutionMap_fst (α β γ μ d₀ d₁ : ℝ) (z : ℝ × ℝ) :
    (mosquitoEvolutionMap α β γ μ d₀ d₁ z).1 =
      β * z.2 ^ 2 / (γ + z.2) - α * z.1 / (1 + z.1) - (d₀ + d₁ * z.1) * z.1 + z.1 := rfl

@[simp, grind =] theorem mosquitoEvolutionMap_snd (α β γ μ d₀ d₁ : ℝ) (z : ℝ × ℝ) :
    (mosquitoEvolutionMap α β γ μ d₀ d₁ z).2 = α * z.1 / (1 + z.1) - μ * z.2 + z.2 := rfl

/-- Reduced discrete mosquito Allee evolution operator
$W_0(x, y) = \left(\frac{\beta y^2}{\gamma + y} + \left(1 - d_0 - \frac{\alpha}{1 + x}\right) x,\;
\frac{\alpha x}{1 + x} + (1 - \mu) y\right)$ obtained when density-dependent larval death vanishes
($d_1 = 0$). -/
noncomputable def mosquitoAlleeMap (α β γ μ d₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (β * z.2 ^ 2 / (γ + z.2) + (1 - d₀ - α / (1 + z.1)) * z.1,
    α * z.1 / (1 + z.1) + (1 - μ) * z.2)

/-- Function-level defining formula for `Papers.arxiv_2407_01969.mosquitoAlleeMap`. -/
theorem mosquitoAlleeMap_def (α β γ μ d₀ : ℝ) :
    mosquitoAlleeMap α β γ μ d₀ = fun z ↦
      (β * z.2 ^ 2 / (γ + z.2) + (1 - d₀ - α / (1 + z.1)) * z.1,
        α * z.1 / (1 + z.1) + (1 - μ) * z.2) := rfl

@[simp, grind =] theorem mosquitoAlleeMap_fst (α β γ μ d₀ : ℝ) (z : ℝ × ℝ) :
    (mosquitoAlleeMap α β γ μ d₀ z).1 =
      β * z.2 ^ 2 / (γ + z.2) + (1 - d₀ - α / (1 + z.1)) * z.1 := rfl

@[simp, grind =] theorem mosquitoAlleeMap_snd (α β γ μ d₀ : ℝ) (z : ℝ × ℝ) :
    (mosquitoAlleeMap α β γ μ d₀ z).2 = α * z.1 / (1 + z.1) + (1 - μ) * z.2 := rfl

/-- When $d_1 = 0$, the general evolution operator `mosquitoEvolutionMap` coincides pointwise with
`mosquitoAlleeMap`. -/
theorem mosquitoEvolutionMap_eq_mosquitoAlleeMap {α β γ μ d₀ d₁ : ℝ} (hd₁ : d₁ = 0)
    (z : ℝ × ℝ) :
    mosquitoEvolutionMap α β γ μ d₀ d₁ z = mosquitoAlleeMap α β γ μ d₀ z := by
  ext <;>
  · simp only [mosquitoEvolutionMap_fst, mosquitoEvolutionMap_snd, mosquitoAlleeMap_fst,
      mosquitoAlleeMap_snd, hd₁, div_eq_mul_inv]
    ring

/-- Function-level identity `mosquitoEvolutionMap α β γ μ d₀ 0 = mosquitoAlleeMap α β γ μ d₀`. -/
theorem mosquitoEvolutionMap_zero_eq_mosquitoAlleeMap (α β γ μ d₀ : ℝ) :
    mosquitoEvolutionMap α β γ μ d₀ 0 = mosquitoAlleeMap α β γ μ d₀ :=
  funext (mosquitoEvolutionMap_eq_mosquitoAlleeMap rfl)

/-- Under $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$, the
reduced mosquito Allee map `mosquitoAlleeMap` maps `nonnegQuadrant` into itself. -/
theorem mapsTo_mosquitoAlleeMap_nonnegQuadrant {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀) nonnegQuadrant nonnegQuadrant := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_nonnegQuadrant_iff]
  have h1x : 1 ≤ 1 + x := by linarith
  have hdiv_le : α / (1 + x) ≤ α := div_le_self hα.le h1x
  have hcoef : 0 ≤ 1 - d₀ - α / (1 + x) := by linarith
  have hγy : 0 ≤ γ + y := add_nonneg hγ.le hy
  refine ⟨?_, ?_⟩
  · simp only [mosquitoAlleeMap_fst]
    exact add_nonneg (div_nonneg (mul_nonneg hβ.le (sq_nonneg y)) hγy) (mul_nonneg hcoef hx)
  · simp only [mosquitoAlleeMap_snd]
    have h1x_nonneg : 0 ≤ 1 + x := by linarith
    exact add_nonneg (div_nonneg (mul_nonneg hα.le hx) h1x_nonneg)
      (mul_nonneg (sub_nonneg.mpr hμ₁) hy)

/-- Under $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $\mu \le 1$, $\alpha + d_0 \le 1$, and
$d_1 = 0$, the discrete mosquito evolution operator `mosquitoEvolutionMap` maps `nonnegQuadrant`
into itself. -/
theorem mapsTo_mosquitoEvolutionMap_nonnegQuadrant {α β γ μ d₀ d₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1) (hd₁ : d₁ = 0) :
    Set.MapsTo (mosquitoEvolutionMap α β γ μ d₀ d₁) nonnegQuadrant nonnegQuadrant := by
  intro z hz
  rw [mosquitoEvolutionMap_eq_mosquitoAlleeMap hd₁ z]
  exact mapsTo_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ hz

/-- Forward iterates of `mosquitoAlleeMap` preserve membership in `nonnegQuadrant` under
$\alpha > 0$, $\beta > 0$, $\gamma > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$. -/
theorem iterate_mosquitoAlleeMap_mem_nonnegQuadrant {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ nonnegQuadrant) (k : ℕ) :
    (mosquitoAlleeMap α β γ μ d₀)^[k] z ∈ nonnegQuadrant :=
  (mapsTo_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀).iterate k hz

/-- When $\gamma > 0$, `mosquitoAlleeMap α β γ μ d₀` is continuous on `nonnegQuadrant`. -/
theorem continuousOn_mosquitoAlleeMap_nonnegQuadrant {α β γ μ d₀ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (mosquitoAlleeMap α β γ μ d₀) nonnegQuadrant := by
  rw [mosquitoAlleeMap_def]
  have h1x_ne : ∀ z ∈ nonnegQuadrant, 1 + z.1 ≠ 0 := fun z hz ↦ by
    have hx := (mem_nonnegQuadrant_iff.mp hz).1
    linarith
  have hγy_ne : ∀ z ∈ nonnegQuadrant, γ + z.2 ≠ 0 := fun z hz ↦ by
    have hy := (mem_nonnegQuadrant_iff.mp hz).2
    linarith
  have hdiv_y : ContinuousOn (fun z : ℝ × ℝ ↦ β * z.2 ^ 2 / (γ + z.2)) nonnegQuadrant :=
    (continuous_const.mul (continuous_snd.pow 2)).continuousOn.div
      (continuous_const.add continuous_snd).continuousOn hγy_ne
  have hdiv_α : ContinuousOn (fun z : ℝ × ℝ ↦ α / (1 + z.1)) nonnegQuadrant :=
    continuousOn_const.div (continuous_const.add continuous_fst).continuousOn h1x_ne
  have hdiv_x : ContinuousOn (fun z : ℝ × ℝ ↦ α * z.1 / (1 + z.1)) nonnegQuadrant :=
    (continuous_const.mul continuous_fst).continuousOn.div
      (continuous_const.add continuous_fst).continuousOn h1x_ne
  exact (hdiv_y.add (((continuousOn_const.sub hdiv_α)).mul continuous_fst.continuousOn)).prodMk
    (hdiv_x.add (continuous_const.mul continuous_snd).continuousOn)

/-- `mosquitoAlleeMap` sends `(0, 0)` to `(0, 0)` for all real parameters. -/
theorem mosquitoAlleeMap_zero (α β γ μ d₀ : ℝ) :
    mosquitoAlleeMap α β γ μ d₀ (0, 0) = (0, 0) := by
  ext <;> simp

/-- The extinction state `(0, 0)` is a fixed point of `mosquitoAlleeMap` for all real parameters.
-/
theorem isFixedPt_mosquitoAlleeMap_zero (α β γ μ d₀ : ℝ) :
    Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) (0, 0) :=
  mosquitoAlleeMap_zero α β γ μ d₀

end EvolutionOperators

/-! ### 2. Fixed-Point Quadratic, Discriminant, Allee Threshold, and Positive Equilibria -/

section FixedPointQuadratic

/-- Leading coefficient $A = d_0 \mu (\alpha + \gamma \mu)$ of the positive-equilibrium quadratic
equation for `mosquitoAlleeMap`. -/
def alleeQuadA (α γ μ d₀ : ℝ) : ℝ :=
  d₀ * μ * (α + γ * μ)

/-- Explicit formula for `Papers.arxiv_2407_01969.alleeQuadA`. -/
theorem alleeQuadA_def (α γ μ d₀ : ℝ) : alleeQuadA α γ μ d₀ = d₀ * μ * (α + γ * μ) := rfl

/-- Linear coefficient $B = \mu (d_0 \gamma \mu + (\alpha + d_0)(\alpha + \gamma \mu)) -
\alpha^2 \beta$ of the positive-equilibrium quadratic equation for `mosquitoAlleeMap`. -/
def alleeQuadB (α β γ μ d₀ : ℝ) : ℝ :=
  μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) - α ^ 2 * β

/-- Explicit formula for `Papers.arxiv_2407_01969.alleeQuadB`. -/
theorem alleeQuadB_def (α β γ μ d₀ : ℝ) :
    alleeQuadB α β γ μ d₀ = μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) - α ^ 2 * β := rfl

/-- Constant term $C = \gamma \mu^2 (\alpha + d_0)$ of the positive-equilibrium quadratic equation
for `mosquitoAlleeMap`. -/
def alleeQuadC (α γ μ d₀ : ℝ) : ℝ :=
  γ * μ ^ 2 * (α + d₀)

/-- Explicit formula for `Papers.arxiv_2407_01969.alleeQuadC`. -/
theorem alleeQuadC_def (α γ μ d₀ : ℝ) : alleeQuadC α γ μ d₀ = γ * μ ^ 2 * (α + d₀) := rfl

/-- Evaluation of the positive-equilibrium quadratic polynomial
$A x^2 + B x + C = d_0 \mu (\alpha + \gamma \mu) x^2 +
\left(\mu (d_0 \gamma \mu + (\alpha + d_0)(\alpha + \gamma \mu)) - \alpha^2 \beta\right) x +
\gamma \mu^2 (\alpha + d_0)$ at $x \in \mathbb{R}$. -/
def alleeQuadEval (α β γ μ d₀ x : ℝ) : ℝ :=
  alleeQuadA α γ μ d₀ * x ^ 2 + alleeQuadB α β γ μ d₀ * x + alleeQuadC α γ μ d₀

/-- Function-level defining formula for `Papers.arxiv_2407_01969.alleeQuadEval`. -/
theorem alleeQuadEval_def (α β γ μ d₀ : ℝ) :
    alleeQuadEval α β γ μ d₀ =
      fun x ↦ alleeQuadA α γ μ d₀ * x ^ 2 + alleeQuadB α β γ μ d₀ * x + alleeQuadC α γ μ d₀ := rfl

@[simp, grind =] theorem alleeQuadEval_apply (α β γ μ d₀ x : ℝ) :
    alleeQuadEval α β γ μ d₀ x =
      alleeQuadA α γ μ d₀ * x ^ 2 + alleeQuadB α β γ μ d₀ * x + alleeQuadC α γ μ d₀ := rfl

/-- Positivity of the quadratic leading coefficient `alleeQuadA` under positive parameters. -/
theorem alleeQuadA_pos {α γ μ d₀ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    0 < alleeQuadA α γ μ d₀ := by
  rw [alleeQuadA_def]
  positivity

/-- Positivity of the quadratic constant term `alleeQuadC` under positive parameters. -/
theorem alleeQuadC_pos {α γ μ d₀ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    0 < alleeQuadC α γ μ d₀ := by
  rw [alleeQuadC_def]
  positivity

/-- Discriminant $D = B^2 - 4 d_0 \gamma \mu^3 (\alpha + d_0)(\alpha + \gamma \mu)$ of the
positive-equilibrium quadratic `alleeQuadEval`. -/
def alleeDiscriminant (α β γ μ d₀ : ℝ) : ℝ :=
  (alleeQuadB α β γ μ d₀) ^ 2 - 4 * d₀ * γ * μ ^ 3 * (α + d₀) * (α + γ * μ)

/-- Explicit formula for `Papers.arxiv_2407_01969.alleeDiscriminant`. -/
theorem alleeDiscriminant_def (α β γ μ d₀ : ℝ) :
    alleeDiscriminant α β γ μ d₀ =
      (alleeQuadB α β γ μ d₀) ^ 2 - 4 * d₀ * γ * μ ^ 3 * (α + d₀) * (α + γ * μ) := rfl

/-- Standard quadratic discriminant form $D = B^2 - 4 A C$ for `alleeDiscriminant`. -/
theorem alleeDiscriminant_eq_sub_four_mul (α β γ μ d₀ : ℝ) :
    alleeDiscriminant α β γ μ d₀ =
      (alleeQuadB α β γ μ d₀) ^ 2 - 4 * alleeQuadA α γ μ d₀ * alleeQuadC α γ μ d₀ := by
  rw [alleeDiscriminant_def, alleeQuadA_def, alleeQuadC_def]
  ring

/-- Critical Allee birth-rate threshold
$\nu = \frac{\mu}{\alpha^2}\left(\sqrt{d_0 \gamma \mu} +
\sqrt{(\alpha + d_0)(\alpha + \gamma \mu)}\right)^2$ separating extinction-only, saddle-node, and
bistable coexistence regimes. -/
noncomputable def alleeThreshold (α γ μ d₀ : ℝ) : ℝ :=
  (μ / α ^ 2) * (√(d₀ * γ * μ) + √((α + d₀) * (α + γ * μ))) ^ 2

/-- Explicit formula for `Papers.arxiv_2407_01969.alleeThreshold`. -/
theorem alleeThreshold_def (α γ μ d₀ : ℝ) :
    alleeThreshold α γ μ d₀ =
      (μ / α ^ 2) * (√(d₀ * γ * μ) + √((α + d₀) * (α + γ * μ))) ^ 2 := rfl

/-- Companion lower root
$\nu_- = \frac{\mu}{\alpha^2}\left(\sqrt{d_0 \gamma \mu} -
\sqrt{(\alpha + d_0)(\alpha + \gamma \mu)}\right)^2$ of `alleeDiscriminant` as a quadratic in
$\beta$. -/
noncomputable def alleeSubThreshold (α γ μ d₀ : ℝ) : ℝ :=
  (μ / α ^ 2) * (√(d₀ * γ * μ) - √((α + d₀) * (α + γ * μ))) ^ 2

/-- Explicit formula for `Papers.arxiv_2407_01969.alleeSubThreshold`. -/
theorem alleeSubThreshold_def (α γ μ d₀ : ℝ) :
    alleeSubThreshold α γ μ d₀ =
      (μ / α ^ 2) * (√(d₀ * γ * μ) - √((α + d₀) * (α + γ * μ))) ^ 2 := rfl

/-- Positivity of `alleeThreshold` for positive parameters. -/
theorem alleeThreshold_pos {α γ μ d₀ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ)
    (hd₀ : 0 < d₀) : 0 < alleeThreshold α γ μ d₀ := by
  rw [alleeThreshold_def]
  have hp : 0 < √(d₀ * γ * μ) := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < √((α + d₀) * (α + γ * μ)) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Nonnegativity of `alleeSubThreshold` whenever `0 ≤ μ`. -/
theorem alleeSubThreshold_nonneg {α γ μ d₀ : ℝ} (hμ₀ : 0 ≤ μ) :
    0 ≤ alleeSubThreshold α γ μ d₀ := by
  rw [alleeSubThreshold_def]
  positivity

/-- Strict inequality `alleeSubThreshold α γ μ d₀ < alleeThreshold α γ μ d₀` under positive
parameters. -/
theorem alleeSubThreshold_lt_alleeThreshold {α γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    alleeSubThreshold α γ μ d₀ < alleeThreshold α γ μ d₀ := by
  rw [alleeSubThreshold_def, alleeThreshold_def]
  set p := √(d₀ * γ * μ)
  set q := √((α + d₀) * (α + γ * μ))
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hsq : (p - q) ^ 2 < (p + q) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq (by positivity)

private lemma sq_mul_alleeThreshold {α γ μ d₀ : ℝ} (hα : α ≠ 0) :
    α ^ 2 * alleeThreshold α γ μ d₀ =
      μ * (√(d₀ * γ * μ) + √((α + d₀) * (α + γ * μ))) ^ 2 := by
  rw [alleeThreshold_def, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hα)]

private lemma sq_mul_alleeSubThreshold {α γ μ d₀ : ℝ} (hα : α ≠ 0) :
    α ^ 2 * alleeSubThreshold α γ μ d₀ =
      μ * (√(d₀ * γ * μ) - √((α + d₀) * (α + γ * μ))) ^ 2 := by
  rw [alleeSubThreshold_def, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hα)]

/-- Exact factorization of the quadratic discriminant in terms of the birth rate $\beta$:
$D = \alpha^4 (\beta - \nu_-)(\beta - \nu)$ for $\alpha, \gamma, \mu, d_0 > 0$. -/
theorem alleeDiscriminant_eq_factor {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    alleeDiscriminant α β γ μ d₀ =
      α ^ 4 * (β - alleeSubThreshold α γ μ d₀) * (β - alleeThreshold α γ μ d₀) := by
  set p := √(d₀ * γ * μ)
  set q := √((α + d₀) * (α + γ * μ))
  have hp2 : p ^ 2 = d₀ * γ * μ := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = (α + d₀) * (α + γ * μ) := Real.sq_sqrt (by positivity)
  have hsub : α ^ 2 * alleeSubThreshold α γ μ d₀ = μ * (p - q) ^ 2 :=
    sq_mul_alleeSubThreshold hα.ne'
  have hthr : α ^ 2 * alleeThreshold α γ μ d₀ = μ * (p + q) ^ 2 :=
    sq_mul_alleeThreshold hα.ne'
  calc
    alleeDiscriminant α β γ μ d₀
        = (μ * (p ^ 2 + q ^ 2) - α ^ 2 * β) ^ 2 - 4 * μ ^ 2 * p ^ 2 * q ^ 2 := by
          rw [alleeDiscriminant_def, alleeQuadB_def, hp2, hq2]
          ring
    _ = (α ^ 2 * β - μ * (p - q) ^ 2) * (α ^ 2 * β - μ * (p + q) ^ 2) := by ring
    _ = (α ^ 2 * β - α ^ 2 * alleeSubThreshold α γ μ d₀) *
          (α ^ 2 * β - α ^ 2 * alleeThreshold α γ μ d₀) := by rw [hsub, hthr]
    _ = α ^ 4 * (β - alleeSubThreshold α γ μ d₀) * (β - alleeThreshold α γ μ d₀) := by ring

/-- At the critical birth rate $\beta = \nu$, the discriminant `alleeDiscriminant` vanishes. -/
theorem alleeDiscriminant_eq_zero_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    alleeDiscriminant α β γ μ d₀ = 0 := by
  rw [alleeDiscriminant_eq_factor hα hγ hμ₀ hd₀, hβ, sub_self, mul_zero]

/-- Above the critical birth rate ($\beta > \nu$), the discriminant `alleeDiscriminant` is strictly
positive. -/
theorem alleeDiscriminant_pos_of_gt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    0 < alleeDiscriminant α β γ μ d₀ := by
  rw [alleeDiscriminant_eq_factor hα hγ hμ₀ hd₀]
  have hsub_lt : alleeSubThreshold α γ μ d₀ < β :=
    (alleeSubThreshold_lt_alleeThreshold hα hγ hμ₀ hd₀).trans hβ
  have h1 : 0 < β - alleeSubThreshold α γ μ d₀ := sub_pos.mpr hsub_lt
  have h2 : 0 < β - alleeThreshold α γ μ d₀ := sub_pos.mpr hβ
  positivity

/-- Nonnegativity of `alleeDiscriminant` whenever $\beta \ge \nu$. -/
theorem alleeDiscriminant_nonneg_of_ge {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    0 ≤ alleeDiscriminant α β γ μ d₀ := by
  rcases eq_or_lt_of_le hβ with hβ_eq | hβ_gt
  · exact (alleeDiscriminant_eq_zero_of_eq hα hγ hμ₀ hd₀ hβ_eq.symm).ge
  · exact (alleeDiscriminant_pos_of_gt hα hγ hμ₀ hd₀ hβ_gt).le

/-- Whenever $\beta \ge \nu$ under positive parameters, the linear coefficient `alleeQuadB` is
strictly negative. -/
theorem alleeQuadB_neg_of_ge {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    alleeQuadB α β γ μ d₀ < 0 := by
  set p := √(d₀ * γ * μ)
  set q := √((α + d₀) * (α + γ * μ))
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hp2 : p ^ 2 = d₀ * γ * μ := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = (α + d₀) * (α + γ * μ) := Real.sq_sqrt (by positivity)
  have hthr : α ^ 2 * alleeThreshold α γ μ d₀ = μ * (p + q) ^ 2 :=
    sq_mul_alleeThreshold hα.ne'
  have hα2β : μ * (p + q) ^ 2 ≤ α ^ 2 * β := by
    rw [← hthr]
    exact mul_le_mul_of_nonneg_left hβ (sq_nonneg α)
  have hpq_pos : 0 < 2 * μ * p * q := by positivity
  rw [alleeQuadB_def, ← hp2, ← hq2]
  nlinarith

/-- Below the critical birth rate ($\beta < \nu$), `alleeQuadEval α β γ μ d₀ x` is strictly
positive for every $x \ge 0$, so `alleeQuadEval` has no nonnegative real roots. -/
theorem alleeQuadEval_pos_of_lt {α β γ μ d₀ x : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β < alleeThreshold α γ μ d₀) (hx : 0 ≤ x) :
    0 < alleeQuadEval α β γ μ d₀ x := by
  have hA : 0 < alleeQuadA α γ μ d₀ := alleeQuadA_pos hα hγ hμ₀ hd₀
  have hC : 0 < alleeQuadC α γ μ d₀ := alleeQuadC_pos hα hγ hμ₀ hd₀
  rcases le_or_gt β (alleeSubThreshold α γ μ d₀) with hβ_low | hβ_mid
  · set p := √(d₀ * γ * μ)
    set q := √((α + d₀) * (α + γ * μ))
    have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
    have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hp2 : p ^ 2 = d₀ * γ * μ := Real.sq_sqrt (by positivity)
    have hq2 : q ^ 2 = (α + d₀) * (α + γ * μ) := Real.sq_sqrt (by positivity)
    have hsub : α ^ 2 * alleeSubThreshold α γ μ d₀ = μ * (p - q) ^ 2 :=
      sq_mul_alleeSubThreshold hα.ne'
    have hα2β : α ^ 2 * β ≤ μ * (p - q) ^ 2 := by
      rw [← hsub]
      exact mul_le_mul_of_nonneg_left hβ_low (sq_nonneg α)
    have hpq_pos : 0 < 2 * μ * p * q := by positivity
    have hB : 0 < alleeQuadB α β γ μ d₀ := by
      rw [alleeQuadB_def, ← hp2, ← hq2]
      nlinarith
    rw [alleeQuadEval_apply]
    have hAx2 : 0 ≤ alleeQuadA α γ μ d₀ * x ^ 2 := mul_nonneg hA.le (sq_nonneg x)
    have hBx : 0 ≤ alleeQuadB α β γ μ d₀ * x := mul_nonneg hB.le hx
    linarith
  · have hD_neg : alleeDiscriminant α β γ μ d₀ < 0 := by
      rw [alleeDiscriminant_eq_factor hα hγ hμ₀ hd₀]
      have hpos1 : 0 < α ^ 4 * (β - alleeSubThreshold α γ μ d₀) :=
        mul_pos (by positivity) (sub_pos.mpr hβ_mid)
      exact mul_neg_of_pos_of_neg hpos1 (sub_neg.mpr hβ)
    have hcomplete : 4 * alleeQuadA α γ μ d₀ * alleeQuadEval α β γ μ d₀ x =
        (2 * alleeQuadA α γ μ d₀ * x + alleeQuadB α β γ μ d₀) ^ 2 -
          alleeDiscriminant α β γ μ d₀ := by
      rw [alleeQuadEval_apply, alleeDiscriminant_eq_sub_four_mul]
      ring
    have h4A_pos : 0 < 4 * alleeQuadA α γ μ d₀ := by positivity
    have hprod_pos : 0 < 4 * alleeQuadA α γ μ d₀ * alleeQuadEval α β γ μ d₀ x := by
      rw [hcomplete]
      have hsq : 0 ≤ (2 * alleeQuadA α γ μ d₀ * x + alleeQuadB α β γ μ d₀) ^ 2 := sq_nonneg _
      linarith
    exact pos_of_mul_pos_right hprod_pos h4A_pos.le

/-- Coalesced positive larvae equilibrium coordinate
$x_1^* = \sqrt{\frac{\gamma \mu (\alpha + d_0)}{d_0 (\alpha + \gamma \mu)}}$ at the tangent
bifurcation $\beta = \nu$. -/
noncomputable def coexistenceCoordTan (α γ μ d₀ : ℝ) : ℝ :=
  √(γ * μ * (α + d₀) / (d₀ * (α + γ * μ)))

/-- Explicit formula for `Papers.arxiv_2407_01969.coexistenceCoordTan`. -/
theorem coexistenceCoordTan_def (α γ μ d₀ : ℝ) :
    coexistenceCoordTan α γ μ d₀ = √(γ * μ * (α + d₀) / (d₀ * (α + γ * μ))) := rfl

/-- Lower positive larvae equilibrium coordinate
$x_2^* = \frac{\alpha^2 \beta - \mu(d_0 \gamma \mu + (\alpha + d_0)(\alpha + \gamma \mu)) -
\sqrt{D}}{2 d_0 \mu (\alpha + \gamma \mu)}$ for $\beta \ge \nu$. -/
noncomputable def coexistenceCoordLower (α β γ μ d₀ : ℝ) : ℝ :=
  (α ^ 2 * β - μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) - √(alleeDiscriminant α β γ μ d₀)) /
    (2 * d₀ * μ * (α + γ * μ))

/-- Explicit formula for `Papers.arxiv_2407_01969.coexistenceCoordLower`. -/
theorem coexistenceCoordLower_def (α β γ μ d₀ : ℝ) :
    coexistenceCoordLower α β γ μ d₀ =
      (α ^ 2 * β - μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) - √(alleeDiscriminant α β γ μ d₀)) /
        (2 * d₀ * μ * (α + γ * μ)) := rfl

/-- Upper positive larvae equilibrium coordinate
$x_3^* = \frac{\alpha^2 \beta - \mu(d_0 \gamma \mu + (\alpha + d_0)(\alpha + \gamma \mu)) +
\sqrt{D}}{2 d_0 \mu (\alpha + \gamma \mu)}$ for $\beta \ge \nu$. -/
noncomputable def coexistenceCoordUpper (α β γ μ d₀ : ℝ) : ℝ :=
  (α ^ 2 * β - μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) + √(alleeDiscriminant α β γ μ d₀)) /
    (2 * d₀ * μ * (α + γ * μ))

/-- Explicit formula for `Papers.arxiv_2407_01969.coexistenceCoordUpper`. -/
theorem coexistenceCoordUpper_def (α β γ μ d₀ : ℝ) :
    coexistenceCoordUpper α β γ μ d₀ =
      (α ^ 2 * β - μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) + √(alleeDiscriminant α β γ μ d₀)) /
        (2 * d₀ * μ * (α + γ * μ)) := rfl

/-- Quadratic-coefficient expression $(-B - \sqrt{D}) / (2 A)$ for `coexistenceCoordLower`. -/
theorem coexistenceCoordLower_eq (α β γ μ d₀ : ℝ) :
    coexistenceCoordLower α β γ μ d₀ =
      (-alleeQuadB α β γ μ d₀ - √(alleeDiscriminant α β γ μ d₀)) /
        (2 * alleeQuadA α γ μ d₀) := by
  rw [coexistenceCoordLower_def, alleeQuadA_def, alleeQuadB_def]
  ring

/-- Quadratic-coefficient expression $(-B + \sqrt{D}) / (2 A)$ for `coexistenceCoordUpper`. -/
theorem coexistenceCoordUpper_eq (α β γ μ d₀ : ℝ) :
    coexistenceCoordUpper α β γ μ d₀ =
      (-alleeQuadB α β γ μ d₀ + √(alleeDiscriminant α β γ μ d₀)) /
        (2 * alleeQuadA α γ μ d₀) := by
  rw [coexistenceCoordUpper_def, alleeQuadA_def, alleeQuadB_def]
  ring

/-- Adult equilibrium coordinate $y^*(x) = \frac{\alpha x}{\mu (1 + x)}$ determined by the second
fixed-point equation $y = \frac{\alpha x}{1 + x} + (1 - \mu) y$. -/
noncomputable def adultEquilibriumOfLarvae (α μ x : ℝ) : ℝ :=
  α * x / (μ * (1 + x))

/-- Function-level defining formula for `Papers.arxiv_2407_01969.adultEquilibriumOfLarvae`. -/
theorem adultEquilibriumOfLarvae_def (α μ : ℝ) :
    adultEquilibriumOfLarvae α μ = fun x ↦ α * x / (μ * (1 + x)) := rfl

@[simp, grind =] theorem adultEquilibriumOfLarvae_apply (α μ x : ℝ) :
    adultEquilibriumOfLarvae α μ x = α * x / (μ * (1 + x)) := rfl

/-- Nonnegativity of `adultEquilibriumOfLarvae α μ x` for `0 ≤ α`, `0 ≤ μ`, and `0 ≤ x`. -/
theorem adultEquilibriumOfLarvae_nonneg {α μ x : ℝ} (hα : 0 ≤ α) (hμ₀ : 0 ≤ μ) (hx : 0 ≤ x) :
    0 ≤ adultEquilibriumOfLarvae α μ x := by
  rw [adultEquilibriumOfLarvae_apply]
  exact div_nonneg (mul_nonneg hα hx) (mul_nonneg hμ₀ (by linarith))

/-- Strict positivity of `adultEquilibriumOfLarvae α μ x` for `0 < α`, `0 < μ`, and `0 < x`. -/
theorem adultEquilibriumOfLarvae_pos {α μ x : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ) (hx : 0 < x) :
    0 < adultEquilibriumOfLarvae α μ x := by
  rw [adultEquilibriumOfLarvae_apply]
  exact div_pos (mul_pos hα hx) (mul_pos hμ₀ (by linarith))

/-- `adultEquilibriumOfLarvae α μ` is strictly increasing on `[0, ∞)` when `0 < α` and `0 < μ`. -/
theorem strictMonoOn_adultEquilibriumOfLarvae {α μ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ) :
    StrictMonoOn (adultEquilibriumOfLarvae α μ) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : 0 ≤ x₁ := hx₁
  have hx₂' : 0 ≤ x₂ := hx₂
  have h1 : 0 < μ * (1 + x₁) := mul_pos hμ₀ (by linarith)
  have h2 : 0 < μ * (1 + x₂) := mul_pos hμ₀ (by linarith)
  have hdiff : adultEquilibriumOfLarvae α μ x₂ - adultEquilibriumOfLarvae α μ x₁ =
      α * (x₂ - x₁) / (μ * (1 + x₁) * (1 + x₂)) := by
    rw [adultEquilibriumOfLarvae_apply, adultEquilibriumOfLarvae_apply]
    have hμ_ne : μ ≠ 0 := hμ₀.ne'
    have hx₁_ne : 1 + x₁ ≠ 0 := by linarith
    have hx₂_ne : 1 + x₂ ≠ 0 := by linarith
    field_simp [hμ_ne, hx₁_ne, hx₂_ne]
    ring
  have hpos : 0 < adultEquilibriumOfLarvae α μ x₂ - adultEquilibriumOfLarvae α μ x₁ := by
    rw [hdiff]
    exact div_pos (mul_pos hα (sub_pos.mpr hlt)) (mul_pos h1 (by linarith))
  linarith

/-- Tangent positive equilibrium point $(x_1^*, y_1^*) \in \mathbb{R} \times \mathbb{R}$ at
$\beta = \nu$. -/
noncomputable def coexistencePtTan (α γ μ d₀ : ℝ) : ℝ × ℝ :=
  (coexistenceCoordTan α γ μ d₀, adultEquilibriumOfLarvae α μ (coexistenceCoordTan α γ μ d₀))

/-- Explicit pair formula for `Papers.arxiv_2407_01969.coexistencePtTan`. -/
theorem coexistencePtTan_def (α γ μ d₀ : ℝ) :
    coexistencePtTan α γ μ d₀ =
      (coexistenceCoordTan α γ μ d₀,
        adultEquilibriumOfLarvae α μ (coexistenceCoordTan α γ μ d₀)) := rfl

@[simp, grind =] theorem coexistencePtTan_fst (α γ μ d₀ : ℝ) :
    (coexistencePtTan α γ μ d₀).1 = coexistenceCoordTan α γ μ d₀ := rfl

@[simp, grind =] theorem coexistencePtTan_snd (α γ μ d₀ : ℝ) :
    (coexistencePtTan α γ μ d₀).2 =
      adultEquilibriumOfLarvae α μ (coexistenceCoordTan α γ μ d₀) := rfl

/-- Lower positive coexistence equilibrium point $(x_2^*, y_2^*) \in \mathbb{R} \times \mathbb{R}$
for $\beta \ge \nu$. -/
noncomputable def coexistencePtLower (α β γ μ d₀ : ℝ) : ℝ × ℝ :=
  (coexistenceCoordLower α β γ μ d₀,
    adultEquilibriumOfLarvae α μ (coexistenceCoordLower α β γ μ d₀))

/-- Explicit pair formula for `Papers.arxiv_2407_01969.coexistencePtLower`. -/
theorem coexistencePtLower_def (α β γ μ d₀ : ℝ) :
    coexistencePtLower α β γ μ d₀ =
      (coexistenceCoordLower α β γ μ d₀,
        adultEquilibriumOfLarvae α μ (coexistenceCoordLower α β γ μ d₀)) := rfl

@[simp, grind =] theorem coexistencePtLower_fst (α β γ μ d₀ : ℝ) :
    (coexistencePtLower α β γ μ d₀).1 = coexistenceCoordLower α β γ μ d₀ := rfl

@[simp, grind =] theorem coexistencePtLower_snd (α β γ μ d₀ : ℝ) :
    (coexistencePtLower α β γ μ d₀).2 =
      adultEquilibriumOfLarvae α μ (coexistenceCoordLower α β γ μ d₀) := rfl

/-- Upper positive coexistence equilibrium point $(x_3^*, y_3^*) \in \mathbb{R} \times \mathbb{R}$
for $\beta \ge \nu$. -/
noncomputable def coexistencePtUpper (α β γ μ d₀ : ℝ) : ℝ × ℝ :=
  (coexistenceCoordUpper α β γ μ d₀,
    adultEquilibriumOfLarvae α μ (coexistenceCoordUpper α β γ μ d₀))

/-- Explicit pair formula for `Papers.arxiv_2407_01969.coexistencePtUpper`. -/
theorem coexistencePtUpper_def (α β γ μ d₀ : ℝ) :
    coexistencePtUpper α β γ μ d₀ =
      (coexistenceCoordUpper α β γ μ d₀,
        adultEquilibriumOfLarvae α μ (coexistenceCoordUpper α β γ μ d₀)) := rfl

@[simp, grind =] theorem coexistencePtUpper_fst (α β γ μ d₀ : ℝ) :
    (coexistencePtUpper α β γ μ d₀).1 = coexistenceCoordUpper α β γ μ d₀ := rfl

@[simp, grind =] theorem coexistencePtUpper_snd (α β γ μ d₀ : ℝ) :
    (coexistencePtUpper α β γ μ d₀).2 =
      adultEquilibriumOfLarvae α μ (coexistenceCoordUpper α β γ μ d₀) := rfl

/-- Positivity of the tangent equilibrium coordinate $x_1^*$ under positive parameters. -/
theorem coexistenceCoordTan_pos {α γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    0 < coexistenceCoordTan α γ μ d₀ := by
  rw [coexistenceCoordTan_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square of `coexistenceCoordTan` in terms of `alleeQuadC / alleeQuadA`. -/
theorem sq_coexistenceCoordTan {α γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    (coexistenceCoordTan α γ μ d₀) ^ 2 = alleeQuadC α γ μ d₀ / alleeQuadA α γ μ d₀ := by
  rw [coexistenceCoordTan_def, Real.sq_sqrt (by positivity), alleeQuadA_def, alleeQuadC_def]
  have hμ_ne : μ ≠ 0 := hμ₀.ne'
  have hd₀_ne : d₀ ≠ 0 := hd₀.ne'
  have hαγ_ne : α + γ * μ ≠ 0 := (by positivity : 0 < α + γ * μ).ne'
  field_simp [hμ_ne, hd₀_ne, hαγ_ne]

/-- For $\beta \ge \nu$ under positive parameters, `alleeQuadEval` factors over its real roots
`coexistenceCoordLower` and `coexistenceCoordUpper`. -/
theorem alleeQuadEval_eq_mul_roots_of_ge {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) (x : ℝ) :
    alleeQuadEval α β γ μ d₀ x =
      alleeQuadA α γ μ d₀ * (x - coexistenceCoordLower α β γ μ d₀) *
        (x - coexistenceCoordUpper α β γ μ d₀) := by
  have hA_ne : alleeQuadA α γ μ d₀ ≠ 0 := (alleeQuadA_pos hα hγ hμ₀ hd₀).ne'
  have hD_nonneg : 0 ≤ alleeDiscriminant α β γ μ d₀ :=
    alleeDiscriminant_nonneg_of_ge hα hγ hμ₀ hd₀ hβ
  have hsqD : (√(alleeDiscriminant α β γ μ d₀)) ^ 2 =
      (alleeQuadB α β γ μ d₀) ^ 2 - 4 * alleeQuadA α γ μ d₀ * alleeQuadC α γ μ d₀ := by
    rw [Real.sq_sqrt hD_nonneg, alleeDiscriminant_eq_sub_four_mul]
  rw [alleeQuadEval_apply, coexistenceCoordLower_eq, coexistenceCoordUpper_eq]
  field_simp [hA_ne]
  linear_combination hsqD

/-- Sum of roots $x_2^* + x_3^* = -B / A$. -/
theorem coexistenceCoordLower_add_coexistenceCoordUpper (α β γ μ d₀ : ℝ) :
    coexistenceCoordLower α β γ μ d₀ + coexistenceCoordUpper α β γ μ d₀ =
      -alleeQuadB α β γ μ d₀ / alleeQuadA α γ μ d₀ := by
  rw [coexistenceCoordLower_eq, coexistenceCoordUpper_eq, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

/-- Vieta product identity $x_2^* \cdot x_3^* = C / A$ when $\beta \ge \nu$. -/
theorem coexistenceCoordLower_mul_coexistenceCoordUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀ =
      alleeQuadC α γ μ d₀ / alleeQuadA α γ μ d₀ := by
  have hA_ne : alleeQuadA α γ μ d₀ ≠ 0 := (alleeQuadA_pos hα hγ hμ₀ hd₀).ne'
  have hD_nonneg : 0 ≤ alleeDiscriminant α β γ μ d₀ :=
    alleeDiscriminant_nonneg_of_ge hα hγ hμ₀ hd₀ hβ
  have hsqD : (√(alleeDiscriminant α β γ μ d₀)) ^ 2 =
      (alleeQuadB α β γ μ d₀) ^ 2 - 4 * alleeQuadA α γ μ d₀ * alleeQuadC α γ μ d₀ := by
    rw [Real.sq_sqrt hD_nonneg, alleeDiscriminant_eq_sub_four_mul]
  rw [coexistenceCoordLower_eq, coexistenceCoordUpper_eq]
  field_simp [hA_ne]
  linear_combination -hsqD

/-- Weak inequality $x_2^* \le x_3^*$ under positive parameters. -/
theorem coexistenceCoordLower_le_coexistenceCoordUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    coexistenceCoordLower α β γ μ d₀ ≤ coexistenceCoordUpper α β γ μ d₀ := by
  rw [coexistenceCoordLower_eq, coexistenceCoordUpper_eq]
  have h2A : 0 < 2 * alleeQuadA α γ μ d₀ := mul_pos two_pos (alleeQuadA_pos hα hγ hμ₀ hd₀)
  have hsqrt : 0 ≤ √(alleeDiscriminant α β γ μ d₀) := Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) h2A.le

/-- Strict ordering $x_2^* < x_3^*$ above the critical birth rate ($\beta > \nu$). -/
theorem coexistenceCoordLower_lt_coexistenceCoordUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    coexistenceCoordLower α β γ μ d₀ < coexistenceCoordUpper α β γ μ d₀ := by
  rw [coexistenceCoordLower_eq, coexistenceCoordUpper_eq]
  have h2A : 0 < 2 * alleeQuadA α γ μ d₀ := mul_pos two_pos (alleeQuadA_pos hα hγ hμ₀ hd₀)
  have hsqrt : 0 < √(alleeDiscriminant α β γ μ d₀) :=
    Real.sqrt_pos.mpr (alleeDiscriminant_pos_of_gt hα hγ hμ₀ hd₀ hβ)
  exact div_lt_div_of_pos_right (by linarith) h2A

/-- Positivity of the lower coexistence coordinate $x_2^*$ whenever $\beta \ge \nu$. -/
theorem coexistenceCoordLower_pos {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    0 < coexistenceCoordLower α β γ μ d₀ := by
  have hA : 0 < alleeQuadA α γ μ d₀ := alleeQuadA_pos hα hγ hμ₀ hd₀
  have hC : 0 < alleeQuadC α γ μ d₀ := alleeQuadC_pos hα hγ hμ₀ hd₀
  have hB : alleeQuadB α β γ μ d₀ < 0 := alleeQuadB_neg_of_ge hα hγ hμ₀ hd₀ hβ
  have hsum : 0 < coexistenceCoordLower α β γ μ d₀ + coexistenceCoordUpper α β γ μ d₀ := by
    rw [coexistenceCoordLower_add_coexistenceCoordUpper]
    exact div_pos (neg_pos.mpr hB) hA
  have hprod : 0 < coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀ := by
    rw [coexistenceCoordLower_mul_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβ]
    exact div_pos hC hA
  have hle : coexistenceCoordLower α β γ μ d₀ ≤ coexistenceCoordUpper α β γ μ d₀ :=
    coexistenceCoordLower_le_coexistenceCoordUpper hα hγ hμ₀ hd₀
  by_contra! hnonpos
  rcases le_or_gt (coexistenceCoordUpper α β γ μ d₀) 0 with hup_nonpos | hup_pos
  · linarith
  · have hmul_nonpos :
        coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos hup_pos.le
    linarith

/-- Positivity of the upper coexistence coordinate $x_3^*$ whenever $\beta \ge \nu$. -/
theorem coexistenceCoordUpper_pos {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    0 < coexistenceCoordUpper α β γ μ d₀ :=
  (coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ).trans_le
    (coexistenceCoordLower_le_coexistenceCoordUpper hα hγ hμ₀ hd₀)

/-- At the tangent bifurcation $\beta = \nu$, `coexistenceCoordLower` equals
`coexistenceCoordTan`. -/
theorem coexistenceCoordLower_eq_tan_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    coexistenceCoordLower α β γ μ d₀ = coexistenceCoordTan α γ μ d₀ := by
  have hle : alleeThreshold α γ μ d₀ ≤ β := hβ.symm.le
  have hD0 : alleeDiscriminant α β γ μ d₀ = 0 :=
    alleeDiscriminant_eq_zero_of_eq hα hγ hμ₀ hd₀ hβ
  have heq_up : coexistenceCoordLower α β γ μ d₀ = coexistenceCoordUpper α β γ μ d₀ := by
    rw [coexistenceCoordLower_eq, coexistenceCoordUpper_eq, hD0, Real.sqrt_zero]
    ring
  have hsq : (coexistenceCoordLower α β γ μ d₀) ^ 2 = (coexistenceCoordTan α γ μ d₀) ^ 2 := by
    calc
      (coexistenceCoordLower α β γ μ d₀) ^ 2
          = coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀ := by
            rw [← heq_up]; ring
      _ = alleeQuadC α γ μ d₀ / alleeQuadA α γ μ d₀ :=
          coexistenceCoordLower_mul_coexistenceCoordUpper hα hγ hμ₀ hd₀ hle
      _ = (coexistenceCoordTan α γ μ d₀) ^ 2 := (sq_coexistenceCoordTan hα hγ hμ₀ hd₀).symm
  have hpos_low : 0 < coexistenceCoordLower α β γ μ d₀ :=
    coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hle
  have hpos_tan : 0 < coexistenceCoordTan α γ μ d₀ :=
    coexistenceCoordTan_pos hα hγ hμ₀ hd₀
  nlinarith

/-- At the tangent bifurcation $\beta = \nu$, `coexistenceCoordUpper` equals
`coexistenceCoordTan`. -/
theorem coexistenceCoordUpper_eq_tan_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    coexistenceCoordUpper α β γ μ d₀ = coexistenceCoordTan α γ μ d₀ := by
  have hD0 : alleeDiscriminant α β γ μ d₀ = 0 :=
    alleeDiscriminant_eq_zero_of_eq hα hγ hμ₀ hd₀ hβ
  have heq : coexistenceCoordUpper α β γ μ d₀ = coexistenceCoordLower α β γ μ d₀ := by
    rw [coexistenceCoordLower_eq, coexistenceCoordUpper_eq, hD0, Real.sqrt_zero]
    ring
  exact heq.trans (coexistenceCoordLower_eq_tan_of_eq hα hγ hμ₀ hd₀ hβ)

/-- Double-root factorization $A (x - x_1^*)^2$ of `alleeQuadEval` at $\beta = \nu$. -/
theorem alleeQuadEval_eq_mul_sq_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) (x : ℝ) :
    alleeQuadEval α β γ μ d₀ x =
      alleeQuadA α γ μ d₀ * (x - coexistenceCoordTan α γ μ d₀) ^ 2 := by
  rw [alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβ.symm.le,
    coexistenceCoordLower_eq_tan_of_eq hα hγ hμ₀ hd₀ hβ,
    coexistenceCoordUpper_eq_tan_of_eq hα hγ hμ₀ hd₀ hβ]
  ring

/-- Along the adult nullcline $y = \frac{\alpha x}{\mu(1 + x)}$ with $\mu > 0$, the second
coordinate of `mosquitoAlleeMap` is stationary. -/
theorem mosquitoAlleeMap_adultEquilibriumOfLarvae_snd {α β γ μ d₀ : ℝ} (hμ₀ : 0 < μ) (x : ℝ) :
    (mosquitoAlleeMap α β γ μ d₀ (x, adultEquilibriumOfLarvae α μ x)).2 =
      adultEquilibriumOfLarvae α μ x := by
  rw [mosquitoAlleeMap_snd, adultEquilibriumOfLarvae_apply]
  rcases eq_or_ne (1 + x) 0 with h1x | h1x
  · simp [h1x]
  · have hμ_ne : μ ≠ 0 := hμ₀.ne'
    field_simp [hμ_ne, h1x]
    ring

private lemma mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub_of_pos {α β γ μ d₀ x : ℝ}
    (hμ₀ : 0 < μ) (hx : 0 ≤ x) (hγy : 0 < γ + adultEquilibriumOfLarvae α μ x) :
    (mosquitoAlleeMap α β γ μ d₀ (x, adultEquilibriumOfLarvae α μ x)).1 - x =
      -x * alleeQuadEval α β γ μ d₀ x / (μ * (1 + x) * (γ * μ + (α + γ * μ) * x)) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hμ1x_pos : 0 < μ * (1 + x) := mul_pos hμ₀ h1x_pos
  have hμ_ne : μ ≠ 0 := hμ₀.ne'
  have h1x_ne : 1 + x ≠ 0 := h1x_pos.ne'
  have hγy_ne : γ + adultEquilibriumOfLarvae α μ x ≠ 0 := hγy.ne'
  set D := γ * μ + (α + γ * μ) * x
  have hdenom_eq : μ * (1 + x) * (γ + adultEquilibriumOfLarvae α μ x) = D := by
    rw [adultEquilibriumOfLarvae_apply]
    field_simp [hμ_ne, h1x_ne]
    ring
  have hdenom_pos : 0 < D := by
    rw [← hdenom_eq]
    exact mul_pos hμ1x_pos hγy
  have hdenom_ne : D ≠ 0 := hdenom_pos.ne'
  have hβy : β * (adultEquilibriumOfLarvae α μ x) ^ 2 /
      (γ + adultEquilibriumOfLarvae α μ x) =
      α ^ 2 * β * x ^ 2 / (μ * (1 + x) * D) := by
    rw [← hdenom_eq, adultEquilibriumOfLarvae_apply]
    rw [adultEquilibriumOfLarvae_apply] at hγy_ne
    field_simp [hμ_ne, h1x_ne, hγy_ne]
  rw [mosquitoAlleeMap_fst, hβy, alleeQuadEval_apply, alleeQuadA_def, alleeQuadB_def,
    alleeQuadC_def]
  field_simp [hμ_ne, h1x_ne, hdenom_ne]
  simp only [D]
  ring

/-- Nullcline displacement identity along $(x, \mathrm{adultEquilibriumOfLarvae}\;\alpha\;\mu\;x)$
for $x \ge 0$, $\alpha \ge 0$, $\gamma > 0$, and $\mu > 0$:
$(W_0(x, y^*(x)))_1 - x = \frac{-x \, (A x^2 + B x + C)}{\mu (1 + x) (\gamma \mu + (\alpha +
\gamma \mu) x)}$. -/
theorem mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub {α β γ μ d₀ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hμ₀ : 0 < μ) {x : ℝ} (hx : 0 ≤ x) :
    (mosquitoAlleeMap α β γ μ d₀ (x, adultEquilibriumOfLarvae α μ x)).1 - x =
      -x * alleeQuadEval α β γ μ d₀ x / (μ * (1 + x) * (γ * μ + (α + γ * μ) * x)) :=
  mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub_of_pos hμ₀ hx
    (add_pos_of_pos_of_nonneg hγ (adultEquilibriumOfLarvae_nonneg hα hμ₀.le hx))

/-- Exact fixed-point characterization of `mosquitoAlleeMap` on `nonnegQuadrant`: for $\gamma > 0$
and $\mu > 0$, a point $z \in \mathbb{R}_+^2$ is fixed by $W_0$ if and only if either $z = (0, 0)$
or $z.1 > 0$, $z.2 = \frac{\alpha z.1}{\mu (1 + z.1)}$, and `alleeQuadEval α β γ μ d₀ z.1 = 0`. -/
theorem isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff {α β γ μ d₀ : ℝ}
    (hγ : 0 < γ) (hμ₀ : 0 < μ) {z : ℝ × ℝ} (hz : z ∈ nonnegQuadrant) :
    Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z ↔
      z = (0, 0) ∨
        (0 < z.1 ∧ z.2 = adultEquilibriumOfLarvae α μ z.1 ∧
          alleeQuadEval α β γ μ d₀ z.1 = 0) := by
  rcases z with ⟨x, y⟩
  rcases mem_nonnegQuadrant_iff.mp hz with ⟨hx, hy⟩
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_ne : 1 + x ≠ 0 := h1x_pos.ne'
  have hμ_ne : μ ≠ 0 := hμ₀.ne'
  constructor
  · intro hfix
    rcases Prod.ext_iff.mp hfix with ⟨hfst, hsnd⟩
    dsimp only at hfst hsnd
    have hy_eq : y = adultEquilibriumOfLarvae α μ x := by
      rw [mosquitoAlleeMap_snd] at hsnd
      have hμy : μ * y = α * x / (1 + x) := by linarith
      rw [adultEquilibriumOfLarvae_apply]
      field_simp [hμ_ne, h1x_ne] at hμy ⊢
      linarith
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · left
      rw [hy_eq, adultEquilibriumOfLarvae_apply]
      simp
    · right
      refine ⟨hx_pos, hy_eq, ?_⟩
      have hγy : 0 < γ + adultEquilibriumOfLarvae α μ x := by
        rw [← hy_eq]
        linarith
      have hdisp := mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub_of_pos
        (β := β) (d₀ := d₀) hμ₀ hx hγy
      rw [← hy_eq, hfst, sub_self] at hdisp
      have hdenom_eq : μ * (1 + x) * (γ + adultEquilibriumOfLarvae α μ x) =
          γ * μ + (α + γ * μ) * x := by
        rw [adultEquilibriumOfLarvae_apply]
        field_simp [hμ_ne, h1x_ne]
        ring
      have hdenom_pos : 0 < μ * (1 + x) * (γ * μ + (α + γ * μ) * x) :=
        mul_pos (mul_pos hμ₀ h1x_pos) (by rw [← hdenom_eq]; exact mul_pos (mul_pos hμ₀ h1x_pos) hγy)
      have hnum : -x * alleeQuadEval α β γ μ d₀ x = 0 := by
        have hdiv := hdisp.symm
        exact (div_eq_zero_iff.mp hdiv).resolve_right hdenom_pos.ne'
      rcases mul_eq_zero.mp hnum with hnegx | hquad
      · linarith
      · exact hquad
  · rintro (heq | ⟨hx_pos, hy_eq, hquad⟩)
    · rw [heq]
      exact isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀
    · dsimp only at hx_pos hy_eq hquad
      have hγy : 0 < γ + adultEquilibriumOfLarvae α μ x := by
        rw [← hy_eq]
        linarith
      have hdisp := mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub_of_pos
        (β := β) (d₀ := d₀) hμ₀ hx hγy
      rw [hquad, mul_zero, zero_div] at hdisp
      have hsnd := mosquitoAlleeMap_adultEquilibriumOfLarvae_snd
        (α := α) (β := β) (γ := γ) (d₀ := d₀) hμ₀ x
      rw [Function.IsFixedPt, hy_eq]
      exact Prod.ext (sub_eq_zero.mp hdisp) hsnd

/-- `coexistencePtTan` belongs to `nonnegQuadrant` under positive parameters. -/
theorem coexistencePtTan_mem_nonnegQuadrant {α γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    coexistencePtTan α γ μ d₀ ∈ nonnegQuadrant := by
  have hx := (coexistenceCoordTan_pos hα hγ hμ₀ hd₀).le
  exact ⟨hx, adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hx⟩

/-- At $\beta = \nu$, `coexistencePtTan` is a fixed point of `mosquitoAlleeMap`. -/
theorem isFixedPt_mosquitoAlleeMap_coexistencePtTan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀) := by
  rw [isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀
    (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀)]
  right
  refine ⟨coexistenceCoordTan_pos hα hγ hμ₀ hd₀, rfl, ?_⟩
  rw [coexistencePtTan_fst, alleeQuadEval_eq_mul_sq_of_eq hα hγ hμ₀ hd₀ hβ]
  simp

/-- For $\beta \ge \nu$, `coexistencePtLower` belongs to `nonnegQuadrant`. -/
theorem coexistencePtLower_mem_nonnegQuadrant {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    coexistencePtLower α β γ μ d₀ ∈ nonnegQuadrant := by
  have hx := (coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ).le
  exact ⟨hx, adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hx⟩

/-- For $\beta \ge \nu$, `coexistencePtLower` is a fixed point of `mosquitoAlleeMap`. -/
theorem isFixedPt_mosquitoAlleeMap_coexistencePtLower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) := by
  rw [isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀
    (coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ)]
  right
  refine ⟨coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ, rfl, ?_⟩
  rw [coexistencePtLower_fst, alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβ]
  simp

/-- For $\beta \ge \nu$, `coexistencePtUpper` belongs to `nonnegQuadrant`. -/
theorem coexistencePtUpper_mem_nonnegQuadrant {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    coexistencePtUpper α β γ μ d₀ ∈ nonnegQuadrant := by
  have hx := (coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβ).le
  exact ⟨hx, adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hx⟩

/-- For $\beta \ge \nu$, `coexistencePtUpper` is a fixed point of `mosquitoAlleeMap`. -/
theorem isFixedPt_mosquitoAlleeMap_coexistencePtUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀) := by
  rw [isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀
    (coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ)]
  right
  refine ⟨coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβ, rfl, ?_⟩
  rw [coexistencePtUpper_fst, alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβ]
  simp

end FixedPointQuadratic

/-! ### 3. Absorbing Box and Punctured Invariant Subrectangles -/

section AbsorbingAndInvariantRegions

/-- Horizontal upper endpoint $\omega_1 = \frac{\alpha^2 \beta}{\mu d_0 (\alpha + \gamma \mu)}$ of
the absorbing rectangle $\Omega$. -/
noncomputable def absorbingUpperX (α β γ μ d₀ : ℝ) : ℝ :=
  α ^ 2 * β / (μ * d₀ * (α + γ * μ))

/-- Explicit formula for `Papers.arxiv_2407_01969.absorbingUpperX`. -/
theorem absorbingUpperX_def (α β γ μ d₀ : ℝ) :
    absorbingUpperX α β γ μ d₀ = α ^ 2 * β / (μ * d₀ * (α + γ * μ)) := rfl

/-- Vertical upper endpoint $\omega_2 = \frac{\alpha}{\mu}$ of the absorbing rectangle $\Omega$. -/
noncomputable def absorbingUpperY (α μ : ℝ) : ℝ :=
  α / μ

/-- Explicit formula for `Papers.arxiv_2407_01969.absorbingUpperY`. -/
theorem absorbingUpperY_def (α μ : ℝ) : absorbingUpperY α μ = α / μ := rfl

/-- Positivity of $\omega_1 = \mathrm{absorbingUpperX}\;\alpha\;\beta\;\gamma\;\mu\;d_0$ under
positive parameters. -/
theorem absorbingUpperX_pos {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    0 < absorbingUpperX α β γ μ d₀ := by
  rw [absorbingUpperX_def]
  positivity

/-- Positivity of $\omega_2 = \mathrm{absorbingUpperY}\;\alpha\;\mu$ when $\alpha > 0$ and
$\mu > 0$. -/
theorem absorbingUpperY_pos {α μ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ) :
    0 < absorbingUpperY α μ := by
  rw [absorbingUpperY_def]
  positivity

/-- Exact saturation identity $\frac{\beta \omega_2^2}{\gamma + \omega_2} = d_0 \omega_1$ linking
the vertical and horizontal absorbing bounds. -/
theorem beta_mul_absorbingUpperY_sq_div_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    β * (absorbingUpperY α μ) ^ 2 / (γ + absorbingUpperY α μ) =
      d₀ * absorbingUpperX α β γ μ d₀ := by
  rw [absorbingUpperX_def, absorbingUpperY_def]
  have hμ_ne : μ ≠ 0 := hμ₀.ne'
  have hd₀_ne : d₀ ≠ 0 := hd₀.ne'
  have hαγ_ne : α + γ * μ ≠ 0 := (by positivity : 0 < α + γ * μ).ne'
  have hγω_ne : γ + α / μ ≠ 0 := (by positivity : 0 < γ + α / μ).ne'
  field_simp [hμ_ne, hd₀_ne, hαγ_ne, hγω_ne]
  ring

/-- The compact absorbing rectangle $\Omega = [0, \omega_1] \times [0, \omega_2]$ in
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def absorbingBox (α β γ μ d₀ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 (absorbingUpperX α β γ μ d₀) ×ˢ Set.Icc 0 (absorbingUpperY α μ)

/-- Explicit product-interval formula for `Papers.arxiv_2407_01969.absorbingBox`. -/
theorem absorbingBox_def (α β γ μ d₀ : ℝ) :
    absorbingBox α β γ μ d₀ =
      Set.Icc 0 (absorbingUpperX α β γ μ d₀) ×ˢ Set.Icc 0 (absorbingUpperY α μ) := rfl

@[simp, grind =] theorem mem_absorbingBox_iff {α β γ μ d₀ : ℝ} {z : ℝ × ℝ} :
    z ∈ absorbingBox α β γ μ d₀ ↔
      (0 ≤ z.1 ∧ z.1 ≤ absorbingUpperX α β γ μ d₀) ∧
        (0 ≤ z.2 ∧ z.2 ≤ absorbingUpperY α μ) := Iff.rfl

/-- Every point of `absorbingBox` lies in `nonnegQuadrant`. -/
theorem absorbingBox_subset_nonnegQuadrant (α β γ μ d₀ : ℝ) :
    absorbingBox α β γ μ d₀ ⊆ nonnegQuadrant :=
  fun _ hz ↦ ⟨hz.1.1, hz.2.1⟩

/-- `absorbingBox` is a compact subset of `ℝ × ℝ`. -/
theorem isCompact_absorbingBox (α β γ μ d₀ : ℝ) : IsCompact (absorbingBox α β γ μ d₀) := by
  rw [absorbingBox_def]
  exact isCompact_Icc.prod isCompact_Icc

/-- Under positive parameters, `(0, 0)` belongs to `absorbingBox`. -/
theorem zero_mem_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    ((0 : ℝ), (0 : ℝ)) ∈ absorbingBox α β γ μ d₀ := by
  rw [mem_absorbingBox_iff]
  exact ⟨⟨le_rfl, (absorbingUpperX_pos hα hβ hγ hμ₀ hd₀).le⟩,
    ⟨le_rfl, (absorbingUpperY_pos hα hμ₀).le⟩⟩

/-- Predicate stating that `A : Set (ℝ × ℝ)` is an absorbing set for `mosquitoAlleeMap` relative to
the biological state space `nonnegQuadrant`: `A` is forward invariant under `W_0` and every orbit
starting in `nonnegQuadrant` eventually enters and remains in `A`. -/
def IsMosquitoAbsorbingSet (α β γ μ d₀ : ℝ) (A : Set (ℝ × ℝ)) : Prop :=
  IsAbsorbingSetOn (mosquitoAlleeMap α β γ μ d₀) nonnegQuadrant A

/-- Explicit definition of `Papers.arxiv_2407_01969.IsMosquitoAbsorbingSet` via
`Dynamics.IsAbsorbingSetOn`. -/
theorem isMosquitoAbsorbingSet_def (α β γ μ d₀ : ℝ) (A : Set (ℝ × ℝ)) :
    IsMosquitoAbsorbingSet α β γ μ d₀ A =
      IsAbsorbingSetOn (mosquitoAlleeMap α β γ μ d₀) nonnegQuadrant A := rfl

@[simp, grind =] theorem isMosquitoAbsorbingSet_iff {α β γ μ d₀ : ℝ} {A : Set (ℝ × ℝ)} :
    IsMosquitoAbsorbingSet α β γ μ d₀ A ↔
      Set.MapsTo (mosquitoAlleeMap α β γ μ d₀) A A ∧
        ∀ z₀ ∈ nonnegQuadrant, ∃ k₀ : ℕ, ∀ k ≥ k₀,
          (mosquitoAlleeMap α β γ μ d₀)^[k] z₀ ∈ A :=
  isAbsorbingSetOn_iff

/-- Lower punctured subrectangle
$\Omega_1(x^*, y^*) = \{(x, y) \in \Omega \mid 0 \le x \le x^* \wedge 0 \le y \le y^*\}
\setminus \{(x^*, y^*)\}$ below a positive equilibrium $z^* = (x^*, y^*)$. -/
noncomputable def lowerInvariantRegion (α β γ μ d₀ : ℝ) (zStar : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ absorbingBox α β γ μ d₀ | 0 ≤ z.1 ∧ z.1 ≤ zStar.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ zStar.2} \ {zStar}

/-- Explicit set-builder formula for `Papers.arxiv_2407_01969.lowerInvariantRegion`. -/
theorem lowerInvariantRegion_def (α β γ μ d₀ : ℝ) (zStar : ℝ × ℝ) :
    lowerInvariantRegion α β γ μ d₀ zStar =
      {z ∈ absorbingBox α β γ μ d₀ |
        0 ≤ z.1 ∧ z.1 ≤ zStar.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ zStar.2} \ {zStar} := rfl

@[simp, grind =] theorem mem_lowerInvariantRegion_iff {α β γ μ d₀ : ℝ} {zStar z : ℝ × ℝ} :
    z ∈ lowerInvariantRegion α β γ μ d₀ zStar ↔
      (z ∈ absorbingBox α β γ μ d₀ ∧ 0 ≤ z.1 ∧ z.1 ≤ zStar.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ zStar.2) ∧
        z ≠ zStar := Iff.rfl

/-- `lowerInvariantRegion` is contained in `absorbingBox`. -/
theorem lowerInvariantRegion_subset_absorbingBox (α β γ μ d₀ : ℝ) (zStar : ℝ × ℝ) :
    lowerInvariantRegion α β γ μ d₀ zStar ⊆ absorbingBox α β γ μ d₀ :=
  fun _ hz ↦ hz.1.1

/-- Whenever `zStar ∈ absorbingBox α β γ μ d₀`, `lowerInvariantRegion` simplifies to the punctured
product rectangle `(Set.Icc 0 zStar.1 ×ˢ Set.Icc 0 zStar.2) \ {zStar}`. -/
theorem lowerInvariantRegion_eq_of_mem {α β γ μ d₀ : ℝ} {zStar : ℝ × ℝ}
    (hzStar : zStar ∈ absorbingBox α β γ μ d₀) :
    lowerInvariantRegion α β γ μ d₀ zStar =
      (Set.Icc 0 zStar.1 ×ˢ Set.Icc 0 zStar.2) \ {zStar} := by
  rcases mem_absorbingBox_iff.mp hzStar with ⟨⟨_, hx_up⟩, ⟨_, hy_up⟩⟩
  ext z
  simp only [mem_lowerInvariantRegion_iff, mem_absorbingBox_iff, Set.mem_sdiff, Set.mem_prod,
    Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hx0, hxz, hy0, hyz⟩, hne⟩
    exact ⟨⟨⟨hx0, hxz⟩, ⟨hy0, hyz⟩⟩, hne⟩
  · rintro ⟨⟨⟨hx0, hxz⟩, ⟨hy0, hyz⟩⟩, hne⟩
    exact ⟨⟨⟨⟨hx0, hxz.trans hx_up⟩, ⟨hy0, hyz.trans hy_up⟩⟩, hx0, hxz, hy0, hyz⟩, hne⟩

/-- Upper punctured subrectangle
$\Omega_2(x^*, y^*) = \{(x, y) \in \Omega \mid x^* \le x \le \omega_1 \wedge y^* \le y \le
\omega_2\} \setminus \{(x^*, y^*)\}$ above a positive equilibrium $z^* = (x^*, y^*)$. -/
noncomputable def upperInvariantRegion (α β γ μ d₀ : ℝ) (zStar : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ absorbingBox α β γ μ d₀ |
    zStar.1 ≤ z.1 ∧ z.1 ≤ absorbingUpperX α β γ μ d₀ ∧
      zStar.2 ≤ z.2 ∧ z.2 ≤ absorbingUpperY α μ} \ {zStar}

/-- Explicit set-builder formula for `Papers.arxiv_2407_01969.upperInvariantRegion`. -/
theorem upperInvariantRegion_def (α β γ μ d₀ : ℝ) (zStar : ℝ × ℝ) :
    upperInvariantRegion α β γ μ d₀ zStar =
      {z ∈ absorbingBox α β γ μ d₀ |
        zStar.1 ≤ z.1 ∧ z.1 ≤ absorbingUpperX α β γ μ d₀ ∧
          zStar.2 ≤ z.2 ∧ z.2 ≤ absorbingUpperY α μ} \ {zStar} := rfl

@[simp, grind =] theorem mem_upperInvariantRegion_iff {α β γ μ d₀ : ℝ} {zStar z : ℝ × ℝ} :
    z ∈ upperInvariantRegion α β γ μ d₀ zStar ↔
      (z ∈ absorbingBox α β γ μ d₀ ∧ zStar.1 ≤ z.1 ∧ z.1 ≤ absorbingUpperX α β γ μ d₀ ∧
        zStar.2 ≤ z.2 ∧ z.2 ≤ absorbingUpperY α μ) ∧ z ≠ zStar := Iff.rfl

/-- `upperInvariantRegion` is contained in `absorbingBox`. -/
theorem upperInvariantRegion_subset_absorbingBox (α β γ μ d₀ : ℝ) (zStar : ℝ × ℝ) :
    upperInvariantRegion α β γ μ d₀ zStar ⊆ absorbingBox α β γ μ d₀ :=
  fun _ hz ↦ hz.1.1

/-- Whenever `zStar ∈ absorbingBox α β γ μ d₀`, `upperInvariantRegion` simplifies to the punctured
product rectangle
`(Set.Icc zStar.1 (absorbingUpperX α β γ μ d₀) ×ˢ Set.Icc zStar.2 (absorbingUpperY α μ)) \
{zStar}`. -/
theorem upperInvariantRegion_eq_of_mem {α β γ μ d₀ : ℝ} {zStar : ℝ × ℝ}
    (hzStar : zStar ∈ absorbingBox α β γ μ d₀) :
    upperInvariantRegion α β γ μ d₀ zStar =
      (Set.Icc zStar.1 (absorbingUpperX α β γ μ d₀) ×ˢ
        Set.Icc zStar.2 (absorbingUpperY α μ)) \ {zStar} := by
  rcases mem_absorbingBox_iff.mp hzStar with ⟨⟨hx_low, _⟩, ⟨hy_low, _⟩⟩
  ext z
  simp only [mem_upperInvariantRegion_iff, mem_absorbingBox_iff, Set.mem_sdiff, Set.mem_prod,
    Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hxz, hx_up, hyz, hy_up⟩, hne⟩
    exact ⟨⟨⟨hxz, hx_up⟩, ⟨hyz, hy_up⟩⟩, hne⟩
  · rintro ⟨⟨⟨hxz, hx_up⟩, ⟨hyz, hy_up⟩⟩, hne⟩
    exact ⟨⟨⟨⟨hx_low.trans hxz, hx_up⟩, ⟨hy_low.trans hyz, hy_up⟩⟩, hxz, hx_up, hyz, hy_up⟩, hne⟩

/-- Every nonzero fixed point `zStar ∈ nonnegQuadrant` of `mosquitoAlleeMap` under
$\alpha, \gamma, \mu, d_0 > 0$ lies strictly inside the open box
$(0, \omega_1) \times (0, \omega_2)$. -/
theorem strictBounds_of_isFixedPt_mosquitoAlleeMap_ne_zero {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    {zStar : ℝ × ℝ} (hz : zStar ∈ nonnegQuadrant) (hne : zStar ≠ (0, 0))
    (hfix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar) :
    0 < zStar.1 ∧ zStar.1 < absorbingUpperX α β γ μ d₀ ∧
      0 < zStar.2 ∧ zStar.2 < absorbingUpperY α μ := by
  have hiff := (isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ hz).mp hfix
  rcases hiff with rfl | ⟨hx_pos, hy_eq, hquad⟩
  · exact absurd rfl hne
  · have hy_pos : 0 < zStar.2 := by
      rw [hy_eq]
      exact adultEquilibriumOfLarvae_pos hα hμ₀ hx_pos
    have hy_lt : zStar.2 < absorbingUpperY α μ := by
      rw [hy_eq, adultEquilibriumOfLarvae_apply, absorbingUpperY_def]
      have hμ_ne : μ ≠ 0 := hμ₀.ne'
      have h1x_pos : 0 < 1 + zStar.1 := by linarith
      have h1x_ne : 1 + zStar.1 ≠ 0 := h1x_pos.ne'
      have hdiff : α / μ - α * zStar.1 / (μ * (1 + zStar.1)) = α / (μ * (1 + zStar.1)) := by
        field_simp [hμ_ne, h1x_ne]
        ring
      have hdiff_pos : 0 < α / (μ * (1 + zStar.1)) := div_pos hα (mul_pos hμ₀ h1x_pos)
      linarith
    have hx_lt : zStar.1 < absorbingUpperX α β γ μ d₀ := by
      have hdenom_pos : 0 < μ * d₀ * (α + γ * μ) := by positivity
      have hP_pos : 0 < μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) := by positivity
      have hC_pos : 0 < alleeQuadC α γ μ d₀ := alleeQuadC_pos hα hγ hμ₀ hd₀
      rw [alleeQuadEval_apply, alleeQuadA_def, alleeQuadB_def] at hquad
      have hmul_pos : 0 < zStar.1 * (α ^ 2 * β - μ * d₀ * (α + γ * μ) * zStar.1) := by
        have hid : zStar.1 * (α ^ 2 * β - μ * d₀ * (α + γ * μ) * zStar.1) =
            μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) * zStar.1 + alleeQuadC α γ μ d₀ := by
          linarith
        rw [hid]
        positivity
      have hsub_pos : 0 < α ^ 2 * β - μ * d₀ * (α + γ * μ) * zStar.1 :=
        pos_of_mul_pos_right hmul_pos hx_pos.le
      rw [absorbingUpperX_def, lt_div_iff₀ hdenom_pos]
      linarith
    exact ⟨hx_pos, hx_lt, hy_pos, hy_lt⟩

/-- Every nonzero fixed point `zStar ∈ nonnegQuadrant` of `mosquitoAlleeMap` belongs to
`absorbingBox`. -/
theorem mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap_ne_zero {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    {zStar : ℝ × ℝ} (hz : zStar ∈ nonnegQuadrant) (hne : zStar ≠ (0, 0))
    (hfix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar) :
    zStar ∈ absorbingBox α β γ μ d₀ := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ :=
    strictBounds_of_isFixedPt_mosquitoAlleeMap_ne_zero hα hγ hμ₀ hd₀ hz hne hfix
  exact ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩

/-- Every fixed point `zStar ∈ nonnegQuadrant` of `mosquitoAlleeMap` (including `(0, 0)`) belongs
to `absorbingBox` under positive parameters $\alpha, \beta, \gamma, \mu, d_0 > 0$. -/
theorem mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    {zStar : ℝ × ℝ} (hz : zStar ∈ nonnegQuadrant)
    (hfix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar) :
    zStar ∈ absorbingBox α β γ μ d₀ := by
  rcases eq_or_ne zStar (0, 0) with rfl | hne
  · exact zero_mem_absorbingBox hα hβ hγ hμ₀ hd₀
  · exact mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap_ne_zero hα hγ hμ₀ hd₀ hz hne hfix

/-- At $\beta = \nu$, `coexistencePtTan` belongs to `absorbingBox`. -/
theorem coexistencePtTan_mem_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    coexistencePtTan α γ μ d₀ ∈ absorbingBox α β γ μ d₀ :=
  mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap_ne_zero hα hγ hμ₀ hd₀
    (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀)
    (fun h ↦ (coexistenceCoordTan_pos hα hγ hμ₀ hd₀).ne' (congrArg Prod.fst h))
    (isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβ)

/-- For $\beta \ge \nu$, `coexistencePtLower` belongs to `absorbingBox`. -/
theorem coexistencePtLower_mem_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    coexistencePtLower α β γ μ d₀ ∈ absorbingBox α β γ μ d₀ :=
  mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap_ne_zero hα hγ hμ₀ hd₀
    (coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ)
    (fun h ↦ (coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ).ne' (congrArg Prod.fst h))
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβ)

/-- For $\beta \ge \nu$, `coexistencePtUpper` belongs to `absorbingBox`. -/
theorem coexistencePtUpper_mem_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    coexistencePtUpper α β γ μ d₀ ∈ absorbingBox α β γ μ d₀ :=
  mem_absorbingBox_of_isFixedPt_mosquitoAlleeMap_ne_zero hα hγ hμ₀ hd₀
    (coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ)
    (fun h ↦ (coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβ).ne' (congrArg Prod.fst h))
    (isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβ)

/-- The upper-boundary nullcline point $(\omega_1, y^*(\omega_1))$ is never a fixed point of
`mosquitoAlleeMap` under positive parameters $\alpha, \beta, \gamma, \mu, d_0 > 0$. -/
theorem not_isFixedPt_mosquitoAlleeMap_absorbingUpperX {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    ¬ Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀)
      (absorbingUpperX α β γ μ d₀,
        adultEquilibriumOfLarvae α μ (absorbingUpperX α β γ μ d₀)) := by
  intro hfix
  have hω₁_pos : 0 < absorbingUpperX α β γ μ d₀ := absorbingUpperX_pos hα hβ hγ hμ₀ hd₀
  have hz_mem : (absorbingUpperX α β γ μ d₀,
      adultEquilibriumOfLarvae α μ (absorbingUpperX α β γ μ d₀)) ∈ nonnegQuadrant :=
    ⟨hω₁_pos.le, adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hω₁_pos.le⟩
  have hne : (absorbingUpperX α β γ μ d₀,
      adultEquilibriumOfLarvae α μ (absorbingUpperX α β γ μ d₀)) ≠ (0, 0) :=
    fun h ↦ hω₁_pos.ne' (congrArg Prod.fst h)
  have hbounds := strictBounds_of_isFixedPt_mosquitoAlleeMap_ne_zero hα hγ hμ₀ hd₀ hz_mem hne hfix
  exact lt_irrefl _ hbounds.2.1

end AbsorbingAndInvariantRegions

end Papers.arxiv_2407_01969
