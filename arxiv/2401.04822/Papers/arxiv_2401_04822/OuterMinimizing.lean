module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otis Chodosh, Ian Ruohoniemi, "On
   minimizers in the liquid drop model", arXiv:2401.04822, https://arxiv.org/abs/2401.04822.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.LiquidDrop.Variational
public import PaperLib.Geometry.SmoothBoundary.OuterMinimizing

/-!
# Newtonian Ball Potential and Conditional Strict Outer-Minimality of Liquid-Drop Minimizers

This module formalizes Sections 2 and 3 of Otis Chodosh and Ian Ruohoniemi,
*On minimizers in the liquid drop model* (`arXiv:2401.04822`):

1. **Piecewise Newtonian potential of balls and the Riesz–Talenti bound**:
   explicit interior, exterior, and unified piecewise formulas for the Newtonian potential
   `PaperLib.LiquidDrop.newtonianPotential` of open and closed three-dimensional Euclidean balls
   together with
   their exact Coulomb self-energy `16 * π ^ 2 / 15 * R ^ 5` and Gamow liquid-drop energy
   `4 * π * R ^ 2 + 16 * π ^ 2 / 15 * R ^ 5`, plus the equal-volume Riesz–Talenti upper bound
   `v_Ω(x) ≤ v_{B_R}(0) = 2 * π * R ^ 2`.
2. **Sharpness of the finite-excess hypothesis in outer-minimality**:
   counterexamples (under standard Lean axioms) demonstrating that the literal unrestricted
   outer-minimizing and
   strictly outer-minimizing quantifiers over all measurable supersets `Ω ⊆ Ω̂ ⊆ ℝ³` fail for every
   measurable set `Ω` with `0 < volume Ω < ⊤` — and in particular for every nonempty open ball
   `Metric.ball 0 R` (`R > 0`) and closed ball `Metric.closedBall 0 R` of volume at most `1` — via
   the ambient competitor `Ω̂ = Set.univ`, which has zero De Giorgi perimeter and infinite excess
   volume `volume (Set.univ \ Ω) = ⊤`.
3. **Conditional strict outer-minimality of liquid-drop minimizers**:
   whenever `0 ≤ V ≤ 1` and the three-dimensional Gamow ground-state energy equals the round-ball
   energy `liquidDropGroundState V = ballLiquidDropOfVolume V`, every volume-`V` minimizer `Ω` of
   `PaperLib.LiquidDrop.liquidDropEnergy` is strictly outer-minimizing
   (`TauCeti.PDE.IsStrictlyOuterMinimizing Ω`), proved in volume-parameterized, intrinsic
   `volume.real Ω`-parameterized, and radius-parameterized (`V = 4 / 3 * π * R ^ 3 ≤ 1`) forms via
   dilation competition and an elementary polynomial elimination free of derivatives and fractional
   powers.

## Main declarations

* `Papers.arxiv_2401_04822.newtonianPotential_ball_eq_ite`,
  `Papers.arxiv_2401_04822.newtonianPotential_closedBall_eq_ite`:
  unified piecewise formula for the Newtonian potential of `Metric.ball c R` and
  `Metric.closedBall c R` (`0 ≤ R`) on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2401_04822.newtonianPotential_and_coulombEnergyReal_ball`,
  `Papers.arxiv_2401_04822.newtonianPotential_and_coulombEnergyReal_closedBall`,
  `Papers.arxiv_2401_04822.newtonianPotential_and_coulombEnergyReal_ball_zero`,
  `Papers.arxiv_2401_04822.newtonianPotential_and_coulombEnergyReal_closedBall_zero`:
  combined interior Newtonian potential, exterior Newtonian potential, Coulomb self-energy, and
  total Gamow liquid-drop energy identities for general and origin-centered round balls in `ℝ³`.
* `Papers.arxiv_2401_04822.newtonianPotential_le_newtonianPotential_ball_zero`,
  `Papers.arxiv_2401_04822.newtonianPotential_le_newtonianPotential_closedBall_zero`:
  equal-volume Riesz–Talenti bound `v_Ω(x) ≤ v_{B_R}(0) = 2 * π * R ^ 2` for open and closed
  balls.
* `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_of_pos_volume`,
  `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_ball`,
  `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_closedBall_le_one`:
  counterexamples (under standard Lean axioms) refuting outer-minimality and strict outer-minimality
  without the
  finite-excess condition `volume (Ω̂ \ Ω) ≠ ⊤`.
* `Papers.arxiv_2401_04822.isStrictlyOuterMinimizing_of_isLiquidDropMinimizer`,
  `Papers.arxiv_2401_04822.isOuterMinimizing_of_isLiquidDropMinimizer`,
  `Papers.arxiv_2401_04822.isStrictlyOuterMinimizing_of_liquidDropEnergy_eq`,
  `Papers.arxiv_2401_04822.isStrictlyOuterMinimizing_of_isLiquidDropMinimizer_radius`:
  conditional strict outer-minimality and outer-minimality of liquid-drop minimizers of volume
  `V ≤ 1`.

## Source correspondence

* `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`:
  - Section `\label{sec:newt-pot}`, equation `\eqref{eq:Newtonian-potential}`
  - Lemma `\label{lemm:NewtonianBall}` (`newtonianPotential_ball_eq_ite`,
    `newtonianPotential_closedBall_eq_ite`, `newtonianPotential_and_coulombEnergyReal_ball`,
    `newtonianPotential_and_coulombEnergyReal_closedBall`,
    `newtonianPotential_and_coulombEnergyReal_ball_zero`,
    `newtonianPotential_and_coulombEnergyReal_closedBall_zero`)
  - Lemma `\label{lemm:riesz-Talenti}` (`newtonianPotential_le_newtonianPotential_ball_zero`,
    `newtonianPotential_le_newtonianPotential_closedBall_zero`)
  - Section `\label{sec:outer-min}`, Proposition `\label{prop:outer-min}`
    (`isStrictlyOuterMinimizing_of_isLiquidDropMinimizer`,
    `isOuterMinimizing_of_isLiquidDropMinimizer`,
    `isStrictlyOuterMinimizing_of_liquidDropEnergy_eq`,
    `isStrictlyOuterMinimizing_of_isLiquidDropMinimizer_radius`)

## Formalization notes

* **Missing finite-excess hypothesis `|Ω̂ \ Ω| < ∞` in the prose definitions of outer-minimizing
  and strictly outer-minimizing sets**
  (`Chodosh_Ruohoniemi_-_Liquid_Drop.tex`, Section 3
  `\label{sec:outer-min}`, line 357):
  Line 357 defines a measurable Caccioppoli set `Ω ⊆ ℝ³` to be outer-minimizing if every measurable
  `Ω̂ ⊇ Ω` satisfies `P(Ω) ≤ P(Ω̂)`, and strictly outer-minimizing if every measurable `Ω̂ ⊇ Ω` with
  `P(Ω̂) ≤ P(Ω)` satisfies `|Ω̂ \ Ω| = 0`, without restricting to finite-excess competitors
  `|Ω̂ \ Ω| < ∞` (whereas line 364 immediately writes `|Ω̂| = (4/3)π R^3 (1 + α^3)` for a real
  `α ≥ 0`, implicitly assuming `|Ω̂| < ∞`). Without `volume (Ω̂ \ Ω) ≠ ⊤`, taking `Ω̂ = Set.univ`
  gives `MeasurableSet Ω̂`, `Ω ⊆ Ω̂`, `P(Ω̂) = 0`, and `volume (Ω̂ \ Ω) = ⊤`, while the
  three-dimensional De Giorgi isoperimetric inequality forces `0 < P(Ω)` whenever
  `0 < volume Ω < ⊤`; thus no measurable set of positive finite volume (not even a nonempty ball of
  volume `≤ 1`) satisfies the literal unrestricted definitions. This is witnessed under standard
  Lean axioms by
  `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_of_pos_volume`,
  `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_ball`, and
  `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_closedBall_le_one`, and repaired
  canonically via
  the finite-excess condition `volume (F \ Ω) ≠ ⊤` built into `TauCeti.PDE.IsOuterMinimizing` and
  `TauCeti.PDE.IsStrictlyOuterMinimizing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04822

open InnerProductSpace MeasureTheory Metric PaperLib.LiquidDrop Set
open scoped ENNReal Pointwise

/-! ### 1. Newtonian Potential of Round Balls and the Riesz–Talenti Bound -/

/-- Unified piecewise formula for the Newtonian potential of an open ball `Metric.ball c R`
(`0 ≤ R`) in `ℝ³`: inside and on the boundary sphere `‖x - c‖ ≤ R` it equals
`(2 * π / 3) * (3 * R ^ 2 - ‖x - c‖ ^ 2)`, and strictly outside (`R < ‖x - c‖`, where `0 < ‖x - c‖`
holds automatically) it equals `4 * π * R ^ 3 / (3 * ‖x - c‖)`. -/
theorem newtonianPotential_ball_eq_ite (c x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    newtonianPotential (ball c R) x =
      if ‖x - c‖ ≤ R then (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x - c‖ ^ 2)
      else 4 * Real.pi * R ^ 3 / (3 * ‖x - c‖) := by
  split_ifs with hx
  · rw [newtonianPotential_ball_of_le hR hx]
    ring
  · have hgt : R < ‖x - c‖ := lt_of_not_ge hx
    have hpos : 0 < ‖x - c‖ := hR.trans_lt hgt
    rw [newtonianPotential_ball_of_ge hR hgt.le]
    field_simp [hpos.ne']

/-- Unified piecewise formula for the Newtonian potential of a closed ball `Metric.closedBall c R`
(`0 ≤ R`) in `ℝ³`. -/
theorem newtonianPotential_closedBall_eq_ite (c x : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) :
    newtonianPotential (closedBall c R) x =
      if ‖x - c‖ ≤ R then (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x - c‖ ^ 2)
      else 4 * Real.pi * R ^ 3 / (3 * ‖x - c‖) := by
  rw [newtonianPotential_congr_ae (closedBall_ae_eq_ball_fin_three c R),
    newtonianPotential_ball_eq_ite c x hR]

/-- Explicit interior Newtonian potential, exterior Newtonian potential, Coulomb self-energy, and
Gamow liquid-drop energy of an open ball `Metric.ball c R` (`0 ≤ R`) in `ℝ³`. -/
theorem newtonianPotential_and_coulombEnergyReal_ball (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) :
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x - c‖ ≤ R →
      newtonianPotential (ball c R) x =
        (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x - c‖ ^ 2)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x - c‖ → 0 < ‖x - c‖ →
      newtonianPotential (ball c R) x =
        4 * Real.pi * R ^ 3 / (3 * ‖x - c‖)) ∧
    coulombEnergyReal (ball c R) = 16 * Real.pi ^ 2 / 15 * R ^ 5 ∧
    liquidDropEnergyReal (ball c R) =
      4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  refine ⟨fun x hx ↦ ?_, fun x hx hpos ↦ ?_, coulombEnergyReal_ball c hR,
    liquidDropEnergyReal_ball c hR⟩
  · rw [newtonianPotential_ball_of_le hR hx]
    ring
  · rw [newtonianPotential_ball_of_ge hR hx]
    field_simp [hpos.ne']

/-- Explicit interior Newtonian potential, exterior Newtonian potential, Coulomb self-energy, and
Gamow liquid-drop energy of a closed ball `Metric.closedBall c R` (`0 ≤ R`) in `ℝ³`. -/
theorem newtonianPotential_and_coulombEnergyReal_closedBall (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) :
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x - c‖ ≤ R →
      newtonianPotential (closedBall c R) x =
        (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x - c‖ ^ 2)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x - c‖ → 0 < ‖x - c‖ →
      newtonianPotential (closedBall c R) x =
        4 * Real.pi * R ^ 3 / (3 * ‖x - c‖)) ∧
    coulombEnergyReal (closedBall c R) = 16 * Real.pi ^ 2 / 15 * R ^ 5 ∧
    liquidDropEnergyReal (closedBall c R) =
      4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  obtain ⟨hle, hge, _, _⟩ := newtonianPotential_and_coulombEnergyReal_ball c hR
  refine ⟨fun x hx ↦ ?_, fun x hx hpos ↦ ?_, coulombEnergyReal_closedBall c hR,
    liquidDropEnergyReal_closedBall c hR⟩
  · rw [newtonianPotential_congr_ae (closedBall_ae_eq_ball_fin_three c R)]
    exact hle x hx
  · rw [newtonianPotential_congr_ae (closedBall_ae_eq_ball_fin_three c R)]
    exact hge x hx hpos

/-- Origin-centered Newtonian potential (in unified piecewise, interior `‖x‖ ≤ R`, and exterior
`R ≤ ‖x‖`, `0 < ‖x‖` forms), Coulomb self-energy `16 * π ^ 2 / 15 * R ^ 5`, and Gamow liquid-drop
energy `4 * π * R ^ 2 + 16 * π ^ 2 / 15 * R ^ 5` of the open round ball `Metric.ball 0 R` (`0 ≤ R`)
in `ℝ³`. -/
theorem newtonianPotential_and_coulombEnergyReal_ball_zero {R : ℝ} (hR : 0 ≤ R) :
    (∀ x : EuclideanSpace ℝ (Fin 3),
      newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) x =
        if ‖x‖ ≤ R then (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x‖ ^ 2)
        else 4 * Real.pi * R ^ 3 / (3 * ‖x‖)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R →
      newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) x =
        (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x‖ ^ 2)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → 0 < ‖x‖ →
      newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) x =
        4 * Real.pi * R ^ 3 / (3 * ‖x‖)) ∧
    coulombEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      16 * Real.pi ^ 2 / 15 * R ^ 5 ∧
    liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  obtain ⟨hle, hge, hcoul, hld⟩ :=
    newtonianPotential_and_coulombEnergyReal_ball (0 : EuclideanSpace ℝ (Fin 3)) hR
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun x hx hpos ↦ ?_, hcoul, hld⟩
  · simpa only [sub_zero] using newtonianPotential_ball_eq_ite 0 x hR
  · simpa only [sub_zero] using hle x (by simpa only [sub_zero] using hx)
  · simpa only [sub_zero] using hge x (by simpa only [sub_zero] using hx)
      (by simpa only [sub_zero] using hpos)

/-- Origin-centered Newtonian potential (in unified piecewise, interior `‖x‖ ≤ R`, and exterior
`R ≤ ‖x‖`, `0 < ‖x‖` forms), Coulomb self-energy `16 * π ^ 2 / 15 * R ^ 5`, and Gamow liquid-drop
energy `4 * π * R ^ 2 + 16 * π ^ 2 / 15 * R ^ 5` of the closed round ball `Metric.closedBall 0 R`
(`0 ≤ R`) in `ℝ³`. -/
theorem newtonianPotential_and_coulombEnergyReal_closedBall_zero {R : ℝ} (hR : 0 ≤ R) :
    (∀ x : EuclideanSpace ℝ (Fin 3),
      newtonianPotential (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) x =
        if ‖x‖ ≤ R then (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x‖ ^ 2)
        else 4 * Real.pi * R ^ 3 / (3 * ‖x‖)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R →
      newtonianPotential (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) x =
        (2 * Real.pi / 3) * (3 * R ^ 2 - ‖x‖ ^ 2)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → 0 < ‖x‖ →
      newtonianPotential (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) x =
        4 * Real.pi * R ^ 3 / (3 * ‖x‖)) ∧
    coulombEnergyReal (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) =
      16 * Real.pi ^ 2 / 15 * R ^ 5 ∧
    liquidDropEnergyReal (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) =
      4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  obtain ⟨hle, hge, hcoul, hld⟩ :=
    newtonianPotential_and_coulombEnergyReal_closedBall (0 : EuclideanSpace ℝ (Fin 3)) hR
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun x hx hpos ↦ ?_, hcoul, hld⟩
  · simpa only [sub_zero] using newtonianPotential_closedBall_eq_ite 0 x hR
  · simpa only [sub_zero] using hle x (by simpa only [sub_zero] using hx)
  · simpa only [sub_zero] using hge x (by simpa only [sub_zero] using hx)
      (by simpa only [sub_zero] using hpos)

/-- **Riesz–Talenti bound on the Newtonian potential in `ℝ³`.** For `0 ≤ R` and any null-measurable
set `Ω ⊆ ℝ³` having the same volume as `Metric.ball 0 R`, every point `x ∈ ℝ³` satisfies
`v_Ω(x) ≤ v_{B_R}(0) = 2 * π * R ^ 2`. -/
theorem newtonianPotential_le_newtonianPotential_ball_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : NullMeasurableSet Ω volume) {R : ℝ} (hR : 0 ≤ R)
    (hvol : volume Ω = volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R))
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential Ω x ≤
        newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) 0 ∧
      newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) 0 =
        2 * Real.pi * R ^ 2 ∧
      newtonianPotential Ω x ≤ 2 * Real.pi * R ^ 2 := by
  have hcenter : newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) 0 =
      2 * Real.pi * R ^ 2 :=
    newtonianPotential_ball_self 0 hR
  have hbound : newtonianPotential Ω x ≤ 2 * Real.pi * R ^ 2 :=
    newtonianPotential_le_two_pi_mul_sq_of_volume_eq hΩ hR hvol x
  exact ⟨hcenter.symm ▸ hbound, hcenter, hbound⟩

/-- **Closed-ball Riesz–Talenti bound on the Newtonian potential in `ℝ³`.** For `0 ≤ R` and any
measurable set `Ω ⊆ ℝ³` having the same volume as `Metric.closedBall 0 R`, every point `x ∈ ℝ³`
satisfies `v_Ω(x) ≤ v_{\overline{B}_R}(0) = 2 * π * R ^ 2`. -/
theorem newtonianPotential_le_newtonianPotential_closedBall_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) {R : ℝ} (hR : 0 ≤ R)
    (hvol : volume Ω = volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential Ω x ≤
        newtonianPotential (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) 0 ∧
      newtonianPotential (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) 0 =
        2 * Real.pi * R ^ 2 ∧
      newtonianPotential Ω x ≤ 2 * Real.pi * R ^ 2 := by
  have hvol_ball : volume Ω = volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    hvol.trans (measure_congr (closedBall_ae_eq_ball_fin_three 0 R))
  have hcenter_eq :
      newtonianPotential (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) 0 =
        newtonianPotential (ball (0 : EuclideanSpace ℝ (Fin 3)) R) 0 :=
    newtonianPotential_congr_ae (closedBall_ae_eq_ball_fin_three 0 R) 0
  obtain ⟨hle, hcenter, hbound⟩ :=
    newtonianPotential_le_newtonianPotential_ball_zero hΩ.nullMeasurableSet hR hvol_ball x
  exact ⟨hcenter_eq.symm ▸ hle, hcenter_eq.trans hcenter, hbound⟩

/-! ### 2. Necessity of Finite Excess Volume in Outer-Minimality -/

private lemma volume_univ_diff_eq_top {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hfin : volume Ω ≠ ⊤) :
    volume ((univ : Set (EuclideanSpace ℝ (Fin 3))) \ Ω) = ⊤ := by
  have huniv_top : volume (univ : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    by_contra hlt
    exact coulombEnergy_ne_top MeasurableSet.univ.nullMeasurableSet hlt
      coulombEnergy_univ_eq_top
  by_contra hdiff
  have hcov : (univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Ω ∪ (univ \ Ω) := fun x _ ↦ by
    by_cases hx : x ∈ Ω
    · exact Or.inl hx
    · exact Or.inr ⟨trivial, hx⟩
  have hle : volume (univ : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ :=
    (measure_mono hcov).trans_lt <|
      (measure_union_le Ω (univ \ Ω)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, lt_top_iff_ne_top.mpr hdiff⟩)
  exact hle.ne huniv_top

/-- **Counterexample to unrestricted outer-minimality on positive-finite-volume sets in `ℝ³`.**
For every measurable set `Ω ⊆ ℝ³` with `0 < volume Ω < ⊤`, the ambient superset `Ω̂ = Set.univ`
is measurable, contains `Ω`, and has `perimeter volume ⊤ Ω̂ = 0 < perimeter volume ⊤ Ω` while
`volume (Ω̂ \ Ω) = ⊤`; consequently, both unrestricted outer-minimality and unrestricted strict
outer-minimality fail if the finite-excess condition `volume (Ω̂ \ Ω) ≠ ⊤` is omitted. -/
theorem not_unrestricted_outerMinimizing_of_pos_volume
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    TauCeti.perimeter volume ⊤ (univ : Set (EuclideanSpace ℝ (Fin 3))) = 0 ∧
      TauCeti.perimeter volume ⊤ (univ : Set (EuclideanSpace ℝ (Fin 3))) <
        TauCeti.perimeter volume ⊤ Ω ∧
      volume ((univ : Set (EuclideanSpace ℝ (Fin 3))) \ Ω) = ⊤ ∧
      ¬ (∀ Ω_hat : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω_hat → Ω ⊆ Ω_hat →
          TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ Ω_hat) ∧
      ¬ (∀ Ω_hat : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω_hat → Ω ⊆ Ω_hat →
          TauCeti.perimeter volume ⊤ Ω_hat ≤ TauCeti.perimeter volume ⊤ Ω →
            volume (Ω_hat \ Ω) = 0) := by
  have hV_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin
  have hBP_pos : 0 < ballPerimeterOfVolume (volume.real Ω) := by
    rw [ballPerimeterOfVolume_def, max_eq_left hV_pos.le]
    positivity
  have hP_pos : 0 < TauCeti.perimeter volume ⊤ Ω :=
    (ENNReal.ofReal_pos.mpr hBP_pos).trans_le
      (ballPerimeterOfVolume_le_perimeter hΩ.nullMeasurableSet hfin)
  have hP_univ : TauCeti.perimeter volume ⊤ (univ : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    TauCeti.perimeter_univ
  have hlt : TauCeti.perimeter volume ⊤ (univ : Set (EuclideanSpace ℝ (Fin 3))) <
      TauCeti.perimeter volume ⊤ Ω :=
    hP_univ.symm ▸ hP_pos
  have hdiff_top : volume ((univ : Set (EuclideanSpace ℝ (Fin 3))) \ Ω) = ⊤ :=
    volume_univ_diff_eq_top hfin
  refine ⟨hP_univ, hlt, hdiff_top, fun hall ↦ ?_, fun hstrict ↦ ?_⟩
  · exact hlt.not_ge (hall univ MeasurableSet.univ (subset_univ Ω))
  · have hz := hstrict univ MeasurableSet.univ (subset_univ Ω) hlt.le
    exact ENNReal.top_ne_zero (hdiff_top.symm.trans hz)

/-- **Open-ball specialization of the unrestricted outer-minimality counterexample in `ℝ³`.**
For every `R > 0`, the open round ball `Metric.ball 0 R ⊆ ℝ³` is a measurable finite-perimeter
(Caccioppoli) set that is strictly outer-minimizing under `TauCeti.PDE.IsStrictlyOuterMinimizing`,
yet `Ω̂ = Set.univ` satisfies `perimeter volume ⊤ Set.univ = 0 < perimeter volume ⊤ (ball 0 R)` and
`volume (Set.univ \ ball 0 R) = ⊤`, refuting both unrestricted outer-minimality and unrestricted
strict outer-minimality. -/
theorem not_unrestricted_outerMinimizing_ball {R : ℝ} (hR : 0 < R) :
    TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≠ ⊤ ∧
      TauCeti.PDE.IsStrictlyOuterMinimizing (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      TauCeti.perimeter volume ⊤ (univ : Set (EuclideanSpace ℝ (Fin 3))) <
        TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      volume ((univ : Set (EuclideanSpace ℝ (Fin 3))) \
        ball (0 : EuclideanSpace ℝ (Fin 3)) R) = ⊤ ∧
      ¬ (∀ Ω_hat : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω_hat → ball (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ Ω_hat →
          TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≤
            TauCeti.perimeter volume ⊤ Ω_hat) ∧
      ¬ (∀ Ω_hat : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω_hat → ball (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ Ω_hat →
          TauCeti.perimeter volume ⊤ Ω_hat ≤
            TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 3)) R) →
            volume (Ω_hat \ ball (0 : EuclideanSpace ℝ (Fin 3)) R) = 0) := by
  have hP_fin : TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≠ ⊤ := by
    rw [perimeter_ball_fin_three 0 hR.le]
    exact ENNReal.ofReal_ne_top
  have hstrict : TauCeti.PDE.IsStrictlyOuterMinimizing (ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    TauCeti.PDE.isStrictlyOuterMinimizing_ball
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0 hR
  obtain ⟨_, hlt, hdiff_top, hnot_om, hnot_som⟩ :=
    not_unrestricted_outerMinimizing_of_pos_volume measurableSet_ball
      (measure_ball_pos volume 0 hR) measure_ball_ne_top
  exact ⟨hP_fin, hstrict, hlt, hdiff_top, hnot_om, hnot_som⟩

/-- **Sub-unit closed-ball counterexample to unrestricted outer-minimality in `ℝ³`.**
For `0 < R ≤ (3 / (4 * π)) ^ (1 / 3)`, `Ω = Metric.closedBall 0 R` has `0 < volume.real Ω ≤ 1`,
finite perimeter `4 * π * R ^ 2`, and satisfies `TauCeti.PDE.IsStrictlyOuterMinimizing Ω`, yet
`Ω̂ = Set.univ` has `perimeter volume ⊤ Ω̂ = 0 < perimeter volume ⊤ Ω` and
`volume (Ω̂ \ Ω) = ⊤ ≠ 0`. -/
theorem not_unrestricted_outerMinimizing_closedBall_le_one {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ≤ 1 ∧
      TauCeti.perimeter volume ⊤ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) =
        ENNReal.ofReal (4 * Real.pi * R ^ 2) ∧
      TauCeti.PDE.IsStrictlyOuterMinimizing (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      TauCeti.perimeter volume ⊤ (univ : Set (EuclideanSpace ℝ (Fin 3))) <
        TauCeti.perimeter volume ⊤ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      volume ((univ : Set (EuclideanSpace ℝ (Fin 3))) \
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) = ⊤ ∧
      ¬ (∀ Ω_hat : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω_hat → closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ Ω_hat →
          TauCeti.perimeter volume ⊤ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ≤
            TauCeti.perimeter volume ⊤ Ω_hat) ∧
      ¬ (∀ Ω_hat : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω_hat → closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ Ω_hat →
          TauCeti.perimeter volume ⊤ Ω_hat ≤
            TauCeti.perimeter volume ⊤ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) →
            volume (Ω_hat \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) = 0) := by
  have hvol_eq : volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) =
      ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := by
    rw [measure_congr (closedBall_ae_eq_ball_fin_three 0 R),
      volume_ball_fin_three_of_nonneg 0 hR.le]
  have hrvol : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) =
      4 * Real.pi / 3 * R ^ 3 := by
    rw [measureReal_def, hvol_eq, ENNReal.toReal_ofReal (by positivity)]
  have hR3_le : R ^ 3 ≤ 3 / (4 * Real.pi) := by
    calc R ^ 3 ≤ ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hR.le hR1 3
      _ = 3 / (4 * Real.pi) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hrvol_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    rw [hrvol]; positivity
  have hrvol_le : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ≤ 1 := by
    rw [hrvol]
    calc 4 * Real.pi / 3 * R ^ 3 ≤ 4 * Real.pi / 3 * (3 / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hR3_le (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have hpos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    rw [hvol_eq]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hstrict :
      TauCeti.PDE.IsStrictlyOuterMinimizing (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    TauCeti.PDE.isStrictlyOuterMinimizing_closedBall
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0 hR
  obtain ⟨_, hlt, hdiff_top, hnot_om, hnot_som⟩ :=
    not_unrestricted_outerMinimizing_of_pos_volume measurableSet_closedBall
      hpos measure_closedBall_lt_top.ne
  exact ⟨hrvol_pos, hrvol_le, perimeter_closedBall_fin_three 0 hR.le,
    hstrict, hlt, hdiff_top, hnot_om, hnot_som⟩

/-! ### 3. Conditional Strict Outer-Minimality of Liquid-Drop Minimizers -/

private lemma isStrictlyOuterMinimizing_of_measure_diff_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ ⦃F : Set (EuclideanSpace ℝ (Fin 3))⦄, MeasurableSet F → Ω ⊆ F →
      volume (F \ Ω) ≠ ⊤ →
      TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω → volume (F \ Ω) = 0) :
    TauCeti.PDE.IsStrictlyOuterMinimizing Ω := by
  refine TauCeti.PDE.isStrictlyOuterMinimizing_def.mpr
    ⟨TauCeti.PDE.isOuterMinimizing_def.mpr fun F hF hsub hvol ↦ ?_, h⟩
  rcases le_total (TauCeti.perimeter volume ⊤ Ω) (TauCeti.perimeter volume ⊤ F) with hle | hge
  · exact hle
  · have hz : volume (F \ Ω) = 0 := h hF hsub hvol hge
    have hae : Ω =ᵐ[volume] F :=
      ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr hsub], hz⟩
    exact (TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae)).le

private lemma not_pos_of_outer_minimizing_poly_ineq {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (ht3 : t ^ 3 = 1 + α ^ 3)
    (hineq : 0 ≤ 12 * (1 + α ^ 3 - t ^ 5) + 5 * α ^ 3 + 2 * α ^ 5) : False := by
  have ht1 : 1 < t :=
    (pow_lt_pow_iff_left₀ zero_le_one ht.le (by norm_num : 3 ≠ 0)).mp
      (by linarith [pow_pos hα 3])
  have hpoly_t : 0 < 3 * t ^ 5 - 5 * α ^ 3 - 3 := by
    have hpos : 0 < (t - 1) ^ 2 * (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr ht1)) (by positivity)
    have hid : (t - 1) ^ 2 * (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) =
        3 * t ^ 5 - 5 * t ^ 3 + 2 := by ring
    linarith [hpos, hid, ht3]
  have hα_cub : 0 < α ^ 3 * (2 * α ^ 2 - 3) := by linarith
  have hα2_gt : 3 / 2 < α ^ 2 := by
    have hpos : 0 < 2 * α ^ 2 - 3 :=
      pos_of_mul_pos_right hα_cub (pow_nonneg hα.le 3)
    linarith
  have hα1 : 1 < α :=
    (pow_lt_pow_iff_left₀ zero_le_one hα.le (by norm_num : 2 ≠ 0)).mp (by linarith)
  have hαt : α < t :=
    (pow_lt_pow_iff_left₀ hα.le ht.le (by norm_num : 3 ≠ 0)).mp (by linarith)
  set s := t / α
  have hs1 : 1 < s := (one_lt_div hα).mpr hαt
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hts : α * s = t := mul_div_cancel₀ t hα.ne'
  have hs3 : α ^ 3 * s ^ 3 = 1 + α ^ 3 := by
    calc α ^ 3 * s ^ 3 = (α * s) ^ 3 := by ring
      _ = 1 + α ^ 3 := by rw [hts, ht3]
  have hs5 : α ^ 5 * s ^ 5 = t ^ 5 := by
    calc α ^ 5 * s ^ 5 = (α * s) ^ 5 := by ring
      _ = t ^ 5 := by rw [hts]
  have hpoly_s : 0 < 3 * t ^ 5 - 5 * α ^ 2 - 3 * α ^ 5 := by
    have hpos : 0 < α ^ 5 * ((s - 1) ^ 2 * (3 * s ^ 3 + 6 * s ^ 2 + 4 * s + 2)) :=
      mul_pos (pow_pos hα 5) (mul_pos (sq_pos_of_pos (sub_pos.mpr hs1)) (by positivity))
    have hid : α ^ 5 * ((s - 1) ^ 2 * (3 * s ^ 3 + 6 * s ^ 2 + 4 * s + 2)) =
        3 * (α ^ 5 * s ^ 5) - 5 * α ^ 2 * (α ^ 3 * s ^ 3) + 2 * α ^ 5 := by ring
    rw [hs5, hs3] at hid
    linarith
  have hf_pos : 0 < 12 - 20 * α ^ 2 + 17 * α ^ 3 - 10 * α ^ 5 := by linarith
  set d := α - 1
  have hd : 0 < d := sub_pos.mpr hα1
  have hαd : α = 1 + d := by dsimp only [d]; ring
  have hf_neg : 12 - 20 * α ^ 2 + 17 * α ^ 3 - 10 * α ^ 5 < 0 := by
    rw [hαd]
    have hexp : 12 - 20 * (1 + d) ^ 2 + 17 * (1 + d) ^ 3 - 10 * (1 + d) ^ 5 =
        -(1 + 39 * d + 69 * d ^ 2 + 83 * d ^ 3 + 50 * d ^ 4 + 10 * d ^ 5) := by ring
    rw [hexp]
    linarith [show 0 < 1 + 39 * d + 69 * d ^ 2 + 83 * d ^ 3 + 50 * d ^ 4 + 10 * d ^ 5 by
      positivity]
  exact hf_pos.not_gt hf_neg

private lemma coulombEnergyReal_union_disjoint_le
    {Ω Γ : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hΓ : MeasurableSet Γ) (hΓ_fin : volume Γ ≠ ⊤) (hdisj : Disjoint Ω Γ)
    {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hR_eq : ballRadiusOfVolume (volume.real Ω) = R)
    (hvΓ_R : volume.real Γ = 4 * Real.pi / 3 * (α * R) ^ 3) :
    coulombEnergyReal (Ω ∪ Γ) ≤
      coulombEnergyReal Ω + 8 * Real.pi ^ 2 / 3 * R ^ 5 * α ^ 3 +
        16 * Real.pi ^ 2 / 15 * R ^ 5 * α ^ 5 := by
  have hinter : volume (Ω ∩ Γ) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]
  have hDΩ_fin : coulombEnergy Ω ≠ ⊤ :=
    coulombEnergy_ne_top hΩ.nullMeasurableSet hΩ_fin
  have hDΓ_fin : coulombEnergy Γ ≠ ⊤ :=
    coulombEnergy_ne_top hΓ.nullMeasurableSet hΓ_fin
  have hint_fin : coulombInteraction Ω Γ ≠ ⊤ :=
    coulombInteraction_ne_top hΩ.nullMeasurableSet hΩ_fin hΓ.nullMeasurableSet hΓ_fin
  have hsplit : coulombEnergyReal (Ω ∪ Γ) =
      coulombEnergyReal Ω + coulombEnergyReal Γ +
        (∫ x in Γ, newtonianPotential Ω x) := by
    rw [coulombEnergyReal_def, coulombEnergy_union hΓ.nullMeasurableSet hinter,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hDΩ_fin, hDΓ_fin⟩) hint_fin,
      ENNReal.toReal_add hDΩ_fin hDΓ_fin, ← coulombEnergyReal_def,
      ← coulombEnergyReal_def, coulombInteraction_comm Ω Γ,
      ← setIntegral_newtonianPotential hΩ.nullMeasurableSet hΩ_fin
        hΓ.nullMeasurableSet hΓ_fin]
  have hint_le : (∫ x in Γ, newtonianPotential Ω x) ≤
      8 * Real.pi ^ 2 / 3 * R ^ 5 * α ^ 3 := by
    calc (∫ x in Γ, newtonianPotential Ω x)
        ≤ ∫ _ in Γ, (2 * Real.pi * R ^ 2) := by
          refine setIntegral_mono
            (integrableOn_newtonianPotential hΩ.nullMeasurableSet hΩ_fin
              hΓ.nullMeasurableSet hΓ_fin)
            (integrableOn_const hΓ_fin) fun x ↦ ?_
          simpa only [hR_eq] using
            newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq
              hΩ.nullMeasurableSet hΩ_fin x
      _ = volume.real Γ * (2 * Real.pi * R ^ 2) := by rw [setIntegral_const, smul_eq_mul]
      _ = 8 * Real.pi ^ 2 / 3 * R ^ 5 * α ^ 3 := by rw [hvΓ_R]; ring
  have hrad_Γ : ballRadiusOfVolume (volume.real Γ) = α * R := by
    rw [hvΓ_R, ballRadiusOfVolume_four_pi_div_three_mul_cube (by positivity)]
  have hDΓ_le : coulombEnergyReal Γ ≤ 16 * Real.pi ^ 2 / 15 * R ^ 5 * α ^ 5 := by
    calc coulombEnergyReal Γ
        ≤ ballCoulombOfVolume (volume.real Γ) :=
          coulombEnergyReal_le_ballCoulombOfVolume hΓ.nullMeasurableSet hΓ_fin
      _ = coulombEnergyReal (ball 0 (ballRadiusOfVolume (volume.real Γ))) :=
          (coulombEnergyReal_ball_ballRadiusOfVolume 0 _).symm
      _ = 16 * Real.pi ^ 2 / 15 * R ^ 5 * α ^ 5 := by
          rw [hrad_Γ, coulombEnergyReal_ball 0 (by positivity)]
          ring
  linarith

/-- **Conditional strict outer-minimality of liquid-drop minimizers of volume `0 ≤ V ≤ 1`.**
If `0 ≤ V ≤ 1` and the three-dimensional Gamow ground-state energy `liquidDropGroundState V`
equals the ball energy `ballLiquidDropOfVolume V`, then every Borel-measurable volume-`V`
minimizer `Ω ⊆ ℝ³` of `liquidDropEnergy` is strictly outer-minimizing. -/
theorem isStrictlyOuterMinimizing_of_isLiquidDropMinimizer
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (hE : liquidDropGroundState V = ballLiquidDropOfVolume V)
    (hΩ : IsLiquidDropMinimizer V Ω) :
    TauCeti.PDE.IsStrictlyOuterMinimizing Ω := by
  rcases eq_or_lt_of_le hV0 with rfl | hVpos
  · have hae : Ω =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
      (isLiquidDropMinimizer_zero_iff.mp hΩ).2
    exact TauCeti.PDE.isStrictlyOuterMinimizing_empty.congr_ae hae.symm
  obtain ⟨hΩ_m, hΩ_vol, hEΩ_fin, hEΩ_eq⟩ := isLiquidDropMinimizer_iff_real.mp hΩ
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_vol ▸ ENNReal.ofReal_ne_top
  have hΩ_rvol : volume.real Ω = V := by
    rw [measureReal_def, hΩ_vol, ENNReal.toReal_ofReal hVpos.le]
  obtain ⟨hPΩ_fin, hDΩ_fin⟩ := ENNReal.add_ne_top.mp (liquidDropEnergy_def Ω ▸ hEΩ_fin)
  refine isStrictlyOuterMinimizing_of_measure_diff_eq_zero fun F hF hsub hdiff_fin hPF_le ↦ ?_
  by_contra hdiff0
  set Γ := F \ Ω
  have hΓ_m : MeasurableSet Γ := hF.diff hΩ_m
  have hvΓ_pos : 0 < volume.real Γ := ENNReal.toReal_pos hdiff0 hdiff_fin
  have hdisj : Disjoint Ω Γ := disjoint_sdiff_self_right
  have hunion : Ω ∪ Γ = F := union_sdiff_cancel hsub
  let R := ballRadiusOfVolume V
  have hR_pos : 0 < R := ballRadiusOfVolume_pos hVpos
  have hR3 : R ^ 3 = 3 * V / (4 * Real.pi) := by
    rw [ballRadiusOfVolume_pow_three, max_eq_left hVpos.le]
  have hV_eq_R : V = 4 * Real.pi / 3 * R ^ 3 := by
    rw [hR3]; field_simp [Real.pi_ne_zero]
  set α := (volume.real Γ / V) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hvΓ_pos hVpos) _
  have hα3 : α ^ 3 = volume.real Γ / V := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hvΓ_eq : volume.real Γ = V * α ^ 3 := by
    rw [hα3, mul_div_cancel₀ _ hVpos.ne']
  have hvΓ_R : volume.real Γ = 4 * Real.pi / 3 * (α * R) ^ 3 := by
    rw [hvΓ_eq, hV_eq_R]; ring
  set t := (1 + α ^ 3) ^ (1 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = 1 + α ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have ht1 : 1 < t :=
    (pow_lt_pow_iff_left₀ zero_le_one ht_pos.le (by norm_num : 3 ≠ 0)).mp
      (by linarith [pow_pos hα_pos 3])
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hF_vol : volume F = ENNReal.ofReal (V * t ^ 3) := by
    rw [← hunion, measure_union hdisj hΓ_m, hΩ_vol, ← ofReal_measureReal hdiff_fin, hvΓ_eq,
      ← ENNReal.ofReal_add hVpos.le (by positivity), ht3]
    congr 1; ring
  have hF_fin : volume F ≠ ⊤ := hF_vol ▸ ENNReal.ofReal_ne_top
  have hPF_fin : TauCeti.perimeter volume ⊤ F ≠ ⊤ := (hPF_le.trans_lt hPΩ_fin.lt_top).ne
  have hDF_fin : coulombEnergy F ≠ ⊤ :=
    coulombEnergy_ne_top hF.nullMeasurableSet hF_fin
  let F_tilde := t⁻¹ • F
  have hFt_m : MeasurableSet F_tilde := measurableSet_smul_of_pos ht_inv_pos hF
  have hFt_vol : volume F_tilde = ENNReal.ofReal V := by
    rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg ht_inv_pos.le,
      finrank_euclideanSpace, Fintype.card_fin, hF_vol, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [ht_pos.ne']
  have hEFt_fin : liquidDropEnergy F_tilde ≠ ⊤ := by
    rw [liquidDropEnergy_smul ht_inv_pos F]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPF_fin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDF_fin⟩
  have hmin_real : liquidDropEnergyReal Ω ≤ liquidDropEnergyReal F_tilde :=
    ENNReal.toReal_mono hEFt_fin (hΩ.le_liquidDropEnergy hFt_m.nullMeasurableSet hFt_vol)
  have hscale_real : t ^ 5 * liquidDropEnergyReal F_tilde =
      t ^ 3 * (TauCeti.perimeter volume ⊤ F).toReal + coulombEnergyReal F := by
    rw [liquidDropEnergyReal_smul ht_inv_pos hPF_fin hDF_fin,
      finrank_euclideanSpace, Fintype.card_fin]
    norm_num
    field_simp [ht_pos.ne']
  have hDF_le : coulombEnergyReal F ≤
      coulombEnergyReal Ω + 8 * Real.pi ^ 2 / 3 * R ^ 5 * α ^ 3 +
        16 * Real.pi ^ 2 / 15 * R ^ 5 * α ^ 5 := by
    rw [← hunion]
    exact coulombEnergyReal_union_disjoint_le hΩ_m hΩ_fin hΓ_m hdiff_fin hdisj hR_pos hα_pos
      (congrArg ballRadiusOfVolume hΩ_rvol) hvΓ_R
  have hPF_real_le : (TauCeti.perimeter volume ⊤ F).toReal ≤
      (TauCeti.perimeter volume ⊤ Ω).toReal :=
    ENNReal.toReal_mono hPΩ_fin hPF_le
  have hDΩ_t3 : coulombEnergyReal Ω ≤ t ^ 3 * coulombEnergyReal Ω :=
    le_mul_of_one_le_left (coulombEnergyReal_nonneg Ω) (one_le_pow₀ ht1.le)
  have hEΩ_split : t ^ 3 * liquidDropEnergyReal Ω =
      t ^ 3 * (TauCeti.perimeter volume ⊤ Ω).toReal + t ^ 3 * coulombEnergyReal Ω := by
    rw [liquidDropEnergyReal_eq_add hPΩ_fin hDΩ_fin, mul_add]
  have hmul_min : t ^ 5 * liquidDropEnergyReal Ω ≤
      t ^ 3 * liquidDropEnergyReal Ω + 8 * Real.pi ^ 2 / 3 * R ^ 5 * α ^ 3 +
        16 * Real.pi ^ 2 / 15 * R ^ 5 * α ^ 5 := by
    have h1 : t ^ 5 * liquidDropEnergyReal Ω ≤
        t ^ 3 * (TauCeti.perimeter volume ⊤ F).toReal + coulombEnergyReal F :=
      (mul_le_mul_of_nonneg_left hmin_real (by positivity)).trans_eq hscale_real
    have h2 : t ^ 3 * (TauCeti.perimeter volume ⊤ F).toReal ≤
        t ^ 3 * (TauCeti.perimeter volume ⊤ Ω).toReal :=
      mul_le_mul_of_nonneg_left hPF_real_le (by positivity)
    linarith [h1, h2, hDF_le, hDΩ_t3, hEΩ_split]
  have hEΩ_ball : liquidDropEnergyReal Ω =
      4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
    rw [hEΩ_eq, hE, ← liquidDropEnergyReal_ball_ballRadiusOfVolume 0 V,
      liquidDropEnergyReal_ball 0 hR_pos.le]
  have hEΩ_lower : 32 * Real.pi ^ 2 / 5 * R ^ 5 ≤ liquidDropEnergyReal Ω := by
    rw [hEΩ_ball]
    have hdiff : 4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 -
        32 * Real.pi ^ 2 / 5 * R ^ 5 = 4 * Real.pi * R ^ 2 * (1 - V) := by
      rw [hV_eq_R]; ring
    have hnn : 0 ≤ 4 * Real.pi * R ^ 2 * (1 - V) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hV1)
    linarith
  have ht35_neg : t ^ 3 - t ^ 5 ≤ 0 := by
    have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1.le
    have hle : t ^ 3 * 1 ≤ t ^ 3 * t ^ 2 :=
      mul_le_mul_of_nonneg_left ht2 (by positivity)
    linarith [show t ^ 3 * t ^ 2 = t ^ 5 by ring]
  have hscaled_poly : 0 ≤ (8 * Real.pi ^ 2 / 15 * R ^ 5) *
      (12 * (1 + α ^ 3 - t ^ 5) + 5 * α ^ 3 + 2 * α ^ 5) := by
    have hterm : (t ^ 3 - t ^ 5) * liquidDropEnergyReal Ω ≤
        (t ^ 3 - t ^ 5) * (32 * Real.pi ^ 2 / 5 * R ^ 5) :=
      mul_le_mul_of_nonpos_left hEΩ_lower ht35_neg
    have hcomb : (t ^ 3 - t ^ 5) * (32 * Real.pi ^ 2 / 5 * R ^ 5) +
        8 * Real.pi ^ 2 / 3 * R ^ 5 * α ^ 3 + 16 * Real.pi ^ 2 / 15 * R ^ 5 * α ^ 5 =
        (8 * Real.pi ^ 2 / 15 * R ^ 5) *
          (12 * (1 + α ^ 3 - t ^ 5) + 5 * α ^ 3 + 2 * α ^ 5) := by
      rw [← ht3]; ring
    linarith [hmul_min, hterm, hcomb]
  have hpoly : 0 ≤ 12 * (1 + α ^ 3 - t ^ 5) + 5 * α ^ 3 + 2 * α ^ 5 :=
    nonneg_of_mul_nonneg_right hscaled_poly (by positivity)
  exact not_pos_of_outer_minimizing_poly_ineq hα_pos ht_pos ht3 hpoly

/-- **Conditional outer-minimality of liquid-drop minimizers of volume `0 ≤ V ≤ 1`.**
Under the hypotheses of `isStrictlyOuterMinimizing_of_isLiquidDropMinimizer`, every volume-`V`
minimizer `Ω ⊆ ℝ³` of `liquidDropEnergy` is outer-minimizing. -/
theorem isOuterMinimizing_of_isLiquidDropMinimizer
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (hE : liquidDropGroundState V = ballLiquidDropOfVolume V)
    (hΩ : IsLiquidDropMinimizer V Ω) :
    TauCeti.PDE.IsOuterMinimizing Ω :=
  (isStrictlyOuterMinimizing_of_isLiquidDropMinimizer hV0 hV1 hE hΩ).isOuterMinimizing

/-- **Intrinsic `volume.real Ω` form of conditional strict outer-minimality.**
If `Ω ⊆ ℝ³` is measurable with finite volume `volume.real Ω ≤ 1`, the ground-state energy at
`volume.real Ω` equals `ballLiquidDropOfVolume (volume.real Ω)`, and `liquidDropEnergy Ω` attains
`ENNReal.ofReal (liquidDropGroundState (volume.real Ω))`, then `Ω` is strictly outer-minimizing. -/
theorem isStrictlyOuterMinimizing_of_liquidDropEnergy_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_m : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hV1 : volume.real Ω ≤ 1)
    (hE : liquidDropGroundState (volume.real Ω) =
      ballLiquidDropOfVolume (volume.real Ω))
    (hΩ_min : liquidDropEnergy Ω =
      ENNReal.ofReal (liquidDropGroundState (volume.real Ω))) :
    TauCeti.PDE.IsStrictlyOuterMinimizing Ω := by
  refine isStrictlyOuterMinimizing_of_isLiquidDropMinimizer measureReal_nonneg hV1 hE ?_
  exact isLiquidDropMinimizer_iff.mpr
    ⟨hΩ_m, (ofReal_measureReal hΩ_fin).symm,
      hΩ_min.trans (ofReal_liquidDropGroundState (volume.real Ω))⟩

/-- **Radius-parameterized conditional strict outer-minimality of liquid-drop minimizers.**
For `0 ≤ R` with ball volume `4 / 3 * π * R ^ 3 ≤ 1`, if the Gamow ground-state energy at volume
`4 / 3 * π * R ^ 3` equals `liquidDropEnergyReal (Metric.ball 0 R)`, then every Borel-measurable
minimizer `Ω ⊆ ℝ³` at volume `4 / 3 * π * R ^ 3` is strictly outer-minimizing. -/
theorem isStrictlyOuterMinimizing_of_isLiquidDropMinimizer_radius
    {R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hR : 0 ≤ R)
    (hV1 : 4 / 3 * Real.pi * R ^ 3 ≤ 1)
    (hE : liquidDropGroundState (4 / 3 * Real.pi * R ^ 3) =
      liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hΩ : IsLiquidDropMinimizer (4 / 3 * Real.pi * R ^ 3) Ω) :
    TauCeti.PDE.IsStrictlyOuterMinimizing Ω := by
  have hV_eq : 4 / 3 * Real.pi * R ^ 3 = 4 * Real.pi / 3 * R ^ 3 := by ring
  have hrad : ballRadiusOfVolume (4 / 3 * Real.pi * R ^ 3) = R := by
    rw [hV_eq, ballRadiusOfVolume_four_pi_div_three_mul_cube hR]
  have hball_eq : liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      ballLiquidDropOfVolume (4 / 3 * Real.pi * R ^ 3) := by
    conv_lhs => rw [← hrad]
    exact liquidDropEnergyReal_ball_ballRadiusOfVolume 0 _
  exact isStrictlyOuterMinimizing_of_isLiquidDropMinimizer (by positivity) hV1
    (hE.trans hball_eq) hΩ

end Papers.arxiv_2401_04822
