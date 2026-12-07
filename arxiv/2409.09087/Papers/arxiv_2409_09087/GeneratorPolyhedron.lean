module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
Network: A Parallel Solver for Parametric Convex Optimization Problems", arXiv:2409.09087 (v1),
https://arxiv.org/abs/2409.09087v1. Original paper copyright (c) 2024 Carmine Delle Femine, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Renewable Generator Capability Polyhedron and Setpoint Projection

Physical capability polyhedron, Euclidean setpoint projection, batch-parameter support, validation
generator profiles, and standard-form polyhedral matrix analysis for the renewable generator case
study of Carmine Delle Femine, *KKT-Informed Neural Network: A Parallel Solver for Parametric Convex
Optimization Problems* (`arXiv:2409.09087v1`, Section 4):

1. **Generator parameters and capability lines**: `GeneratorParams`, `GeneratorParams.IsValid`,
   `GeneratorParams.HasPosMaxPower`, sloped bounds (`tau1`, `rho1`, `tau2`, `rho2`), symmetries,
   sign bounds, corner interpolation at $P_g^+$ and $\overline{P}_g$, and `fig1GeneratorParams`.
2. **Feasible set and strict Slater point**: `generatorFeasibleSet`, convexity, compactness,
   completeness, nonemptiness, and interiority of `generatorSlaterPoint`.
3. **Setpoint projection and unique optimal setpoint**: `setpointObj`, its `Optimization.qpObj`
   bridge, strict convexity, smoothness, Riesz gradient `x - a`, and `optimalSetpoint` via
   `GameTheory.hilbertProjection` with variational-inequality and `1`-Lipschitz properties.
4. **Standard-form polyhedral matrices, validation profiles, and row-7 sign analysis**:
   `literalGeneratorG`, `generatorG`, `generatorH`, `repairedPolyhedron`, `literalPolyhedron`,
   equality `repairedPolyhedron gp = generatorFeasibleSet gp` when `gp.pMax ≤ gp.pBar`, matrix
   Slater inequalities, `7`-parameter unpacking (`setpointOfTheta`, `generatorParamsOfTheta`,
   `InTrainingSupport`), Gym-ANM validation profiles (`generator1Params`, `generator2Params`), and
   counterexamples witnessing the row-7 sign statement discrepancy in `literalGeneratorG`.

## Main declarations

- `Papers.arxiv_2409_09087.GeneratorParams`, `GeneratorParams.IsValid`,
  `GeneratorParams.HasPosMaxPower`, `GeneratorParams.tau1`, `GeneratorParams.rho1`,
  `GeneratorParams.tau2`, `GeneratorParams.rho2`, `tau2_eq_neg_tau1`, `rho2_eq_neg_rho1`,
  `tau1_nonpos`, `tau2_nonneg`, `qBar_le_rho1`, `rho1_pos`, `rho2_neg`,
  `tau1_mul_pPlus_add_rho1`, `tau1_mul_pBar_add_rho1`, `tau2_mul_pPlus_add_rho2`,
  `tau2_mul_pBar_add_rho2`, `fig1GeneratorParams`.
- `Papers.arxiv_2409_09087.generatorFeasibleSet`, `zero_mem_generatorFeasibleSet`,
  `nonempty_generatorFeasibleSet`, `convex_generatorFeasibleSet`, `isClosed_generatorFeasibleSet`,
  `isBounded_generatorFeasibleSet`, `isCompact_generatorFeasibleSet`,
  `isComplete_generatorFeasibleSet`, `generatorSlaterPoint`,
  `strict_inequalities_generatorSlaterPoint`, `generatorSlaterPoint_mem_interior`.
- `Papers.arxiv_2409_09087.setpointObj`, `setpointObj_eq_qpObj_add`,
  `strictConvexOn_setpointObj`, `convexOn_setpointObj`, `contDiff_setpointObj`,
  `hasGradientAt_setpointObj`, `gradient_setpointObj`, `optimalSetpoint`, `optimalSetpoint_mem`,
  `isMinOn_setpointObj_optimalSetpoint`, `eq_optimalSetpoint_iff_isMinOn`,
  `optimalSetpoint_eq_self_of_mem`, `inner_sub_optimalSetpoint_le_zero`,
  `isVariationalInequalitySol_optimalSetpoint`, `lipschitzWith_one_optimalSetpoint`,
  `continuous_optimalSetpoint`.
- `Papers.arxiv_2409_09087.literalGeneratorG`, `generatorG`, `generatorH`,
  `repairedPolyhedron`, `literalPolyhedron`, `repairedPolyhedron_eq_inter`,
  `repairedPolyhedron_eq_generatorFeasibleSet`,
  `generatorG_mulVec_generatorSlaterPoint_sub_lt_zero`, `setpointOfTheta`, `generatorParamsOfTheta`,
  `InTrainingSupport`, `isValid_generatorParamsOfTheta`, `generator1Params`, `generator2Params`,
  `erratum1_literalGeneratorG_row6_eq_row5`, `literalPolyhedron_eq`,
  `erratum1_literalPolyhedron_ne_generatorFeasibleSet_gen1`,
  `erratum1_literalPolyhedron_ne_generatorFeasibleSet_of_lt`.

## Source correspondence

Anchored to `Preprint.tex` (`arXiv:2409.09087v1`):
- Section 4.1 (Problem description, Figure 1, lines 317–414): capability
  parameters, boundary lines, feasible set, Slater point, projection objective, optimal setpoint,
  and standard-form matrices $G, h$.
- Section 4.2 (Experimental results, lines 431–452): `setpointOfTheta`,
  `generatorParamsOfTheta`, `InTrainingSupport`, `isValid_generatorParamsOfTheta`.
- Section 4.2.2 (Evaluation, lines 520–526): `generator1Params`, `generator2Params`.

## Formalization Notes

- **Section 4.1, standard-form matrix $G$ (Problem description, lines 403–406 of
  `arXiv:2409.09087v1`)**: column 7 of $G^T$ prints second-row entry $+1$, making row 7 of
  $G x - h \le 0$ equal to $\tau^{(2)}_g P + Q + \rho^{(2)}_g \le 0$, which duplicates row 6
  (`erratum1_literalGeneratorG_row6_eq_row5`) and omits $Q \ge \tau^{(2)}_g P + \rho^{(2)}_g$
  (`erratum1_literalPolyhedron_ne_generatorFeasibleSet_gen1`). Setting entry `(6, 1)` of $G$ to `-1`
  (`generatorG`) recovers $\mathcal{D}$ whenever $P^{\mathrm{(max)}}_{g,t} \le \overline{P}_g$
  (`repairedPolyhedron_eq_generatorFeasibleSet`).
- **Section 4.1, strict threshold domain $0 < P_g^+ < \overline{P}_g$
  (Problem description, line 322 vs. lines 336, 338)**: line 322 writes
  $P_g^+ \in ]0, \overline{P}_g]$, whereas lines 336 and 338 divide by $\overline{P}_g - P_g^+$.
  `GeneratorParams.IsValid` and `InTrainingSupport` enforce $0 < P_g^+ < \overline{P}_g$ so that
  $\overline{P}_g - P_g^+ > 0$ and the capability slopes $\tau^{(1)}_g, \tau^{(2)}_g$ are
  well-defined without division by zero.
-/

public section

open Matrix Set
open scoped Topology InnerProductSpace NNReal ContDiff

namespace Papers.arxiv_2409_09087

/-! ### 1. Physical Generator Parameters and Capability Boundary Lines -/

/-- Physical capability parameters $(\overline{P}_g, P_g^+, \overline{Q}_g, Q_g^+,
P^{\mathrm{(max)}}_{g,t})$ of a controllable renewable energy generator in a power grid. -/
@[ext]
structure GeneratorParams where
  /-- Maximum rated active power output $\overline{P}_g$. -/
  pBar : ℝ
  /-- Active power threshold $P_g^+$ above which reactive capability decreases linearly. -/
  pPlus : ℝ
  /-- Maximum rated reactive power magnitude $\overline{Q}_g$. -/
  qBar : ℝ
  /-- Reactive power magnitude cap $Q_g^+$ at rated active power $\overline{P}_g$. -/
  qPlus : ℝ
  /-- Time-varying external-condition active power limit $P^{\mathrm{(max)}}_{g,t}$. -/
  pMax : ℝ

namespace GeneratorParams

/-- Domain validity predicate for physical generator capability parameters:
$0 < P_g^+ < \overline{P}_g$, $0 < Q_g^+ \le \overline{Q}_g$, and
$0 \le P^{\mathrm{(max)}}_{g,t} \le \overline{P}_g$, ensuring $\overline{P}_g - P_g^+ > 0$. -/
@[expose] def IsValid (gp : GeneratorParams) : Prop :=
  0 < gp.pPlus ∧ gp.pPlus < gp.pBar ∧ 0 < gp.qPlus ∧ gp.qPlus ≤ gp.qBar ∧
    0 ≤ gp.pMax ∧ gp.pMax ≤ gp.pBar
lemma isValid_def (gp : GeneratorParams) :
    gp.IsValid = (0 < gp.pPlus ∧ gp.pPlus < gp.pBar ∧ 0 < gp.qPlus ∧ gp.qPlus ≤ gp.qBar ∧
      0 ≤ gp.pMax ∧ gp.pMax ≤ gp.pBar) := rfl
@[simp, grind =] lemma isValid_iff {gp : GeneratorParams} :
    gp.IsValid ↔ 0 < gp.pPlus ∧ gp.pPlus < gp.pBar ∧ 0 < gp.qPlus ∧ gp.qPlus ≤ gp.qBar ∧
      0 ≤ gp.pMax ∧ gp.pMax ≤ gp.pBar := Iff.rfl

/-- Strict positivity $0 < \overline{P}_g$ for valid generator parameters. -/
theorem IsValid.pBar_pos {gp : GeneratorParams} (hgp : gp.IsValid) : 0 < gp.pBar :=
  hgp.1.trans hgp.2.1
/-- Strict positivity $\overline{P}_g - P_g^+ > 0$ of the slope denominator. -/
theorem IsValid.pBar_sub_pPlus_pos {gp : GeneratorParams} (hgp : gp.IsValid) :
    0 < gp.pBar - gp.pPlus := sub_pos.mpr hgp.2.1
/-- Distinctness $P_g^+ \ne \overline{P}_g$ for valid generator parameters. -/
theorem IsValid.pPlus_ne_pBar {gp : GeneratorParams} (hgp : gp.IsValid) : gp.pPlus ≠ gp.pBar :=
  hgp.2.1.ne
/-- Strict positivity $0 < \overline{Q}_g$ for valid generator parameters. -/
theorem IsValid.qBar_pos {gp : GeneratorParams} (hgp : gp.IsValid) : 0 < gp.qBar :=
  hgp.2.2.1.trans_le hgp.2.2.2.1

/-- Non-degenerate operating regime in which `gp.IsValid` holds and available active power is
strictly positive ($P^{\mathrm{(max)}}_{g,t} > 0$), guaranteeing a nonempty capability interior. -/
@[expose] def HasPosMaxPower (gp : GeneratorParams) : Prop := gp.IsValid ∧ 0 < gp.pMax
lemma hasPosMaxPower_def (gp : GeneratorParams) :
    gp.HasPosMaxPower = (gp.IsValid ∧ 0 < gp.pMax) := rfl
@[simp, grind =] lemma hasPosMaxPower_iff {gp : GeneratorParams} :
    gp.HasPosMaxPower ↔ gp.IsValid ∧ 0 < gp.pMax := Iff.rfl
/-- Domain validity extracted from `GeneratorParams.HasPosMaxPower`. -/
theorem HasPosMaxPower.isValid {gp : GeneratorParams} (hgp : gp.HasPosMaxPower) : gp.IsValid :=
  hgp.1
/-- Strict positivity $0 < P^{\mathrm{(max)}}_{g,t}$ extracted from `HasPosMaxPower`. -/
theorem HasPosMaxPower.pMax_pos {gp : GeneratorParams} (hgp : gp.HasPosMaxPower) : 0 < gp.pMax :=
  hgp.2

/-- Upper capability slope $\tau^{(1)}_g = (Q_g^+ - \overline{Q}_g) / (\overline{P}_g - P_g^+)$. -/
@[expose]
noncomputable def tau1 (gp : GeneratorParams) : ℝ := (gp.qPlus - gp.qBar) / (gp.pBar - gp.pPlus)
lemma tau1_def (gp : GeneratorParams) : gp.tau1 = (gp.qPlus - gp.qBar) / (gp.pBar - gp.pPlus) := rfl
/-- Upper reactive capability intercept $\rho^{(1)}_g = \overline{Q}_g - \tau^{(1)}_g P_g^+$. -/
@[expose] noncomputable def rho1 (gp : GeneratorParams) : ℝ := gp.qBar - gp.tau1 * gp.pPlus
lemma rho1_def (gp : GeneratorParams) : gp.rho1 = gp.qBar - gp.tau1 * gp.pPlus := rfl
/-- Lower capability slope $\tau^{(2)}_g = (\overline{Q}_g - Q_g^+) / (\overline{P}_g - P_g^+)$. -/
@[expose]
noncomputable def tau2 (gp : GeneratorParams) : ℝ := (gp.qBar - gp.qPlus) / (gp.pBar - gp.pPlus)
lemma tau2_def (gp : GeneratorParams) : gp.tau2 = (gp.qBar - gp.qPlus) / (gp.pBar - gp.pPlus) := rfl
/-- Lower reactive capability intercept $\rho^{(2)}_g = -\overline{Q}_g - \tau^{(2)}_g P_g^+$. -/
@[expose] noncomputable def rho2 (gp : GeneratorParams) : ℝ := -gp.qBar - gp.tau2 * gp.pPlus
lemma rho2_def (gp : GeneratorParams) : gp.rho2 = -gp.qBar - gp.tau2 * gp.pPlus := rfl

/-- Exact slope reflection symmetry $\tau^{(2)}_g = -\tau^{(1)}_g$. -/
theorem tau2_eq_neg_tau1 (gp : GeneratorParams) : gp.tau2 = -gp.tau1 := by
  rw [tau2_def gp, tau1_def gp]; ring
/-- Exact intercept reflection symmetry $\rho^{(2)}_g = -\rho^{(1)}_g$. -/
theorem rho2_eq_neg_rho1 (gp : GeneratorParams) : gp.rho2 = -gp.rho1 := by
  rw [rho2_def gp, rho1_def gp, tau2_eq_neg_tau1 gp]; ring

/-- Under `gp.IsValid`, the upper reactive capability slope satisfies $\tau^{(1)}_g \le 0$. -/
theorem tau1_nonpos {gp : GeneratorParams} (hgp : gp.IsValid) : gp.tau1 ≤ 0 := by
  rw [tau1_def]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgp.2.2.2.1) hgp.pBar_sub_pPlus_pos.le
/-- Under `gp.IsValid`, the lower reactive capability slope satisfies $0 \le \tau^{(2)}_g$. -/
theorem tau2_nonneg {gp : GeneratorParams} (hgp : gp.IsValid) : 0 ≤ gp.tau2 := by
  rw [tau2_eq_neg_tau1]; linarith [tau1_nonpos hgp]
/-- Under `gp.IsValid`, the upper intercept satisfies $\overline{Q}_g \le \rho^{(1)}_g$. -/
theorem qBar_le_rho1 {gp : GeneratorParams} (hgp : gp.IsValid) : gp.qBar ≤ gp.rho1 := by
  rw [rho1_def]; linarith [mul_nonpos_of_nonpos_of_nonneg (tau1_nonpos hgp) hgp.1.le]
/-- Under `gp.IsValid`, the upper reactive capability intercept is strictly positive. -/
theorem rho1_pos {gp : GeneratorParams} (hgp : gp.IsValid) : 0 < gp.rho1 :=
  hgp.qBar_pos.trans_le (qBar_le_rho1 hgp)
/-- Under `gp.IsValid`, the lower reactive capability intercept is strictly negative. -/
theorem rho2_neg {gp : GeneratorParams} (hgp : gp.IsValid) : gp.rho2 < 0 := by
  rw [rho2_eq_neg_rho1]; linarith [rho1_pos hgp]
/-- Upper capability line at $P = P_g^+$: $\tau^{(1)}_g P_g^+ + \rho^{(1)}_g = \overline{Q}_g$. -/
theorem tau1_mul_pPlus_add_rho1 (gp : GeneratorParams) :
    gp.tau1 * gp.pPlus + gp.rho1 = gp.qBar := by rw [rho1_def gp]; ring
/-- Upper capability line at $P = \overline{P}_g$ when $P_g^+ \ne \overline{P}_g$. -/
theorem tau1_mul_pBar_add_rho1 {gp : GeneratorParams} (hne : gp.pPlus ≠ gp.pBar) :
    gp.tau1 * gp.pBar + gp.rho1 = gp.qPlus := by
  rw [rho1_def, tau1_def]; field_simp [sub_ne_zero.mpr hne.symm]; ring
/-- Lower capability line at $P = P_g^+$: $\tau^{(2)}_g P_g^+ + \rho^{(2)}_g = -\overline{Q}_g$. -/
theorem tau2_mul_pPlus_add_rho2 (gp : GeneratorParams) :
    gp.tau2 * gp.pPlus + gp.rho2 = -gp.qBar := by rw [rho2_def gp]; ring
/-- Lower capability line at $P = \overline{P}_g$ when $P_g^+ \ne \overline{P}_g$. -/
theorem tau2_mul_pBar_add_rho2 {gp : GeneratorParams} (hne : gp.pPlus ≠ gp.pBar) :
    gp.tau2 * gp.pBar + gp.rho2 = -gp.qPlus := by
  rw [tau2_eq_neg_tau1, rho2_eq_neg_rho1]; linarith [tau1_mul_pBar_add_rho1 hne]

end GeneratorParams

export GeneratorParams (tau2_eq_neg_tau1 rho2_eq_neg_rho1 tau1_nonpos tau2_nonneg qBar_le_rho1
  rho1_pos rho2_neg tau1_mul_pPlus_add_rho1 tau1_mul_pBar_add_rho1 tau2_mul_pPlus_add_rho2
  tau2_mul_pBar_add_rho2)

/-- Concrete generator parameters `(6, 4, 3, 2, 5)` from the capability diagram in Section 4.1. -/
@[expose] def fig1GeneratorParams : GeneratorParams := ⟨6, 4, 3, 2, 5⟩
lemma fig1GeneratorParams_def : fig1GeneratorParams = ⟨6, 4, 3, 2, 5⟩ := rfl
/-- The diagram generator parameters `fig1GeneratorParams` satisfy `HasPosMaxPower`. -/
theorem hasPosMaxPower_fig1GeneratorParams : fig1GeneratorParams.HasPosMaxPower := by
  rw [GeneratorParams.hasPosMaxPower_iff, GeneratorParams.isValid_iff, fig1GeneratorParams_def]
  norm_num
/-- The diagram generator parameters `fig1GeneratorParams` satisfy `IsValid`. -/
theorem isValid_fig1GeneratorParams : fig1GeneratorParams.IsValid :=
  hasPosMaxPower_fig1GeneratorParams.isValid
/-- Slopes and intercepts for `fig1GeneratorParams` along `(4, 3)` through `(5, 5 / 2)` to `(6, 2)`.
-/
theorem slopes_fig1GeneratorParams :
    fig1GeneratorParams.tau1 = -1 / 2 ∧ fig1GeneratorParams.rho1 = 5 ∧
      fig1GeneratorParams.tau2 = 1 / 2 ∧ fig1GeneratorParams.rho2 = -5 ∧
      fig1GeneratorParams.tau1 * fig1GeneratorParams.pMax + fig1GeneratorParams.rho1 = 5 / 2 := by
  rw [GeneratorParams.rho2_def, GeneratorParams.tau2_def, GeneratorParams.rho1_def,
    GeneratorParams.tau1_def, fig1GeneratorParams_def]; norm_num

/-! ### 2. Capability Feasible Set, Convex/Compact Structure, and Strict Slater Point -/

/-- Planar active-reactive power capability set
$\mathcal{D} = \{(P, Q) \in \mathbb{R}^2 \mid 0 \le P \le P^{\mathrm{(max)}}_{g,t},\;
-\overline{Q}_g \le Q \le \overline{Q}_g,\; Q \le \tau^{(1)}_g P + \rho^{(1)}_g,\;
\tau^{(2)}_g P + \rho^{(2)}_g \le Q\}$. -/
@[expose] def generatorFeasibleSet (gp : GeneratorParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ gp.pMax ∧ -gp.qBar ≤ x 1 ∧ x 1 ≤ gp.qBar ∧
    x 1 ≤ gp.tau1 * x 0 + gp.rho1 ∧ gp.tau2 * x 0 + gp.rho2 ≤ x 1}
lemma generatorFeasibleSet_def (gp : GeneratorParams) :
    generatorFeasibleSet gp =
      {x | 0 ≤ x 0 ∧ x 0 ≤ gp.pMax ∧ -gp.qBar ≤ x 1 ∧ x 1 ≤ gp.qBar ∧
        x 1 ≤ gp.tau1 * x 0 + gp.rho1 ∧ gp.tau2 * x 0 + gp.rho2 ≤ x 1} := rfl
@[simp, grind =] lemma mem_generatorFeasibleSet_iff {gp : GeneratorParams}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ generatorFeasibleSet gp ↔
      0 ≤ x 0 ∧ x 0 ≤ gp.pMax ∧ -gp.qBar ≤ x 1 ∧ x 1 ≤ gp.qBar ∧
        x 1 ≤ gp.tau1 * x 0 + gp.rho1 ∧ gp.tau2 * x 0 + gp.rho2 ≤ x 1 := Iff.rfl

/-- Under `gp.IsValid`, the zero power injection `(0, 0)` belongs to `generatorFeasibleSet gp`. -/
theorem zero_mem_generatorFeasibleSet {gp : GeneratorParams} (hgp : gp.IsValid) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ generatorFeasibleSet gp := by
  rw [mem_generatorFeasibleSet_iff]; simp only [PiLp.zero_apply, mul_zero, zero_add]
  exact ⟨le_rfl, hgp.2.2.2.2.1, by linarith [hgp.qBar_pos], hgp.qBar_pos.le,
    (gp.rho1_pos hgp).le, (gp.rho2_neg hgp).le⟩
/-- Under `gp.IsValid`, the capability set `generatorFeasibleSet gp` is nonempty. -/
theorem nonempty_generatorFeasibleSet {gp : GeneratorParams} (hgp : gp.IsValid) :
    (generatorFeasibleSet gp).Nonempty := ⟨0, zero_mem_generatorFeasibleSet hgp⟩

private lemma convex_combo_le {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u ≤ c) (hv : v ≤ c) : a * u + b * v ≤ c := by
  calc a * u + b * v ≤ a * c + b * c := by gcongr
    _ = c := by rw [← add_mul, hab, one_mul]

/-- For any generator parameters `gp`, `generatorFeasibleSet gp` is convex. -/
theorem convex_generatorFeasibleSet (gp : GeneratorParams) :
    Convex ℝ (generatorFeasibleSet gp) := by
  intro x hx y hy a b ha hb hab; rw [mem_generatorFeasibleSet_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hx with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi, hx_up, hx_dn⟩
  rcases hy with ⟨hy0_lo, hy0_hi, hy1_lo, hy1_hi, hy_up, hy_dn⟩
  refine ⟨by positivity, convex_combo_le ha hb hab hx0_hi hy0_hi, ?_,
    convex_combo_le ha hb hab hx1_hi hy1_hi, ?_, ?_⟩
  · linarith [convex_combo_le ha hb hab (neg_le_neg hx1_lo) (neg_le_neg hy1_lo)]
  · calc a * x 1 + b * y 1
        ≤ a * (gp.tau1 * x 0 + gp.rho1) + b * (gp.tau1 * y 0 + gp.rho1) := by gcongr
      _ = gp.tau1 * (a * x 0 + b * y 0) + gp.rho1 := by
        nth_rw 3 [← one_mul gp.rho1]; rw [← hab]; ring
  · calc gp.tau2 * (a * x 0 + b * y 0) + gp.rho2
        = a * (gp.tau2 * x 0 + gp.rho2) + b * (gp.tau2 * y 0 + gp.rho2) := by
          nth_rw 1 [← one_mul gp.rho2, ← hab]; ring
      _ ≤ a * x 1 + b * y 1 := by gcongr

private lemma continuous_coord_fin2 (i : Fin 2) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- For any generator parameters `gp`, `generatorFeasibleSet gp` is closed. -/
theorem isClosed_generatorFeasibleSet (gp : GeneratorParams) :
    IsClosed (generatorFeasibleSet gp) := by
  have hc0 := continuous_coord_fin2 0; have hc1 := continuous_coord_fin2 1
  rw [generatorFeasibleSet_def gp]
  exact (isClosed_le continuous_const hc0).inter <| (isClosed_le hc0 continuous_const).inter <|
    (isClosed_le continuous_const hc1).inter <| (isClosed_le hc1 continuous_const).inter <|
    (isClosed_le hc1 ((continuous_const.mul hc0).add continuous_const)).inter <|
    isClosed_le ((continuous_const.mul hc0).add continuous_const) hc1

/-- For any generator parameters `gp`, `generatorFeasibleSet gp` is metrically bounded. -/
theorem isBounded_generatorFeasibleSet (gp : GeneratorParams) :
    Bornology.IsBounded (generatorFeasibleSet gp) := by
  let R : ℝ := max 0 gp.pMax + max 0 gp.qBar
  have hR_nn : 0 ≤ R := add_nonneg (le_max_left 0 gp.pMax) (le_max_left 0 gp.qBar)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R)).subset
    fun x ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi, _, _⟩ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    ← Real.sqrt_sq hR_nn]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : |x 0| ≤ max 0 gp.pMax := (abs_of_nonneg hx0_lo).symm ▸ hx0_hi.trans (le_max_right _ _)
  have h1 : |x 1| ≤ max 0 gp.qBar := (abs_le.mpr ⟨hx1_lo, hx1_hi⟩).trans (le_max_right _ _)
  refine Real.sqrt_le_sqrt ?_
  have hsq0 : (x 0) ^ 2 ≤ (max 0 gp.pMax) ^ 2 :=
    sq_abs (x 0) ▸ pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : (x 1) ^ 2 ≤ (max 0 gp.qBar) ^ 2 :=
    sq_abs (x 1) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcross : 0 ≤ 2 * max 0 gp.pMax * max 0 gp.qBar :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)
  have hexp : R ^ 2 = (max 0 gp.pMax) ^ 2 + (max 0 gp.qBar) ^ 2 +
      2 * max 0 gp.pMax * max 0 gp.qBar := by dsimp only [R]; ring
  linarith

/-- For any generator parameters `gp`, `generatorFeasibleSet gp` is compact. -/
theorem isCompact_generatorFeasibleSet (gp : GeneratorParams) :
    IsCompact (generatorFeasibleSet gp) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_generatorFeasibleSet gp)
    (isBounded_generatorFeasibleSet gp)
/-- For any generator parameters `gp`, `generatorFeasibleSet gp` is complete. -/
theorem isComplete_generatorFeasibleSet (gp : GeneratorParams) :
    IsComplete (generatorFeasibleSet gp) := (isCompact_generatorFeasibleSet gp).isComplete

/-- Canonical strict Slater interior point
$x_{\mathrm{Slater}} = (\tfrac{1}{2} \min(P_g^+, P^{\mathrm{(max)}}_{g,t}), 0)$ of $\mathcal{D}$. -/
@[expose]
noncomputable def generatorSlaterPoint (gp : GeneratorParams) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![min gp.pPlus gp.pMax / 2, 0]
lemma generatorSlaterPoint_def (gp : GeneratorParams) :
    generatorSlaterPoint gp = WithLp.toLp 2 ![min gp.pPlus gp.pMax / 2, 0] := rfl
@[simp, grind =] lemma generatorSlaterPoint_apply_zero (gp : GeneratorParams) :
    generatorSlaterPoint gp 0 = min gp.pPlus gp.pMax / 2 := rfl
@[simp, grind =] lemma generatorSlaterPoint_apply_one (gp : GeneratorParams) :
    generatorSlaterPoint gp 1 = 0 := rfl

/-- Under `gp.HasPosMaxPower`, `generatorSlaterPoint gp` satisfies all six defining inequalities of
`generatorFeasibleSet gp` and the active-power rating bound `x 0 < gp.pBar` strictly. -/
theorem strict_inequalities_generatorSlaterPoint {gp : GeneratorParams} (hgp : gp.HasPosMaxPower) :
    let x := generatorSlaterPoint gp
    0 < x 0 ∧ x 0 < gp.pMax ∧ x 0 < gp.pBar ∧ -gp.qBar < x 1 ∧ x 1 < gp.qBar ∧
      x 1 < gp.tau1 * x 0 + gp.rho1 ∧ gp.tau2 * x 0 + gp.rho2 < x 1 := by
  have hv := hgp.isValid
  have hmin_pos : 0 < min gp.pPlus gp.pMax := lt_min hv.1 hgp.pMax_pos
  have hx0_pos : 0 < generatorSlaterPoint gp 0 := by rw [generatorSlaterPoint_apply_zero]; linarith
  have hx0_lt_pPlus : generatorSlaterPoint gp 0 < gp.pPlus := by
    rw [generatorSlaterPoint_apply_zero]; linarith [min_le_left gp.pPlus gp.pMax]
  have hx0_lt_pMax : generatorSlaterPoint gp 0 < gp.pMax := by
    rw [generatorSlaterPoint_apply_zero]; linarith [min_le_right gp.pPlus gp.pMax]
  have hup : 0 < gp.tau1 * generatorSlaterPoint gp 0 + gp.rho1 := by
    rw [GeneratorParams.rho1_def]
    linarith [mul_nonneg_of_nonpos_of_nonpos (gp.tau1_nonpos hv) (sub_nonpos.mpr hx0_lt_pPlus.le),
      hv.qBar_pos]
  have hdn : gp.tau2 * generatorSlaterPoint gp 0 + gp.rho2 < 0 := by
    rw [gp.tau2_eq_neg_tau1, gp.rho2_eq_neg_rho1]; linarith
  simp only [generatorSlaterPoint_apply_one]
  exact ⟨hx0_pos, hx0_lt_pMax, hx0_lt_pPlus.trans hv.2.1, by linarith [hv.qBar_pos],
    hv.qBar_pos, hup, hdn⟩

/-- Under `gp.HasPosMaxPower`, `generatorSlaterPoint gp` belongs to `generatorFeasibleSet gp`. -/
theorem generatorSlaterPoint_mem {gp : GeneratorParams} (hgp : gp.HasPosMaxPower) :
    generatorSlaterPoint gp ∈ generatorFeasibleSet gp := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := strict_inequalities_generatorSlaterPoint hgp
  exact ⟨h1.le, h2.le, h4.le, h5.le, h6.le, h7.le⟩

/-- Under `gp.HasPosMaxPower`, `generatorSlaterPoint gp` lies in the interior of
`generatorFeasibleSet gp`. -/
theorem generatorSlaterPoint_mem_interior {gp : GeneratorParams} (hgp : gp.HasPosMaxPower) :
    generatorSlaterPoint gp ∈ interior (generatorFeasibleSet gp) := by
  have hc0 := continuous_coord_fin2 0; have hc1 := continuous_coord_fin2 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 0 < y 0 ∧ y 0 < gp.pMax ∧ -gp.qBar < y 1 ∧ y 1 < gp.qBar ∧
      y 1 < gp.tau1 * y 0 + gp.rho1 ∧ gp.tau2 * y 0 + gp.rho2 < y 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hc0).inter <| (isOpen_lt hc0 continuous_const).inter <|
      (isOpen_lt continuous_const hc1).inter <| (isOpen_lt hc1 continuous_const).inter <|
      (isOpen_lt hc1 ((continuous_const.mul hc0).add continuous_const)).inter <|
      isOpen_lt ((continuous_const.mul hc0).add continuous_const) hc1
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := strict_inequalities_generatorSlaterPoint hgp
  exact mem_interior.mpr ⟨U, fun _ ⟨u1, u2, u3, u4, u5, u6⟩ ↦
    ⟨u1.le, u2.le, u3.le, u4.le, u5.le, u6.le⟩, hU_open, ⟨h1, h2, h4, h5, h6, h7⟩⟩

/-! ### 3. Setpoint Projection Objective and Unique Optimal Setpoint -/

/-- Half-squared Euclidean distance objective $f_a(x) = \tfrac{1}{2} \|a - x\|_2^2$. -/
@[expose]
noncomputable def setpointObj (a x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖a - x‖ ^ 2
lemma setpointObj_def (a x : EuclideanSpace ℝ (Fin 2)) :
    setpointObj a x = (1 / 2 : ℝ) * ‖a - x‖ ^ 2 := rfl
@[simp, grind =] lemma setpointObj_self (a : EuclideanSpace ℝ (Fin 2)) : setpointObj a a = 0 := by
  simp [setpointObj_def]
/-- Nonnegativity of `setpointObj a x`. -/
theorem setpointObj_nonneg (a x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ setpointObj a x := by
  rw [setpointObj_def]; positivity

private lemma euclidean_inner_eq_dotProduct_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact quadratic-program decomposition of `setpointObj`:
$\tfrac{1}{2}\|a - x\|_2^2 = (-a)^T x + \tfrac{1}{2} x^T I x + \tfrac{1}{2}\|a\|_2^2$. -/
theorem setpointObj_eq_qpObj_add (a x : EuclideanSpace ℝ (Fin 2)) :
    setpointObj a x =
      Optimization.qpObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (-a.ofLp) x.ofLp +
        (1 / 2 : ℝ) * ‖a‖ ^ 2 := by
  rw [setpointObj_def, Optimization.qpObj_def, norm_sub_sq_real, one_mulVec, neg_dotProduct,
    ← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq x,
    euclidean_inner_eq_dotProduct_fin2 a a, euclidean_inner_eq_dotProduct_fin2 x x,
    euclidean_inner_eq_dotProduct_fin2 a x]; ring

/-- Second-order increment identity for `setpointObj a`:
$f_a(y) - f_a(x) = \langle x - a, y - x \rangle + \tfrac{1}{2}\|y - x\|_2^2$. -/
theorem setpointObj_sub_setpointObj (a x y : EuclideanSpace ℝ (Fin 2)) :
    setpointObj a y - setpointObj a x = ⟪x - a, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [setpointObj_def, setpointObj_def, show a - y = (a - x) - (y - x) by abel, norm_sub_sq_real,
    show x - a = -(a - x) by abel, inner_neg_left]; ring

/-- Strict convexity of `setpointObj a` on `Set.univ`. -/
theorem strictConvexOn_setpointObj (a : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (setpointObj a) := by
  refine ⟨convex_univ, fun x _ y _ hxy t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin 2) := t₁ • x + t₂ • y
  have hx_step : x - z = (-t₂) • (y - x) := by
    dsimp only [z]; rw [show t₁ = 1 - t₂ by linarith, sub_smul, one_smul, neg_smul, smul_sub]; abel
  have hy_step : y - z = t₁ • (y - x) := by
    dsimp only [z]; rw [show t₂ = 1 - t₁ by linarith, sub_smul, one_smul, smul_sub]; abel
  have hx_diff := setpointObj_sub_setpointObj a z x
  have hy_diff := setpointObj_sub_setpointObj a z y
  rw [hx_step, inner_smul_right, norm_smul, Real.norm_of_nonpos (by linarith : -t₂ ≤ 0),
    neg_neg, mul_pow] at hx_diff
  rw [hy_step, inner_smul_right, norm_smul, Real.norm_of_nonneg ht₁.le, mul_pow] at hy_diff
  have hx_eq : setpointObj a x =
      setpointObj a z - t₂ * ⟪z - a, y - x⟫_ℝ + (1 / 2 : ℝ) * (t₂ ^ 2 * ‖y - x‖ ^ 2) := by linarith
  have hy_eq : setpointObj a y =
      setpointObj a z + t₁ * ⟪z - a, y - x⟫_ℝ + (1 / 2 : ℝ) * (t₁ ^ 2 * ‖y - x‖ ^ 2) := by linarith
  have hcomb : t₁ * setpointObj a x + t₂ * setpointObj a y - setpointObj a z =
      (1 / 2 : ℝ) * (t₁ * t₂) * ‖y - x‖ ^ 2 := by
    rw [hx_eq, hy_eq]
    calc t₁ * (setpointObj a z - t₂ * ⟪z - a, y - x⟫_ℝ + 1 / 2 * (t₂ ^ 2 * ‖y - x‖ ^ 2)) +
          t₂ * (setpointObj a z + t₁ * ⟪z - a, y - x⟫_ℝ + 1 / 2 * (t₁ ^ 2 * ‖y - x‖ ^ 2)) -
          setpointObj a z
        = (t₁ + t₂ - 1) * setpointObj a z +
            (1 / 2 : ℝ) * (t₁ * t₂) * (t₁ + t₂) * ‖y - x‖ ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (t₁ * t₂) * ‖y - x‖ ^ 2 := by rw [hsum]; ring
  have hpos : 0 < (1 / 2 : ℝ) * (t₁ * t₂) * ‖y - x‖ ^ 2 :=
    mul_pos (mul_pos (by norm_num) (mul_pos ht₁ ht₂))
      (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy.symm))
  simp only [smul_eq_mul]; dsimp only [z] at hcomb; linarith

/-- Convexity of `setpointObj a` on `Set.univ`. -/
theorem convexOn_setpointObj (a : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (setpointObj a) := (strictConvexOn_setpointObj a).convexOn

/-- Smoothness ($C^n$ for every $n$) of `setpointObj a`. -/
theorem contDiff_setpointObj (a : EuclideanSpace ℝ (Fin 2)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (setpointObj a) := by
  have heq : setpointObj a = fun x ↦ (1 / 2 : ℝ) * ⟪a - x, a - x⟫_ℝ := by
    ext x; rw [setpointObj_def, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul ((contDiff_const.sub contDiff_id).inner ℝ
    (contDiff_const.sub contDiff_id))

/-- Exact Riesz gradient of `setpointObj a` at `x`: `HasGradientAt (setpointObj a) (x - a) x`. -/
theorem hasGradientAt_setpointObj (a x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (setpointObj a) (x - a) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by positivity : 0 < 2 * ε)) fun y hy ↦ ?_
  have hy_lt : ‖y - x‖ < 2 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hrem : setpointObj a y - setpointObj a x - ⟪x - a, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by linarith [setpointObj_sub_setpointObj a x y]
  change ‖setpointObj a y - setpointObj a x - ⟪x - a, y - x⟫_ℝ‖ ≤ ε * ‖y - x‖
  rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖y - x‖ ^ 2 = ((1 / 2 : ℝ) * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (y - x))
@[simp, grind =] theorem gradient_setpointObj (a x : EuclideanSpace ℝ (Fin 2)) :
    gradient (setpointObj a) x = x - a := (hasGradientAt_setpointObj a x).gradient

/-- Unique optimal active-reactive power setpoint $x^* = \Pi_{\mathcal{D}}(a)$ obtained by
projecting the desired setpoint $a$ onto `generatorFeasibleSet gp`. -/
@[expose] noncomputable def optimalSetpoint (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  GameTheory.hilbertProjection (generatorFeasibleSet gp) (nonempty_generatorFeasibleSet hgp)
    (isComplete_generatorFeasibleSet gp) (convex_generatorFeasibleSet gp) a
lemma optimalSetpoint_def (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) :
    optimalSetpoint gp hgp a =
      GameTheory.hilbertProjection (generatorFeasibleSet gp) (nonempty_generatorFeasibleSet hgp)
        (isComplete_generatorFeasibleSet gp) (convex_generatorFeasibleSet gp) a := rfl
/-- The projected setpoint `optimalSetpoint gp hgp a` belongs to `generatorFeasibleSet gp`. -/
theorem optimalSetpoint_mem (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) : optimalSetpoint gp hgp a ∈ generatorFeasibleSet gp :=
  GameTheory.hilbertProjection_mem (generatorFeasibleSet gp) (nonempty_generatorFeasibleSet hgp)
    (isComplete_generatorFeasibleSet gp) (convex_generatorFeasibleSet gp) a
/-- Obtuse-angle variational characterization of `optimalSetpoint` over `generatorFeasibleSet gp`.
-/
theorem inner_sub_optimalSetpoint_le_zero (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ generatorFeasibleSet gp) :
    ⟪a - optimalSetpoint gp hgp a, y - optimalSetpoint gp hgp a⟫_ℝ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero (nonempty_generatorFeasibleSet hgp)
    (isComplete_generatorFeasibleSet gp) (convex_generatorFeasibleSet gp) a hy
/-- Global optimality of `optimalSetpoint gp hgp a` for `setpointObj a`. -/
theorem isMinOn_setpointObj_optimalSetpoint (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (setpointObj a) (generatorFeasibleSet gp) (optimalSetpoint gp hgp a) := by
  intro y hy; change setpointObj a (optimalSetpoint gp hgp a) ≤ setpointObj a y
  have hdiff := setpointObj_sub_setpointObj a (optimalSetpoint gp hgp a) y
  rw [show optimalSetpoint gp hgp a - a = -(a - optimalSetpoint gp hgp a) by abel,
    inner_neg_left] at hdiff
  linarith [inner_sub_optimalSetpoint_le_zero gp hgp a hy,
    show 0 ≤ (1 / 2 : ℝ) * ‖y - optimalSetpoint gp hgp a‖ ^ 2 by positivity]
/-- Unique minimizer characterization of `optimalSetpoint` on `generatorFeasibleSet gp`. -/
theorem eq_optimalSetpoint_iff_isMinOn (gp : GeneratorParams) (hgp : gp.IsValid)
    (a x : EuclideanSpace ℝ (Fin 2)) :
    x = optimalSetpoint gp hgp a ↔
      x ∈ generatorFeasibleSet gp ∧ IsMinOn (setpointObj a) (generatorFeasibleSet gp) x := by
  refine ⟨?_, fun ⟨hx, hmin⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨optimalSetpoint_mem gp hgp a, isMinOn_setpointObj_optimalSetpoint gp hgp a⟩
  · set p := optimalSetpoint gp hgp a
    have hle : setpointObj a x ≤ setpointObj a p := hmin (optimalSetpoint_mem gp hgp a)
    have hdiff := setpointObj_sub_setpointObj a p x
    rw [show p - a = -(a - p) by abel, inner_neg_left] at hdiff
    have hvi := inner_sub_optimalSetpoint_le_zero gp hgp a hx
    have hsq0 : ‖x - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
/-- Any setpoint `a ∈ generatorFeasibleSet gp` is fixed by `optimalSetpoint`. -/
@[simp] theorem optimalSetpoint_eq_self_of_mem {gp : GeneratorParams} (hgp : gp.IsValid)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ generatorFeasibleSet gp) :
    optimalSetpoint gp hgp a = a :=
  GameTheory.hilbertProjection_eq_self (nonempty_generatorFeasibleSet hgp)
    (isComplete_generatorFeasibleSet gp) (convex_generatorFeasibleSet gp) ha
/-- Stampacchia variational-inequality optimality of `optimalSetpoint`. -/
theorem isVariationalInequalitySol_optimalSetpoint (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.IsVariationalInequalitySol (generatorFeasibleSet gp) (gradient (setpointObj a))
      (optimalSetpoint gp hgp a) := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨optimalSetpoint_mem gp hgp a, fun y hy ↦ ?_⟩
  rw [gradient_setpointObj, show optimalSetpoint gp hgp a - a = -(a - optimalSetpoint gp hgp a) by
    abel, inner_neg_left, neg_nonneg]
  exact inner_sub_optimalSetpoint_le_zero gp hgp a hy
/-- Non-expansiveness (`1`-Lipschitz continuity) of `optimalSetpoint gp hgp`. -/
theorem lipschitzWith_one_optimalSetpoint (gp : GeneratorParams) (hgp : gp.IsValid) :
    LipschitzWith 1 (optimalSetpoint gp hgp) :=
  GameTheory.lipschitzWith_one_hilbertProjection (generatorFeasibleSet gp)
    (nonempty_generatorFeasibleSet hgp) (isComplete_generatorFeasibleSet gp)
    (convex_generatorFeasibleSet gp)
/-- Continuity of `optimalSetpoint gp hgp` with respect to the desired setpoint `a`. -/
theorem continuous_optimalSetpoint (gp : GeneratorParams) (hgp : gp.IsValid) :
    Continuous (optimalSetpoint gp hgp) := (lipschitzWith_one_optimalSetpoint gp hgp).continuous

/-! ### 4. Standard-Form Polyhedral Matrices, Validation Profiles, and Row-7 Sign Analysis -/

/-- The literal `7 × 2` matrix $G$ printed in Section 4.1 of `arXiv:2409.09087v1` (entry `(6, 1)`
equal to `+1`). -/
@[expose] noncomputable def literalGeneratorG (gp : GeneratorParams) : Matrix (Fin 7) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![1, 0], ![1, 0], ![0, -1], ![0, 1], ![-gp.tau1, 1], ![gp.tau2, 1]]
lemma literalGeneratorG_def (gp : GeneratorParams) : literalGeneratorG gp =
    Matrix.of ![![-1, 0], ![1, 0], ![1, 0], ![0, -1], ![0, 1], ![-gp.tau1, 1], ![gp.tau2, 1]] :=
  rfl
/-- The sign-repaired `7 × 2` constraint matrix $G$ (entry `(6, 1)` equal to `-1`). -/
@[expose] noncomputable def generatorG (gp : GeneratorParams) : Matrix (Fin 7) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![1, 0], ![1, 0], ![0, -1], ![0, 1], ![-gp.tau1, 1], ![gp.tau2, -1]]
lemma generatorG_def (gp : GeneratorParams) : generatorG gp =
    Matrix.of ![![-1, 0], ![1, 0], ![1, 0], ![0, -1], ![0, 1], ![-gp.tau1, 1], ![gp.tau2, -1]] :=
  rfl
/-- Right-hand side vector $h = (0, \overline{P}_g, P^{\mathrm{(max)}}_{g,t}, \overline{Q}_g,
\overline{Q}_g, \rho^{(1)}_g, -\rho^{(2)}_g)^T \in \mathbb{R}^7$ of the capability inequalities. -/
@[expose] noncomputable def generatorH (gp : GeneratorParams) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![0, gp.pBar, gp.pMax, gp.qBar, gp.qBar, gp.rho1, -gp.rho2]
lemma generatorH_def (gp : GeneratorParams) :
    generatorH gp = WithLp.toLp 2 ![0, gp.pBar, gp.pMax, gp.qBar, gp.qBar, gp.rho1, -gp.rho2] := rfl

@[simp, grind =] lemma generatorH_apply_zero (gp : GeneratorParams) : generatorH gp 0 = 0 := rfl
@[simp, grind =] lemma generatorH_apply_one (gp : GeneratorParams) :
    generatorH gp 1 = gp.pBar := rfl
@[simp, grind =] lemma generatorH_apply_two (gp : GeneratorParams) :
    generatorH gp 2 = gp.pMax := rfl
@[simp, grind =] lemma generatorH_apply_three (gp : GeneratorParams) :
    generatorH gp 3 = gp.qBar := rfl
@[simp, grind =] lemma generatorH_apply_four (gp : GeneratorParams) :
    generatorH gp 4 = gp.qBar := rfl
@[simp, grind =] lemma generatorH_apply_five (gp : GeneratorParams) :
    generatorH gp 5 = gp.rho1 := rfl
@[simp, grind =] lemma generatorH_apply_six (gp : GeneratorParams) :
    generatorH gp 6 = -gp.rho2 := rfl

@[simp, grind =] lemma generatorG_mulVec_zero (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 0 = -v 0 := by simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma generatorG_mulVec_one (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 1 = v 0 := by simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma generatorG_mulVec_two (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 2 = v 0 := by simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma generatorG_mulVec_three (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 3 = -v 1 := by simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma generatorG_mulVec_four (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 4 = v 1 := by simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma generatorG_mulVec_five (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 5 = -gp.tau1 * v 0 + v 1 := by
  simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma generatorG_mulVec_six (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (generatorG gp *ᵥ v) 6 = gp.tau2 * v 0 - v 1 := by
  simp [generatorG_def, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

@[simp, grind =] lemma literalGeneratorG_mulVec_zero (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 0 = -v 0 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma literalGeneratorG_mulVec_one (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 1 = v 0 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma literalGeneratorG_mulVec_two (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 2 = v 0 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma literalGeneratorG_mulVec_three (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 3 = -v 1 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma literalGeneratorG_mulVec_four (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 4 = v 1 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma literalGeneratorG_mulVec_five (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 5 = -gp.tau1 * v 0 + v 1 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma literalGeneratorG_mulVec_six (gp : GeneratorParams) (v : Fin 2 → ℝ) :
    (literalGeneratorG gp *ᵥ v) 6 = gp.tau2 * v 0 + v 1 := by
  simp [literalGeneratorG_def, mulVec, dotProduct, Fin.sum_univ_two]

private lemma forall_fin7_iff {P : Fin 7 → Prop} :
    (∀ i : Fin 7, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ i; fin_cases i <;> assumption

/-- Polyhedron `{x | ∀ i : Fin 7, (generatorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0}` cut out by
the sign-repaired standard-form generator constraints. -/
@[expose] def repairedPolyhedron (gp : GeneratorParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 7, (generatorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0}
lemma repairedPolyhedron_def (gp : GeneratorParams) :
    repairedPolyhedron gp =
      {x | ∀ i : Fin 7, (generatorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0} := rfl
@[simp, grind =] lemma mem_repairedPolyhedron_iff {gp : GeneratorParams}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ repairedPolyhedron gp ↔
      ∀ i : Fin 7, (generatorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0 := Iff.rfl

/-- Equivalence between `repairedPolyhedron gp` and `Optimization.IsQPFeasible` for
`(generatorG gp, (generatorH gp).ofLp)`. -/
theorem mem_repairedPolyhedron_iff_isQPFeasible {gp : GeneratorParams}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ repairedPolyhedron gp ↔
      Optimization.IsQPFeasible (generatorG gp) (generatorH gp).ofLp x.ofLp := by
  rw [mem_repairedPolyhedron_iff, Optimization.isQPFeasible_iff]
  exact forall_congr' fun _ ↦ sub_nonpos

/-- Polyhedron `{x | ∀ i : Fin 7, (literalGeneratorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0}` cut
out by the literal standard-form matrix printed in `arXiv:2409.09087v1`. -/
@[expose] def literalPolyhedron (gp : GeneratorParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 7, (literalGeneratorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0}
lemma literalPolyhedron_def (gp : GeneratorParams) :
    literalPolyhedron gp =
      {x | ∀ i : Fin 7, (literalGeneratorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0} := rfl
@[simp, grind =] lemma mem_literalPolyhedron_iff {gp : GeneratorParams}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ literalPolyhedron gp ↔
      ∀ i : Fin 7, (literalGeneratorG gp *ᵥ x.ofLp) i - (generatorH gp) i ≤ 0 := Iff.rfl

/-- For every `gp : GeneratorParams`, the repaired standard-form polyhedron equals the intersection
of `generatorFeasibleSet gp` with the active-power rating half-space `{x | x 0 ≤ gp.pBar}`. -/
theorem repairedPolyhedron_eq_inter (gp : GeneratorParams) :
    repairedPolyhedron gp = generatorFeasibleSet gp ∩ {x | x 0 ≤ gp.pBar} := by
  ext x
  rw [mem_repairedPolyhedron_iff, forall_fin7_iff, Set.mem_inter_iff, mem_generatorFeasibleSet_iff,
    Set.mem_ofPred_eq]
  simp only [Fin.isValue, generatorG_mulVec_zero, generatorG_mulVec_one, generatorG_mulVec_two,
    generatorG_mulVec_three, generatorG_mulVec_four, generatorG_mulVec_five, generatorG_mulVec_six,
    generatorH_apply_zero, generatorH_apply_one, generatorH_apply_two, generatorH_apply_three,
    generatorH_apply_four, generatorH_apply_five, generatorH_apply_six, sub_zero]
  change (-x 0 ≤ 0 ∧ x 0 - gp.pBar ≤ 0 ∧ x 0 - gp.pMax ≤ 0 ∧ -x 1 - gp.qBar ≤ 0 ∧
    x 1 - gp.qBar ≤ 0 ∧ -gp.tau1 * x 0 + x 1 - gp.rho1 ≤ 0 ∧ gp.tau2 * x 0 - x 1 - -gp.rho2 ≤ 0) ↔ _
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨h0, h2, h3, h4, h5, h6⟩, h1⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩⟩

/-- Whenever `gp.pMax ≤ gp.pBar` (in particular whenever `gp.IsValid`), the repaired standard-form
polyhedron coincides with `generatorFeasibleSet gp`. -/
theorem repairedPolyhedron_eq_generatorFeasibleSet {gp : GeneratorParams}
    (hp : gp.pMax ≤ gp.pBar) : repairedPolyhedron gp = generatorFeasibleSet gp := by
  rw [repairedPolyhedron_eq_inter, inter_eq_left]; exact fun _ hx ↦ hx.2.1.trans hp
/-- Under `gp.IsValid`, `repairedPolyhedron gp = generatorFeasibleSet gp`. -/
theorem repairedPolyhedron_eq_generatorFeasibleSet_of_isValid {gp : GeneratorParams}
    (hgp : gp.IsValid) : repairedPolyhedron gp = generatorFeasibleSet gp :=
  repairedPolyhedron_eq_generatorFeasibleSet hgp.2.2.2.2.2

/-- Under `gp.HasPosMaxPower`, all seven affine constraints in `generatorG gp *ᵥ x - generatorH gp`
are strictly negative at `generatorSlaterPoint gp` (Slater's condition in matrix form). -/
theorem generatorG_mulVec_generatorSlaterPoint_sub_lt_zero {gp : GeneratorParams}
    (hgp : gp.HasPosMaxPower) (i : Fin 7) :
    (generatorG gp *ᵥ (generatorSlaterPoint gp).ofLp) i - (generatorH gp) i < 0 := by
  revert i; rw [forall_fin7_iff]
  obtain ⟨h0, hpMax, hpBar, hqLo, hqHi, hUp, hDn⟩ := strict_inequalities_generatorSlaterPoint hgp
  simp only [Fin.isValue, generatorG_mulVec_zero, generatorG_mulVec_one, generatorG_mulVec_two,
    generatorG_mulVec_three, generatorG_mulVec_four, generatorG_mulVec_five, generatorG_mulVec_six,
    generatorH_apply_zero, generatorH_apply_one, generatorH_apply_two, generatorH_apply_three,
    generatorH_apply_four, generatorH_apply_five, generatorH_apply_six, sub_zero]
  let s := generatorSlaterPoint gp
  change -s 0 < 0 ∧ s 0 - gp.pBar < 0 ∧ s 0 - gp.pMax < 0 ∧ -s 1 - gp.qBar < 0 ∧
    s 1 - gp.qBar < 0 ∧ -gp.tau1 * s 0 + s 1 - gp.rho1 < 0 ∧ gp.tau2 * s 0 - s 1 - -gp.rho2 < 0
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Extraction of the desired setpoint $a = (\theta_0, \theta_1) \in \mathbb{R}^2$ from a
`7`-dimensional KINN parameter vector
$\theta = (a_P, a_Q, \overline{P}_g, P_g^+, \overline{Q}_g, Q_g^+, P^{\mathrm{(max)}}_{g,t})$. -/
@[expose]
noncomputable def setpointOfTheta (θ : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![θ 0, θ 1]
lemma setpointOfTheta_def (θ : EuclideanSpace ℝ (Fin 7)) :
    setpointOfTheta θ = WithLp.toLp 2 ![θ 0, θ 1] := rfl
@[simp, grind =] lemma setpointOfTheta_apply_zero (θ : EuclideanSpace ℝ (Fin 7)) :
    setpointOfTheta θ 0 = θ 0 := rfl
@[simp, grind =] lemma setpointOfTheta_apply_one (θ : EuclideanSpace ℝ (Fin 7)) :
    setpointOfTheta θ 1 = θ 1 := rfl

/-- Extraction of physical generator parameters $(\theta_2, \theta_3, \theta_4, \theta_5, \theta_6)$
from a `7`-dimensional KINN parameter vector. -/
@[expose] def generatorParamsOfTheta (θ : EuclideanSpace ℝ (Fin 7)) : GeneratorParams :=
  ⟨θ 2, θ 3, θ 4, θ 5, θ 6⟩
lemma generatorParamsOfTheta_def (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorParamsOfTheta θ = ⟨θ 2, θ 3, θ 4, θ 5, θ 6⟩ := rfl
@[simp, grind =] lemma generatorParamsOfTheta_pBar (θ : EuclideanSpace ℝ (Fin 7)) :
    (generatorParamsOfTheta θ).pBar = θ 2 := rfl
@[simp, grind =] lemma generatorParamsOfTheta_pPlus (θ : EuclideanSpace ℝ (Fin 7)) :
    (generatorParamsOfTheta θ).pPlus = θ 3 := rfl
@[simp, grind =] lemma generatorParamsOfTheta_qBar (θ : EuclideanSpace ℝ (Fin 7)) :
    (generatorParamsOfTheta θ).qBar = θ 4 := rfl
@[simp, grind =] lemma generatorParamsOfTheta_qPlus (θ : EuclideanSpace ℝ (Fin 7)) :
    (generatorParamsOfTheta θ).qPlus = θ 5 := rfl
@[simp, grind =] lemma generatorParamsOfTheta_pMax (θ : EuclideanSpace ℝ (Fin 7)) :
    (generatorParamsOfTheta θ).pMax = θ 6 := rfl

/-- Support predicate for the uniform KINN batch sampling distribution over `7`-dimensional
parameter vectors $\theta$: $a_P \in [0, 1]$, $a_Q \in [-1, 1]$,
$\overline{P}_g \in [0.2, 0.8]$, $P_g^+ \in (0, \overline{P}_g)$,
$\overline{Q}_g \in [0.2, 0.8]$, $Q_g^+ \in (0, \overline{Q}_g]$, and
$P^{\mathrm{(max)}}_{g,t} \in [0, \overline{P}_g]$. -/
@[expose] def InTrainingSupport (θ : EuclideanSpace ℝ (Fin 7)) : Prop :=
  0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ -1 ≤ θ 1 ∧ θ 1 ≤ 1 ∧ 2 / 10 ≤ θ 2 ∧ θ 2 ≤ 8 / 10 ∧
    0 < θ 3 ∧ θ 3 < θ 2 ∧ 2 / 10 ≤ θ 4 ∧ θ 4 ≤ 8 / 10 ∧ 0 < θ 5 ∧ θ 5 ≤ θ 4 ∧
    0 ≤ θ 6 ∧ θ 6 ≤ θ 2
lemma inTrainingSupport_def (θ : EuclideanSpace ℝ (Fin 7)) :
    InTrainingSupport θ =
      (0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ -1 ≤ θ 1 ∧ θ 1 ≤ 1 ∧ 2 / 10 ≤ θ 2 ∧ θ 2 ≤ 8 / 10 ∧
        0 < θ 3 ∧ θ 3 < θ 2 ∧ 2 / 10 ≤ θ 4 ∧ θ 4 ≤ 8 / 10 ∧ 0 < θ 5 ∧ θ 5 ≤ θ 4 ∧
        0 ≤ θ 6 ∧ θ 6 ≤ θ 2) := rfl
@[simp, grind =] lemma inTrainingSupport_iff {θ : EuclideanSpace ℝ (Fin 7)} :
    InTrainingSupport θ ↔
      0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ -1 ≤ θ 1 ∧ θ 1 ≤ 1 ∧ 2 / 10 ≤ θ 2 ∧ θ 2 ≤ 8 / 10 ∧
        0 < θ 3 ∧ θ 3 < θ 2 ∧ 2 / 10 ≤ θ 4 ∧ θ 4 ≤ 8 / 10 ∧ 0 < θ 5 ∧ θ 5 ≤ θ 4 ∧
        0 ≤ θ 6 ∧ θ 6 ≤ θ 2 := Iff.rfl

/-- Every parameter vector `θ` in `InTrainingSupport` induces valid physical generator parameters
`(generatorParamsOfTheta θ).IsValid`. -/
theorem isValid_generatorParamsOfTheta {θ : EuclideanSpace ℝ (Fin 7)} (hθ : InTrainingSupport θ) :
    (generatorParamsOfTheta θ).IsValid := by
  rcases hθ with ⟨-, -, -, -, -, -, h3_pos, h3_lt, -, -, h5_pos, h5_le, h6_nn, h6_le⟩
  exact ⟨h3_pos, h3_lt, h5_pos, h5_le, h6_nn, h6_le⟩
/-- Every parameter vector `θ` in `InTrainingSupport` with `0 < θ 6` satisfies `HasPosMaxPower`. -/
theorem hasPosMaxPower_generatorParamsOfTheta {θ : EuclideanSpace ℝ (Fin 7)}
    (hθ : InTrainingSupport θ) (hpMax : 0 < θ 6) :
    (generatorParamsOfTheta θ).HasPosMaxPower := ⟨isValid_generatorParamsOfTheta hθ, hpMax⟩

/-- First Gym-ANM validation generator profile `[0.3, 0.2, 0.3, 0.15]` with limit `pMax`. -/
@[expose] noncomputable def generator1Params (pMax : ℝ) : GeneratorParams :=
  ⟨3 / 10, 2 / 10, 3 / 10, 15 / 100, pMax⟩
lemma generator1Params_def (pMax : ℝ) :
    generator1Params pMax = ⟨3 / 10, 2 / 10, 3 / 10, 15 / 100, pMax⟩ := rfl
/-- Exact domain validity characterization for `generator1Params pMax`. -/
theorem isValid_generator1Params {pMax : ℝ} :
    (generator1Params pMax).IsValid ↔ 0 ≤ pMax ∧ pMax ≤ 3 / 10 := by
  rw [GeneratorParams.isValid_iff, generator1Params_def]
  exact ⟨fun ⟨_, _, _, _, h0, h1⟩ ↦ ⟨h0, h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num, h0, h1⟩⟩
/-- Exact `HasPosMaxPower` characterization for `generator1Params pMax`. -/
theorem hasPosMaxPower_generator1Params {pMax : ℝ} :
    (generator1Params pMax).HasPosMaxPower ↔ 0 < pMax ∧ pMax ≤ 3 / 10 := by
  rw [GeneratorParams.hasPosMaxPower_iff, isValid_generator1Params]
  exact ⟨fun ⟨⟨_, hle⟩, hpos⟩ ↦ ⟨hpos, hle⟩, fun ⟨hpos, hle⟩ ↦ ⟨⟨hpos.le, hle⟩, hpos⟩⟩
/-- Upper reactive capability slope `-3 / 2` for the first Gym-ANM validation generator. -/
@[simp, grind =] theorem tau1_generator1Params (pMax : ℝ) : (generator1Params pMax).tau1 = -3 / 2 :=
  by rw [GeneratorParams.tau1_def, generator1Params_def]; norm_num
/-- Upper reactive capability intercept `3 / 5` for the first Gym-ANM validation generator. -/
@[simp, grind =] theorem rho1_generator1Params (pMax : ℝ) : (generator1Params pMax).rho1 = 3 / 5 :=
  by rw [GeneratorParams.rho1_def, tau1_generator1Params, generator1Params_def]; norm_num
/-- Lower reactive capability slope `3 / 2` for the first Gym-ANM validation generator. -/
@[simp, grind =] theorem tau2_generator1Params (pMax : ℝ) : (generator1Params pMax).tau2 = 3 / 2 :=
  by rw [tau2_eq_neg_tau1, tau1_generator1Params]; norm_num
/-- Lower reactive capability intercept `-3 / 5` for the first Gym-ANM validation generator. -/
@[simp, grind =] theorem rho2_generator1Params (pMax : ℝ) : (generator1Params pMax).rho2 = -3 / 5 :=
  by rw [rho2_eq_neg_rho1, rho1_generator1Params]; norm_num

/-- Second Gym-ANM validation generator profile `[0.5, 0.35, 0.5, 0.2]` with limit `pMax`. -/
@[expose] noncomputable def generator2Params (pMax : ℝ) : GeneratorParams :=
  ⟨5 / 10, 35 / 100, 5 / 10, 2 / 10, pMax⟩
lemma generator2Params_def (pMax : ℝ) :
    generator2Params pMax = ⟨5 / 10, 35 / 100, 5 / 10, 2 / 10, pMax⟩ := rfl
/-- Exact domain validity characterization for `generator2Params pMax`. -/
theorem isValid_generator2Params {pMax : ℝ} :
    (generator2Params pMax).IsValid ↔ 0 ≤ pMax ∧ pMax ≤ 5 / 10 := by
  rw [GeneratorParams.isValid_iff, generator2Params_def]
  exact ⟨fun ⟨_, _, _, _, h0, h1⟩ ↦ ⟨h0, h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num, h0, h1⟩⟩
/-- Exact `HasPosMaxPower` characterization for `generator2Params pMax`. -/
theorem hasPosMaxPower_generator2Params {pMax : ℝ} :
    (generator2Params pMax).HasPosMaxPower ↔ 0 < pMax ∧ pMax ≤ 5 / 10 := by
  rw [GeneratorParams.hasPosMaxPower_iff, isValid_generator2Params]
  exact ⟨fun ⟨⟨_, hle⟩, hpos⟩ ↦ ⟨hpos, hle⟩, fun ⟨hpos, hle⟩ ↦ ⟨⟨hpos.le, hle⟩, hpos⟩⟩
/-- Upper reactive capability slope `-2` for the second Gym-ANM validation generator. -/
@[simp, grind =] theorem tau1_generator2Params (pMax : ℝ) : (generator2Params pMax).tau1 = -2 := by
  rw [GeneratorParams.tau1_def, generator2Params_def]; norm_num
/-- Upper reactive capability intercept `6 / 5` for the second Gym-ANM validation generator. -/
@[simp, grind =] theorem rho1_generator2Params (pMax : ℝ) : (generator2Params pMax).rho1 = 6 / 5 :=
  by rw [GeneratorParams.rho1_def, tau1_generator2Params, generator2Params_def]; norm_num
/-- Lower reactive capability slope `2` for the second Gym-ANM validation generator. -/
@[simp, grind =] theorem tau2_generator2Params (pMax : ℝ) : (generator2Params pMax).tau2 = 2 := by
  rw [tau2_eq_neg_tau1, tau1_generator2Params]; norm_num
/-- Lower reactive capability intercept `-6 / 5` for the second Gym-ANM validation generator. -/
@[simp, grind =] theorem rho2_generator2Params (pMax : ℝ) : (generator2Params pMax).rho2 = -6 / 5 :=
  by rw [rho2_eq_neg_rho1, rho1_generator2Params]; norm_num

/-- **Row-7 duplication identity for `literalGeneratorG`**: because $\tau^{(2)}_g = -\tau^{(1)}_g$
and $\rho^{(2)}_g = -\rho^{(1)}_g$, the seventh scalar residual of `literalGeneratorG gp *ᵥ x - h`
is identically equal to the sixth scalar residual for all `gp` and `x`. -/
theorem erratum1_literalGeneratorG_row6_eq_row5 (gp : GeneratorParams)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (literalGeneratorG gp *ᵥ x.ofLp) 6 - (generatorH gp) 6 =
      (literalGeneratorG gp *ᵥ x.ofLp) 5 - (generatorH gp) 5 := by
  rw [literalGeneratorG_mulVec_six, literalGeneratorG_mulVec_five, generatorH_apply_six,
    generatorH_apply_five, gp.tau2_eq_neg_tau1, gp.rho2_eq_neg_rho1]; ring

/-- Explicit coordinate description of `literalPolyhedron gp`, showing that the lower sloped
capability constraint $\tau^{(2)}_g P + \rho^{(2)}_g \le Q$ is completely absent. -/
theorem literalPolyhedron_eq (gp : GeneratorParams) :
    literalPolyhedron gp =
      {x | 0 ≤ x 0 ∧ x 0 ≤ gp.pBar ∧ x 0 ≤ gp.pMax ∧ -gp.qBar ≤ x 1 ∧ x 1 ≤ gp.qBar ∧
        x 1 ≤ gp.tau1 * x 0 + gp.rho1} := by
  ext x
  rw [mem_literalPolyhedron_iff, forall_fin7_iff, Set.mem_ofPred_eq,
    erratum1_literalGeneratorG_row6_eq_row5 gp x]
  simp only [Fin.isValue, literalGeneratorG_mulVec_zero, literalGeneratorG_mulVec_one,
    literalGeneratorG_mulVec_two, literalGeneratorG_mulVec_three, literalGeneratorG_mulVec_four,
    literalGeneratorG_mulVec_five, generatorH_apply_zero, generatorH_apply_one,
    generatorH_apply_two, generatorH_apply_three, generatorH_apply_four, generatorH_apply_five,
    sub_zero]
  change (-x 0 ≤ 0 ∧ x 0 - gp.pBar ≤ 0 ∧ x 0 - gp.pMax ≤ 0 ∧ -x 1 - gp.qBar ≤ 0 ∧
    x 1 - gp.qBar ≤ 0 ∧ -gp.tau1 * x 0 + x 1 - gp.rho1 ≤ 0 ∧
      -gp.tau1 * x 0 + x 1 - gp.rho1 ≤ 0) ↔ _
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩⟩

/-- **Concrete validation-generator counterexample to `literalPolyhedron = generatorFeasibleSet`**:
for `gp = generator1Params (3 / 10)` (with $\theta = (0, 0, 0.3, 0.2, 0.3, 0.15, 0.3)$ in
`InTrainingSupport` and `gp.HasPosMaxPower`), $x = (3 / 10, -1 / 4)$ belongs to
`literalPolyhedron gp` yet violates $\tau^{(2)}_g P + \rho^{(2)}_g = -3 / 20 \le Q$ in
`generatorFeasibleSet gp`, whence `literalPolyhedron gp ≠ generatorFeasibleSet gp`. -/
theorem erratum1_literalPolyhedron_ne_generatorFeasibleSet_gen1 :
    let gp := generator1Params (3 / 10)
    let θ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![0, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, -1 / 4]
    gp.HasPosMaxPower ∧ InTrainingSupport θ ∧ generatorParamsOfTheta θ = gp ∧
      x ∈ literalPolyhedron gp ∧ x ∉ generatorFeasibleSet gp ∧
      literalPolyhedron gp ≠ generatorFeasibleSet gp := by
  intro gp θ x
  have hpos : gp.HasPosMaxPower := by rw [hasPosMaxPower_generator1Params]; norm_num
  have hθ : InTrainingSupport θ := by
    rw [inTrainingSupport_iff]
    change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧
      2 / 10 ≤ (3 / 10 : ℝ) ∧ (3 / 10 : ℝ) ≤ 8 / 10 ∧ 0 < (2 / 10 : ℝ) ∧ (2 / 10 : ℝ) < 3 / 10 ∧
      2 / 10 ≤ (3 / 10 : ℝ) ∧ (3 / 10 : ℝ) ≤ 8 / 10 ∧ 0 < (15 / 100 : ℝ) ∧ (15 / 100 : ℝ) ≤ 3 / 10 ∧
      0 ≤ (3 / 10 : ℝ) ∧ (3 / 10 : ℝ) ≤ 3 / 10
    norm_num
  have hx_lit : x ∈ literalPolyhedron gp := by
    rw [literalPolyhedron_eq]
    simp only [Set.mem_ofPred_eq, tau1_generator1Params, rho1_generator1Params, gp]
    rw [generator1Params_def]
    change 0 ≤ (3 / 10 : ℝ) ∧ (3 / 10 : ℝ) ≤ 3 / 10 ∧ (3 / 10 : ℝ) ≤ 3 / 10 ∧
      -(3 / 10 : ℝ) ≤ -1 / 4 ∧ (-1 / 4 : ℝ) ≤ 3 / 10 ∧ (-1 / 4 : ℝ) ≤ (-3 / 2) * (3 / 10) + 3 / 5
    norm_num
  have hx_not_feas : x ∉ generatorFeasibleSet gp := by
    rw [mem_generatorFeasibleSet_iff]; simp only [tau2_generator1Params, rho2_generator1Params, gp]
    rintro ⟨-, -, -, -, -, hdn⟩
    change (3 / 2 : ℝ) * (3 / 10) + (-3 / 5) ≤ -1 / 4 at hdn; norm_num at hdn
  exact ⟨hpos, hθ, rfl, hx_lit, hx_not_feas, fun heq ↦ hx_not_feas (heq ▸ hx_lit)⟩

/-- General non-equivalence criterion: for every valid generator parameter tuple with active
reactive-power sloping (`gp.qPlus < gp.qBar` and `gp.pPlus < gp.pMax`), `(gp.pMax, -gp.qBar)` lies
in `literalPolyhedron gp` yet outside `generatorFeasibleSet gp`. -/
theorem erratum1_literalPolyhedron_ne_generatorFeasibleSet_of_lt {gp : GeneratorParams}
    (hgp : gp.IsValid) (hq : gp.qPlus < gp.qBar) (hp : gp.pPlus < gp.pMax) :
    literalPolyhedron gp ≠ generatorFeasibleSet gp := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![gp.pMax, -gp.qBar]
  have hx0 : x 0 = gp.pMax := rfl
  have hx1 : x 1 = -gp.qBar := rfl
  have htau1_pMax : gp.qPlus ≤ gp.tau1 * gp.pMax + gp.rho1 := by
    have pbar_val := gp.tau1_mul_pBar_add_rho1 hgp.pPlus_ne_pBar
    linarith [mul_le_mul_of_nonpos_left hgp.2.2.2.2.2 (gp.tau1_nonpos hgp)]
  have hx_lit : x ∈ literalPolyhedron gp := by
    rw [literalPolyhedron_eq, Set.mem_ofPred_eq, hx0, hx1]
    exact ⟨hgp.2.2.2.2.1, hgp.2.2.2.2.2, le_rfl, le_rfl, by linarith [hgp.qBar_pos],
      by linarith [hgp.qBar_pos, hgp.2.2.1]⟩
  have htau2_pos : 0 < gp.tau2 := by
    rw [GeneratorParams.tau2_def]; exact div_pos (sub_pos.mpr hq) hgp.pBar_sub_pPlus_pos
  have hx_not_feas : x ∉ generatorFeasibleSet gp := by
    rw [mem_generatorFeasibleSet_iff, hx0, hx1]; rintro ⟨-, -, -, -, -, hdn⟩
    rw [GeneratorParams.rho2_def] at hdn; linarith [mul_pos htau2_pos (sub_pos.mpr hp)]
  exact fun heq ↦ hx_not_feas (heq ▸ hx_lit)

end Papers.arxiv_2409_09087
