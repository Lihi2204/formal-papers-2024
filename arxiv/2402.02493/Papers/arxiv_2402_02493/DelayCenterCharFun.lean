module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2402_02493.SubspaceSwitchingODE
public import Papers.arxiv_2402_02493.SwitchingDiffusion

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Delay-Center Characteristic Function Closed Form, Asymptotics, and Joint Realization

Formalizes the second half of Subsection 4.4 (lines 671–777) of Valery Doobko and Elena
Karachanskaya, *Indicator Random Processes and its Application for Modeling Open Stochastic Systems*
(`arXiv:2402.02493v1`), covering:

1. Exact identification of the one-dimensional driftless delay-center characteristic function
   $J_1(t)$ from Subsection 4.2 (`delayCenterDriftlessCharFun`) with the $(\beta, 0)$
   specialization of the two-dimensional subspace-switching characteristic function
   (`subspaceSwitchingCharFun` / `subspaceSwitchingRealCharFun`), the coefficient reduction
   `\label{2030}`, the second-order differential equation `\label{2032}`, and the initial
   conditions $J_1(0) = 1$, $J_1'(0) = -\frac{1}{2}\beta^2 b^2$.
2. Discriminant positivity, characteristic roots, explicit repaired closed-form solutions for both
   $J_1(t)$ and the general two-dimensional characteristic function $J(t)$ (line 776), strict
   positivity $J_1(t) > 0$ for all $t \ge 0$ (line 774), and exponential decay
   $\lim_{t \to \infty} J_1(t) = 0$ for $r > 0$, $b \ne 0$, $\beta \ne 0$ (line 719) together with
   sharpness at $b = 0$ or $\beta = 0$.
3. Source erratum witness (`erratum3_delayCenter_paper_solution_ne`) demonstrating on a concrete
   joint Poisson–Wiener probability space ($r = 1$, $b = 1$, $\beta = 2$, $t = 2$) that the printed
   closed-form formula on lines 762–765 (which omits the factor $1/2$ in the quadratic roots and
   differentiates $J_1$ without $t$-differentiation on lines 736–755) disagrees with the genuine
   characteristic function $J_1(t)$ and fails both `\label{2032}` and
   $J_1'(0) = -\frac{1}{2}\beta^2 b^2$.
4. Joint intended-domain realization (`exists_subspaceSwitching_and_delayCenter_model`) on a single
   product Poisson–Wiener probability space satisfying all hypotheses of the subspace-switching and
   delay-center theorems simultaneously.

## Main declarations

- **Delay-center ODE reduction and initial conditions**:
  `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_eq_subspaceSwitchingCharFun`,
  `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_eq_subspaceSwitchingRealCharFun`,
  `Papers.arxiv_2402_02493.subspaceSwitching_ode_coeff_specialize`,
  `Papers.arxiv_2402_02493.delayCenterRealCharFun_ode_Ici`,
  `Papers.arxiv_2402_02493.delayCenterRealCharFun_ode_Ioi`,
  `Papers.arxiv_2402_02493.delayCenterRealCharFun_initial_conditions`,
  `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_ode_Ici`.
- **Discriminant, characteristic roots, and repaired closed-form solutions**:
  `Papers.arxiv_2402_02493.delayCenterDiscriminant`,
  `Papers.arxiv_2402_02493.delayCenterDiscriminant_sq`,
  `Papers.arxiv_2402_02493.delayCenterDiscriminant_pos`,
  `Papers.arxiv_2402_02493.delayCenter_quarter_sq_gt_discriminant_sq_iff`,
  `Papers.arxiv_2402_02493.delayCenterRootPlus`,
  `Papers.arxiv_2402_02493.delayCenterRootMinus`,
  `Papers.arxiv_2402_02493.delayCenterRootPlus_neg`,
  `Papers.arxiv_2402_02493.delayCenterRootMinus_neg`,
  `Papers.arxiv_2402_02493.delayCenterClosedForm`,
  `Papers.arxiv_2402_02493.delayCenterClosedForm_pos`,
  `Papers.arxiv_2402_02493.delayCenterRealCharFun_eq_closedForm`,
  `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_eq_closedForm`,
  `Papers.arxiv_2402_02493.tendsto_delayCenterRealCharFun_atTop_zero`,
  `Papers.arxiv_2402_02493.delayCenterRealCharFun_eq_one_of_mul_eq_zero`,
  `Papers.arxiv_2402_02493.subspaceSwitchingDiscriminant`,
  `Papers.arxiv_2402_02493.subspaceSwitchingClosedForm`,
  `Papers.arxiv_2402_02493.subspaceSwitchingClosedForm_zero_right`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_eq_closedForm`,
  `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_eq_closedForm`.
- **Source erratum witness and joint Poisson–Wiener model**:
  `Papers.arxiv_2402_02493.erratum3_delayCenter_paper_solution_ne`,
  `Papers.arxiv_2402_02493.exists_subspaceSwitching_and_delayCenter_model`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`, Subsection 4.4, lines 671–777):
  - Eq. (28), Eq. (29), lines 683–699, 723:
    `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_eq_subspaceSwitchingCharFun`,
    `Papers.arxiv_2402_02493.subspaceSwitching_ode_coeff_specialize`,
    `Papers.arxiv_2402_02493.delayCenterRealCharFun_ode_Ici`,
    `Papers.arxiv_2402_02493.delayCenterRealCharFun_ode_Ioi`,
    `Papers.arxiv_2402_02493.delayCenterRealCharFun_initial_conditions`.
  - Lines 700–719:
    `Papers.arxiv_2402_02493.delayCenterDiscriminant_sq`,
    `Papers.arxiv_2402_02493.delayCenterDiscriminant_pos`,
    `Papers.arxiv_2402_02493.delayCenter_quarter_sq_gt_discriminant_sq_iff`,
    `Papers.arxiv_2402_02493.tendsto_delayCenterRealCharFun_atTop_zero`.
  - Lines 712–776:
    `Papers.arxiv_2402_02493.delayCenterClosedForm`,
    `Papers.arxiv_2402_02493.delayCenterClosedForm_pos`,
    `Papers.arxiv_2402_02493.delayCenterRealCharFun_eq_closedForm`,
    `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_eq_closedForm`,
    `Papers.arxiv_2402_02493.subspaceSwitchingClosedForm`,
    `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_eq_closedForm`,
    `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_eq_closedForm`,
    `Papers.arxiv_2402_02493.erratum3_delayCenter_paper_solution_ne`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_02493

/-! ### Delay-center specialization and ODE (`\label{2030}`, `\label{2032}`) -/

section DelayCenterSpecialization

/-- The one-dimensional driftless delay-center characteristic function with constant volatility `b`
and frequency `β` coincides identically with the `(β, 0)` specialization of the two-dimensional
subspace-switching characteristic function. -/
theorem delayCenterDriftlessCharFun_eq_subspaceSwitchingCharFun {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (M : ℝ≥0 → Ω → ℕ) (b β : ℝ) (t : ℝ≥0) :
    delayCenterDriftlessCharFun hW M (fun _ ↦ b) β t =
      subspaceSwitchingCharFun hW M b β 0 t := by
  let _ : MeasurableSpace Ω := mΩ
  simp [delayCenterDriftlessCharFun_apply, subspaceSwitchingCharFun_apply,
    subspaceSwitchingX_apply, mul_assoc]

/-- When `(w, M)` is a filtered Brownian motion with almost surely continuous paths and `M` is
jointly `(borel ℝ≥0 × ℱ 0)`-measurable, `delayCenterDriftlessCharFun hW M (fun _ ↦ b) β t` equals
the real conditional-Gaussian expectation `subspaceSwitchingRealCharFun M P b β 0 t`. -/
theorem delayCenterDriftlessCharFun_eq_subspaceSwitchingRealCharFun {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω))
    {M : ℝ≥0 → Ω → ℕ}
    (hM₀ : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (b β : ℝ) (t : ℝ≥0) :
    delayCenterDriftlessCharFun hW M (fun _ ↦ b) β t =
      (subspaceSwitchingRealCharFun M P b β 0 (t : ℝ) : ℂ) := by
  rw [delayCenterDriftlessCharFun_eq_subspaceSwitchingCharFun,
    subspaceSwitchingCharFun_eq_real hW hc hM₀ b β 0 t]

/-- Algebraic coefficient specialization (`\label{2030}`): the symmetric ODE coefficients of
Equation `(2022)` reduce under both `(α, β) = (β, 0)` and `(α, β) = (0, β)` to
`(1/2)(β² b² + 4r)` and `(1/2) r β² b²`. -/
theorem subspaceSwitching_ode_coeff_specialize (r b β : ℝ) :
    ((1 / 2 : ℝ) * (4 * r + (β ^ 2 + (0 : ℝ) ^ 2) * b ^ 2) =
        (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) ∧
      (1 / 2 : ℝ) * (r * β ^ 2 + (1 / 2 : ℝ) * β ^ 2 * (0 : ℝ) ^ 2 * b ^ 2 + r * (0 : ℝ) ^ 2) *
          b ^ 2 =
        (1 / 2 : ℝ) * r * β ^ 2 * b ^ 2) ∧
    ((1 / 2 : ℝ) * (4 * r + ((0 : ℝ) ^ 2 + β ^ 2) * b ^ 2) =
        (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) ∧
      (1 / 2 : ℝ) * (r * (0 : ℝ) ^ 2 + (1 / 2 : ℝ) * (0 : ℝ) ^ 2 * β ^ 2 * b ^ 2 + r * β ^ 2) *
          b ^ 2 =
        (1 / 2 : ℝ) * r * β ^ 2 * b ^ 2) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **Equation `(2032)` on `[0, ∞)`**: for a homogeneous Poisson process `M` of rate `r`, the
delay-center real characteristic function `J₁(t) = subspaceSwitchingRealCharFun M P b β 0 t`
satisfies `J₁''(t) + (1/2)(β² b² + 4r) J₁'(t) + (1/2) r β² b² J₁(t) = 0` within `Set.Ici 0`. -/
theorem delayCenterRealCharFun_ode_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM : IsHomogeneousPoissonProcess M r P)
    (b β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let J₁ := subspaceSwitchingRealCharFun M P b β 0
    derivWithin (derivWithin J₁ (Ici 0)) (Ici 0) t +
      (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * (r : ℝ)) * derivWithin J₁ (Ici 0) t +
      (1 / 2 : ℝ) * (r : ℝ) * β ^ 2 * b ^ 2 * J₁ t = 0 := by
  intro J₁
  have hode := subspaceSwitchingRealCharFun_ode_Ici hM b β 0 ht
  dsimp only [J₁]
  linear_combination hode

/-- **Equation `(2032)` on `(0, ∞)`** with two-sided derivatives: for `t > 0`,
`J₁''(t) + (1/2)(β² b² + 4r) J₁'(t) + (1/2) r β² b² J₁(t) = 0`. -/
theorem delayCenterRealCharFun_ode_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM : IsHomogeneousPoissonProcess M r P)
    (b β : ℝ) {t : ℝ} (ht : 0 < t) :
    let J₁ := subspaceSwitchingRealCharFun M P b β 0
    deriv (deriv J₁) t +
      (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * (r : ℝ)) * deriv J₁ t +
      (1 / 2 : ℝ) * (r : ℝ) * β ^ 2 * b ^ 2 * J₁ t = 0 := by
  intro J₁
  have hode := subspaceSwitchingRealCharFun_ode_Ioi hM b β 0 ht
  dsimp only [J₁]
  linear_combination hode

/-- **Initial conditions for `J₁(t)`** (line 723): `J₁(0) = 1` and right-derivative
`J₁'(0) = -(1/2) β² b²` when `M` is a homogeneous Poisson process. -/
theorem delayCenterRealCharFun_initial_conditions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM : IsHomogeneousPoissonProcess M r P) (b β : ℝ) :
    subspaceSwitchingRealCharFun M P b β 0 0 = 1 ∧
      derivWithin (subspaceSwitchingRealCharFun M P b β 0) (Ici 0) 0 =
        -(1 / 2 : ℝ) * β ^ 2 * b ^ 2 := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  exact ⟨subspaceSwitchingRealCharFun_zero (P := P) M b β 0,
    derivWithin_subspaceSwitchingRealCharFun_zero hM b β 0⟩

/-- **Complex-valued Equation `(2032)`** for the genuine Itô delay-center characteristic function
`s ↦ delayCenterDriftlessCharFun hW M (fun _ ↦ b) β s.toNNReal` on `Set.Ici 0`. -/
theorem delayCenterDriftlessCharFun_ode_Ici {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ w P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω)) {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hM_pois : @IsHomogeneousPoissonProcess Ω mΩ M r P)
    (hM₀ : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (b β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let Jc : ℝ → ℂ := fun s ↦ delayCenterDriftlessCharFun hW M (fun _ ↦ b) β s.toNNReal
    derivWithin (derivWithin Jc (Ici 0)) (Ici 0) t +
      ((1 / 2 : ℂ) * ((β : ℂ) ^ 2 * (b : ℂ) ^ 2 + 4 * (r : ℂ))) *
        derivWithin Jc (Ici 0) t +
      ((1 / 2 : ℂ) * (r : ℂ) * (β : ℂ) ^ 2 * (b : ℂ) ^ 2) * Jc t = 0 := by
  intro Jc
  have hJc_eq : Jc = fun s ↦ subspaceSwitchingCharFun hW M b β 0 s.toNNReal := by
    ext s
    exact delayCenterDriftlessCharFun_eq_subspaceSwitchingCharFun hW M b β s.toNNReal
  have hJt : subspaceSwitchingCharFun hW M b β 0 t.toNNReal = Jc t :=
    (congrFun hJc_eq t).symm
  have hode := subspaceSwitchingCharFun_ode_Ici hW hc hM_pois hM₀ b β 0 ht
  dsimp only at hode
  rw [← hJc_eq, hJt, Complex.ofReal_zero] at hode
  linear_combination hode

end DelayCenterSpecialization

/-! ### Discriminant, characteristic roots, and ODE closed-form engine -/

section ClosedFormSolutions

/-- Radical discriminant `√((1/4) β⁴ b⁴ + 4 r²)` appearing in the characteristic roots of
Equation `(2032)` (lines 703–715). -/
def delayCenterDiscriminant (r b β : ℝ) : ℝ :=
  √((1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2)

/-- Function-level unfolding lemma for `delayCenterDiscriminant`. -/
theorem delayCenterDiscriminant_def :
    delayCenterDiscriminant = fun r b β ↦ √((1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `delayCenterDiscriminant`. -/
@[simp, grind =]
theorem delayCenterDiscriminant_apply (r b β : ℝ) :
    delayCenterDiscriminant r b β = √((1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2) :=
  rfl

/-- Algebraic discriminant identity (lines 703–706):
`(1/4)(β² b² + 4r)² - 2r β² b² = (1/4) β⁴ b⁴ + 4r²`, matching `(delayCenterDiscriminant r b β)²`. -/
theorem delayCenterDiscriminant_sq (r b β : ℝ) :
    (1 / 4 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) ^ 2 - 2 * r * β ^ 2 * b ^ 2 =
      (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2 ∧
    (delayCenterDiscriminant r b β) ^ 2 = (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2 := by
  refine ⟨by ring, ?_⟩
  rw [delayCenterDiscriminant_apply, Real.sq_sqrt (by positivity)]

/-- Strict positivity of `delayCenterDiscriminant r b β` whenever `r ≠ 0` (in particular `r > 0`,
line 706). -/
theorem delayCenterDiscriminant_pos {r : ℝ} (hr : r ≠ 0) (b β : ℝ) :
    0 < delayCenterDiscriminant r b β := by
  rw [delayCenterDiscriminant_apply]
  have hr2 : 0 < 4 * r ^ 2 := by positivity
  have hb4 : 0 ≤ (1 / 4 : ℝ) * β ^ 4 * b ^ 4 := by positivity
  exact Real.sqrt_pos.mpr (by linarith)

/-- Sharp characterization of the strict inequality `(1/4)(β² b² + 4r)² > (1/4) β⁴ b⁴ + 4r²`
used on line 719: for `r > 0`, strict inequality holds if and only if `β ≠ 0` and `b ≠ 0`. -/
theorem delayCenter_quarter_sq_gt_discriminant_sq_iff {r : ℝ} (hr : 0 < r) (b β : ℝ) :
    (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2 < (1 / 4 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) ^ 2 ↔
      β ≠ 0 ∧ b ≠ 0 := by
  have hdiff : (1 / 4 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) ^ 2 -
      ((1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2) = 2 * r * β ^ 2 * b ^ 2 := by ring
  rw [← sub_pos, hdiff]
  constructor
  · intro hpos
    refine ⟨fun hβ ↦ ?_, fun hb ↦ ?_⟩
    · simp [hβ] at hpos
    · simp [hb] at hpos
  · rintro ⟨hβ, hb⟩
    positivity

/-- Upper characteristic root `ρ₊ = (-(1/2)(β² b² + 4r) + √((1/4) β⁴ b⁴ + 4r²)) / 2` of
`ρ² + (1/2)(β² b² + 4r) ρ + (1/2) r β² b² = 0`. -/
def delayCenterRootPlus (r b β : ℝ) : ℝ :=
  (-(1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) + delayCenterDiscriminant r b β) / 2

/-- Function-level unfolding lemma for `delayCenterRootPlus`. -/
theorem delayCenterRootPlus_def :
    delayCenterRootPlus = fun r b β ↦
      (-(1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) + delayCenterDiscriminant r b β) / 2 :=
  rfl

/-- Pointwise evaluation formula for `delayCenterRootPlus`. -/
@[simp, grind =]
theorem delayCenterRootPlus_apply (r b β : ℝ) :
    delayCenterRootPlus r b β =
      (-(1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) + delayCenterDiscriminant r b β) / 2 :=
  rfl

/-- Lower characteristic root `ρ₋ = (-(1/2)(β² b² + 4r) - √((1/4) β⁴ b⁴ + 4r²)) / 2` of
`ρ² + (1/2)(β² b² + 4r) ρ + (1/2) r β² b² = 0`. -/
def delayCenterRootMinus (r b β : ℝ) : ℝ :=
  (-(1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) - delayCenterDiscriminant r b β) / 2

/-- Function-level unfolding lemma for `delayCenterRootMinus`. -/
theorem delayCenterRootMinus_def :
    delayCenterRootMinus = fun r b β ↦
      (-(1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) - delayCenterDiscriminant r b β) / 2 :=
  rfl

/-- Pointwise evaluation formula for `delayCenterRootMinus`. -/
@[simp, grind =]
theorem delayCenterRootMinus_apply (r b β : ℝ) :
    delayCenterRootMinus r b β =
      (-(1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) - delayCenterDiscriminant r b β) / 2 :=
  rfl

/-- Strict negativity of `delayCenterRootPlus r b β` when `r > 0`, `b ≠ 0`, and `β ≠ 0`. -/
theorem delayCenterRootPlus_neg {r b β : ℝ} (hr : 0 < r) (hb : b ≠ 0) (hβ : β ≠ 0) :
    delayCenterRootPlus r b β < 0 := by
  rw [delayCenterRootPlus_apply, delayCenterDiscriminant_apply]
  have hp : 0 < (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) := by positivity
  have hsq : (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2 <
      ((1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r)) ^ 2 := by
    have h := (delayCenter_quarter_sq_gt_discriminant_sq_iff hr b β).mpr ⟨hβ, hb⟩
    linarith [show ((1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r)) ^ 2 =
      (1 / 4 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) ^ 2 by ring]
  have hsqrt : √((1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2) <
      (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) :=
    (Real.sqrt_lt' hp).mpr hsq
  linarith

/-- Strict negativity of `delayCenterRootMinus r b β` for all `r > 0` and `b, β ∈ ℝ`. -/
theorem delayCenterRootMinus_neg {r : ℝ} (hr : 0 < r) (b β : ℝ) :
    delayCenterRootMinus r b β < 0 := by
  rw [delayCenterRootMinus_apply]
  have hd : 0 < delayCenterDiscriminant r b β := delayCenterDiscriminant_pos hr.ne' b β
  have hp : 0 < (1 / 2 : ℝ) * (β ^ 2 * b ^ 2 + 4 * r) := by positivity
  linarith

/-- Repaired closed-form solution `C₁ exp(ρ₊ t) + C₂ exp(ρ₋ t)` for the one-dimensional
delay-center characteristic function Cauchy problem (`\label{2032}` and line 723). -/
def delayCenterClosedForm (r b β t : ℝ) : ℝ :=
  let D := delayCenterDiscriminant r b β
  (1 / 2 : ℝ) * (1 + (2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) / D) *
      Real.exp (delayCenterRootPlus r b β * t) +
    (1 / 2 : ℝ) * (1 - (2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) / D) *
      Real.exp (delayCenterRootMinus r b β * t)

/-- Function-level unfolding lemma for `delayCenterClosedForm`. -/
theorem delayCenterClosedForm_def :
    delayCenterClosedForm = fun r b β t ↦
      let D := delayCenterDiscriminant r b β
      (1 / 2 : ℝ) * (1 + (2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) / D) *
          Real.exp (delayCenterRootPlus r b β * t) +
        (1 / 2 : ℝ) * (1 - (2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) / D) *
          Real.exp (delayCenterRootMinus r b β * t) :=
  rfl

/-- Pointwise evaluation formula for `delayCenterClosedForm`. -/
@[simp, grind =]
theorem delayCenterClosedForm_apply (r b β t : ℝ) :
    delayCenterClosedForm r b β t =
      (1 / 2 : ℝ) *
          (1 + (2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) / delayCenterDiscriminant r b β) *
          Real.exp (delayCenterRootPlus r b β * t) +
        (1 / 2 : ℝ) *
          (1 - (2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) / delayCenterDiscriminant r b β) *
          Real.exp (delayCenterRootMinus r b β * t) :=
  rfl

/-- Strict positivity `delayCenterClosedForm r b β t > 0` for all `r > 0`, `b, β, t ∈ ℝ`
(cf. line 774). -/
theorem delayCenterClosedForm_pos {r : ℝ} (hr : 0 < r) (b β t : ℝ) :
    0 < delayCenterClosedForm r b β t := by
  rw [delayCenterClosedForm_apply]
  set D := delayCenterDiscriminant r b β
  have hD_pos : 0 < D := delayCenterDiscriminant_pos hr.ne' b β
  have hD_sq : D ^ 2 = (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2 :=
    (delayCenterDiscriminant_sq r b β).2
  set num := 2 * r - (1 / 2 : ℝ) * β ^ 2 * b ^ 2
  have hnum_sq : num ^ 2 ≤ D ^ 2 := by
    rw [hD_sq]
    have hnonneg : 0 ≤ 2 * r * β ^ 2 * b ^ 2 := by positivity
    dsimp only [num]
    linarith
  have habs : |num| ≤ D := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hD_pos.le]
    exact Real.sqrt_le_sqrt hnum_sq
  have hdiv_ge : -1 ≤ num / D := by
    rw [le_div_iff₀ hD_pos]
    linarith [(abs_le.mp habs).1]
  have hdiv_le : num / D ≤ 1 := by
    rw [div_le_iff₀ hD_pos]
    linarith [(abs_le.mp habs).2]
  have hC₂_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 - num / D) := by linarith
  have hC₁_pos : 0 < (1 / 2 : ℝ) * (1 + num / D) := by
    by_cases hbb : β ^ 2 * b ^ 2 = 0
    · have hnum_eq : num = 2 * r := by dsimp only [num]; linear_combination -(1 / 2 : ℝ) * hbb
      have hD_eq : D = 2 * r := by
        dsimp only [D]
        rw [delayCenterDiscriminant_apply,
          show (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2 = (2 * r) ^ 2 by
            calc (1 / 4 : ℝ) * β ^ 4 * b ^ 4 + 4 * r ^ 2
                = (1 / 4 : ℝ) * (β ^ 2 * b ^ 2) ^ 2 + 4 * r ^ 2 := by ring
              _ = (2 * r) ^ 2 := by rw [hbb]; ring,
          Real.sqrt_sq (by positivity)]
      rw [hnum_eq, hD_eq, div_self (by positivity)]
      norm_num
    · have hbb_pos : 0 < β ^ 2 * b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hbb)
      have hstrict_sq : num ^ 2 < D ^ 2 := by
        rw [hD_sq]
        have hpos_prod : 0 < 2 * r * (β ^ 2 * b ^ 2) := mul_pos (by positivity) hbb_pos
        dsimp only [num]
        linarith
      have habs_lt : |num| < D := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_lt' hD_pos).mpr hstrict_sq
      have hgt : -1 < num / D := by
        rw [lt_div_iff₀ hD_pos]
        linarith [(abs_lt.mp habs_lt).1]
      linarith
  exact add_pos_of_pos_of_nonneg (mul_pos hC₁_pos (Real.exp_pos _))
    (mul_nonneg hC₂_nonneg (Real.exp_pos _).le)

/-- General two-dimensional radical discriminant `√((1/4)(α² - β²)² b⁴ + 4 r²)` for the
subspace-switching characteristic function ODE `\label{2022}` (line 776). -/
def subspaceSwitchingDiscriminant (r b α β : ℝ) : ℝ :=
  √((1 / 4 : ℝ) * (α ^ 2 - β ^ 2) ^ 2 * b ^ 4 + 4 * r ^ 2)

/-- Function-level unfolding lemma for `subspaceSwitchingDiscriminant`. -/
theorem subspaceSwitchingDiscriminant_def :
    subspaceSwitchingDiscriminant =
      fun r b α β ↦ √((1 / 4 : ℝ) * (α ^ 2 - β ^ 2) ^ 2 * b ^ 4 + 4 * r ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `subspaceSwitchingDiscriminant`. -/
@[simp, grind =]
theorem subspaceSwitchingDiscriminant_apply (r b α β : ℝ) :
    subspaceSwitchingDiscriminant r b α β =
      √((1 / 4 : ℝ) * (α ^ 2 - β ^ 2) ^ 2 * b ^ 4 + 4 * r ^ 2) :=
  rfl

/-- Repaired closed-form solution for the general two-dimensional subspace-switching characteristic
function ODE `\label{2022}` obtained by inverse coefficient substitution (line 776). -/
def subspaceSwitchingClosedForm (r b α β t : ℝ) : ℝ :=
  let P₂ := (1 / 2 : ℝ) * (4 * r + (α ^ 2 + β ^ 2) * b ^ 2)
  let D₂ := subspaceSwitchingDiscriminant r b α β
  (1 / 2 : ℝ) * (1 + (2 * r - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) / D₂) *
      Real.exp (((-P₂ + D₂) / 2) * t) +
    (1 / 2 : ℝ) * (1 - (2 * r - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) / D₂) *
      Real.exp (((-P₂ - D₂) / 2) * t)

/-- Function-level unfolding lemma for `subspaceSwitchingClosedForm`. -/
theorem subspaceSwitchingClosedForm_def :
    subspaceSwitchingClosedForm = fun r b α β t ↦
      let P₂ := (1 / 2 : ℝ) * (4 * r + (α ^ 2 + β ^ 2) * b ^ 2)
      let D₂ := subspaceSwitchingDiscriminant r b α β
      (1 / 2 : ℝ) * (1 + (2 * r - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) / D₂) *
          Real.exp (((-P₂ + D₂) / 2) * t) +
        (1 / 2 : ℝ) * (1 - (2 * r - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) / D₂) *
          Real.exp (((-P₂ - D₂) / 2) * t) :=
  rfl

/-- Pointwise evaluation formula for `subspaceSwitchingClosedForm`. -/
@[simp, grind =]
theorem subspaceSwitchingClosedForm_apply (r b α β t : ℝ) :
    subspaceSwitchingClosedForm r b α β t =
      (1 / 2 : ℝ) *
          (1 + (2 * r - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) /
            subspaceSwitchingDiscriminant r b α β) *
          Real.exp (((-((1 / 2 : ℝ) * (4 * r + (α ^ 2 + β ^ 2) * b ^ 2)) +
            subspaceSwitchingDiscriminant r b α β) / 2) * t) +
        (1 / 2 : ℝ) *
          (1 - (2 * r - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) /
            subspaceSwitchingDiscriminant r b α β) *
          Real.exp (((-((1 / 2 : ℝ) * (4 * r + (α ^ 2 + β ^ 2) * b ^ 2)) -
            subspaceSwitchingDiscriminant r b α β) / 2) * t) :=
  rfl

/-- Specializing `(α, β) = (β, 0)` in `subspaceSwitchingClosedForm` recovers
`delayCenterClosedForm` identically. -/
theorem subspaceSwitchingClosedForm_zero_right (r b β t : ℝ) :
    subspaceSwitchingClosedForm r b β 0 t = delayCenterClosedForm r b β t := by
  have hD : subspaceSwitchingDiscriminant r b β 0 = delayCenterDiscriminant r b β := by
    rw [subspaceSwitchingDiscriminant_apply, delayCenterDiscriminant_apply]
    congr 1
    ring
  rw [subspaceSwitchingClosedForm_apply, delayCenterClosedForm_apply, hD,
    delayCenterRootPlus_apply, delayCenterRootMinus_apply]
  congr 1 <;> congr 1
  · congr 2; ring
  · congr 1; ring
  · congr 2; ring
  · congr 1; ring

private lemma is_const_of_hasDerivWithinAt_zero_Ici {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rfl
  · have hcont : ContinuousOn g (Icc 0 t) :=
      ContinuousOn.mono (fun s hs ↦ (hg s hs).continuousWithinAt) Icc_subset_Ici_self
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos hcont
      fun s hs ↦ (hg s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hsub : g t - g 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    exact sub_eq_zero.mp hsub

private lemma first_order_factor_Ici {J J' : ℝ → ℝ} {p q ρ σ : ℝ}
    (hsum : ρ + σ = -p) (hmul : ρ * σ = q)
    (hJ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt J (J' s) (Ici 0) s)
    (hJ' : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt J' (-p * J' s - q * J s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    J' t - ρ * J t = (J' 0 - ρ * J 0) * Real.exp (σ * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-σ * s) * (J' s - ρ * J s)
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-σ * u))
        (-σ * Real.exp (-σ * s)) (Ici 0) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-σ)).exp).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun u ↦ J' u - ρ * J u)
        ((-p * J' s - q * J s) - ρ * J' s) (Ici 0) s :=
      (hJ' s hs).sub ((hJ s hs).const_mul ρ)
    refine (hexp.mul hlin).congr_deriv ?_
    have hp : p = -(ρ + σ) := by linarith
    rw [hp, ← hmul]
    ring
  have hg_eq : g t = g 0 := is_const_of_hasDerivWithinAt_zero_Ici hg_deriv ht
  have hg0 : g 0 = J' 0 - ρ * J 0 := by simp [g]
  have hmul_exp : Real.exp (σ * t) * g t = J' t - ρ * J t := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, show σ * t + -σ * t = 0 by ring, Real.exp_zero, one_mul]
  rw [← hmul_exp, hg_eq, hg0, mul_comm]

private lemma second_order_closed_form_Ici {J J' : ℝ → ℝ} {p q r₁ r₂ : ℝ}
    (hsum : r₁ + r₂ = -p) (hmul : r₁ * r₂ = q) (hne : r₁ ≠ r₂)
    (hJ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt J (J' s) (Ici 0) s)
    (hJ' : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt J' (-p * J' s - q * J s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    J t = ((J' 0 - r₂ * J 0) / (r₁ - r₂)) * Real.exp (r₁ * t) +
      ((r₁ * J 0 - J' 0) / (r₁ - r₂)) * Real.exp (r₂ * t) := by
  have h₁ := first_order_factor_Ici hsum hmul hJ hJ' ht
  have h₂ := first_order_factor_Ici (by linarith : r₂ + r₁ = -p) (by linarith : r₂ * r₁ = q)
    hJ hJ' ht
  have hdiff : (r₁ - r₂) * J t =
      (J' 0 - r₂ * J 0) * Real.exp (r₁ * t) + (r₁ * J 0 - J' 0) * Real.exp (r₂ * t) := by
    linear_combination h₂ - h₁
  have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  calc J t = ((r₁ - r₂) * J t) / (r₁ - r₂) := (mul_div_cancel_left₀ _ hsub_ne).symm
    _ = ((J' 0 - r₂ * J 0) / (r₁ - r₂)) * Real.exp (r₁ * t) +
        ((r₁ * J 0 - J' 0) / (r₁ - r₂)) * Real.exp (r₂ * t) := by rw [hdiff]; ring

/-- **Exact closed-form representation of the two-dimensional subspace-switching characteristic
function** (`main.tex` line 776): for any homogeneous Poisson process `M` of strictly positive rate
`r > 0`, `subspaceSwitchingRealCharFun M P b α β t = subspaceSwitchingClosedForm r b α β t` for all
`t ≥ 0`. -/
theorem subspaceSwitchingRealCharFun_eq_closedForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM : IsHomogeneousPoissonProcess M r P) (hr : 0 < r)
    (b α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    subspaceSwitchingRealCharFun M P b α β t = subspaceSwitchingClosedForm (r : ℝ) b α β t := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let J := subspaceSwitchingRealCharFun M P b α β
  let J' := derivWithin J (Ici 0)
  let P₂ : ℝ := (1 / 2 : ℝ) * (4 * (r : ℝ) + (α ^ 2 + β ^ 2) * b ^ 2)
  let Q₂ : ℝ := (1 / 2 : ℝ) *
    ((r : ℝ) * α ^ 2 + (1 / 2 : ℝ) * α ^ 2 * β ^ 2 * b ^ 2 + (r : ℝ) * β ^ 2) * b ^ 2
  let D₂ : ℝ := subspaceSwitchingDiscriminant (r : ℝ) b α β
  have hD₂_pos : 0 < D₂ := by
    dsimp only [D₂]
    rw [subspaceSwitchingDiscriminant_apply]
    exact Real.sqrt_pos.mpr (by positivity)
  have hD₂_sq : D₂ ^ 2 = (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) ^ 2 * b ^ 4 + 4 * (r : ℝ) ^ 2 := by
    dsimp only [D₂]
    rw [subspaceSwitchingDiscriminant_apply, Real.sq_sqrt (by positivity)]
  let r₁ : ℝ := (-P₂ + D₂) / 2
  let r₂ : ℝ := (-P₂ - D₂) / 2
  have hsum : r₁ + r₂ = -P₂ := by dsimp only [r₁, r₂]; ring
  have hmul : r₁ * r₂ = Q₂ := by
    calc r₁ * r₂ = (P₂ ^ 2 - D₂ ^ 2) / 4 := by dsimp only [r₁, r₂]; ring
      _ = Q₂ := by rw [hD₂_sq]; dsimp only [P₂, Q₂]; ring
  have hne : r₁ ≠ r₂ := by
    have hdiff : r₁ - r₂ = D₂ := by dsimp only [r₁, r₂]; ring
    intro heq
    linarith [sub_eq_zero.mpr heq]
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hJ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt J (J' s) (Ici 0) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hs
    dsimp only [J, J']
    rwa [hd.derivWithin (hu s hs)]
  have hJ'_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt J' (-P₂ * J' s - Q₂ * J s) (Ici 0) s :=
    fun s hs ↦ by
      let μp : ℝ := (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2
      let μm : ℝ := (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2
      have hdJ : ∀ u ∈ Ici (0 : ℝ), J' u = -(μp * J u + μm * subspaceSwitchingAuxK M P b α β u) :=
        fun u hu' ↦ (hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hu').derivWithin
          (hu u hu')
      have h1 := (((hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hs).const_mul μp).add
        ((hasDerivWithinAt_subspaceSwitchingAuxK_Ici hM b α β hs).const_mul μm)).neg
      refine (h1.congr (fun u hu' ↦ hdJ u hu') (hdJ s hs)).congr_deriv ?_
      rw [hdJ s hs]
      dsimp only [P₂, Q₂, μp, μm, J]
      ring
  have hsol := second_order_closed_form_Ici hsum hmul hne hJ_deriv hJ'_deriv ht
  have hJ0 : J 0 = 1 := subspaceSwitchingRealCharFun_zero (P := P) M b α β
  have hJ'0 : J' 0 = -(1 / 2 : ℝ) * α ^ 2 * b ^ 2 :=
    derivWithin_subspaceSwitchingRealCharFun_zero hM b α β
  rw [hJ0, hJ'0] at hsol
  rw [subspaceSwitchingClosedForm_apply]
  have hr_diff : r₁ - r₂ = D₂ := by dsimp only [r₁, r₂]; ring
  rw [hr_diff] at hsol
  have hc₁ : (-(1 / 2 : ℝ) * α ^ 2 * b ^ 2 - r₂ * 1) / D₂ =
      (1 / 2 : ℝ) * (1 + (2 * (r : ℝ) - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) / D₂) := by
    dsimp only [r₂, P₂]
    field_simp [hD₂_pos.ne']
    ring
  have hc₂ : (r₁ * 1 - -(1 / 2 : ℝ) * α ^ 2 * b ^ 2) / D₂ =
      (1 / 2 : ℝ) * (1 - (2 * (r : ℝ) - (1 / 2 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2) / D₂) := by
    dsimp only [r₁, P₂]
    field_simp [hD₂_pos.ne']
    ring
  rw [show subspaceSwitchingRealCharFun M P b α β t = J t from rfl, hsol, hc₁, hc₂]

/-- **Complex-valued two-dimensional closed-form theorem**: for `(W, M)` a filtered Brownian motion
and independent `(borel ℝ≥0 × ℱ 0)`-measurable homogeneous Poisson process of rate `r > 0`,
`subspaceSwitchingCharFun hW M b α β t` equals `subspaceSwitchingClosedForm r b α β t`. -/
theorem subspaceSwitchingCharFun_eq_closedForm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hM_pois : @IsHomogeneousPoissonProcess Ω mΩ M r P) (hr : 0 < r)
    (hM₀ : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (b α β : ℝ) (t : ℝ≥0) :
    subspaceSwitchingCharFun hW M b α β t =
      (subspaceSwitchingClosedForm (r : ℝ) b α β (t : ℝ) : ℂ) := by
  let _ : MeasurableSpace Ω := mΩ
  rw [subspaceSwitchingCharFun_eq_real hW hc hM₀ b α β t,
    subspaceSwitchingRealCharFun_eq_closedForm hM_pois hr b α β t.coe_nonneg]

/-- **Repaired closed-form solution for `J₁(t)`** (lines 712–766): for any homogeneous Poisson
process `M` of rate `r > 0`,
`subspaceSwitchingRealCharFun M P b β 0 t = delayCenterClosedForm r b β t` for all `t ≥ 0`. -/
theorem delayCenterRealCharFun_eq_closedForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM : IsHomogeneousPoissonProcess M r P) (hr : 0 < r)
    (b β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    subspaceSwitchingRealCharFun M P b β 0 t = delayCenterClosedForm (r : ℝ) b β t := by
  rw [subspaceSwitchingRealCharFun_eq_closedForm hM hr b β 0 ht,
    subspaceSwitchingClosedForm_zero_right]

/-- **Repaired closed-form solution for the genuine Itô delay-center characteristic function**
`delayCenterDriftlessCharFun` (Subsection 4.2 line 362 & Subsection 4.4 lines 675–766). -/
theorem delayCenterDriftlessCharFun_eq_closedForm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω))
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM_pois : @IsHomogeneousPoissonProcess Ω mΩ M r P) (hr : 0 < r)
    (hM₀ : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (b β : ℝ) (t : ℝ≥0) :
    delayCenterDriftlessCharFun hW M (fun _ ↦ b) β t =
      (delayCenterClosedForm (r : ℝ) b β (t : ℝ) : ℂ) := by
  let _ : MeasurableSpace Ω := mΩ
  rw [delayCenterDriftlessCharFun_eq_subspaceSwitchingRealCharFun hW hc hM₀ b β t,
    delayCenterRealCharFun_eq_closedForm hM_pois hr b β t.coe_nonneg]

/-- **Asymptotic vanishing `lim_{t → ∞} J₁(t) = 0`** (line 719): when `r > 0`, `b ≠ 0`, and
`β ≠ 0`, both characteristic roots are strictly negative and the delay-center characteristic
function decays exponentially to `0` as `t → ∞`. -/
theorem tendsto_delayCenterRealCharFun_atTop_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hM : IsHomogeneousPoissonProcess M r P) (hr : 0 < r)
    {b β : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) :
    Tendsto (subspaceSwitchingRealCharFun M P b β 0) atTop (𝓝 0) := by
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hρp : delayCenterRootPlus (r : ℝ) b β < 0 := delayCenterRootPlus_neg hr_real hb hβ
  have hρm : delayCenterRootMinus (r : ℝ) b β < 0 := delayCenterRootMinus_neg hr_real b β
  have htend_p : Tendsto (fun t : ℝ ↦ Real.exp (delayCenterRootPlus (r : ℝ) b β * t))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hρp)
  have htend_m : Tendsto (fun t : ℝ ↦ Real.exp (delayCenterRootMinus (r : ℝ) b β * t))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hρm)
  have htend_cf : Tendsto (delayCenterClosedForm (r : ℝ) b β) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) =
        (1 / 2 : ℝ) *
            (1 + (2 * (r : ℝ) - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) /
              delayCenterDiscriminant (r : ℝ) b β) * 0 +
          (1 / 2 : ℝ) *
            (1 - (2 * (r : ℝ) - (1 / 2 : ℝ) * β ^ 2 * b ^ 2) /
              delayCenterDiscriminant (r : ℝ) b β) * 0 := by ring
    rw [delayCenterClosedForm_def, h0]
    exact (htend_p.const_mul _).add (htend_m.const_mul _)
  refine htend_cf.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (delayCenterRealCharFun_eq_closedForm hM hr b β ht).symm

/-- **Sharpness of `b ≠ 0 ∧ β ≠ 0` for asymptotic decay**: whenever `β * b = 0` (i.e., `β = 0` or
`b = 0`), `subspaceSwitchingRealCharFun M P b β 0 t = 1` for every `t : ℝ` on any probability
space, so `lim_{t → ∞} J₁(t) = 1 ≠ 0`. -/
theorem delayCenterRealCharFun_eq_one_of_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : ℝ≥0 → Ω → ℕ) {b β : ℝ} (h : β * b = 0)
    (t : ℝ) :
    subspaceSwitchingRealCharFun M P b β 0 t = 1 := by
  rw [subspaceSwitchingRealCharFun_apply]
  rcases mul_eq_zero.mp h with rfl | rfl
  · have hfac : ∀ ω, subspaceSwitchingFactor M b 0 0 t ω = 1 := fun ω ↦ by
      simp [subspaceSwitchingFactor_apply]
    simp_rw [hfac]
    simp
  · have hfac : ∀ ω, subspaceSwitchingFactor M 0 β 0 t ω = 1 := fun ω ↦ by
      simp [subspaceSwitchingFactor_apply]
    simp_rw [hfac]
    simp

end ClosedFormSolutions

/-! ### Joint Poisson–Wiener intended-domain realization and Source Erratum 3 witness -/

section JointRealizationAndErratum3

private def locallyFiniteNatSet : Set (Measure ℝ≥0) :=
  {μ | ∀ m : ℕ, μ (Ioc 0 (m : ℝ≥0)) < ∞}

private def rcPoissonCount (t : ℝ≥0) (μ : Measure ℝ≥0) : ℕ := by
  classical
  exact if μ ∈ locallyFiniteNatSet then ⌊(μ (Ioc 0 t)).toNNReal⌋₊ else 0

private lemma rightContinuous_rcPoissonCount (μ : Measure ℝ≥0) (t : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ rcPoissonCount s μ) (Ici t) t := by
  classical
  by_cases hμ : μ ∈ locallyFiniteNatSet
  · let k : ℕ := ⌊(μ (Ioc 0 t)).toNNReal⌋₊
    have ht_fin : μ (Ioc 0 t) ≠ ∞ := by
      have hsub : Ioc 0 t ⊆ Ioc 0 (⌈t⌉₊ : ℝ≥0) := Ioc_subset_Ioc_right (Nat.le_ceil t)
      exact ((measure_mono hsub).trans_lt (hμ ⌈t⌉₊)).ne
    have ht_lt : μ (Ioc 0 t) < ((k + 1 : ℕ) : ℝ≥0∞) := by
      have hfl : (μ (Ioc 0 t)).toNNReal < ((k + 1 : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.lt_floor_add_one (μ (Ioc 0 t)).toNNReal
      rw [← ENNReal.coe_toNNReal ht_fin]
      exact_mod_cast hfl
    let S (n : ℕ) : Set ℝ≥0 := Ioc 0 (t + 1 / ((n : ℝ≥0) + 1))
    have hanti : Antitone S := fun m n hmn x hx ↦
      ⟨hx.1, hx.2.trans (add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
        t)⟩
    have hinter : (⋂ n : ℕ, S n) = Ioc 0 t := by
      ext x
      simp only [S, mem_iInter, mem_Ioc]
      refine ⟨fun hx ↦ ⟨(hx 0).1, ?_⟩, fun hx n ↦ ⟨hx.1, hx.2.trans le_self_add⟩⟩
      have hreal : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact NNReal.coe_le_coe.mp (ge_of_tendsto hreal
        (.of_forall fun n ↦ by exact_mod_cast (hx n).2))
    have hS0_fin : μ (S 0) ≠ ∞ := by
      have hsub : S 0 ⊆ Ioc 0 (⌈t + 1⌉₊ : ℝ≥0) :=
        Ioc_subset_Ioc_right (by simpa [S] using Nat.le_ceil (t + 1))
      exact ((measure_mono hsub).trans_lt (hμ ⌈t + 1⌉₊)).ne
    have htend : Tendsto (fun n : ℕ ↦ μ (S n)) atTop (𝓝 (μ (Ioc 0 t))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti
        ⟨0, hS0_fin⟩
    obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds ht_lt)).exists
    have hmem_nhds : Icc t (t + 1 / ((N : ℝ≥0) + 1)) ∈ 𝓝[≥] t :=
      Icc_mem_nhdsGE (lt_add_of_pos_right t (by positivity))
    have hc : ContinuousWithinAt (fun _ : ℝ≥0 ↦ rcPoissonCount t μ) (Ici t) t :=
      continuousWithinAt_const
    refine hc.congr_of_eventuallyEq ?_ rfl
    filter_upwards [hmem_nhds] with s hs
    simp only [rcPoissonCount, hμ, ↓reduceIte]
    have hs_le_SN : μ (Ioc 0 s) ≤ μ (S N) := measure_mono (Ioc_subset_Ioc_right hs.2)
    have hs_lt : μ (Ioc 0 s) < ((k + 1 : ℕ) : ℝ≥0∞) := hs_le_SN.trans_lt hN
    have hs_fin : μ (Ioc 0 s) ≠ ∞ := hs_lt.ne_top
    have h_ge : k ≤ ⌊(μ (Ioc 0 s)).toNNReal⌋₊ :=
      Nat.floor_mono (ENNReal.toNNReal_mono hs_fin (measure_mono (Ioc_subset_Ioc_right hs.1)))
    have h_lt : ⌊(μ (Ioc 0 s)).toNNReal⌋₊ < k + 1 := by
      rw [Nat.floor_lt zero_le]
      have hcast : ((μ (Ioc 0 s)).toNNReal : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞) := by
        rwa [ENNReal.coe_toNNReal hs_fin]
      exact_mod_cast hcast
    omega
  · have hc : ContinuousWithinAt (fun _ : ℝ≥0 ↦ (0 : ℕ)) (Ici t) t := continuousWithinAt_const
    exact hc.congr (fun s _ ↦ by simp [rcPoissonCount, hμ]) (by simp [rcPoissonCount, hμ])

private lemma measurable_rcPoissonCount (t : ℝ≥0) : Measurable (rcPoissonCount t) := by
  classical
  have hm_set : MeasurableSet locallyFiniteNatSet := by
    have heq : locallyFiniteNatSet =
        ⋂ m : ℕ, (fun μ : Measure ℝ≥0 ↦ μ (Ioc 0 (m : ℝ≥0))) ⁻¹' Iio ∞ := by
      ext μ; simp [locallyFiniteNatSet]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ (Measure.measurable_coe measurableSet_Ioc) measurableSet_Iio
  have hfn : rcPoissonCount t = fun μ ↦
      if μ ∈ locallyFiniteNatSet then ⌊(μ (Ioc 0 t)).toNNReal⌋₊ else 0 := by
    ext μ; simp [rcPoissonCount]
  rw [hfn]
  exact Measurable.ite hm_set
    ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor) measurable_const

private lemma prod_boxes_piSystem_and_generateFrom' {α β : Type*}
    (mα : MeasurableSpace α) (mβ : MeasurableSpace β) :
    IsPiSystem (Set.image2 (· ×ˢ ·) {A : Set α | MeasurableSet[mα] A}
      {B : Set β | MeasurableSet[mβ] B}) ∧
    mα.prod mβ = MeasurableSpace.generateFrom
      (Set.image2 (· ×ˢ ·) {A : Set α | MeasurableSet[mα] A}
        {B : Set β | MeasurableSet[mβ] B}) := by
  let _ : MeasurableSpace α := mα
  let _ : MeasurableSpace β := mβ
  exact ⟨isPiSystem_prod, generateFrom_prod.symm⟩

private lemma single_piSystem_and_generateFrom' {α : Type*} (mα : MeasurableSpace α) :
    IsPiSystem {S : Set α | MeasurableSet[mα] S} ∧
      mα = MeasurableSpace.generateFrom {S : Set α | MeasurableSet[mα] S} := by
  let _ : MeasurableSpace α := mα
  exact ⟨MeasurableSpace.isPiSystem_measurableSet, MeasurableSpace.generateFrom_measurableSet.symm⟩

private lemma indep_comap_snd_prod_single {Ω₁ Ω₂ : Type*} {mA mB : MeasurableSpace Ω₂}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hmA : mA ≤ m₂) (hmB : mB ≤ m₂) (hind : Indep mA mB P₂) :
    Indep (MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂) mA) (m₁.prod mB) (P₁.prod P₂) := by
  let mLeft := MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂) mA
  have hle_left : mLeft ≤ m₁.prod m₂ := (Measurable.mono measurable_snd le_rfl hmA).comap_le
  have hle_right : m₁.prod mB ≤ m₁.prod m₂ := MeasurableSpace.prod_mono le_rfl hmB
  obtain ⟨hp1, hg1⟩ := single_piSystem_and_generateFrom' mLeft
  obtain ⟨hp2, hg2⟩ := prod_boxes_piSystem_and_generateFrom' m₁ mB
  refine IndepSets.indep hle_left hle_right hp1 hp2 hg1 hg2 ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨C, hC, rfl⟩ ⟨A, hA, B, hB, rfl⟩
  dsimp only
  have hpre : (Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' C = Set.univ ×ˢ C := by ext ⟨x, y⟩; simp
  have hinter : ((Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' C) ∩ (A ×ˢ B) = A ×ˢ (C ∩ B) := by
    ext ⟨x, y⟩; simp [and_left_comm]
  rw [hinter, hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (hind.indepSet_of_measurableSet hC hB).measure_inter_eq_mul, measure_univ, one_mul,
    mul_left_comm]

/-- **Joint nontrivial intended-domain realization** for the two-dimensional subspace-switching
diffusion and the one-dimensional delay-center model: for every Poisson rate `r : ℝ≥0` and
volatility `b : ℝ`, the product Poisson–Wiener law on
`Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ))` carries a filtered Brownian motion `w` with everywhere
continuous paths and an independent right-continuous homogeneous Poisson process `M` of rate `r`
satisfying `(borel ℝ≥0 × ℱ 0)`-measurability (`hM₀`), predictability (`IsStronglyPredictable ℱ M`),
and `IsOneDimDelayCenterDriftless hW M (fun _ ↦ b) (subspaceSwitchingX hW M b)`. -/
theorem exists_subspaceSwitching_and_delayCenter_model (r : ℝ≥0) (b : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (w : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ w P)
      (M : ℝ≥0 → Ω → ℕ),
      Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ w t ω)) ∧
      @IsHomogeneousPoissonProcess Ω mΩ M r P ∧
      Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
        (Function.uncurry M) ∧
      IsStronglyPredictable ℱ M ∧
      IsOneDimDelayCenterDriftless hW M (fun _ ↦ b) (subspaceSwitchingX hW M b) := by
  classical
  let Λ : Measure ℝ≥0 := (r : ℝ≥0∞) • nnvolume
  have : IsLocallyFiniteMeasure Λ := nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hPi₀ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have : IsProbabilityMeasure Λ.poissonLaw := hPi₀.isProbabilityMeasure
  let P₁ : Measure (Measure ℝ≥0) := Λ.poissonLaw
  let P₂ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P : Measure (Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := P₁.prod P₂
  let ℱW : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
    Filtration.natural gluedWienerProcess fun u ↦
      (measurable_gluedWienerProcess u).stronglyMeasurable
  have hW₀ : IsFilteredPreBrownianReal ℱW gluedWienerProcess P₂ :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural _
  let ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ)))) :=
    { seq t := (inferInstance : MeasurableSpace (Measure ℝ≥0)).prod (ℱW t)
      mono' s t hst := MeasurableSpace.prod_mono le_rfl (ℱW.mono hst)
      le' t := MeasurableSpace.prod_mono le_rfl (ℱW.le t) }
  let w : ℝ≥0 → Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess t ω.2
  have hmp₂ : MeasurePreserving Prod.snd P P₂ := MeasureTheory.measurePreserving_snd
  have hpreW : IsPreBrownianReal w P := ⟨fun I ↦ (hW₀.hasLaw I).comp hmp₂.hasLaw⟩
  have hadaptW : Adapted ℱ w := fun t ↦
    (hW₀.adapted t).comp
      (@measurable_snd (Measure ℝ≥0) (ℕ → C(unitInterval, ℝ)) inferInstance (ℱW t))
  have hW : IsFilteredPreBrownianReal ℱ w P :=
    { toIsPreBrownianReal := hpreW
      adapted := hadaptW
      indep_sub s t hst := by
        have hcomp : w t - w s = (gluedWienerProcess t - gluedWienerProcess s) ∘ Prod.snd := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        have hmΔ : MeasurableSpace.comap (gluedWienerProcess t - gluedWienerProcess s)
            inferInstance ≤ (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
          (((hW₀.adapted t).mono (ℱW.le t) le_rfl).sub
            ((hW₀.adapted s).mono (ℱW.le s) le_rfl)).comap_le
        exact indep_comap_snd_prod_single hmΔ (ℱW.le s) (hW₀.indep_sub hst) }
  let M : ℝ≥0 → Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ)) → ℕ := fun t ω ↦ rcPoissonCount t ω.1
  have hmp₁ : MeasurePreserving Prod.fst P P₁ := MeasureTheory.measurePreserving_fst
  have hPi : IsPoissonRandomMeasure P Prod.fst Λ :=
    hPi₀.of_identDistrib measurable_fst ⟨aemeasurable_id, measurable_fst.aemeasurable, by
      rw [Measure.map_id, hmp₁.map_eq]⟩
  have hae_fin : ∀ᵐ μ ∂P₁, μ ∈ locallyFiniteNatSet :=
    ae_all_iff.mpr fun m : ℕ ↦
      hPi₀.ae_lt_top (A := Ioc 0 (m : ℝ≥0)) measurableSet_Ioc measure_Ioc_lt_top
  have hae_M : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = ⌊(ω.1 (Ioc 0 t)).toNNReal⌋₊ := by
    filter_upwards [hmp₁.quasiMeasurePreserving.ae hae_fin] with ω hω t
    simp [M, rcPoissonCount, hω]
  have hM_pois : IsHomogeneousPoissonProcess M r P :=
    { hasIndepIncrements := fun k ts hts ↦
        (hPi.hasIndepIncrements_nat_count k ts hts).congr fun i ↦ by
          filter_upwards [hae_M] with ω hω; simp only [hω]
      measurable := fun t ↦ (measurable_rcPoissonCount t).comp measurable_fst
      ae_zero := .of_forall fun ω ↦ by
        by_cases h : ω.1 ∈ locallyFiniteNatSet <;> simp [M, rcPoissonCount, h]
      ae_monotone := by
        filter_upwards [hPi.ae_monotone_nat_count, hae_M] with ω hmono hω s t hst
        simpa only [hω] using hmono hst
      hasLaw_sub := fun s u hsu ↦
        (hPi.hasLaw_nat_count_sub_smul_nnvolume hsu).congr (by
          filter_upwards [hae_M] with ω hω; simp only [hω]) }
  have hM_F0 (t : ℝ≥0) : Measurable[ℱ 0] (M t) :=
    (measurable_rcPoissonCount t).comp
      (@measurable_fst (Measure ℝ≥0) (ℕ → C(unitInterval, ℝ)) inferInstance (ℱW 0))
  have hM₀ : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M) :=
    measurable_uncurry_of_measurable_of_rightContinuous hM_F0 fun ω t ↦
      rightContinuous_rcPoissonCount ω.1 t
  have hprod_le_pred : MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0) ≤
      ℱ.predictable := by
    refine sup_le ℱ.measurable_fst_predictable.comap_le ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro A hA
    have hunion : Prod.snd ⁻¹' A = ({(0 : ℝ≥0)} ×ˢ A) ∪ (Ioi (0 : ℝ≥0) ×ˢ A) := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_Ioi]
      rcases eq_zero_or_pos t with rfl | ht
      · simp
      · simp [ht.ne', ht]
    change MeasurableSet[ℱ.predictable] (Prod.snd ⁻¹' A)
    rw [hunion]
    exact (measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hA).union
      (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := 0) hA)
  have hM_pred : IsStronglyPredictable ℱ M :=
    (hM₀.mono hprod_le_pred le_rfl).stronglyMeasurable
  let HX : ℝ≥0 → Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun τ ω ↦ evenParityIndicator (M τ ω) * b
  have hHX_pred : IsStronglyPredictable ℱ HX :=
    ((measurable_of_countable fun n : ℕ ↦ evenParityIndicator n * b).comp
      (hM₀.mono hprod_le_pred le_rfl)).stronglyMeasurable
  have hHX_bi : BrownianIntegrable ℱ P HX := ⟨hHX_pred, fun _ ↦ by
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    exact MemLp.of_bound (hHX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable |b|
      (.of_forall fun p ↦ by
        simp only [HX, Real.norm_eq_abs, abs_mul, Function.uncurry]
        exact mul_le_of_le_one_left (abs_nonneg b)
          ((isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp M
            ).norm_le_one p.1 p.2))⟩
  have hcW : ∀ ω : Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ)), Continuous (fun t ↦ w t ω) :=
    fun ω ↦ continuous_gluedWienerProcess ω.2
  have hy : IsOneDimDelayCenterDriftless hW M (fun _ ↦ b) (subspaceSwitchingX hW M b) := by
    rw [subspaceSwitchingX_def]
    exact isOneDimDelayCenterDriftless_itoIntegral hW (.of_forall hcW) hHX_bi
  have hnt : Nontrivial (Measure ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := by
    have : Nontrivial (Measure ℝ≥0) :=
      ⟨0, Measure.dirac 0, fun h ↦ by
        have := congrArg (fun μ : Measure ℝ≥0 ↦ μ Set.univ) h; simp at this⟩
    infer_instance
  exact ⟨_, inferInstance, P, inferInstance, ℱ, w, hW, M, hnt, hcW, hM_pois, hM₀, hM_pred, hy⟩

/-- **Source Erratum 3 witness (Subsection 4.4, lines 714–765 of `arXiv:2402.02493v1`)**: at
strictly positive parameters `r = 1`, `b = 1`, `β = 2`, `t = 2` on a genuine joint Poisson–Wiener
probability space satisfying all standing assumptions of the delay-center model, the closed-form
expression printed on lines 762–765 of `main.tex` (which omits the outer factor `1/2` in the
characteristic roots and uses `C₂ = ((1/16) r⁻² β⁴ b⁴ + 1)^(-1/2)`) strictly disagrees with both
`subspaceSwitchingRealCharFun M P 1 2 0 2` and `delayCenterDriftlessCharFun hW M (fun _ ↦ 1) 2 2`,
and fails the initial derivative condition `J₁'(0) = -(1/2) β² b²` of line 723. -/
theorem erratum3_delayCenter_paper_solution_ne :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (w : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ w P)
      (M : ℝ≥0 → Ω → ℕ),
      (∀ ω, Continuous (fun t ↦ w t ω)) ∧
      @IsHomogeneousPoissonProcess Ω mΩ M 1 P ∧
      IsOneDimDelayCenterDriftless hW M (fun _ ↦ (1 : ℝ)) (subspaceSwitchingX hW M 1) ∧
      (let J_paper : ℝ → ℝ := fun t ↦
         Real.exp (-(1 / 2 : ℝ) * t * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * (1 : ℝ)) +
             t * √((1 / 4 : ℝ) * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 4 * (1 : ℝ) ^ 2)) +
           (((1 / 16 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 1) ^ (-(1 / 2 : ℝ))) *
             (Real.exp (-(1 / 2 : ℝ) * t * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * (1 : ℝ)) -
                 t * √((1 / 4 : ℝ) * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 4 * (1 : ℝ) ^ 2)) -
               Real.exp (-(1 / 2 : ℝ) * t * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * (1 : ℝ)) +
                 t * √((1 / 4 : ℝ) * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 4 * (1 : ℝ) ^ 2)))
       @subspaceSwitchingRealCharFun Ω mΩ M P 1 2 0 2 ≠ J_paper 2 ∧
       delayCenterDriftlessCharFun hW M (fun _ ↦ (1 : ℝ)) 2 2 ≠ (J_paper 2 : ℂ) ∧
       derivWithin J_paper (Ici 0) 0 ≠ -(1 / 2 : ℝ) * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, w, hW, M, _, hcW, hM_pois, hM₀, _, hy⟩ :=
    exists_subspaceSwitching_and_delayCenter_model 1 1
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨Ω, mΩ, P, hP, ℱ, w, hW, M, hcW, hM_pois, hy, ?_⟩
  intro J_paper
  have h8 : (1 / 4 : ℝ) * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 4 * (1 : ℝ) ^ 2 = 8 := by norm_num
  have h8_lt_9 : √(8 : ℝ) < 3 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)
  have h8_pos : 0 < √(8 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have htrue_eq : subspaceSwitchingRealCharFun M P 1 2 0 2 =
      (1 / 2 : ℝ) * Real.exp (-4 + √8) + (1 / 2 : ℝ) * Real.exp (-4 - √8) := by
    rw [delayCenterRealCharFun_eq_closedForm hM_pois (by norm_num : (0 : ℝ≥0) < 1) 1 2
      (by norm_num : (0 : ℝ) ≤ 2)]
    rw [delayCenterClosedForm_apply, delayCenterRootPlus_apply, delayCenterRootMinus_apply,
      delayCenterDiscriminant_apply]
    push_cast
    rw [h8]
    have hnum0 : (2 * (1 : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2) / √8 = 0 := by
      have : 2 * (1 : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 0 := by norm_num
      rw [this, zero_div]
    rw [hnum0]
    congr 1 <;> congr 1 <;> [norm_num; congr 1; norm_num; congr 1] <;> ring
  have hpaper_lt : J_paper 2 < Real.exp (-8 + 2 * √8) := by
    dsimp only [J_paper]
    rw [h8]
    have hc2_pos : 0 < ((1 / 16 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 1) ^
        (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hexp_diff :
        Real.exp (-(1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * 1) - 2 * √8) <
          Real.exp (-(1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * 1) + 2 * √8) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hmul_neg : (((1 / 16 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 1) ^
        (-(1 / 2 : ℝ))) *
          (Real.exp (-(1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * 1) - 2 * √8) -
            Real.exp (-(1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * 1) + 2 * √8)) < 0 :=
      mul_neg_of_pos_of_neg hc2_pos (sub_neg.mpr hexp_diff)
    have hexp_eq : -(1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * 1) + 2 * √8 =
        -8 + 2 * √8 := by ring
    linarith [show Real.exp (-(1 / 2 : ℝ) * 2 * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * 1) + 2 * √8) =
      Real.exp (-8 + 2 * √8) by rw [hexp_eq]]
  have hexp_gap : Real.exp (-8 + 2 * √8) < (1 / 2 : ℝ) * Real.exp (-4 + √8) := by
    have h2_lt : (2 : ℝ) < Real.exp (4 - √8) := by
      have hlin := Real.add_one_lt_exp (show (4 - √8 : ℝ) ≠ 0 by linarith)
      linarith
    have hpos_e : 0 < Real.exp (-8 + 2 * √8) := Real.exp_pos _
    have hprod : Real.exp (-8 + 2 * √8) * 2 < Real.exp (-8 + 2 * √8) * Real.exp (4 - √8) :=
      mul_lt_mul_of_pos_left h2_lt hpos_e
    rw [← Real.exp_add, show -8 + 2 * √8 + (4 - √8) = -4 + √8 by ring] at hprod
    linarith
  have hreal_ne : subspaceSwitchingRealCharFun M P 1 2 0 2 ≠ J_paper 2 := by
    rw [htrue_eq]
    have hpos_m : 0 < (1 / 2 : ℝ) * Real.exp (-4 - √8) := by positivity
    linarith
  have hcomp_ne : delayCenterDriftlessCharFun hW M (fun _ ↦ (1 : ℝ)) 2 2 ≠ (J_paper 2 : ℂ) := by
    rw [delayCenterDriftlessCharFun_eq_subspaceSwitchingRealCharFun hW (.of_forall hcW) hM₀ 1 2 2]
    push_cast
    exact_mod_cast hreal_ne
  have hderiv_ne :
      derivWithin J_paper (Ici 0) 0 ≠ -(1 / 2 : ℝ) * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 := by
    let c₂ : ℝ :=
      ((1 / 16 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 1) ^ (-(1 / 2 : ℝ))
    let ap : ℝ := -(1 / 2 : ℝ) * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * (1 : ℝ)) + √8
    let am : ℝ := -(1 / 2 : ℝ) * ((2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 4 * (1 : ℝ)) - √8
    have hJp_eq : J_paper = fun t ↦
        Real.exp (ap * t) + c₂ * (Real.exp (am * t) - Real.exp (ap * t)) := by
      ext t
      dsimp only [J_paper, c₂, ap, am]
      rw [h8]
      congr 1
      · congr 1; ring
      · congr 1; congr 1 <;> (congr 1; ring)
    have hdp : HasDerivAt (fun t ↦ Real.exp (ap * t)) ap 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ap).exp
    have hdm : HasDerivAt (fun t ↦ Real.exp (am * t)) am 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul am).exp
    have hd_paper : HasDerivWithinAt J_paper (ap + c₂ * (am - ap)) (Ici 0) 0 := by
      rw [hJp_eq]
      exact (hdp.add ((hdm.sub hdp).const_mul c₂)).hasDerivWithinAt
    rw [hd_paper.derivWithin (uniqueDiffOn_Ici 0 0 (le_refl 0))]
    have hc₂_sq : c₂ ^ 2 = 1 / 2 := by
      dsimp only [c₂]
      rw [show (1 / 16 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ 4 * (1 : ℝ) ^ 4 + 1 = 2 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by norm_num) _
    have hc₂_mul : c₂ * √8 = 2 := by
      have hsq : (c₂ * √8) ^ 2 = 2 ^ 2 := by
        calc (c₂ * √8) ^ 2 = c₂ ^ 2 * (√8) ^ 2 := by ring
          _ = (1 / 2 : ℝ) * 8 := by rw [hc₂_sq, Real.sq_sqrt (by norm_num)]
          _ = 2 ^ 2 := by norm_num
      nlinarith [mul_pos hc₂_pos h8_pos]
    have hval : ap + c₂ * (am - ap) = -8 + √8 := by
      have hdiff_a : am - ap = -2 * √8 := by dsimp only [ap, am]; ring
      have hap_eq : ap = -4 + √8 := by dsimp only [ap]; ring
      rw [hdiff_a, hap_eq]
      calc -4 + √8 + c₂ * (-2 * √8) = -4 + √8 - 2 * (c₂ * √8) := by ring
        _ = -8 + √8 := by rw [hc₂_mul]; ring
    rw [hval]
    linarith
  exact ⟨hreal_ne, hcomp_ne, hderiv_ne⟩

end JointRealizationAndErratum3

end Papers.arxiv_2402_02493

end
end
