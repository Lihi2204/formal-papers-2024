module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Marimuthu, A. Jeeva, Nasir Ali,
   "Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions",
   arXiv:2408.01466 (v1), https://arxiv.org/abs/2408.01466. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Mittag-Leffler Poisson Distribution Series and Univalent Subclasses

Defines the geometric function theory subclasses on the punctured open unit disc
$\mathbb{E} = \{z \in \mathbb{C} : 0 < |z| < 1\}$ and the Mittag-Leffler-type Poisson
distribution series $\mathcal{F}(p,u,v)$, $\mathcal{P}(p,u,v)$ together with their radial
Alexander-type integral transforms $\mathcal{G}(p,u,v)$ and $\mathcal{H}(p,u,v)$.

## Main declarations

- `puncturedUnitDisc`: The punctured open unit disc $\{z \in \mathbb{C} : 0 < \|z\| < 1\}$.
- `IsInClassA`, `IsInClassH`: Normalized analytic functions $\mathcal{A}$ and negative-coefficient
  subfamily $\mathcal{H}$ on the unit disc.
- `IsStarlikeComplexOrder`, `IsConvexComplexOrder`, `IsBoundedTurningComplexOrder`, `IsSpirallike`,
  `IsSpirallikeOfOrder`, `IsRobertson`: Subclasses $\mathcal{S}(\delta)$, $\mathcal{C}(\delta)$,
  $\mathcal{R}(\delta)$ of complex order $\delta \in \mathbb{C}^*$ and their classical
  specializations.
- `IsClassS`, `IsClassR`, `IsClassK`, `IsClassREta`: Parameterized subclasses
  $\mathcal{S}(\delta, \eta, \tau)$, $\mathcal{R}(\delta, \eta, \tau)$, $\mathcal{K}(\eta, \delta)$,
  and $\mathcal{R}(\eta, \delta)$.
- `mlPoissonPMF`, `mlPoissonCoeff`, `mlPoissonSeriesF`, `mlPoissonSeriesP`, `mlPoissonIntegralG`,
  `mlPoissonIntegralH`: Mittag-Leffler-type Poisson distribution series and integral operators.

## Source correspondence

* `main.tex` (`arXiv:2408.01466v1`):
  - Equations (1.1)–(1.4) and Remarks 1.1–1.2 (`main.tex:81-139`): `puncturedUnitDisc`,
    `IsInClassA`, `IsInClassH`, `IsStarlikeComplexOrder`, `IsConvexComplexOrder`,
    `IsBoundedTurningComplexOrder`, `IsSpirallike`, `IsSpirallikeOfOrder`, `IsRobertson`.
  - Definition 1.1 (`main.tex:145-167`): `IsClassS`, `IsClassR`.
  - Definition 1.4 (`main.tex:168-190`): `IsClassK`, `IsClassREta`.
  - Unnumbered display equations (`main.tex:199-215`): `mlPoissonPMF`, `mlPoissonCoeff`,
    `mlPoissonSeriesF`, `mlPoissonSeriesP`.
  - Section 3 unnumbered display (`main.tex:391-393`): `mlPoissonIntegralG`, `mlPoissonIntegralH`.

## Formalization Notes

- In `main.tex:84`, the open unit disc $\mathbb{E}$ is written $\{z \in \mathbb{C} : 0 < |z| < 1\}$
  (the punctured unit disc, where $z f'(z) / f(z)$ and $f(z) / z$ avoid division by zero), while
  analyticity of $f(z) = z + \sum_{s=2}^\infty a_s z^s$ holds on the full open unit disc
  $\{z \in \mathbb{C} : |z| < 1\}$. We distinguish `Metric.ball (0 : ℂ) 1` (domain of analyticity)
  from `puncturedUnitDisc` (domain of pointwise differential inequalities).
- In `main.tex:136`, the inequality $> 0$ is omitted from the display defining
  $\mathcal{R}(\delta)$; we include $> 0$ matching `main.tex:176` and the identity
  $\mathcal{R}(0, \delta) = \mathcal{R}(\delta)$ at `main.tex:190`.
-/

@[expose] public section

open scoped Real Topology

namespace Papers.arxiv_2408_01466

/-! ### Punctured Unit Disc and Normalized Analytic Subclasses -/

/-- The punctured open unit disc $\mathbb{E} = \{z \in \mathbb{C} : 0 < \|z\| < 1\}$. -/
def puncturedUnitDisc : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}

/-- Definitional unfolding of `puncturedUnitDisc`. -/
lemma puncturedUnitDisc_def : puncturedUnitDisc = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := rfl

/-- Membership characterization for `puncturedUnitDisc`. -/
@[simp, grind =]
lemma mem_puncturedUnitDisc_iff {z : ℂ} : z ∈ puncturedUnitDisc ↔ 0 < ‖z‖ ∧ ‖z‖ < 1 := Iff.rfl

/-- Equivalence between `puncturedUnitDisc` and `Metric.ball (0 : ℂ) 1 \ {0}`. -/
lemma puncturedUnitDisc_eq_ball_sdiff_zero :
    puncturedUnitDisc = Metric.ball (0 : ℂ) 1 \ {0} := by
  ext z
  simp [puncturedUnitDisc_def, dist_zero_right, and_comm]

/-- Any point of `puncturedUnitDisc` lies in `Metric.ball (0 : ℂ) 1` and is nonzero. -/
lemma mem_ball_and_ne_zero_of_mem_puncturedUnitDisc {z : ℂ} (hz : z ∈ puncturedUnitDisc) :
    z ∈ Metric.ball (0 : ℂ) 1 ∧ z ≠ 0 := by
  rw [puncturedUnitDisc_eq_ball_sdiff_zero, Set.mem_sdiff, Set.mem_singleton_iff] at hz
  exact hz

/-- Class $\mathcal{A}$ of normalized analytic functions $f(z) = z + \sum_{s=2}^\infty a_s z^s$
on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def IsInClassA (f : ℂ → ℂ) : Prop := Complex.IsNormalizedAnalytic f

/-- Definitional unfolding of `IsInClassA`. -/
lemma isInClassA_def {f : ℂ → ℂ} : IsInClassA f ↔ Complex.IsNormalizedAnalytic f := Iff.rfl

/-- Unfolded characterization of `IsInClassA`. -/
@[simp]
lemma isInClassA_iff {f : ℂ → ℂ} :
    IsInClassA f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 :=
  Complex.isNormalizedAnalytic_iff

/-- Class $\mathcal{H}$ of normalized analytic functions on the unit disc with non-positive
Taylor coefficients from degree $2$ onward: $f(z) = z - \sum_{s=2}^\infty a_s z^s$ with
$a_s \ge 0$. -/
def IsInClassH (f : ℂ → ℂ) (a : ℕ → ℝ) : Prop :=
  (∀ s : ℕ, 0 ≤ a s) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ (a (n + 2) : ℂ) * z ^ (n + 2)) (z - f z)

/-- Definitional unfolding of `IsInClassH`. -/
lemma isInClassH_def {f : ℂ → ℂ} {a : ℕ → ℝ} :
    IsInClassH f a ↔
      (∀ s : ℕ, 0 ≤ a s) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ (a (n + 2) : ℂ) * z ^ (n + 2)) (z - f z) :=
  Iff.rfl

/-! ### Complex-Order Starlike, Convex, and Bounded-Turning Subclasses -/

/-- Subclass $\mathcal{S}(\delta)$ of functions in $\mathcal{A}$ that are starlike of complex
order $\delta \in \mathbb{C}^*$: $f(z) \ne 0$ and
$\mathrm{Re}(1 + \delta^{-1}(z f'(z)/f(z) - 1)) > 0$ on `puncturedUnitDisc`. -/
def IsStarlikeComplexOrder (δ : ℂ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ IsInClassA f ∧ (∀ z ∈ puncturedUnitDisc, f z ≠ 0) ∧
    ∀ z ∈ puncturedUnitDisc, 0 < (1 + δ⁻¹ * (z * deriv f z / f z - 1)).re

/-- Definitional unfolding of `IsStarlikeComplexOrder`. -/
lemma isStarlikeComplexOrder_def {δ : ℂ} {f : ℂ → ℂ} :
    IsStarlikeComplexOrder δ f ↔
      δ ≠ 0 ∧ IsInClassA f ∧ (∀ z ∈ puncturedUnitDisc, f z ≠ 0) ∧
        ∀ z ∈ puncturedUnitDisc, 0 < (1 + δ⁻¹ * (z * deriv f z / f z - 1)).re :=
  Iff.rfl

/-- Class $\mathcal{S}^\theta$ of $\theta$-spirallike functions ($|\theta| < \pi/2$), obtained as
$\mathcal{S}(e^{-i\theta}\cos\theta)$. -/
def IsSpirallike (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  |θ| < Real.pi / 2 ∧
    IsStarlikeComplexOrder (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ)) f

/-- Definitional unfolding of `IsSpirallike`. -/
lemma isSpirallike_def {θ : ℝ} {f : ℂ → ℂ} :
    IsSpirallike θ f ↔
      |θ| < Real.pi / 2 ∧
        IsStarlikeComplexOrder (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ)) f :=
  Iff.rfl

/-- Class $\mathcal{S}^\theta_\zeta$ of $\theta$-spirallike functions of order $\zeta$
($|\theta| < \pi/2$, $0 \le \zeta < 1$), obtained as
$\mathcal{S}((1 - \zeta)e^{-i\theta}\cos\theta)$. -/
def IsSpirallikeOfOrder (θ ζ : ℝ) (f : ℂ → ℂ) : Prop :=
  |θ| < Real.pi / 2 ∧ 0 ≤ ζ ∧ ζ < 1 ∧
    IsStarlikeComplexOrder
      (((1 - ζ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ))) f

/-- Definitional unfolding of `IsSpirallikeOfOrder`. -/
lemma isSpirallikeOfOrder_def {θ ζ : ℝ} {f : ℂ → ℂ} :
    IsSpirallikeOfOrder θ ζ f ↔
      |θ| < Real.pi / 2 ∧ 0 ≤ ζ ∧ ζ < 1 ∧
        IsStarlikeComplexOrder
          (((1 - ζ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ))) f :=
  Iff.rfl

/-- Subclass $\mathcal{C}(\delta)$ of functions in $\mathcal{A}$ that are convex of complex
order $\delta \in \mathbb{C}^*$: $f'(z) \ne 0$ and
$\mathrm{Re}(1 + \delta^{-1}(z f''(z)/f'(z))) > 0$ on `puncturedUnitDisc`. -/
def IsConvexComplexOrder (δ : ℂ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ IsInClassA f ∧ (∀ z ∈ puncturedUnitDisc, deriv f z ≠ 0) ∧
    ∀ z ∈ puncturedUnitDisc, 0 < (1 + δ⁻¹ * (z * deriv (deriv f) z / deriv f z)).re

/-- Definitional unfolding of `IsConvexComplexOrder`. -/
lemma isConvexComplexOrder_def {δ : ℂ} {f : ℂ → ℂ} :
    IsConvexComplexOrder δ f ↔
      δ ≠ 0 ∧ IsInClassA f ∧ (∀ z ∈ puncturedUnitDisc, deriv f z ≠ 0) ∧
        ∀ z ∈ puncturedUnitDisc, 0 < (1 + δ⁻¹ * (z * deriv (deriv f) z / deriv f z)).re :=
  Iff.rfl

/-- Class of $\theta$-Robertson functions ($|\theta| < \pi/2$), obtained as
$\mathcal{C}(e^{-i\theta}\cos\theta)$. -/
def IsRobertson (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  |θ| < Real.pi / 2 ∧
    IsConvexComplexOrder (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ)) f

/-- Definitional unfolding of `IsRobertson`. -/
lemma isRobertson_def {θ : ℝ} {f : ℂ → ℂ} :
    IsRobertson θ f ↔
      |θ| < Real.pi / 2 ∧
        IsConvexComplexOrder (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ)) f :=
  Iff.rfl

/-- Subclass $\mathcal{R}(\delta)$ of functions in $\mathcal{A}$ with bounded turning of complex
order $\delta \in \mathbb{C}^*$: $\mathrm{Re}(1 + \delta^{-1}(f'(z) - 1)) > 0$ on
`puncturedUnitDisc`. -/
def IsBoundedTurningComplexOrder (δ : ℂ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ IsInClassA f ∧
    ∀ z ∈ puncturedUnitDisc, 0 < (1 + δ⁻¹ * (deriv f z - 1)).re

/-- Definitional unfolding of `IsBoundedTurningComplexOrder`. -/
lemma isBoundedTurningComplexOrder_def {δ : ℂ} {f : ℂ → ℂ} :
    IsBoundedTurningComplexOrder δ f ↔
      δ ≠ 0 ∧ IsInClassA f ∧
        ∀ z ∈ puncturedUnitDisc, 0 < (1 + δ⁻¹ * (deriv f z - 1)).re :=
  Iff.rfl

/-! ### Parameterized Subclasses `IsClassS`, `IsClassR`, `IsClassK`, and `IsClassREta` -/

/-- Subclass $\mathcal{S}(\delta, \eta, \tau)$ of negative-coefficient functions in $\mathcal{H}$
satisfying
$\|(1/\delta)((z f'(z) + \eta z^2 f''(z))/(\eta z f'(z) + (1-\eta) f(z)) - 1)\| < \tau$
on `puncturedUnitDisc`, where $\delta \in \mathbb{C}^*$, $0 < \tau \le 1$, and
$0 \le \eta \le 1$. -/
def IsClassS (δ : ℂ) (η τ : ℝ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
    (∃ a : ℕ → ℝ, IsInClassH f a) ∧
    (∀ z ∈ puncturedUnitDisc,
      (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z ≠ 0) ∧
    ∀ z ∈ puncturedUnitDisc,
      ‖δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
        ((η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z) - 1)‖ < τ

/-- Definitional unfolding of `IsClassS`. -/
lemma isClassS_def {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} :
    IsClassS δ η τ f ↔
      δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
        (∃ a : ℕ → ℝ, IsInClassH f a) ∧
        (∀ z ∈ puncturedUnitDisc,
          (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z ≠ 0) ∧
        ∀ z ∈ puncturedUnitDisc,
          ‖δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
            ((η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z) - 1)‖ < τ :=
  Iff.rfl

/-- Subclass $\mathcal{R}(\delta, \eta, \tau)$ of negative-coefficient functions in $\mathcal{H}$
satisfying $\|(1/\delta)(f'(z) + \eta z f''(z) - 1)\| < \tau$ on `puncturedUnitDisc`, where
$\delta \in \mathbb{C}^*$, $0 < \tau \le 1$, and $0 \le \eta \le 1$. -/
def IsClassR (δ : ℂ) (η τ : ℝ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
    (∃ a : ℕ → ℝ, IsInClassH f a) ∧
    ∀ z ∈ puncturedUnitDisc,
      ‖δ⁻¹ * (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1)‖ < τ

/-- Definitional unfolding of `IsClassR`. -/
lemma isClassR_def {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} :
    IsClassR δ η τ f ↔
      δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
        (∃ a : ℕ → ℝ, IsInClassH f a) ∧
        ∀ z ∈ puncturedUnitDisc,
          ‖δ⁻¹ * (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1)‖ < τ :=
  Iff.rfl

/-- Subclass $\mathcal{A}(j)$ ($j \ge 1$) of normalized analytic functions on the unit disc with
non-positive Taylor coefficients from degree $j + 1$ onward:
$f(z) = z - \sum_{s=j+1}^\infty a_s z^s$ with $a_s \ge 0$. -/
def IsInClassAj (j : ℕ) (f : ℂ → ℂ) (a : ℕ → ℝ) : Prop :=
  1 ≤ j ∧ (∀ s : ℕ, 0 ≤ a s) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a (n + j + 1) : ℂ) * z ^ (n + j + 1)) (z - f z)

/-- Definitional unfolding of `IsInClassAj`. -/
lemma isInClassAj_def {j : ℕ} {f : ℂ → ℂ} {a : ℕ → ℝ} :
    IsInClassAj j f a ↔
      1 ≤ j ∧ (∀ s : ℕ, 0 ≤ a s) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun n : ℕ ↦ (a (n + j + 1) : ℂ) * z ^ (n + j + 1)) (z - f z) :=
  Iff.rfl

/-- Specialization $\mathcal{A}(1) = \mathcal{H}$. -/
theorem isInClassAj_one_iff {f : ℂ → ℂ} {a : ℕ → ℝ} :
    IsInClassAj 1 f a ↔ IsInClassH f a := by
  simp [isInClassAj_def, isInClassH_def]

/-- Subclass $\mathcal{S}_j(\delta, \eta, \tau)$ ($j \ge 1$) of functions in $\mathcal{A}(j)$
satisfying
$\|(1/\delta)((z f'(z) + \eta z^2 f''(z))/(\eta z f'(z) + (1-\eta)f(z)) - 1)\| < \tau$
on `puncturedUnitDisc`, where $\delta \in \mathbb{C}^*$, $0 < \tau \le 1$, and
$0 \le \eta \le 1$. -/
def IsClassSj (j : ℕ) (δ : ℂ) (η τ : ℝ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
    (∃ a : ℕ → ℝ, IsInClassAj j f a) ∧
    (∀ z ∈ puncturedUnitDisc,
      (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z ≠ 0) ∧
    ∀ z ∈ puncturedUnitDisc,
      ‖δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
        ((η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z) - 1)‖ < τ

/-- Definitional unfolding of `IsClassSj`. -/
lemma isClassSj_def {j : ℕ} {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} :
    IsClassSj j δ η τ f ↔
      δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
        (∃ a : ℕ → ℝ, IsInClassAj j f a) ∧
        (∀ z ∈ puncturedUnitDisc,
          (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z ≠ 0) ∧
        ∀ z ∈ puncturedUnitDisc,
          ‖δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
            ((η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z) - 1)‖ < τ :=
  Iff.rfl

/-- Specialization $\mathcal{S}_1(\delta, \eta, \tau) = \mathcal{S}(\delta, \eta, \tau)$. -/
theorem isClassSj_one_iff {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} :
    IsClassSj 1 δ η τ f ↔ IsClassS δ η τ f := by
  simp [isClassSj_def, isClassS_def, isInClassAj_one_iff]

/-- Subclass $\mathcal{R}_j(\delta, \eta, \tau)$ ($j \ge 1$) of functions in $\mathcal{A}(j)$
satisfying $\|(1/\delta)(f'(z) + \eta z f''(z) - 1)\| < \tau$ on `puncturedUnitDisc`, where
$\delta \in \mathbb{C}^*$, $0 < \tau \le 1$, and $0 \le \eta \le 1$. -/
def IsClassRj (j : ℕ) (δ : ℂ) (η τ : ℝ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
    (∃ a : ℕ → ℝ, IsInClassAj j f a) ∧
    ∀ z ∈ puncturedUnitDisc,
      ‖δ⁻¹ * (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1)‖ < τ

/-- Definitional unfolding of `IsClassRj`. -/
lemma isClassRj_def {j : ℕ} {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} :
    IsClassRj j δ η τ f ↔
      δ ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
        (∃ a : ℕ → ℝ, IsInClassAj j f a) ∧
        ∀ z ∈ puncturedUnitDisc,
          ‖δ⁻¹ * (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1)‖ < τ :=
  Iff.rfl

/-- Specialization $\mathcal{R}_1(\delta, \eta, \tau) = \mathcal{R}(\delta, \eta, \tau)$. -/
theorem isClassRj_one_iff {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} :
    IsClassRj 1 δ η τ f ↔ IsClassR δ η τ f := by
  simp [isClassRj_def, isClassR_def, isInClassAj_one_iff]

/-- Subclass $\mathcal{K}(\eta, \delta)$ of functions in $\mathcal{A}$ satisfying
$\mathrm{Re}(1 + \delta^{-1}((z f'(z) + \eta z^2 f''(z))/(\eta z f'(z) + (1-\eta)f(z)) - 1))$
$> 0$ on `puncturedUnitDisc`, where $\delta \in \mathbb{C}^*$ and $0 \le \eta \le 1$. -/
def IsClassK (η : ℝ) (δ : ℂ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ 0 ≤ η ∧ η ≤ 1 ∧ IsInClassA f ∧
    (∀ z ∈ puncturedUnitDisc,
      (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z ≠ 0) ∧
    ∀ z ∈ puncturedUnitDisc,
      0 < (1 + δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
        ((η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z) - 1)).re

/-- Definitional unfolding of `IsClassK`. -/
lemma isClassK_def {η : ℝ} {δ : ℂ} {f : ℂ → ℂ} :
    IsClassK η δ f ↔
      δ ≠ 0 ∧ 0 ≤ η ∧ η ≤ 1 ∧ IsInClassA f ∧
        (∀ z ∈ puncturedUnitDisc,
          (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z ≠ 0) ∧
        ∀ z ∈ puncturedUnitDisc,
          0 < (1 + δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
            ((η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z) - 1)).re :=
  Iff.rfl

/-- Subclass $\mathcal{R}(\eta, \delta)$ of functions in $\mathcal{A}$ satisfying
$\mathrm{Re}(1 + \delta^{-1}(f'(z) + \eta z f''(z) - 1)) > 0$ on `puncturedUnitDisc`,
where $\delta \in \mathbb{C}^*$ and $0 \le \eta \le 1$. -/
def IsClassREta (η : ℝ) (δ : ℂ) (f : ℂ → ℂ) : Prop :=
  δ ≠ 0 ∧ 0 ≤ η ∧ η ≤ 1 ∧ IsInClassA f ∧
    ∀ z ∈ puncturedUnitDisc,
      0 < (1 + δ⁻¹ * (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1)).re

/-- Definitional unfolding of `IsClassREta`. -/
lemma isClassREta_def {η : ℝ} {δ : ℂ} {f : ℂ → ℂ} :
    IsClassREta η δ f ↔
      δ ≠ 0 ∧ 0 ≤ η ∧ η ≤ 1 ∧ IsInClassA f ∧
        ∀ z ∈ puncturedUnitDisc,
          0 < (1 + δ⁻¹ * (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1)).re :=
  Iff.rfl

/-- Specialization $\mathcal{K}(0, \delta) = \mathcal{S}(\delta)$. -/
theorem isClassK_zero_iff {δ : ℂ} {f : ℂ → ℂ} :
    IsClassK 0 δ f ↔ IsStarlikeComplexOrder δ f := by
  simp [isClassK_def, isStarlikeComplexOrder_def]

/-- Specialization $\mathcal{K}(1, \delta) = \mathcal{C}(\delta)$. -/
theorem isClassK_one_iff {δ : ℂ} {f : ℂ → ℂ} :
    IsClassK 1 δ f ↔ IsConvexComplexOrder δ f := by
  simp only [isClassK_def, isConvexComplexOrder_def, zero_le_one, le_refl, true_and, sub_self,
    Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul]
  refine ⟨fun ⟨hδ, hf, hne, hre⟩ ↦ ?_, fun ⟨hδ, hf, hne, hre⟩ ↦ ?_⟩
  · have hne' : ∀ z ∈ puncturedUnitDisc, deriv f z ≠ 0 := fun z hz ↦
      right_ne_zero_of_mul (hne z hz)
    refine ⟨hδ, hf, hne', fun z hz ↦ ?_⟩
    have hz0 : z ≠ 0 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
    have h1 := hre z hz
    have hsimp : (z * deriv f z + z ^ 2 * deriv (deriv f) z) / (z * deriv f z) - 1 =
        z * deriv (deriv f) z / deriv f z := by
      have hdf := hne' z hz
      field_simp [hz0, hdf]
      ring
    rwa [hsimp] at h1
  · refine ⟨hδ, hf, fun z hz ↦ mul_ne_zero (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
      (hne z hz), fun z hz ↦ ?_⟩
    have hz0 : z ≠ 0 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
    have h1 := hre z hz
    have hsimp : (z * deriv f z + z ^ 2 * deriv (deriv f) z) / (z * deriv f z) - 1 =
        z * deriv (deriv f) z / deriv f z := by
      have hdf := hne z hz
      field_simp [hz0, hdf]
      ring
    rw [hsimp]
    exact h1

/-- Specialization $\mathcal{R}(0, \delta) = \mathcal{R}(\delta)$. -/
theorem isClassREta_zero_iff {δ : ℂ} {f : ℂ → ℂ} :
    IsClassREta 0 δ f ↔ IsBoundedTurningComplexOrder δ f := by
  simp [isClassREta_def, isBoundedTurningComplexOrder_def]

/-! ### Mittag-Leffler-Type Poisson Distribution Series and Integral Operators -/

/-- Probability mass function $p^n / (E_{u,v}(p)\,\Gamma(u n + v))$ ($n \ge 0$) of the
Mittag-Leffler-type Poisson distribution. -/
noncomputable def mlPoissonPMF (p u v : ℝ) (n : ℕ) : ℝ :=
  p ^ n / (Real.mittagLeffler u v p * Real.Gamma (u * n + v))

/-- Definitional unfolding of `mlPoissonPMF`. -/
lemma mlPoissonPMF_def (p u v : ℝ) (n : ℕ) :
    mlPoissonPMF p u v n = p ^ n / (Real.mittagLeffler u v p * Real.Gamma (u * n + v)) := rfl

/-- Coefficient sequence $a_s = p^{s-1} / (E_{u,v}(p)\,\Gamma(u(s-1) + v))$ for $s \ge 2$
(and $0$ for $s \le 1$). -/
noncomputable def mlPoissonCoeff (p u v : ℝ) (s : ℕ) : ℝ :=
  if s ≤ 1 then 0 else p ^ (s - 1) / (Real.mittagLeffler u v p * Real.Gamma (u * (s - 1) + v))

/-- Definitional unfolding of `mlPoissonCoeff`. -/
lemma mlPoissonCoeff_def (p u v : ℝ) (s : ℕ) :
    mlPoissonCoeff p u v s =
      if s ≤ 1 then 0 else
        p ^ (s - 1) / (Real.mittagLeffler u v p * Real.Gamma (u * (s - 1) + v)) :=
  rfl

/-- Evaluation of `mlPoissonCoeff` at $s = n + 2$. -/
@[simp]
lemma mlPoissonCoeff_add_two (p u v : ℝ) (n : ℕ) :
    mlPoissonCoeff p u v (n + 2) = mlPoissonPMF p u v (n + 1) := by
  rw [mlPoissonCoeff_def, ite_eq_right (by omega), mlPoissonPMF_def,
    show n + 2 - 1 = n + 1 by omega]
  push_cast
  ring_nf

/-- Non-negativity of `mlPoissonPMF` when $p \ge 0$ and $u, v > 0$. -/
lemma mlPoissonPMF_nonneg {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    0 ≤ mlPoissonPMF p u v n := by
  rw [mlPoissonPMF_def]
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu hv hp
  have hG : 0 < Real.Gamma (u * n + v) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Non-negativity of `mlPoissonCoeff` when $p \ge 0$ and $u, v > 0$. -/
lemma mlPoissonCoeff_nonneg {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v) (s : ℕ) :
    0 ≤ mlPoissonCoeff p u v s := by
  rw [mlPoissonCoeff_def]
  split_ifs with hs
  · exact le_rfl
  · have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu hv hp
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
    have hG : 0 < Real.Gamma (u * ((s : ℝ) - 1) + v) := Real.Gamma_pos_of_pos (by nlinarith)
    exact div_nonneg (pow_nonneg hp _) (mul_nonneg hml.le hG.le)

/-- The Mittag-Leffler-type Poisson distribution series
$\mathcal{F}(p,u,v)(z) = z + \sum_{s=2}^\infty \frac{p^{s-1}}{E_{u,v}(p)\Gamma(u(s-1)+v)} z^s$. -/
noncomputable def mlPoissonSeriesF (p u v : ℝ) (z : ℂ) : ℂ :=
  z + ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2)

/-- Definitional unfolding of `mlPoissonSeriesF`. -/
lemma mlPoissonSeriesF_def (p u v : ℝ) (z : ℂ) :
    mlPoissonSeriesF p u v z = z + ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2) := rfl

/-- The negative-coefficient Mittag-Leffler-type Poisson distribution series
$\mathcal{P}(p,u,v)(z) = 2z - \mathcal{F}(p,u,v)(z)
= z - \sum_{s=2}^\infty \frac{p^{s-1}}{E_{u,v}(p)\Gamma(u(s-1)+v)} z^s$. -/
noncomputable def mlPoissonSeriesP (p u v : ℝ) (z : ℂ) : ℂ :=
  2 * z - mlPoissonSeriesF p u v z

/-- Definitional unfolding of `mlPoissonSeriesP`. -/
lemma mlPoissonSeriesP_def (p u v : ℝ) (z : ℂ) :
    mlPoissonSeriesP p u v z = 2 * z - mlPoissonSeriesF p u v z := rfl

/-- Series expansion of `mlPoissonSeriesP`. -/
lemma mlPoissonSeriesP_eq_sub_tsum (p u v : ℝ) (z : ℂ) :
    mlPoissonSeriesP p u v z = z - ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2) := by
  rw [mlPoissonSeriesP_def, mlPoissonSeriesF_def]
  ring

/-- The Alexander-type integral operator
$\mathcal{G}(p,u,v)(z) = \int_0^z \frac{\mathcal{P}(p,u,v)(t)}{t}\,dt$, parameterized along
the radial segment $[0, z]$ via the continuous difference quotient `dslope`. -/
noncomputable def mlPoissonIntegralG (p u v : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, dslope (mlPoissonSeriesP p u v) 0 ((t : ℂ) * z) * z

/-- Definitional unfolding of `mlPoissonIntegralG`. -/
lemma mlPoissonIntegralG_def (p u v : ℝ) (z : ℂ) :
    mlPoissonIntegralG p u v z =
      ∫ t in (0 : ℝ)..1, dslope (mlPoissonSeriesP p u v) 0 ((t : ℂ) * z) * z := rfl

/-- The Alexander-type integral operator
$\mathcal{H}(p,u,v)(z) = \int_0^z \frac{\mathcal{F}(p,u,v)(t)}{t}\,dt$, parameterized along
the radial segment $[0, z]$ via the continuous difference quotient `dslope`. -/
noncomputable def mlPoissonIntegralH (p u v : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z

/-- Definitional unfolding of `mlPoissonIntegralH`. -/
lemma mlPoissonIntegralH_def (p u v : ℝ) (z : ℂ) :
    mlPoissonIntegralH p u v z =
      ∫ t in (0 : ℝ)..1, dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z := rfl

end Papers.arxiv_2408_01466
