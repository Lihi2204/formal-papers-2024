module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_02493.IndicatorProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Regime-Switching Diffusions and Random Time Delay Centers

Formalizes Subsections 4.1 and 4.2 of Valery Doobko and Elena Karachanskaya,
*Indicator Random Processes and its Application for Modeling Open Stochastic Systems*
(`arXiv:2402.02493v1`), covering multidimensional regime-switching and subspace-switching Itô
stochastic differential equations, Kac-model velocity-switching specialization, diffusion processes
with random time delay centers, drift-removal reduction and characteristic function, parity laws and
time-dependent diffusion coefficient for the product of two independent homogeneous Poisson
processes, single-Poisson asymptotic parity equidistribution, and a concrete nontrivial
product-Poisson Wiener model.

## Main declarations

- **Subsection 4.1 — Regime-switching and subspace-switching Itô SDEs**:
  `Papers.arxiv_2402_02493.IsRegimeSwitchingSDE`,
  `Papers.arxiv_2402_02493.isRegimeSwitchingSDE_iff`,
  `Papers.arxiv_2402_02493.IsSubspaceSwitchingSDE`,
  `Papers.arxiv_2402_02493.isSubspaceSwitchingSDE_iff`,
  `Papers.arxiv_2402_02493.IsSubspaceSwitchingSDE.add_ae_eq_kac`.
- **Subsection 4.2 — Random time delay centers, drift reduction, and characteristic function**:
  `Papers.arxiv_2402_02493.IsDelayCenterSDE`,
  `Papers.arxiv_2402_02493.isDelayCenterSDE_iff`,
  `Papers.arxiv_2402_02493.isDelayCenterSDE_iff_isRegimeSwitchingSDE_zero`,
  `Papers.arxiv_2402_02493.IsOneDimDelayCenterWithDrift`,
  `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless`,
  `Papers.arxiv_2402_02493.delayCenterDriftShift`,
  `Papers.arxiv_2402_02493.isOneDimDelayCenterWithDrift_iff_driftless`,
  `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun`,
  `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless.charFun_eq`.
- **Subsection 4.2 — Product of independent Poisson processes and diffusion coefficient**:
  `Papers.arxiv_2402_02493.evenParityIndicator_mul`,
  `Papers.arxiv_2402_02493.oddParityIndicator_mul`,
  `Papers.arxiv_2402_02493.tsum_prob_even_mul_of_indepFun`,
  `Papers.arxiv_2402_02493.integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.three_quarters_lt_tsum_prob_even_mul_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.integral_shifted_evenParityIndicator_mul_lt_one_quarter`,
  `Papers.arxiv_2402_02493.productPoissonDiffCoeff`,
  `Papers.arxiv_2402_02493.productPoissonDiffCoeff_eq_half_sq_mul_integral_one_add_cos`,
  `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless.integral_sq_productPoisson`,
  `Papers.arxiv_2402_02493.hasDerivAt_integral_productPoissonDiffCoeff`,
  `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless.hasDerivWithinAt_integral_sq`,
  `Papers.arxiv_2402_02493.productPoissonDiffCoeff_zero`,
  `Papers.arxiv_2402_02493.tendsto_productPoissonDiffCoeff_atTop`,
  `Papers.arxiv_2402_02493.IsHomogeneousPoissonProcess.tendsto_tsum_prob_even_atTop`,
  `Papers.arxiv_2402_02493.IsHomogeneousPoissonProcess.tendsto_tsum_prob_odd_atTop`,
  `Papers.arxiv_2402_02493.exists_productPoisson_delayCenter_model`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`):
  - Subsection 4.1, lines 254–261: `Papers.arxiv_2402_02493.IsRegimeSwitchingSDE`,
    `Papers.arxiv_2402_02493.isRegimeSwitchingSDE_iff`.
  - Eq. (8), lines 265–271: `Papers.arxiv_2402_02493.IsSubspaceSwitchingSDE`,
    `Papers.arxiv_2402_02493.isSubspaceSwitchingSDE_iff`.
  - Subsection 4.1, lines 274–282: `Papers.arxiv_2402_02493.IsSubspaceSwitchingSDE.add_ae_eq_kac`.
  - Eq. (11), lines 328–338: `Papers.arxiv_2402_02493.IsDelayCenterSDE`,
    `Papers.arxiv_2402_02493.isDelayCenterSDE_iff`,
    `Papers.arxiv_2402_02493.isDelayCenterSDE_iff_isRegimeSwitchingSDE_zero`.
  - Eqs. (12)–(13), lines 340–358:
    `Papers.arxiv_2402_02493.IsOneDimDelayCenterWithDrift`,
    `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless`,
    `Papers.arxiv_2402_02493.delayCenterDriftShift`,
    `Papers.arxiv_2402_02493.isOneDimDelayCenterWithDrift_iff_driftless`.
  - Subsection 4.2, lines 360–363: `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun`,
    `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless.charFun_eq`.
  - Subsection 4.2, lines 367–378: `Papers.arxiv_2402_02493.evenParityIndicator_mul`,
    `Papers.arxiv_2402_02493.tsum_prob_even_mul_of_indepFun`,
    `Papers.arxiv_2402_02493.integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure`,
    `Papers.arxiv_2402_02493.three_quarters_lt_tsum_prob_even_mul_of_hasLaw_poissonMeasure`,
    `Papers.arxiv_2402_02493.integral_shifted_evenParityIndicator_mul_lt_one_quarter`.
  - Eq. (14), lines 381–396: `Papers.arxiv_2402_02493.productPoissonDiffCoeff`,
    `Papers.arxiv_2402_02493.productPoissonDiffCoeff_eq_half_sq_mul_integral_one_add_cos`,
    `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless.integral_sq_productPoisson`,
    `Papers.arxiv_2402_02493.hasDerivAt_integral_productPoissonDiffCoeff`,
    `Papers.arxiv_2402_02493.IsOneDimDelayCenterDriftless.hasDerivWithinAt_integral_sq`,
    `Papers.arxiv_2402_02493.productPoissonDiffCoeff_zero`,
    `Papers.arxiv_2402_02493.tendsto_productPoissonDiffCoeff_atTop`.
  - Subsection 4.2, lines 399–415:
    `Papers.arxiv_2402_02493.IsHomogeneousPoissonProcess.tendsto_tsum_prob_even_atTop`,
    `Papers.arxiv_2402_02493.IsHomogeneousPoissonProcess.tendsto_tsum_prob_odd_atTop`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_02493

/-! ### Subsection 4.1: Regime-switching and subspace-switching multidimensional Itô SDEs -/

section SwitchingSDEs

variable {d d₁ d₂ m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {w : Fin m → ℝ≥0 → Ω → ℝ}

/-- Integral-form solution predicate for the multidimensional regime-switching Itô stochastic
differential equation
`dx(t) = χ₁(t) a₁(x(t), t) dt + χ₂(t) B₁(x(t), t) dw(t)`
`+ (1 - χ₁(t)) a₂(x(t), t) dt + (1 - χ₂(t)) B₂(x(t), t) dw(t)`
driven by an `m`-dimensional filtered independent pre-Brownian motion `w` with almost surely
continuous paths, pathwise interval-integrable drift, and `BrownianIntegrable` diffusion
integrands. -/
def IsRegimeSwitchingSDE (hB : IsFilteredIndepPreBrownian ℱ w P)
    (χ₁ χ₂ : ℝ≥0 → Ω → ℝ)
    (a₁ a₂ : (Fin d → ℝ) → ℝ≥0 → Fin d → ℝ)
    (B₁ B₂ : (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ)
    (x : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsIndicatorProcess χ₁ ∧ IsIndicatorProcess χ₂ ∧
    (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
    (∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
      IntervalIntegrable
        (fun s : ℝ ↦
          χ₁ s.toNNReal ω * a₁ (x s.toNNReal ω) s.toNNReal i +
            (1 - χ₁ s.toNNReal ω) * a₂ (x s.toNNReal ω) s.toNNReal i)
        volume 0 (t : ℝ)) ∧
    (∀ (i : Fin d) (j : Fin m),
      BrownianIntegrable ℱ P
        (fun s ω ↦ χ₂ s ω * B₁ (x s ω) s i j + (1 - χ₂ s ω) * B₂ (x s ω) s i j)) ∧
    ∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
      x t ω i = x 0 ω i +
        (∫ s in (0 : ℝ)..(t : ℝ),
          (χ₁ s.toNNReal ω * a₁ (x s.toNNReal ω) s.toNNReal i +
            (1 - χ₁ s.toNNReal ω) * a₂ (x s.toNNReal ω) s.toNNReal i)) +
        indepMultiIto hB
          (fun j s ω' ↦ χ₂ s ω' * B₁ (x s ω') s i j + (1 - χ₂ s ω') * B₂ (x s ω') s i j) t ω

/-- Definitional `↔` characterization of `IsRegimeSwitchingSDE`. -/
@[simp, grind =]
theorem isRegimeSwitchingSDE_iff {hB : IsFilteredIndepPreBrownian ℱ w P}
    {χ₁ χ₂ : ℝ≥0 → Ω → ℝ}
    {a₁ a₂ : (Fin d → ℝ) → ℝ≥0 → Fin d → ℝ}
    {B₁ B₂ : (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ}
    {x : ℝ≥0 → Ω → Fin d → ℝ} :
    IsRegimeSwitchingSDE hB χ₁ χ₂ a₁ a₂ B₁ B₂ x ↔
      IsIndicatorProcess χ₁ ∧ IsIndicatorProcess χ₂ ∧
        (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
        (∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
          IntervalIntegrable
            (fun s : ℝ ↦
              χ₁ s.toNNReal ω * a₁ (x s.toNNReal ω) s.toNNReal i +
                (1 - χ₁ s.toNNReal ω) * a₂ (x s.toNNReal ω) s.toNNReal i)
            volume 0 (t : ℝ)) ∧
        (∀ (i : Fin d) (j : Fin m),
          BrownianIntegrable ℱ P
            (fun s ω ↦ χ₂ s ω * B₁ (x s ω) s i j + (1 - χ₂ s ω) * B₂ (x s ω) s i j)) ∧
        ∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
          x t ω i = x 0 ω i +
            (∫ s in (0 : ℝ)..(t : ℝ),
              (χ₁ s.toNNReal ω * a₁ (x s.toNNReal ω) s.toNNReal i +
                (1 - χ₁ s.toNNReal ω) * a₂ (x s.toNNReal ω) s.toNNReal i)) +
            indepMultiIto hB
              (fun j s ω' ↦
                χ₂ s ω' * B₁ (x s ω') s i j + (1 - χ₂ s ω') * B₂ (x s ω') s i j) t ω :=
  Iff.rfl

/-- Integral-form solution predicate for the coupled subspace-switching Itô SDE system
`dx(t) = χ(t) [a₁(x(t), y(t), t) dt + B₁(x(t), y(t), t) dw(t)]`,
`dy(t) = (1 - χ(t)) [a₂(x(t), y(t), t) dt + B₂(x(t), y(t), t) dw(t)]`
driven by an `m`-dimensional filtered independent pre-Brownian motion `w`. -/
def IsSubspaceSwitchingSDE (hB : IsFilteredIndepPreBrownian ℱ w P)
    (χ : ℝ≥0 → Ω → ℝ)
    (a₁ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Fin d₁ → ℝ)
    (a₂ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Fin d₂ → ℝ)
    (B₁ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Matrix (Fin d₁) (Fin m) ℝ)
    (B₂ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Matrix (Fin d₂) (Fin m) ℝ)
    (x : ℝ≥0 → Ω → Fin d₁ → ℝ) (y : ℝ≥0 → Ω → Fin d₂ → ℝ) : Prop :=
  IsIndicatorProcess χ ∧
    (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
    (∀ (t : ℝ≥0) (i : Fin d₁), ∀ᵐ ω ∂P,
      IntervalIntegrable
        (fun s : ℝ ↦ χ s.toNNReal ω * a₁ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal i)
        volume 0 (t : ℝ)) ∧
    (∀ (t : ℝ≥0) (k : Fin d₂), ∀ᵐ ω ∂P,
      IntervalIntegrable
        (fun s : ℝ ↦ (1 - χ s.toNNReal ω) * a₂ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal k)
        volume 0 (t : ℝ)) ∧
    (∀ (i : Fin d₁) (j : Fin m),
      BrownianIntegrable ℱ P (fun s ω ↦ χ s ω * B₁ (x s ω) (y s ω) s i j)) ∧
    (∀ (k : Fin d₂) (j : Fin m),
      BrownianIntegrable ℱ P (fun s ω ↦ (1 - χ s ω) * B₂ (x s ω) (y s ω) s k j)) ∧
    (∀ (t : ℝ≥0) (i : Fin d₁), ∀ᵐ ω ∂P,
      x t ω i = x 0 ω i +
        (∫ s in (0 : ℝ)..(t : ℝ),
          χ s.toNNReal ω * a₁ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal i) +
        indepMultiIto hB (fun j s ω' ↦ χ s ω' * B₁ (x s ω') (y s ω') s i j) t ω) ∧
    ∀ (t : ℝ≥0) (k : Fin d₂), ∀ᵐ ω ∂P,
      y t ω k = y 0 ω k +
        (∫ s in (0 : ℝ)..(t : ℝ),
          (1 - χ s.toNNReal ω) * a₂ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal k) +
        indepMultiIto hB (fun j s ω' ↦ (1 - χ s ω') * B₂ (x s ω') (y s ω') s k j) t ω

/-- Definitional `↔` characterization of `IsSubspaceSwitchingSDE`. -/
@[simp, grind =]
theorem isSubspaceSwitchingSDE_iff {hB : IsFilteredIndepPreBrownian ℱ w P}
    {χ : ℝ≥0 → Ω → ℝ}
    {a₁ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Fin d₁ → ℝ}
    {a₂ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Fin d₂ → ℝ}
    {B₁ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Matrix (Fin d₁) (Fin m) ℝ}
    {B₂ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → ℝ≥0 → Matrix (Fin d₂) (Fin m) ℝ}
    {x : ℝ≥0 → Ω → Fin d₁ → ℝ} {y : ℝ≥0 → Ω → Fin d₂ → ℝ} :
    IsSubspaceSwitchingSDE hB χ a₁ a₂ B₁ B₂ x y ↔
      IsIndicatorProcess χ ∧
        (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
        (∀ (t : ℝ≥0) (i : Fin d₁), ∀ᵐ ω ∂P,
          IntervalIntegrable
            (fun s : ℝ ↦ χ s.toNNReal ω * a₁ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal i)
            volume 0 (t : ℝ)) ∧
        (∀ (t : ℝ≥0) (k : Fin d₂), ∀ᵐ ω ∂P,
          IntervalIntegrable
            (fun s : ℝ ↦
              (1 - χ s.toNNReal ω) * a₂ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal k)
            volume 0 (t : ℝ)) ∧
        (∀ (i : Fin d₁) (j : Fin m),
          BrownianIntegrable ℱ P (fun s ω ↦ χ s ω * B₁ (x s ω) (y s ω) s i j)) ∧
        (∀ (k : Fin d₂) (j : Fin m),
          BrownianIntegrable ℱ P (fun s ω ↦ (1 - χ s ω) * B₂ (x s ω) (y s ω) s k j)) ∧
        (∀ (t : ℝ≥0) (i : Fin d₁), ∀ᵐ ω ∂P,
          x t ω i = x 0 ω i +
            (∫ s in (0 : ℝ)..(t : ℝ),
              χ s.toNNReal ω * a₁ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal i) +
            indepMultiIto hB (fun j s ω' ↦ χ s ω' * B₁ (x s ω') (y s ω') s i j) t ω) ∧
        ∀ (t : ℝ≥0) (k : Fin d₂), ∀ᵐ ω ∂P,
          y t ω k = y 0 ω k +
            (∫ s in (0 : ℝ)..(t : ℝ),
              (1 - χ s.toNNReal ω) * a₂ (x s.toNNReal ω) (y s.toNNReal ω) s.toNNReal k) +
            indepMultiIto hB (fun j s ω' ↦ (1 - χ s ω') * B₂ (x s ω') (y s ω') s k j) t ω :=
  Iff.rfl

private lemma indepMultiIto_zero_ae_eq (hB : IsFilteredIndepPreBrownian ℱ w P)
    (hc : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) (t : ℝ≥0) :
    indepMultiIto hB 0 t =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun j : Fin m ↦
    ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist (hc j)).ae_eq_eval t]
    with ω hω
  simp only [indepMultiIto_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ hω j

/-- **Kac-model specialization of the subspace-switching SDE**: when `B₁ = 0`, `B₂ = 0`,
`a₁ = fun _ _ _ _ ↦ -c`, and `a₂ = fun _ _ _ _ ↦ c`, the sum `x(t) + y(t)` of any solution `(x, y)`
to `IsSubspaceSwitchingSDE` has pathwise interval-integrable velocity `(1 - 2 χ(s)) c` almost surely
and satisfies `x(t)_i + y(t)_i = x(0)_i + y(0)_i + ∫₀^t (1 - 2 χ(s)) c ds`
`= x(0)_i + y(0)_i + ∫₀^t (2 (1 - χ(s)) - 1) c ds` almost surely for every `t` and coordinate
`i`. -/
theorem IsSubspaceSwitchingSDE.add_ae_eq_kac {hB : IsFilteredIndepPreBrownian ℱ w P}
    {χ : ℝ≥0 → Ω → ℝ} {c : ℝ} {x y : ℝ≥0 → Ω → Fin d → ℝ}
    (hsol : IsSubspaceSwitchingSDE hB χ
      (fun _ _ _ _ ↦ -c) (fun _ _ _ _ ↦ c) 0 0 x y)
    (t : ℝ≥0) (i : Fin d) :
    IsIndicatorProcess (fun s ω ↦ 1 - χ s ω) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ (1 - 2 * χ s.toNNReal ω) * c) volume 0 (t : ℝ)) ∧
      (∀ᵐ ω ∂P,
        x t ω i + y t ω i = x 0 ω i + y 0 ω i +
          ∫ s in (0 : ℝ)..(t : ℝ), (1 - 2 * χ s.toNNReal ω) * c) ∧
      (∀ᵐ ω ∂P,
        x t ω i + y t ω i = x 0 ω i + y 0 ω i +
          ∫ s in (0 : ℝ)..(t : ℝ), (2 * (1 - χ s.toNNReal ω) - 1) * c) := by
  rcases hsol with ⟨hχ, hc, hint₁, hint₂, -, -, hx, hy⟩
  have hzero_ito : indepMultiIto hB (0 : Fin m → ℝ≥0 → Ω → ℝ) t =ᵐ[P] 0 :=
    indepMultiIto_zero_ae_eq hB hc t
  have hB₁_zero :
      (fun j s (ω' : Ω) ↦
        χ s ω' * (0 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ)
          (x s ω') (y s ω') s i j) = 0 := by
    ext j s ω'
    simp
  have hB₂_zero :
      (fun j s (ω' : Ω) ↦
        (1 - χ s ω') * (0 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ)
          (x s ω') (y s ω') s i j) = 0 := by
    ext j s ω'
    simp
  have halg₁ (ω : Ω) :
      (fun s : ℝ ↦ χ s.toNNReal ω * (-c) + (1 - χ s.toNNReal ω) * c) =
        fun s : ℝ ↦ (1 - 2 * χ s.toNNReal ω) * c := by
    ext s
    ring
  have halg₂ (ω : Ω) :
      (fun s : ℝ ↦ (1 - 2 * χ s.toNNReal ω) * c) =
        fun s : ℝ ↦ (2 * (1 - χ s.toNNReal ω) - 1) * c := by
    ext s
    ring
  have hint_sum : ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s : ℝ ↦ (1 - 2 * χ s.toNNReal ω) * c) volume 0 (t : ℝ) := by
    filter_upwards [hint₁ t i, hint₂ t i] with ω h1 h2
    simpa only [halg₁ ω] using h1.add h2
  have hmain : ∀ᵐ ω ∂P,
      x t ω i + y t ω i = x 0 ω i + y 0 ω i +
        ∫ s in (0 : ℝ)..(t : ℝ), (1 - 2 * χ s.toNNReal ω) * c := by
    filter_upwards [hx t i, hy t i, hint₁ t i, hint₂ t i, hzero_ito] with ω hxω hyω h1 h2 hz
    rw [hB₁_zero] at hxω
    rw [hB₂_zero] at hyω
    have hz' : indepMultiIto hB (0 : Fin m → ℝ≥0 → Ω → ℝ) t ω = 0 := hz
    rw [hxω, hyω, hz', add_zero, add_zero]
    have hadd_int := (intervalIntegral.integral_add h1 h2).symm
    rw [halg₁ ω] at hadd_int
    linarith [hadd_int]
  refine ⟨hχ.one_sub, hint_sum, hmain, ?_⟩
  filter_upwards [hmain] with ω hω
  simpa only [halg₂ ω] using hω

end SwitchingSDEs

/-! ### Subsection 4.2: Diffusion with random time delay centers and drift removal -/

section DelayCenterModels

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Integral-form solution predicate for the `d`-dimensional delay-center Itô SDE
`dx(t) = χ(t) [a(x(t), t) dt + B(x(t), t) dw(t)]` (covering planar surface diffusion for `d = 2`
and three-dimensional bulk diffusion for `d = 3`). -/
def IsDelayCenterSDE {w : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ w P)
    (χ : ℝ≥0 → Ω → ℝ)
    (a : (Fin d → ℝ) → ℝ≥0 → Fin d → ℝ)
    (B : (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ)
    (x : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsIndicatorProcess χ ∧
    (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
    (∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
      IntervalIntegrable
        (fun s : ℝ ↦ χ s.toNNReal ω * a (x s.toNNReal ω) s.toNNReal i)
        volume 0 (t : ℝ)) ∧
    (∀ (i : Fin d) (j : Fin m),
      BrownianIntegrable ℱ P (fun s ω ↦ χ s ω * B (x s ω) s i j)) ∧
    ∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
      x t ω i = x 0 ω i +
        (∫ s in (0 : ℝ)..(t : ℝ), χ s.toNNReal ω * a (x s.toNNReal ω) s.toNNReal i) +
        indepMultiIto hB (fun j s ω' ↦ χ s ω' * B (x s ω') s i j) t ω

/-- Definitional `↔` characterization of `IsDelayCenterSDE`. -/
@[simp, grind =]
theorem isDelayCenterSDE_iff {w : Fin m → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ w P}
    {χ : ℝ≥0 → Ω → ℝ}
    {a : (Fin d → ℝ) → ℝ≥0 → Fin d → ℝ}
    {B : (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ}
    {x : ℝ≥0 → Ω → Fin d → ℝ} :
    IsDelayCenterSDE hB χ a B x ↔
      IsIndicatorProcess χ ∧
        (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ w j t ω)) ∧
        (∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
          IntervalIntegrable
            (fun s : ℝ ↦ χ s.toNNReal ω * a (x s.toNNReal ω) s.toNNReal i)
            volume 0 (t : ℝ)) ∧
        (∀ (i : Fin d) (j : Fin m),
          BrownianIntegrable ℱ P (fun s ω ↦ χ s ω * B (x s ω) s i j)) ∧
        ∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
          x t ω i = x 0 ω i +
            (∫ s in (0 : ℝ)..(t : ℝ), χ s.toNNReal ω * a (x s.toNNReal ω) s.toNNReal i) +
            indepMultiIto hB (fun j s ω' ↦ χ s ω' * B (x s ω') s i j) t ω :=
  Iff.rfl

/-- `IsDelayCenterSDE` is the exact specialization of `IsRegimeSwitchingSDE` in which both regime
indicators equal `χ` and the second regime has zero drift and diffusion (`a₂ = 0`, `B₂ = 0`). -/
theorem isDelayCenterSDE_iff_isRegimeSwitchingSDE_zero {w : Fin m → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ w P}
    {χ : ℝ≥0 → Ω → ℝ}
    {a : (Fin d → ℝ) → ℝ≥0 → Fin d → ℝ}
    {B : (Fin d → ℝ) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ}
    {x : ℝ≥0 → Ω → Fin d → ℝ} :
    IsDelayCenterSDE hB χ a B x ↔ IsRegimeSwitchingSDE hB χ χ a 0 B 0 x := by
  simp only [isDelayCenterSDE_iff, isRegimeSwitchingSDE_iff, Pi.zero_apply, Matrix.zero_apply,
    mul_zero, add_zero, and_self_left]

/-- Integral-form solution predicate for the one-dimensional delay-center model with deterministic
drift `dx(t) = a(t) dt + evenParityIndicator(N(t)) b(t) dw(t)`, `x(0) = 0`. -/
def IsOneDimDelayCenterWithDrift {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P)
    (N : ℝ≥0 → Ω → ℕ) (a b : ℝ≥0 → ℝ) (x : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω)) ∧
    (∀ t : ℝ≥0, IntervalIntegrable (fun τ : ℝ ↦ a τ.toNNReal) volume 0 (t : ℝ)) ∧
    BrownianIntegrable ℱ P (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ) ∧
    x 0 =ᵐ[P] 0 ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      x t ω = (∫ τ in (0 : ℝ)..(t : ℝ), a τ.toNNReal) +
        hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω

/-- Definitional `↔` characterization of `IsOneDimDelayCenterWithDrift`. -/
@[simp, grind =]
theorem isOneDimDelayCenterWithDrift_iff {w : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ w P}
    {N : ℝ≥0 → Ω → ℕ} {a b : ℝ≥0 → ℝ} {x : ℝ≥0 → Ω → ℝ} :
    IsOneDimDelayCenterWithDrift hW N a b x ↔
      (∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω)) ∧
        (∀ t : ℝ≥0, IntervalIntegrable (fun τ : ℝ ↦ a τ.toNNReal) volume 0 (t : ℝ)) ∧
        BrownianIntegrable ℱ P (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ) ∧
        x 0 =ᵐ[P] 0 ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          x t ω = (∫ τ in (0 : ℝ)..(t : ℝ), a τ.toNNReal) +
            hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω :=
  Iff.rfl

/-- Integral-form solution predicate for the drift-reduced one-dimensional delay-center model
`dy(t) = evenParityIndicator(N(t)) b(t) dw(t)`, `y(0) = 0`. -/
def IsOneDimDelayCenterDriftless {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P)
    (N : ℝ≥0 → Ω → ℕ) (b : ℝ≥0 → ℝ) (y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω)) ∧
    BrownianIntegrable ℱ P (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ) ∧
    y 0 =ᵐ[P] 0 ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      y t ω = hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω

/-- Definitional `↔` characterization of `IsOneDimDelayCenterDriftless`. -/
@[simp, grind =]
theorem isOneDimDelayCenterDriftless_iff {w : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ w P}
    {N : ℝ≥0 → Ω → ℕ} {b : ℝ≥0 → ℝ} {y : ℝ≥0 → Ω → ℝ} :
    IsOneDimDelayCenterDriftless hW N b y ↔
      (∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω)) ∧
        BrownianIntegrable ℱ P (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ) ∧
        y 0 =ᵐ[P] 0 ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          y t ω = hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω :=
  Iff.rfl

/-- Canonical solution `hW.itoIntegral (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ)` of
`IsOneDimDelayCenterDriftless` whenever `w` has a.s. continuous paths and the parity-modulated
volatility is `BrownianIntegrable`. -/
theorem isOneDimDelayCenterDriftless_itoIntegral {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ w t ω))
    {N : ℝ≥0 → Ω → ℕ} {b : ℝ≥0 → ℝ}
    (hH : BrownianIntegrable ℱ P (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ)) :
    IsOneDimDelayCenterDriftless hW N b
      (hW.itoIntegral (fun τ ω ↦ evenParityIndicator (N τ ω) * b τ)) :=
  ⟨hc, hH, hW.itoIntegral_zero_ae_eq hc hH, fun _ ↦ .of_forall fun _ ↦ rfl⟩

/-- Deterministic drift-removal change of variables `y(t) = x(t) - ∫₀^t a(τ) dτ` reducing the
one-dimensional delay-center SDE with drift to its driftless form. -/
def delayCenterDriftShift (a : ℝ≥0 → ℝ) (x : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x t ω - ∫ τ in (0 : ℝ)..(t : ℝ), a τ.toNNReal

/-- Function-level unfolding lemma for `delayCenterDriftShift`. -/
theorem delayCenterDriftShift_def (a : ℝ≥0 → ℝ) (x : ℝ≥0 → Ω → ℝ) :
    delayCenterDriftShift a x = fun t ω ↦ x t ω - ∫ τ in (0 : ℝ)..(t : ℝ), a τ.toNNReal :=
  rfl

/-- Pointwise evaluation formula for `delayCenterDriftShift`. -/
@[simp, grind =]
theorem delayCenterDriftShift_apply (a : ℝ≥0 → ℝ) (x : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    delayCenterDriftShift a x t ω = x t ω - ∫ τ in (0 : ℝ)..(t : ℝ), a τ.toNNReal :=
  rfl

/-- **Drift-removal equivalence**: for any locally interval-integrable deterministic drift `a`, a
process `x` solves `IsOneDimDelayCenterWithDrift hW N a b x` if and only if
`y = delayCenterDriftShift a x` solves `IsOneDimDelayCenterDriftless hW N b y`. -/
theorem isOneDimDelayCenterWithDrift_iff_driftless {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P)
    (N : ℝ≥0 → Ω → ℕ) {a : ℝ≥0 → ℝ} (b : ℝ≥0 → ℝ) (x : ℝ≥0 → Ω → ℝ)
    (ha : ∀ t : ℝ≥0, IntervalIntegrable (fun τ : ℝ ↦ a τ.toNNReal) volume 0 (t : ℝ)) :
    IsOneDimDelayCenterWithDrift hW N a b x ↔
      IsOneDimDelayCenterDriftless hW N b (delayCenterDriftShift a x) := by
  have hz : delayCenterDriftShift a x 0 = x 0 := by
    ext ω
    simp [delayCenterDriftShift_apply]
  constructor
  · rintro ⟨hc, _, hH, hx0, hx⟩
    refine ⟨hc, hH, hz ▸ hx0, fun t ↦ ?_⟩
    filter_upwards [hx t] with ω hω
    simp only [delayCenterDriftShift_apply, hω, add_sub_cancel_left]
  · rintro ⟨hc, hH, hy0, hy⟩
    refine ⟨hc, ha, hH, hz ▸ hy0, fun t ↦ ?_⟩
    filter_upwards [hy t] with ω hω
    simp only [delayCenterDriftShift_apply] at hω
    linarith

/-- Characteristic function `J₁(t) = E[exp(i β ∫₀^t evenParityIndicator(N(τ)) b(τ) dw(τ))]` of the
driftless one-dimensional delay-center process. -/
def delayCenterDriftlessCharFun {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (N : ℝ≥0 → Ω → ℕ) (b : ℝ≥0 → ℝ)
    (β : ℝ) (t : ℝ≥0) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
    (hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω : ℂ)) ∂P

/-- Function-level unfolding lemma for `delayCenterDriftlessCharFun`. -/
theorem delayCenterDriftlessCharFun_def {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (N : ℝ≥0 → Ω → ℕ) (b : ℝ≥0 → ℝ) :
    delayCenterDriftlessCharFun hW N b = fun (β : ℝ) (t : ℝ≥0) ↦
      ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
        (hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω : ℂ)) ∂P :=
  rfl

/-- Pointwise evaluation formula for `delayCenterDriftlessCharFun`. -/
@[simp, grind =]
theorem delayCenterDriftlessCharFun_apply {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (N : ℝ≥0 → Ω → ℕ) (b : ℝ≥0 → ℝ)
    (β : ℝ) (t : ℝ≥0) :
    delayCenterDriftlessCharFun hW N b β t =
      ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
        (hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ) t ω : ℂ)) ∂P :=
  rfl

/-- At frequency `β = 0`, `delayCenterDriftlessCharFun` evaluates to `1`. -/
theorem delayCenterDriftlessCharFun_zero_freq {w : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ w P) (N : ℝ≥0 → Ω → ℕ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) :
    delayCenterDriftlessCharFun hW N b 0 t = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  simp [delayCenterDriftlessCharFun_apply]

/-- For any solution `y` of `IsOneDimDelayCenterDriftless hW N b y`, `ω ↦ exp(i β y(t, ω))` is
integrable and its expectation equals `delayCenterDriftlessCharFun hW N b β t` as well as the
explicit cosine-integral representation
`E[exp((1/2) i β ∫₀^t (1 + cos(π N(τ))) b(τ) dw(τ))]`. -/
theorem IsOneDimDelayCenterDriftless.charFun_eq {w : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ w P}
    {N : ℝ≥0 → Ω → ℕ} {b : ℝ≥0 → ℝ} {y : ℝ≥0 → Ω → ℝ}
    (hy : IsOneDimDelayCenterDriftless hW N b y) (β : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (β : ℂ) * (y t ω : ℂ))) P ∧
      ∫ ω, Complex.exp (Complex.I * (β : ℂ) * (y t ω : ℂ)) ∂P =
        delayCenterDriftlessCharFun hW N b β t ∧
      delayCenterDriftlessCharFun hW N b β t =
        ∫ ω, Complex.exp ((1 / 2 : ℂ) * Complex.I * (β : ℂ) *
          (hW.itoIntegral
            (fun τ ω' ↦ (1 + Real.cos (Real.pi * (N τ ω' : ℝ))) * b τ) t ω : ℂ)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hy with ⟨hc, hH, -, hyeq⟩
  let H : ℝ≥0 → Ω → ℝ := fun τ ω' ↦ evenParityIndicator (N τ ω') * b τ
  let K : ℝ≥0 → Ω → ℝ := fun τ ω' ↦ (1 + Real.cos (Real.pi * (N τ ω' : ℝ))) * b τ
  have hK_eq : K = fun τ ω' ↦ (2 : ℝ) * H τ ω' := by
    ext τ ω'
    dsimp only [H, K]
    rw [evenParityIndicator_def]
    ring
  have hK_bi : BrownianIntegrable ℱ P K := by
    rw [hK_eq]
    exact hH.const_mul 2
  have hH_half : H = fun τ ω' ↦ (1 / 2 : ℝ) * K τ ω' := by
    ext τ ω'
    rw [hK_eq]
    ring
  have hy_aem : AEStronglyMeasurable (y t) P :=
    (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable.congr (EventuallyEq.symm (hyeq t))
  have hcont_cexp : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (r : ℂ))) := by
    fun_prop
  have hint_y : Integrable (fun ω ↦ Complex.exp (Complex.I * (β : ℂ) * (y t ω : ℂ))) P := by
    refine Integrable.of_bound (hcont_cexp.comp_aestronglyMeasurable hy_aem) 1
      (.of_forall fun ω ↦ ?_)
    rw [show Complex.I * (β : ℂ) * (y t ω : ℂ) = ((β * y t ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have heq₁ : ∫ ω, Complex.exp (Complex.I * (β : ℂ) * (y t ω : ℂ)) ∂P =
      delayCenterDriftlessCharFun hW N b β t := by
    rw [delayCenterDriftlessCharFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [hyeq t] with ω hω
    rw [hω]
  refine ⟨hint_y, heq₁, ?_⟩
  rw [delayCenterDriftlessCharFun_apply]
  have hscale : hW.itoIntegral H t =ᵐ[P] fun ω ↦ (1 / 2 : ℝ) * hW.itoIntegral K t ω := by
    conv_lhs => rw [hH_half]
    exact (hW.itoIntegral_const_mul_indist hc hK_bi (1 / 2)).ae_eq_eval t
  refine integral_congr_ae ?_
  filter_upwards [hscale] with ω hω
  change Complex.exp (Complex.I * (β : ℂ) * (hW.itoIntegral H t ω : ℂ)) = _
  rw [hω]
  congr 1
  push_cast
  ring

end DelayCenterModels

/-! ### Subsection 4.2: Product of independent Poisson processes and diffusion coefficient -/

section ProductPoissonParity

/-- Product parity identity: `m * n` is even if and only if `m` and `n` are not both odd, expressed
algebraically as `evenParityIndicator (m * n) = 1 - oddParityIndicator m * oddParityIndicator n`. -/
theorem evenParityIndicator_mul (m n : ℕ) :
    evenParityIndicator (m * n) = 1 - oddParityIndicator m * oddParityIndicator n := by
  rcases Nat.even_or_odd' m with ⟨s₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' n with ⟨s₂, rfl | rfl⟩
  · rw [show 2 * s₁ * (2 * s₂) = 2 * (2 * s₁ * s₂) by ring]
    simp only [evenParityIndicator_two_mul, oddParityIndicator_two_mul]
    norm_num
  · rw [show 2 * s₁ * (2 * s₂ + 1) = 2 * (s₁ * (2 * s₂ + 1)) by ring]
    simp only [evenParityIndicator_two_mul, oddParityIndicator_two_mul]
    norm_num
  · rw [show (2 * s₁ + 1) * (2 * s₂) = 2 * ((2 * s₁ + 1) * s₂) by ring]
    simp only [evenParityIndicator_two_mul, oddParityIndicator_two_mul]
    norm_num
  · rw [show (2 * s₁ + 1) * (2 * s₂ + 1) = 2 * (2 * s₁ * s₂ + s₁ + s₂) + 1 by ring]
    simp only [evenParityIndicator_two_mul_add_one, oddParityIndicator_two_mul_add_one]
    norm_num

/-- Odd-parity multiplicative identity:
`oddParityIndicator (m * n) = oddParityIndicator m * oddParityIndicator n`. -/
theorem oddParityIndicator_mul (m n : ℕ) :
    oddParityIndicator (m * n) = oddParityIndicator m * oddParityIndicator n := by
  rw [oddParityIndicator_eq_one_sub_evenParityIndicator, evenParityIndicator_mul]
  ring

/-- Shifted product parity identity `evenParityIndicator (m * n + 1) =
oddParityIndicator m * oddParityIndicator n` corresponding to `χ̂(t) = χ(N(t) + 1)`. -/
theorem evenParityIndicator_mul_add_one (m n : ℕ) :
    evenParityIndicator (m * n + 1) = oddParityIndicator m * oddParityIndicator n := by
  rw [evenParityIndicator_add_one, oddParityIndicator_mul]

private lemma summable_and_integral_parity_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P) :
    Summable (fun s : ℕ ↦ P.real {ω | X ω = 2 * s}) ∧
      Summable (fun s : ℕ ↦ P.real {ω | X ω = 2 * s + 1}) ∧
      (∑' s : ℕ, P.real {ω | X ω = 2 * s}) = ∫ ω, evenParityIndicator (X ω) ∂P ∧
      (∑' s : ℕ, P.real {ω | X ω = 2 * s + 1}) = ∫ ω, oddParityIndicator (X ω) ∂P := by
  let μ : Measure ℕ := P.map X
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hsingle (k : ℕ) : P.real {ω | X ω = k} = μ.real {k} := by
    have hpre : {ω | X ω = k} = X ⁻¹' {k} := rfl
    rw [hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k), measureReal_def]
  have hsum_all : Summable (fun k : ℕ ↦ μ.real {k}) := by
    have hdisj : Pairwise (fun i j : ℕ ↦ Disjoint ({i} : Set ℕ) {j}) :=
      fun _ _ hij ↦ Set.disjoint_singleton.mpr hij
    have hunion : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by
      ext k; simp
    have htsum_enn : (∑' k : ℕ, μ {k}) = 1 := by
      rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, hunion, measure_univ]
    exact ENNReal.summable_toReal (by rw [htsum_enn]; exact ENNReal.one_ne_top)
  have hinj_even : Function.Injective (fun s : ℕ ↦ 2 * s) :=
    mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
  have hinj_odd : Function.Injective (fun s : ℕ ↦ 2 * s + 1) :=
    (add_left_injective 1).comp hinj_even
  have hsum_even : Summable (fun s : ℕ ↦ P.real {ω | X ω = 2 * s}) := by
    simp_rw [hsingle]
    exact hsum_all.comp_injective hinj_even
  have hsum_odd : Summable (fun s : ℕ ↦ P.real {ω | X ω = 2 * s + 1}) := by
    simp_rw [hsingle]
    exact hsum_all.comp_injective hinj_odd
  have hint_countable {φ : ℕ → ℝ} (hφ_bdd : ∀ n, ‖φ n‖ ≤ 1) :
      ∫ ω, φ (X ω) ∂P = ∑' n : ℕ, μ.real {n} * φ n := by
    have hmap := integral_map hX (measurable_of_countable φ).aestronglyMeasurable
    rw [← hmap]
    have hint_μ : Integrable φ μ :=
      Integrable.of_bound (measurable_of_countable φ).aestronglyMeasurable 1
        (.of_forall hφ_bdd)
    rw [integral_countable hint_μ]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul]
  have heven_eq : (∑' s : ℕ, P.real {ω | X ω = 2 * s}) = ∫ ω, evenParityIndicator (X ω) ∂P := by
    have hφ_bdd (n : ℕ) : ‖evenParityIndicator n‖ ≤ 1 :=
      (isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp
        (fun _ m ↦ m)).norm_le_one () n
    rw [hint_countable hφ_bdd]
    let f : ℕ → ℝ := fun n ↦ μ.real {n} * evenParityIndicator n
    have hf_even : HasSum (fun s : ℕ ↦ f (2 * s)) (∑' s : ℕ, P.real {ω | X ω = 2 * s}) := by
      convert hsum_even.hasSum using 1
      ext s
      simp [f, hsingle]
    have hf_odd : HasSum (fun s : ℕ ↦ f (2 * s + 1)) 0 := by
      convert hasSum_zero (α := ℝ) (β := ℕ) using 1
      ext s
      simp [f]
    exact ((hf_even.even_add_odd hf_odd).tsum_eq.trans (add_zero _)).symm
  have hodd_eq : (∑' s : ℕ, P.real {ω | X ω = 2 * s + 1}) = ∫ ω, oddParityIndicator (X ω) ∂P := by
    have hφ_bdd (n : ℕ) : ‖oddParityIndicator n‖ ≤ 1 :=
      (isConditionallyPeriodicIndicator_oddParityIndicator.isIndicatorProcess_comp
        (fun _ m ↦ m)).norm_le_one () n
    rw [hint_countable hφ_bdd]
    let f : ℕ → ℝ := fun n ↦ μ.real {n} * oddParityIndicator n
    have hf_even : HasSum (fun s : ℕ ↦ f (2 * s)) 0 := by
      convert hasSum_zero (α := ℝ) (β := ℕ) using 1
      ext s
      simp [f]
    have hf_odd : HasSum (fun s : ℕ ↦ f (2 * s + 1)) (∑' s : ℕ, P.real {ω | X ω = 2 * s + 1}) := by
      convert hsum_odd.hasSum using 1
      ext s
      simp [f, hsingle]
    exact ((hf_even.even_add_odd hf_odd).tsum_eq.trans (zero_add _)).symm
  exact ⟨hsum_even, hsum_odd, heven_eq, hodd_eq⟩

/-- **Product even-probability series identity**: for any two independent a.e.-measurable
`ℕ`-valued random variables `N₁` and `N₂` on a probability space, all three parity probability
series are summable and
`∑' s, P(N₁ * N₂ = 2s) = 1 - (∑' s₁, P(N₁ = 2s₁ + 1)) * (∑' s₂, P(N₂ = 2s₂ + 1))`. -/
theorem tsum_prob_even_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₁ N₂ : Ω → ℕ}
    (hN₁ : AEMeasurable N₁ P) (hN₂ : AEMeasurable N₂ P) (hind : IndepFun N₁ N₂ P) :
    Summable (fun s : ℕ ↦ P.real {ω | N₁ ω * N₂ ω = 2 * s}) ∧
      Summable (fun s₁ : ℕ ↦ P.real {ω | N₁ ω = 2 * s₁ + 1}) ∧
      Summable (fun s₂ : ℕ ↦ P.real {ω | N₂ ω = 2 * s₂ + 1}) ∧
      (∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s}) =
        1 - (∑' s₁ : ℕ, P.real {ω | N₁ ω = 2 * s₁ + 1}) *
          (∑' s₂ : ℕ, P.real {ω | N₂ ω = 2 * s₂ + 1}) := by
  have hmul_aem : AEMeasurable (fun ω ↦ N₁ ω * N₂ ω) P := hN₁.mul hN₂
  obtain ⟨hsum_prod, -, heven_prod, -⟩ := summable_and_integral_parity_of_aemeasurable hmul_aem
  obtain ⟨-, hsum_odd₁, -, hodd₁⟩ := summable_and_integral_parity_of_aemeasurable hN₁
  obtain ⟨-, hsum_odd₂, -, hodd₂⟩ := summable_and_integral_parity_of_aemeasurable hN₂
  refine ⟨hsum_prod, hsum_odd₁, hsum_odd₂, ?_⟩
  rw [heven_prod, hodd₁, hodd₂]
  simp_rw [evenParityIndicator_mul]
  have hm_odd : Measurable oddParityIndicator := measurable_of_countable _
  have hind_odd : IndepFun (oddParityIndicator ∘ N₁) (oddParityIndicator ∘ N₂) P :=
    hind.comp hm_odd hm_odd
  have hae₁ : AEStronglyMeasurable (fun ω ↦ oddParityIndicator (N₁ ω)) P :=
    (hm_odd.comp_aemeasurable hN₁).aestronglyMeasurable
  have hae₂ : AEStronglyMeasurable (fun ω ↦ oddParityIndicator (N₂ ω)) P :=
    (hm_odd.comp_aemeasurable hN₂).aestronglyMeasurable
  have hint_prod : Integrable (fun ω ↦ oddParityIndicator (N₁ ω) * oddParityIndicator (N₂ ω)) P :=
    Integrable.of_bound (hae₁.mul hae₂) 1 (.of_forall fun ω ↦ by
      have hb := ((isConditionallyPeriodicIndicator_oddParityIndicator.isIndicatorProcess_comp
        (fun _ ω' ↦ N₁ ω')).mul
        (isConditionallyPeriodicIndicator_oddParityIndicator.isIndicatorProcess_comp
          (fun _ ω' ↦ N₂ ω'))).norm_le_one () ω
      exact hb)
  rw [integral_sub (integrable_const 1) hint_prod, integral_const, probReal_univ, smul_eq_mul,
    mul_one]
  congr 1
  exact hind_odd.integral_fun_mul_eq_mul_integral hae₁ hae₂

/-- **Expectation and even-series identity for the product of two independent Poisson variables**
`N₁ ~ Po(μ₁ * t)` and `N₂ ~ Po(μ₂ * t)`:
`E[evenParityIndicator(N₁ * N₂)] = ∑' s, P(N₁ * N₂ = 2s)`
`= 1 - (1/4)(1 - exp(-2 μ₁ t))(1 - exp(-2 μ₂ t))`
`= (1/4)(4 - (1 - exp(-2 μ₁ t))(1 - exp(-2 μ₂ t)))`. -/
theorem integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : Ω → ℕ} {μ₁ μ₂ t : ℝ≥0}
    (hN₁ : HasLaw N₁ (poissonMeasure (μ₁ * t)) P)
    (hN₂ : HasLaw N₂ (poissonMeasure (μ₂ * t)) P)
    (hind : IndepFun N₁ N₂ P) :
    ∫ ω, evenParityIndicator (N₁ ω * N₂ ω) ∂P =
        1 - (1 / 4 : ℝ) * (1 - Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))) *
          (1 - Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ))) ∧
      ∫ ω, evenParityIndicator (N₁ ω * N₂ ω) ∂P =
        (1 / 4 : ℝ) * (4 - (1 - Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))) *
          (1 - Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ)))) ∧
      (∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s}) =
        ∫ ω, evenParityIndicator (N₁ ω * N₂ ω) ∂P := by
  have := hN₁.isProbabilityMeasure
  have hmul_aem : AEMeasurable (fun ω ↦ N₁ ω * N₂ ω) P := hN₁.aemeasurable.mul hN₂.aemeasurable
  obtain ⟨-, -, heven_prod, -⟩ := summable_and_integral_parity_of_aemeasurable hmul_aem
  have htsum := (tsum_prob_even_mul_of_indepFun hN₁.aemeasurable hN₂.aemeasurable hind).2.2.2
  have hodd₁ := tsum_prob_odd_of_hasLaw_poissonMeasure hN₁
  have hodd₂ := tsum_prob_odd_of_hasLaw_poissonMeasure hN₂
  have hval₁ : (∑' s₁ : ℕ, P.real {ω | N₁ ω = 2 * s₁ + 1}) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))) := by
    rw [hodd₁.1, hodd₁.2.1]
    push_cast
    ring_nf
  have hval₂ : (∑' s₂ : ℕ, P.real {ω | N₂ ω = 2 * s₂ + 1}) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ))) := by
    rw [hodd₂.1, hodd₂.2.1]
    push_cast
    ring_nf
  have heq1 : ∫ ω, evenParityIndicator (N₁ ω * N₂ ω) ∂P =
      1 - (1 / 4 : ℝ) * (1 - Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))) *
        (1 - Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ))) := by
    rw [← heven_prod, htsum, hval₁, hval₂]
    ring
  refine ⟨heq1, ?_, heven_prod⟩
  rw [heq1]
  ring

/-- **Strict dominance of motion over rest** for the product of two independent Poisson variables
`N₁ ~ Po(μ₁ * t)` and `N₂ ~ Po(μ₂ * t)`: the probability of an even product (particle in motion)
strictly exceeds `3 / 4`, whereas the probability of an odd product (particle at rest) is strictly
below `1 / 4`. -/
theorem three_quarters_lt_tsum_prob_even_mul_of_hasLaw_poissonMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : Ω → ℕ} {μ₁ μ₂ t : ℝ≥0}
    (hN₁ : HasLaw N₁ (poissonMeasure (μ₁ * t)) P)
    (hN₂ : HasLaw N₂ (poissonMeasure (μ₂ * t)) P)
    (hind : IndepFun N₁ N₂ P) :
    (3 / 4 : ℝ) < ∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s} ∧
      (∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s + 1}) < 1 / 4 ∧
      (∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s + 1}) <
        ∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s} := by
  have := hN₁.isProbabilityMeasure
  have hprod := integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure hN₁ hN₂ hind
  have hmul_aem : AEMeasurable (fun ω ↦ N₁ ω * N₂ ω) P := hN₁.aemeasurable.mul hN₂.aemeasurable
  obtain ⟨-, -, heven_int, hodd_int⟩ := summable_and_integral_parity_of_aemeasurable hmul_aem
  let e₁ : ℝ := Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))
  let e₂ : ℝ := Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ))
  have he₁_pos : 0 < e₁ := Real.exp_pos _
  have he₂_pos : 0 < e₂ := Real.exp_pos _
  have he₂_le : e₂ ≤ 1 := by
    dsimp only [e₂]
    exact Real.exp_le_one_iff.mpr (by nlinarith [μ₂.coe_nonneg, t.coe_nonneg])
  have hlt_one : (1 - e₁) * (1 - e₂) < 1 := by
    have hpos : 0 < e₁ * (1 - e₂) + e₂ := add_pos_of_nonneg_of_pos
      (mul_nonneg he₁_pos.le (sub_nonneg.mpr he₂_le)) he₂_pos
    linarith
  have heven_gt : (3 / 4 : ℝ) < ∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s} := by
    rw [hprod.2.2, hprod.1]
    change (3 / 4 : ℝ) < 1 - (1 / 4 : ℝ) * (1 - e₁) * (1 - e₂)
    linarith
  have hsum_one : (∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s}) +
      (∑' s : ℕ, P.real {ω | N₁ ω * N₂ ω = 2 * s + 1}) = 1 := by
    rw [heven_int, hodd_int]
    simp_rw [oddParityIndicator_eq_one_sub_evenParityIndicator]
    have hint_even : Integrable (fun ω ↦ evenParityIndicator (N₁ ω * N₂ ω)) P :=
      Integrable.of_bound
        ((measurable_of_countable evenParityIndicator).comp_aemeasurable
          (hN₁.aemeasurable.mul hN₂.aemeasurable)).aestronglyMeasurable 1
        (.of_forall fun ω ↦ (isConditionallyPeriodicIndicator_evenParityIndicator
          |>.isIndicatorProcess_comp (fun _ ω' ↦ N₁ ω' * N₂ ω')).norm_le_one () ω)
    rw [integral_sub (integrable_const 1) hint_even, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    ring
  exact ⟨heven_gt, by linarith, by linarith⟩

/-- For the shifted indicator `χ̂(t) = evenParityIndicator (N₁ * N₂ + 1)` (reversing the roles of
motion and rest), the expectation / probability of motion equals
`(1/4)(1 - exp(-2 μ₁ t))(1 - exp(-2 μ₂ t)) < 1/4 < 1/2`. -/
theorem integral_shifted_evenParityIndicator_mul_lt_one_quarter
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : Ω → ℕ} {μ₁ μ₂ t : ℝ≥0}
    (hN₁ : HasLaw N₁ (poissonMeasure (μ₁ * t)) P)
    (hN₂ : HasLaw N₂ (poissonMeasure (μ₂ * t)) P)
    (hind : IndepFun N₁ N₂ P) :
    ∫ ω, evenParityIndicator (N₁ ω * N₂ ω + 1) ∂P =
        (1 / 4 : ℝ) * (1 - Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))) *
          (1 - Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ))) ∧
      ∫ ω, evenParityIndicator (N₁ ω * N₂ ω + 1) ∂P < 1 / 4 := by
  have := hN₁.isProbabilityMeasure
  have hprod := integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure hN₁ hN₂ hind
  have hbounds := three_quarters_lt_tsum_prob_even_mul_of_hasLaw_poissonMeasure hN₁ hN₂ hind
  have hmul_aem : AEMeasurable (fun ω ↦ N₁ ω * N₂ ω) P := hN₁.aemeasurable.mul hN₂.aemeasurable
  obtain ⟨-, -, -, hodd_int⟩ := summable_and_integral_parity_of_aemeasurable hmul_aem
  simp_rw [evenParityIndicator_add_one]
  refine ⟨?_, hodd_int ▸ hbounds.2.1⟩
  simp_rw [oddParityIndicator_eq_one_sub_evenParityIndicator]
  have hint_even : Integrable (fun ω ↦ evenParityIndicator (N₁ ω * N₂ ω)) P :=
    Integrable.of_bound
      ((measurable_of_countable evenParityIndicator).comp_aemeasurable
        (hN₁.aemeasurable.mul hN₂.aemeasurable)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (isConditionallyPeriodicIndicator_evenParityIndicator
        |>.isIndicatorProcess_comp (fun _ ω' ↦ N₁ ω' * N₂ ω')).norm_le_one () ω)
  rw [integral_sub (integrable_const 1) hint_even, integral_const, probReal_univ, smul_eq_mul,
    mul_one, hprod.1]
  ring

end ProductPoissonParity

/-! ### Subsection 4.2: Time-dependent diffusion coefficient `D(t)` and asymptotic limits -/

section DiffusionCoefficientAndAsymptotics

/-- Time-dependent effective diffusion coefficient
`D(t) = (1/4) b² (4 - (1 - exp(-2 μ₁ t))(1 - exp(-2 μ₂ t)))` of a one-dimensional Brownian
diffusion interrupted by delay centers governed by the product of two independent homogeneous
Poisson processes of rates `μ₁` and `μ₂`. -/
def productPoissonDiffCoeff (b : ℝ) (μ₁ μ₂ : ℝ≥0) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * b ^ 2 *
    (4 - (1 - Real.exp (-2 * (μ₁ : ℝ) * t)) * (1 - Real.exp (-2 * (μ₂ : ℝ) * t)))

/-- Function-level unfolding lemma for `productPoissonDiffCoeff`. -/
theorem productPoissonDiffCoeff_def (b : ℝ) (μ₁ μ₂ : ℝ≥0) :
    productPoissonDiffCoeff b μ₁ μ₂ = fun t ↦
      (1 / 4 : ℝ) * b ^ 2 *
        (4 - (1 - Real.exp (-2 * (μ₁ : ℝ) * t)) * (1 - Real.exp (-2 * (μ₂ : ℝ) * t))) :=
  rfl

/-- Pointwise evaluation formula for `productPoissonDiffCoeff`. -/
@[simp, grind =]
theorem productPoissonDiffCoeff_apply (b : ℝ) (μ₁ μ₂ : ℝ≥0) (t : ℝ) :
    productPoissonDiffCoeff b μ₁ μ₂ t =
      (1 / 4 : ℝ) * b ^ 2 *
        (4 - (1 - Real.exp (-2 * (μ₁ : ℝ) * t)) * (1 - Real.exp (-2 * (μ₂ : ℝ) * t))) :=
  rfl

/-- Initial value `D(0) = b²` of the effective diffusion coefficient. -/
theorem productPoissonDiffCoeff_zero (b : ℝ) (μ₁ μ₂ : ℝ≥0) :
    productPoissonDiffCoeff b μ₁ μ₂ 0 = b ^ 2 := by
  simp only [productPoissonDiffCoeff_apply, mul_zero, Real.exp_zero, sub_self, sub_zero]
  ring

/-- Rate-positivity sharpness: at `μ₁ = 0`, `productPoissonDiffCoeff b 0 μ₂ t = b²` everywhere. -/
theorem productPoissonDiffCoeff_zero_rate_left (b : ℝ) (μ₂ : ℝ≥0) (t : ℝ) :
    productPoissonDiffCoeff b 0 μ₂ t = b ^ 2 := by
  simp only [productPoissonDiffCoeff_apply, NNReal.coe_zero, mul_zero, zero_mul, Real.exp_zero,
    sub_self, sub_zero]
  ring

/-- Continuity of `t ↦ productPoissonDiffCoeff b μ₁ μ₂ t` on `ℝ`. -/
theorem continuous_productPoissonDiffCoeff (b : ℝ) (μ₁ μ₂ : ℝ≥0) :
    Continuous (productPoissonDiffCoeff b μ₁ μ₂) := by
  rw [productPoissonDiffCoeff_def]
  fun_prop

/-- Expectation representation `D(t) = (1/2) b² E[1 + cos(π N₁(t) N₂(t))]` for independent
Poisson random variables `N₁(t) ~ Po(μ₁ * t)` and `N₂(t) ~ Po(μ₂ * t)`. -/
theorem productPoissonDiffCoeff_eq_half_sq_mul_integral_one_add_cos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ≥0 → Ω → ℕ}
    (b : ℝ) {μ₁ μ₂ : ℝ≥0} (t : ℝ≥0)
    (hN₁ : HasLaw (N₁ t) (poissonMeasure (μ₁ * t)) P)
    (hN₂ : HasLaw (N₂ t) (poissonMeasure (μ₂ * t)) P)
    (hind : IndepFun (N₁ t) (N₂ t) P) :
    productPoissonDiffCoeff b μ₁ μ₂ (t : ℝ) =
      (1 / 2 : ℝ) * b ^ 2 *
        ∫ ω, (1 + Real.cos (Real.pi * ((N₁ t ω * N₂ t ω : ℕ) : ℝ))) ∂P := by
  have hprod := (integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure hN₁ hN₂ hind).2.1
  have hpull : (1 / 2 : ℝ) * ∫ ω, (1 + Real.cos (Real.pi * ((N₁ t ω * N₂ t ω : ℕ) : ℝ))) ∂P =
      ∫ ω, evenParityIndicator (N₁ t ω * N₂ t ω) ∂P := by
    rw [← integral_const_mul]
    simp_rw [← evenParityIndicator_def]
  calc productPoissonDiffCoeff b μ₁ μ₂ (t : ℝ)
      = b ^ 2 * ((1 / 4 : ℝ) * (4 - (1 - Real.exp (-2 * (μ₁ : ℝ) * (t : ℝ))) *
          (1 - Real.exp (-2 * (μ₂ : ℝ) * (t : ℝ))))) := by
        rw [productPoissonDiffCoeff_apply]; ring
    _ = b ^ 2 * ∫ ω, evenParityIndicator (N₁ t ω * N₂ t ω) ∂P := by rw [← hprod]
    _ = (1 / 2 : ℝ) * b ^ 2 *
          ∫ ω, (1 + Real.cos (Real.pi * ((N₁ t ω * N₂ t ω : ℕ) : ℝ))) ∂P := by
        rw [← hpull]; ring

private lemma map_coe_timeMeasure (t : ℝ≥0) :
    (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc 0 (t : ℝ)) := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc t, he.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, and_iff_right_iff_imp]
  exact fun hx ↦ hx.1.le

private lemma integral_timeMeasure_eq_intervalIntegral (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ τ : ℝ≥0, f (τ : ℝ) ∂(timeMeasure t) = ∫ u in (0 : ℝ)..(t : ℝ), f u := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← he.integral_map, map_coe_timeMeasure t, intervalIntegral.integral_of_le t.coe_nonneg]

/-- **Mean-square displacement formula** for the one-dimensional delay-center Brownian diffusion
interrupted by the product of two independent Poisson processes `N₁(τ) ~ Po(μ₁ * τ)` and
`N₂(τ) ~ Po(μ₂ * τ)`:
`E[y(t)²] = ∫₀^t productPoissonDiffCoeff b μ₁ μ₂ τ dτ`. -/
theorem IsOneDimDelayCenterDriftless.integral_sq_productPoisson
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ w P}
    {N₁ N₂ : ℝ≥0 → Ω → ℕ} {b : ℝ} {μ₁ μ₂ : ℝ≥0} {y : ℝ≥0 → Ω → ℝ}
    (hy : IsOneDimDelayCenterDriftless hW (fun τ ω ↦ N₁ τ ω * N₂ τ ω) (fun _ ↦ b) y)
    (hN₁ : ∀ τ : ℝ≥0, HasLaw (N₁ τ) (poissonMeasure (μ₁ * τ)) P)
    (hN₂ : ∀ τ : ℝ≥0, HasLaw (N₂ τ) (poissonMeasure (μ₂ * τ)) P)
    (hind : ∀ τ : ℝ≥0, IndepFun (N₁ τ) (N₂ τ) P) (t : ℝ≥0) :
    ∫ ω, (y t ω) ^ 2 ∂P = ∫ τ in (0 : ℝ)..(t : ℝ), productPoissonDiffCoeff b μ₁ μ₂ τ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hy with ⟨hc, hH, -, hyeq⟩
  let H : ℝ≥0 → Ω → ℝ := fun τ ω ↦ evenParityIndicator (N₁ τ ω * N₂ τ ω) * b
  have hy_sq : ∫ ω, (y t ω) ^ 2 ∂P = ∫ ω, (hW.itoIntegral H t ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hyeq t] with ω hω
    rw [hω]
  rw [hy_sq, hW.integral_sq_itoIntegral hc hH t]
  have hint_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hslice (τ : ℝ≥0) : ∫ ω, (H τ ω) ^ 2 ∂P = productPoissonDiffCoeff b μ₁ μ₂ (τ : ℝ) := by
    have hsq (ω : Ω) : (H τ ω) ^ 2 = b ^ 2 * evenParityIndicator (N₁ τ ω * N₂ τ ω) := by
      dsimp only [H]
      have hsq_ind : (evenParityIndicator (N₁ τ ω * N₂ τ ω)) ^ 2 =
          evenParityIndicator (N₁ τ ω * N₂ τ ω) :=
        (isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp
          (fun s ω' ↦ N₁ s ω' * N₂ s ω')).sq_eq_self τ ω
      calc (evenParityIndicator (N₁ τ ω * N₂ τ ω) * b) ^ 2
          = b ^ 2 * (evenParityIndicator (N₁ τ ω * N₂ τ ω)) ^ 2 := by ring
        _ = b ^ 2 * evenParityIndicator (N₁ τ ω * N₂ τ ω) := by rw [hsq_ind]
    simp_rw [hsq]
    rw [integral_const_mul,
      (integral_evenParityIndicator_mul_of_hasLaw_poissonMeasure (hN₁ τ) (hN₂ τ) (hind τ)).2.1,
      productPoissonDiffCoeff_apply]
    ring
  simp_rw [hslice]
  exact integral_timeMeasure_eq_intervalIntegral (productPoissonDiffCoeff b μ₁ μ₂) t

/-- Fundamental-theorem-of-calculus derivative identity
`d/dt (∫₀^t productPoissonDiffCoeff b μ₁ μ₂ τ dτ) = productPoissonDiffCoeff b μ₁ μ₂ t` at every
`t : ℝ`. -/
theorem hasDerivAt_integral_productPoissonDiffCoeff (b : ℝ) (μ₁ μ₂ : ℝ≥0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, productPoissonDiffCoeff b μ₁ μ₂ τ)
      (productPoissonDiffCoeff b μ₁ μ₂ t) t := by
  have hcont := continuous_productPoissonDiffCoeff b μ₁ μ₂
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Direct time-derivative identity `d E[y(t)²] / dt = D(t)` within `[0, ∞)` at every `t : ℝ≥0`
(including the right-derivative `D(0) = b²` at `t = 0`) for any solution `y` of the driftless
product-Poisson delay-center SDE. -/
theorem IsOneDimDelayCenterDriftless.hasDerivWithinAt_integral_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ w P}
    {N₁ N₂ : ℝ≥0 → Ω → ℕ} {b : ℝ} {μ₁ μ₂ : ℝ≥0} {y : ℝ≥0 → Ω → ℝ}
    (hy : IsOneDimDelayCenterDriftless hW (fun τ ω ↦ N₁ τ ω * N₂ τ ω) (fun _ ↦ b) y)
    (hN₁ : ∀ τ : ℝ≥0, HasLaw (N₁ τ) (poissonMeasure (μ₁ * τ)) P)
    (hN₂ : ∀ τ : ℝ≥0, HasLaw (N₂ τ) (poissonMeasure (μ₂ * τ)) P)
    (hind : ∀ τ : ℝ≥0, IndepFun (N₁ τ) (N₂ τ) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, (y u.toNNReal ω) ^ 2 ∂P)
      (productPoissonDiffCoeff b μ₁ μ₂ (t : ℝ)) (Set.Ici 0) (t : ℝ) := by
  have hderiv := (hasDerivAt_integral_productPoissonDiffCoeff b μ₁ μ₂ (t : ℝ)).hasDerivWithinAt
    (s := Set.Ici 0)
  refine hderiv.congr (fun u hu ↦ ?_) ?_
  · rw [hy.integral_sq_productPoisson hN₁ hN₂ hind u.toNNReal, Real.coe_toNNReal u hu]
  · rw [Real.toNNReal_coe, hy.integral_sq_productPoisson hN₁ hN₂ hind t]

private lemma tendsto_exp_neg_two_mul_atTop {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * (r : ℝ) * t)) atTop (𝓝 0) := by
  have hneg : -2 * (r : ℝ) < 0 := by
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    linarith
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)

/-- **Asymptotic diffusion coefficient limit** `lim_{t → ∞} D(t) = (3 / 4) b²` when both Poisson
rates `μ₁` and `μ₂` are strictly positive. -/
theorem tendsto_productPoissonDiffCoeff_atTop (b : ℝ) {μ₁ μ₂ : ℝ≥0}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Tendsto (productPoissonDiffCoeff b μ₁ μ₂) atTop (𝓝 ((3 / 4 : ℝ) * b ^ 2)) := by
  have he₁ := tendsto_exp_neg_two_mul_atTop hμ₁
  have he₂ := tendsto_exp_neg_two_mul_atTop hμ₂
  have hlim : Tendsto (fun t : ℝ ↦
      (1 / 4 : ℝ) * b ^ 2 *
        (4 - (1 - Real.exp (-2 * (μ₁ : ℝ) * t)) * (1 - Real.exp (-2 * (μ₂ : ℝ) * t))))
      atTop (𝓝 ((1 / 4 : ℝ) * b ^ 2 * (4 - (1 - 0) * (1 - 0)))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.sub ((tendsto_const_nhds.sub he₁).mul (tendsto_const_nhds.sub he₂)))
  rw [show (1 / 4 : ℝ) * b ^ 2 * (4 - (1 - (0 : ℝ)) * (1 - 0)) = (3 / 4 : ℝ) * b ^ 2 by ring]
    at hlim
  simpa only [← productPoissonDiffCoeff_def] using hlim

private lemma tendsto_coe_nnreal_atTop : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
  tendsto_atTop.mpr fun a ↦ (eventually_ge_atTop a.toNNReal).mono fun _ ht ↦
    (Real.le_coe_toNNReal a).trans (NNReal.coe_le_coe.mpr ht)

/-- **Asymptotic even-parity equidistribution** for a single homogeneous Poisson process of positive
rate `μ > 0`: `lim_{t → ∞} ∑' s, P(N(t) = 2s) = 1 / 2`. -/
theorem IsHomogeneousPoissonProcess.tendsto_tsum_prob_even_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {μ : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess N μ P) (hμ : 0 < μ) :
    Tendsto (fun t : ℝ≥0 ↦ ∑' s : ℕ, P.real {ω | N t ω = 2 * s}) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hform (t : ℝ≥0) : (∑' s : ℕ, P.real {ω | N t ω = 2 * s}) =
      (1 / 2 : ℝ) * (1 + Real.exp (-2 * (μ : ℝ) * (t : ℝ))) := by
    have hev := tsum_prob_even_of_hasLaw_poissonMeasure (hN.hasLaw_eval t)
    rw [hev.1, hev.2]
    push_cast
    ring_nf
  simp_rw [hform]
  have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * (μ : ℝ) * (t : ℝ))) atTop (𝓝 0) :=
    (tendsto_exp_neg_two_mul_atTop hμ).comp tendsto_coe_nnreal_atTop
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add hexp)
  simpa using hlim

/-- **Asymptotic odd-parity equidistribution** for a single homogeneous Poisson process of positive
rate `μ > 0`: `lim_{t → ∞} ∑' s, P(N(t) = 2s + 1) = 1 / 2`. -/
theorem IsHomogeneousPoissonProcess.tendsto_tsum_prob_odd_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {μ : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess N μ P) (hμ : 0 < μ) :
    Tendsto (fun t : ℝ≥0 ↦ ∑' s : ℕ, P.real {ω | N t ω = 2 * s + 1}) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hform (t : ℝ≥0) : (∑' s : ℕ, P.real {ω | N t ω = 2 * s + 1}) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (μ : ℝ) * (t : ℝ))) := by
    have hod := tsum_prob_odd_of_hasLaw_poissonMeasure (hN.hasLaw_eval t)
    rw [hod.1, hod.2.1]
    push_cast
    ring_nf
  simp_rw [hform]
  have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * (μ : ℝ) * (t : ℝ))) atTop (𝓝 0) :=
    (tendsto_exp_neg_two_mul_atTop hμ).comp tendsto_coe_nnreal_atTop
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
  simpa using hlim

end DiffusionCoefficientAndAsymptotics

/-! ### Concrete joint intended-domain witness for product-Poisson delay-center diffusion -/

section ConcreteModel

private noncomputable def rightGridStep (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌊t * ((n : ℝ≥0) + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma rightGridStep_eq_on_strip (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Set.Ico ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) (((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1))) :
    rightGridStep n t = ((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) := by
  have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have hlt : t * ((n : ℝ≥0) + 1) < (k : ℝ≥0) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hn).mp ht.2
  have hfl : ⌊t * ((n : ℝ≥0) + 1)⌋₊ = k :=
    (Nat.floor_eq_iff (zero_le (a := t * ((n : ℝ≥0) + 1)))).mpr ⟨(div_le_iff₀ hn).mp ht.1, hlt⟩
  simp [rightGridStep, hfl]

private lemma rightGridStep_bounds (n : ℕ) (t : ℝ≥0) :
    t ≤ rightGridStep n t ∧ rightGridStep n t ≤ t + 1 / ((n : ℝ≥0) + 1) := by
  have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  constructor
  · rw [rightGridStep, le_div_iff₀ hn]
    push_cast
    exact (Nat.lt_floor_add_one (t * ((n : ℝ≥0) + 1))).le
  · rw [rightGridStep, div_le_iff₀ hn]
    have hle : ((⌊t * ((n : ℝ≥0) + 1)⌋₊ : ℕ) : ℝ≥0) ≤ t * ((n : ℝ≥0) + 1) :=
      Nat.floor_le (zero_le (a := t * ((n : ℝ≥0) + 1)))
    push_cast
    calc ((⌊t * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) + 1)
        ≤ t * ((n : ℝ≥0) + 1) + 1 := add_le_add_left hle 1
      _ = (t + 1 / ((n : ℝ≥0) + 1)) * ((n : ℝ≥0) + 1) := by
          rw [add_mul, one_div, inv_mul_cancel₀ hn.ne']

private def locallyFiniteOnNatSet : Set (Measure ℝ≥0) :=
  {μ | ∀ m : ℕ, μ (Set.Ioc 0 (m : ℝ≥0)) < ∞}

private lemma measurableSet_locallyFiniteOnNatSet : MeasurableSet locallyFiniteOnNatSet := by
  have heq : locallyFiniteOnNatSet =
      ⋂ m : ℕ, (fun μ : Measure ℝ≥0 ↦ μ (Set.Ioc 0 (m : ℝ≥0))) ⁻¹' Set.Iio ∞ := by
    ext μ
    simp [locallyFiniteOnNatSet]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦
    (Measure.measurable_coe measurableSet_Ioc) measurableSet_Iio

private noncomputable def regNatCount (t : ℝ≥0) (μ : Measure ℝ≥0) : ℕ := by
  classical
  exact if μ ∈ locallyFiniteOnNatSet then ⌊(μ (Set.Ioc 0 t)).toNNReal⌋₊ else 0

private lemma measurable_uncurry_regNatCount :
    Measurable (Function.uncurry regNatCount) := by
  classical
  let g (n : ℕ) : ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun p ↦
    if p.2 ∈ locallyFiniteOnNatSet then p.2 (Set.Ioc 0 (rightGridStep n p.1)) else 0
  have hg_raw_meas (n : ℕ) :
      Measurable (fun p : ℝ≥0 × Measure ℝ≥0 ↦ p.2 (Set.Ioc 0 (rightGridStep n p.1))) := by
    intro B hB
    have hpre : (fun p : ℝ≥0 × Measure ℝ≥0 ↦ p.2 (Set.Ioc 0 (rightGridStep n p.1))) ⁻¹' B =
        ⋃ k : ℕ, Set.Ico ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) (((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)) ×ˢ
          ((fun μ : Measure ℝ≥0 ↦
            μ (Set.Ioc 0 (((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)))) ⁻¹' B) := by
      ext ⟨t, μ⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod]
      constructor
      · intro hp
        have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
        let k := ⌊t * ((n : ℝ≥0) + 1)⌋₊
        have hmem : t ∈ Set.Ico ((k : ℝ≥0) / ((n : ℝ≥0) + 1))
            (((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)) := by
          refine ⟨(div_le_iff₀ hn).mpr (Nat.floor_le (zero_le (a := t * ((n : ℝ≥0) + 1)))),
            (lt_div_iff₀ hn).mpr ?_⟩
          dsimp only [k]
          push_cast
          exact Nat.lt_floor_add_one (t * ((n : ℝ≥0) + 1))
        exact ⟨k, hmem, rightGridStep_eq_on_strip n k hmem ▸ hp⟩
      · rintro ⟨k, hmem, hp⟩
        rwa [rightGridStep_eq_on_strip n k hmem]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      measurableSet_Ico.prod ((Measure.measurable_coe measurableSet_Ioc) hB)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (hg_raw_meas n).ite (measurableSet_locallyFiniteOnNatSet.preimage measurable_snd)
      measurable_const
  let f : ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun p ↦
    if p.2 ∈ locallyFiniteOnNatSet then p.2 (Set.Ioc 0 p.1) else 0
  have hlim (p : ℝ≥0 × Measure ℝ≥0) : Tendsto (fun n : ℕ ↦ g n p) atTop (𝓝 (f p)) := by
    dsimp only [g, f]
    by_cases hp : p.2 ∈ locallyFiniteOnNatSet
    · simp only [hp, ↓reduceIte]
      let S (n : ℕ) : Set ℝ≥0 := Set.Ioc 0 (p.1 + 1 / ((n : ℝ≥0) + 1))
      have hanti : Antitone S := fun m n hmn x hx ↦ by
        refine ⟨hx.1, hx.2.trans (add_le_add_right ?_ p.1)⟩
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hinter : (⋂ n : ℕ, S n) = Set.Ioc 0 p.1 := by
        ext x
        simp only [S, Set.mem_iInter, Set.mem_Ioc]
        refine ⟨fun hx ↦ ⟨(hx 0).1, ?_⟩, fun hx n ↦ ⟨hx.1, hx.2.trans le_self_add⟩⟩
        have hreal : Tendsto (fun n : ℕ ↦ (p.1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (p.1 : ℝ)) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact NNReal.coe_le_coe.mp (ge_of_tendsto hreal
          (.of_forall fun n ↦ by exact_mod_cast (hx n).2))
      have hfin0 : p.2 (S 0) ≠ ∞ := by
        have hsub : S 0 ⊆ Set.Ioc 0 (⌈p.1 + 1⌉₊ : ℝ≥0) :=
          Set.Ioc_subset_Ioc_right (by simpa [S] using Nat.le_ceil (p.1 + 1))
        exact ((measure_mono hsub).trans_lt (hp ⌈p.1 + 1⌉₊)).ne
      have htend_S : Tendsto (fun n : ℕ ↦ p.2 (S n)) atTop (𝓝 (p.2 (Set.Ioc 0 p.1))) := by
        rw [← hinter]
        exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti
          ⟨0, hfin0⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_S
        (fun n ↦ measure_mono (Set.Ioc_subset_Ioc_right (rightGridStep_bounds n p.1).1))
        (fun n ↦ measure_mono (Set.Ioc_subset_Ioc_right (rightGridStep_bounds n p.1).2))
    · simp [hp]
  have hf_meas : Measurable f := measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hlim)
  have heq : Function.uncurry regNatCount = (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) ∘ f := by
    ext ⟨t, μ⟩
    by_cases hμ : μ ∈ locallyFiniteOnNatSet <;> simp [regNatCount, f, hμ]
  rw [heq]
  exact Measurable.nat_floor (Measurable.ennreal_toNNReal hf_meas)

private lemma ae_regNatCount_eq (r : ℝ≥0) :
    have _ : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
      nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
    ∀ᵐ μ ∂((r : ℝ≥0∞) • nnvolume).poissonLaw,
      ∀ t : ℝ≥0, regNatCount t μ = ⌊(μ (Set.Ioc 0 t)).toNNReal⌋₊ := by
  intro _
  have hPi : IsPoissonRandomMeasure ((r : ℝ≥0∞) • nnvolume).poissonLaw id
      ((r : ℝ≥0∞) • nnvolume) := isPoissonRandomMeasure_poissonLaw _
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦
    hPi.ae_lt_top (A := Set.Ioc 0 (m : ℝ≥0)) measurableSet_Ioc measure_Ioc_lt_top] with μ hμ t
  have hmem : μ ∈ locallyFiniteOnNatSet := hμ
  simp [regNatCount, hmem]

private lemma measurable_snd_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × Ω) Ω ℱ.predictable (ℱ 0) Prod.snd := by
  intro A hA
  have hunion : (Prod.snd : ℝ≥0 × Ω → Ω) ⁻¹' A = ({0} ×ˢ A) ∪ (Set.Ioi 0 ×ˢ A) := by
    ext ⟨t, ω⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi,
      pos_iff_ne_zero]
    exact ⟨fun h ↦ (eq_or_ne t 0).imp (fun ht ↦ ⟨ht, h⟩) (fun ht ↦ ⟨ht, h⟩),
      fun h ↦ h.elim And.right And.right⟩
  rw [hunion]
  exact (measurableSet_predictable_singleton_bot_prod hA).union
    (measurableSet_predictable_Ioi_prod hA)

private lemma prod_boxes_piSystem_and_generateFrom {α β : Type*}
    (mα : MeasurableSpace α) (mβ : MeasurableSpace β) :
    IsPiSystem (Set.image2 (· ×ˢ ·) {A : Set α | MeasurableSet[mα] A}
      {B : Set β | MeasurableSet[mβ] B}) ∧
    mα.prod mβ = MeasurableSpace.generateFrom
      (Set.image2 (· ×ˢ ·) {A : Set α | MeasurableSet[mα] A}
        {B : Set β | MeasurableSet[mβ] B}) := by
  let _ : MeasurableSpace α := mα
  let _ : MeasurableSpace β := mβ
  exact ⟨isPiSystem_prod, generateFrom_prod.symm⟩

private lemma single_piSystem_and_generateFrom {α : Type*} (mα : MeasurableSpace α) :
    IsPiSystem {S : Set α | MeasurableSet[mα] S} ∧
      mα = MeasurableSpace.generateFrom {S : Set α | MeasurableSet[mα] S} := by
  let _ : MeasurableSpace α := mα
  exact ⟨MeasurableSpace.isPiSystem_measurableSet, MeasurableSpace.generateFrom_measurableSet.symm⟩

private lemma indep_comap_snd_prod {Ω₁ Ω₂ : Type*} {mA mB : MeasurableSpace Ω₂}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hmA : mA ≤ m₂) (hmB : mB ≤ m₂) (hind : Indep mA mB P₂) :
    Indep (MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂) mA) (m₁.prod mB) (P₁.prod P₂) := by
  let mLeft := MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂) mA
  have hle_left : mLeft ≤ m₁.prod m₂ := (Measurable.mono measurable_snd le_rfl hmA).comap_le
  have hle_right : m₁.prod mB ≤ m₁.prod m₂ := MeasurableSpace.prod_mono le_rfl hmB
  obtain ⟨hp1, hg1⟩ := single_piSystem_and_generateFrom mLeft
  obtain ⟨hp2, hg2⟩ := prod_boxes_piSystem_and_generateFrom m₁ mB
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

private lemma isHomogeneousPoissonProcess_comp_regNatCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (r : ℝ≥0) {π : Ω → Measure ℝ≥0} (hπ_meas : Measurable π) :
    have _ : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
      nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
    MeasurePreserving π P ((r : ℝ≥0∞) • nnvolume).poissonLaw →
      IsHomogeneousPoissonProcess (fun t ω ↦ regNatCount t (π ω)) r P := by
  intro _ hmp
  let Λ : Measure ℝ≥0 := (r : ℝ≥0∞) • nnvolume
  have : IsLocallyFiniteMeasure Λ := nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hPi₀ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have : IsProbabilityMeasure Λ.poissonLaw := hPi₀.isProbabilityMeasure
  have hPi : IsPoissonRandomMeasure P π Λ :=
    hPi₀.of_identDistrib hπ_meas ⟨aemeasurable_id, hπ_meas.aemeasurable, by
      rw [Measure.map_id, hmp.map_eq]⟩
  have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, regNatCount t (π ω) = ⌊(π ω (Set.Ioc 0 t)).toNNReal⌋₊ :=
    hmp.quasiMeasurePreserving.ae (ae_regNatCount_eq r)
  refine
    { hasIndepIncrements := fun k ts hts ↦
        (hPi.hasIndepIncrements_nat_count k ts hts).congr fun i ↦ by
          filter_upwards [hae] with ω hω; simp only [hω]
      measurable := fun t ↦
        measurable_uncurry_regNatCount.comp (measurable_const.prodMk hπ_meas)
      ae_zero := .of_forall fun ω ↦ by
        by_cases h : π ω ∈ locallyFiniteOnNatSet <;> simp [regNatCount, h]
      ae_monotone := by
        filter_upwards [hPi.ae_monotone_nat_count, hae] with ω hmono hω s t hst
        simpa only [hω] using hmono hst
      hasLaw_sub := fun s u hsu ↦
        (hPi.hasLaw_nat_count_sub_smul_nnvolume hsu).congr (by
          filter_upwards [hae] with ω hω; simp only [hω]) }

/-- **Concrete nontrivial intended-domain realization** of the product-Poisson delay-center
Brownian diffusion on `((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)))`: for any
volatility `b : ℝ`, locally interval-integrable deterministic drift `a : ℝ≥0 → ℝ`, and Poisson
rates `μ₁, μ₂ : ℝ≥0`, the product Poisson-Wiener law carries two independent homogeneous Poisson
processes `N₁, N₂` of rates `μ₁, μ₂`, a filtered Brownian motion `w` with everywhere continuous
paths, a driftless solution `y` of `IsOneDimDelayCenterDriftless`, a drifted solution `x` of
`IsOneDimDelayCenterWithDrift`, and a 1D solution of `IsDelayCenterSDE` whose second moment equals
`∫₀^t productPoissonDiffCoeff b μ₁ μ₂ τ dτ`. -/
theorem exists_productPoisson_delayCenter_model (b : ℝ) (μ₁ μ₂ : ℝ≥0) (a : ℝ≥0 → ℝ)
    (ha : ∀ t : ℝ≥0, IntervalIntegrable (fun τ : ℝ ↦ a τ.toNNReal) volume 0 (t : ℝ)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (w : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ w P)
      (hB₁ : IsFilteredIndepPreBrownian ℱ (fun _ : Fin 1 ↦ w) P)
      (N₁ N₂ : ℝ≥0 → Ω → ℕ) (x y : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ w t ω)) ∧
      IsHomogeneousPoissonProcess N₁ μ₁ P ∧
      IsHomogeneousPoissonProcess N₂ μ₂ P ∧
      (∀ t : ℝ≥0, IndepFun (N₁ t) (N₂ t) P) ∧
      IsOneDimDelayCenterDriftless hW (fun t ω ↦ N₁ t ω * N₂ t ω) (fun _ ↦ b) y ∧
      IsOneDimDelayCenterWithDrift hW (fun t ω ↦ N₁ t ω * N₂ t ω) a (fun _ ↦ b) x ∧
      IsDelayCenterSDE hB₁ (fun t ω ↦ evenParityIndicator (N₁ t ω * N₂ t ω))
        (0 : (Fin 1 → ℝ) → ℝ≥0 → Fin 1 → ℝ)
        (fun _ _ ↦ Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ b)
        (fun t ω (_ : Fin 1) ↦ y t ω) ∧
      ∀ t : ℝ≥0,
        ∫ ω, (y t ω) ^ 2 ∂P = ∫ τ in (0 : ℝ)..(t : ℝ), productPoissonDiffCoeff b μ₁ μ₂ τ := by
  let Λ₁ : Measure ℝ≥0 := (μ₁ : ℝ≥0∞) • nnvolume
  let Λ₂ : Measure ℝ≥0 := (μ₂ : ℝ≥0∞) • nnvolume
  have : IsLocallyFiniteMeasure Λ₁ := nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have : IsLocallyFiniteMeasure Λ₂ := nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have : IsProbabilityMeasure Λ₁.poissonLaw :=
    (isPoissonRandomMeasure_poissonLaw Λ₁).isProbabilityMeasure
  have : IsProbabilityMeasure Λ₂.poissonLaw :=
    (isPoissonRandomMeasure_poissonLaw Λ₂).isProbabilityMeasure
  let P₁ : Measure (Measure ℝ≥0 × Measure ℝ≥0) := Λ₁.poissonLaw.prod Λ₂.poissonLaw
  let P₂ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P : Measure ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ))) := P₁.prod P₂
  let ℱW : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
    Filtration.natural gluedWienerProcess fun u ↦
      (measurable_gluedWienerProcess u).stronglyMeasurable
  have hW₀ : IsFilteredPreBrownianReal ℱW gluedWienerProcess P₂ :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural _
  let ℱ : Filtration ℝ≥0
      (inferInstance :
        MeasurableSpace ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)))) :=
    { seq t := (inferInstance : MeasurableSpace (Measure ℝ≥0 × Measure ℝ≥0)).prod (ℱW t)
      mono' s t hst := MeasurableSpace.prod_mono le_rfl (ℱW.mono hst)
      le' t := MeasurableSpace.prod_mono le_rfl (ℱW.le t) }
  let w : ℝ≥0 → (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ gluedWienerProcess t ω.2
  have hmp₂ : MeasurePreserving Prod.snd P P₂ := MeasureTheory.measurePreserving_snd
  have hpreW : IsPreBrownianReal w P := ⟨fun I ↦ (hW₀.hasLaw I).comp hmp₂.hasLaw⟩
  have hadaptW : Adapted ℱ w := fun t ↦
    (hW₀.adapted t).comp (@measurable_snd (Measure ℝ≥0 × Measure ℝ≥0)
      (ℕ → C(unitInterval, ℝ)) inferInstance (ℱW t))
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
        exact indep_comap_snd_prod hmΔ (ℱW.le s) (hW₀.indep_sub hst) }
  have hB₁ : IsFilteredIndepPreBrownian ℱ (fun _ : Fin 1 ↦ w) P := by
    refine ⟨inferInstance, fun _ ↦ hpreW, fun _ ↦ hadaptW, fun s t hst ↦ ⟨?_, ?_⟩⟩
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets _
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
      · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, measure_univ,
          Finset.prod_empty]
      · have hS : S = {i} := by ext j; simp [Subsingleton.elim j i, hi]
        subst hS
        simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton]
    · refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
      have hfn : (fun ω (_ : Fin 1) ↦ w t ω - w s ω) =
          (fun r : ℝ ↦ fun _ : Fin 1 ↦ r) ∘ (w t - w s) := rfl
      rw [hfn, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_id).comap_le
  let N₁ : ℝ≥0 → (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)) → ℕ :=
    fun t ω ↦ regNatCount t ω.1.1
  let N₂ : ℝ≥0 → (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)) → ℕ :=
    fun t ω ↦ regNatCount t ω.1.2
  have hmp₁ : MeasurePreserving Prod.fst P P₁ := MeasureTheory.measurePreserving_fst
  have hpois₁ : IsHomogeneousPoissonProcess N₁ μ₁ P :=
    isHomogeneousPoissonProcess_comp_regNatCount μ₁ (measurable_fst.comp measurable_fst)
      (MeasureTheory.measurePreserving_fst.comp hmp₁)
  have hpois₂ : IsHomogeneousPoissonProcess N₂ μ₂ P :=
    isHomogeneousPoissonProcess_comp_regNatCount μ₂ (measurable_snd.comp measurable_fst)
      (MeasureTheory.measurePreserving_snd.comp hmp₁)
  have hind_N (t : ℝ≥0) : IndepFun (N₁ t) (N₂ t) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro t₁ t₂ _ _
    let A₁ : Set (Measure ℝ≥0) := (fun μ ↦ regNatCount t μ) ⁻¹' t₁
    let A₂ : Set (Measure ℝ≥0) := (fun μ ↦ regNatCount t μ) ⁻¹' t₂
    have h₁ : N₁ t ⁻¹' t₁ = (A₁ ×ˢ Set.univ) ×ˢ Set.univ := by ext ⟨⟨_, _⟩, _⟩; simp [N₁, A₁]
    have h₂ : N₂ t ⁻¹' t₂ = (Set.univ ×ˢ A₂) ×ˢ Set.univ := by ext ⟨⟨_, _⟩, _⟩; simp [N₂, A₂]
    have h₁₂ : N₁ t ⁻¹' t₁ ∩ N₂ t ⁻¹' t₂ = (A₁ ×ˢ A₂) ×ˢ Set.univ := by
      ext ⟨⟨_, _⟩, _⟩; simp [N₁, N₂, A₁, A₂]
    rw [h₁₂, h₁, h₂]
    simp only [P, P₁, Measure.prod_prod, measure_univ, mul_one, one_mul]
  let H : ℝ≥0 → (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ evenParityIndicator (N₁ t ω * N₂ t ω) * b
  have hH_pred : IsStronglyPredictable ℱ H := by
    let _ : MeasurableSpace
        (ℝ≥0 × ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)))) := ℱ.predictable
    have hm_ω1 : Measurable
        (fun p : ℝ≥0 × ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ))) ↦ p.2.1) :=
      (@measurable_fst (Measure ℝ≥0 × Measure ℝ≥0) (ℕ → C(unitInterval, ℝ))
        inferInstance (ℱW 0)).comp (measurable_snd_predictable ℱ)
    have hm_N₁ : Measurable
        (fun p : ℝ≥0 × ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ))) ↦
          N₁ p.1 p.2) :=
      measurable_uncurry_regNatCount.comp
        (ℱ.measurable_fst_predictable.prodMk (measurable_fst.comp hm_ω1))
    have hm_N₂ : Measurable
        (fun p : ℝ≥0 × ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ))) ↦
          N₂ p.1 p.2) :=
      measurable_uncurry_regNatCount.comp
        (ℱ.measurable_fst_predictable.prodMk (measurable_snd.comp hm_ω1))
    exact ((measurable_of_countable (fun n : ℕ ↦ evenParityIndicator n * b)).comp
      (hm_N₁.mul hm_N₂)).stronglyMeasurable
  have hH_bi : BrownianIntegrable ℱ P H := by
    refine ⟨hH_pred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable |b|
      (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg b)
      ((isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp
        (fun s ω ↦ N₁ s ω * N₂ s ω)).norm_le_one p.1 p.2)
  have hcW : ∀ ω : (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)),
      Continuous (fun t ↦ w t ω) := fun ω ↦ continuous_gluedWienerProcess ω.2
  let y : ℝ≥0 → (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)) → ℝ := hW.itoIntegral H
  let x : ℝ≥0 → (Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ (∫ τ in (0 : ℝ)..(t : ℝ), a τ.toNNReal) + y t ω
  have hy_sol : IsOneDimDelayCenterDriftless hW (fun t ω ↦ N₁ t ω * N₂ t ω) (fun _ ↦ b) y :=
    isOneDimDelayCenterDriftless_itoIntegral hW (.of_forall hcW) hH_bi
  have hx_shift : delayCenterDriftShift a x = y := by
    ext t ω; simp only [delayCenterDriftShift_apply, x, add_sub_cancel_left]
  have hx_sol : IsOneDimDelayCenterWithDrift hW (fun t ω ↦ N₁ t ω * N₂ t ω) a (fun _ ↦ b) x :=
    (isOneDimDelayCenterWithDrift_iff_driftless hW _ (fun _ ↦ b) x ha).mpr (hx_shift ▸ hy_sol)
  have hdelay_sde : IsDelayCenterSDE hB₁
      (fun t ω ↦ evenParityIndicator (N₁ t ω * N₂ t ω))
      (0 : (Fin 1 → ℝ) → ℝ≥0 → Fin 1 → ℝ)
      (fun _ _ ↦ Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ b)
      (fun t ω (_ : Fin 1) ↦ y t ω) := by
    refine ⟨isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp _,
      fun _ ↦ .of_forall hcW,
      fun t _ ↦ .of_forall fun _ ↦ by
        simp only [Pi.zero_apply, mul_zero]; exact IntervalIntegrable.zero,
      fun _ _ ↦ by simpa only [Matrix.of_apply] using hH_bi, fun t _ ↦ ?_⟩
    filter_upwards [hy_sol.2.2.1] with ω hy0
    have hy0' : y 0 ω = 0 := hy0
    simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, hy0', add_zero, zero_add,
      indepMultiIto_apply, Fin.sum_univ_one, Matrix.of_apply]
    rfl
  have hnt : Nontrivial ((Measure ℝ≥0 × Measure ℝ≥0) × (ℕ → C(unitInterval, ℝ))) := by
    have : Nontrivial (Measure ℝ≥0) :=
      ⟨0, Measure.dirac 0, fun h ↦ by
        have := congrArg (fun μ : Measure ℝ≥0 ↦ μ Set.univ) h; simp at this⟩
    infer_instance
  exact ⟨_, inferInstance, P, inferInstance, ℱ, w, hW, hB₁, N₁, N₂, x, y, hnt, hcW,
    hpois₁, hpois₂, hind_N, hy_sol, hx_sol, hdelay_sde,
    fun t ↦ hy_sol.integral_sq_productPoisson hpois₁.hasLaw_eval hpois₂.hasLaw_eval hind_N t⟩

end ConcreteModel

end Papers.arxiv_2402_02493

end
end
