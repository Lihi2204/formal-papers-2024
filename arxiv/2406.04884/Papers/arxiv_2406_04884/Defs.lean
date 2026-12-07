module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v3),
   https://arxiv.org/abs/2406.04884v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Core Definitions and Periodic Calculus for Multichromatic McKean–Vlasov Models

Core operators, functionals, canonical probability-measure bridges on `AddCircle (2 * Real.pi)`,
periodic convolution calculus, and the equivalence between smooth stationary solutions of the
McKean–Vlasov PDE and fixed points of the Kirkwood–Monroe map.

## Main declarations

- `periodicConv`, `freeEnergy`, `mckeanVlasovOp`, `IsStationaryPDE`,
  `kirkwoodMonroeZ`, `kirkwoodMonroeMap`, `IsKirkwoodMonroe`, `IsKirkwoodMonroeAE`
- `cosPoly`, `cosineMoment`, `sineMoment`, `uniformDensity`, `criticalBeta`
- `l2Inner`, `evenMode`, `rescaledFokkerPlanckOp`, `groundStatePotential`, `schrodingerOp`
- `periodicDensityMeasure`, `equidistributedDiracMeasure`
- `isStationaryPDE_of_isKirkwoodMonroe`, `isKirkwoodMonroe_of_isStationaryPDE`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v3`):
  Eqs. `(e:mckean_external)`, `(e:free_en)`, `(e:lane_emden)`, `(e:McK_Vl)`,
  Section 1 (Footnote 1), Section 2.1, Section 3, and Section 4.

## Formalization Notes

None in this foundational definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Set Filter

/-! ### Core operators and functionals -/

/-- Periodic convolution `(f ⋆ g)(x) = ∫_0^{2π} f(x - y) g(y) dy` on `[0, 2π]`. -/
noncomputable def periodicConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(2 * π), f (x - y) * g y

/-- Free energy functional `F(ρ, β, κ)` of the 1D McKean–Vlasov equation on `[0, 2π]`. -/
noncomputable def freeEnergy (β κ : ℝ) (V W ρ : ℝ → ℝ) : ℝ :=
  β⁻¹ * (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) +
    (∫ x in (0 : ℝ)..(2 * π), V x * ρ x) +
    (κ / 2) * (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), W (x - y) * ρ x * ρ y)

/-- Right-hand side of the 1D McKean–Vlasov PDE on `[0, 2π]`:
`β⁻¹ ρ'' + (V' ρ)' + κ ((W' ⋆ ρ) ρ)'`. -/
noncomputable def mckeanVlasovOp (β κ : ℝ) (V W ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  β⁻¹ * iteratedDeriv 2 ρ x +
    deriv (fun t ↦ deriv V t * ρ t) x +
    κ * deriv (fun t ↦ periodicConv (deriv W) ρ t * ρ t) x

/-- A function `ρ` is a stationary solution of the McKean–Vlasov PDE if `mckeanVlasovOp`
vanishes everywhere. -/
def IsStationaryPDE (β κ : ℝ) (V W ρ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, mckeanVlasovOp β κ V W ρ x = 0

/-- Normalization constant `Z = ∫_0^{2π} exp(-β (V(y) + κ (W ⋆ ρ)(y))) dy` in the
Kirkwood–Monroe / generalized Lane–Emden equation. -/
noncomputable def kirkwoodMonroeZ (β κ : ℝ) (V W ρ : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(2 * π), Real.exp (-β * (V y + κ * periodicConv W ρ y))

/-- Kirkwood–Monroe fixed-point operator `ρ ↦ Z⁻¹ exp(-β (V + κ W ⋆ ρ))`. -/
noncomputable def kirkwoodMonroeMap (β κ : ℝ) (V W ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-β * (V x + κ * periodicConv W ρ x)) / kirkwoodMonroeZ β κ V W ρ

/-- Pointwise Kirkwood–Monroe stationary condition `ρ = Z⁻¹ exp(-β (V + κ W ⋆ ρ))`. -/
def IsKirkwoodMonroe (β κ : ℝ) (V W ρ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ρ x = kirkwoodMonroeMap β κ V W ρ x

/-- Almost-everywhere Kirkwood–Monroe stationary condition on `ℝ` (for `L²` solutions). -/
def IsKirkwoodMonroeAE (β κ : ℝ) (V W ρ : ℝ → ℝ) : Prop :=
  ρ =ᵐ[volume] kirkwoodMonroeMap β κ V W ρ

/-- Finite even cosine polynomial `∑_{k=1}^n c_k cos(k x)`. -/
noncomputable def cosPoly (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * x)

/-- `k`-th cosine Fourier moment `r_k = ∫_0^{2π} cos(k x) ρ(x) dx`. -/
noncomputable def cosineMoment (ρ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) * ρ x

/-- `k`-th sine Fourier moment `s_k = ∫_0^{2π} sin(k x) ρ(x) dx`. -/
noncomputable def sineMoment (ρ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * x) * ρ x

/-- Uniform probability density `1 / (2π)` on `[0, 2π]`. -/
noncomputable def uniformDensity : ℝ → ℝ := fun _ ↦ (2 * π)⁻¹

/-- Critical inverse temperature `β_c = inf { -2 / a_k | 1 ≤ k ≤ n, a_k < 0 }`. -/
noncomputable def criticalBeta (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun k ↦ -2 / a k) '' {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ a k < 0})

/-- Real `L²(0, 2π)` inner product `⟨f, g⟩ = ∫_0^{2π} f(x) g(x) dx`. -/
noncomputable def l2Inner (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π), f x * g x

/-- Normalized even Fourier mode `ψ_0^{(m)}(x) = π^{-1/2} cos(m x)` for `m ≥ 1`. -/
noncomputable def evenMode (m : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x)

/-- Rescaled linearized Fokker–Planck operator `β L ρ = ρ'' + β (U' ρ)'`. -/
noncomputable def rescaledFokkerPlanckOp (β : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 ρ x + β * deriv (fun t ↦ deriv U t * ρ t) x

/-- Ground-state Schrödinger potential `Φ = (β² / 4) (U')² - (β / 2) U''`. -/
noncomputable def groundStatePotential (β : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  β ^ 2 / 4 * (deriv U x) ^ 2 - β / 2 * iteratedDeriv 2 U x

/-- One-dimensional Schrödinger operator `H f = f'' - Φ f`. -/
noncomputable def schrodingerOp (Φ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 f x - Φ x * f x

@[simp]
theorem uniformDensity_apply (x : ℝ) : uniformDensity x = (2 * π)⁻¹ := rfl

lemma periodicConv_def (f g : ℝ → ℝ) :
    periodicConv f g = fun x ↦ ∫ y in (0 : ℝ)..(2 * π), f (x - y) * g y := rfl

lemma periodicConv_apply (f g : ℝ → ℝ) (x : ℝ) :
    periodicConv f g x = ∫ y in (0 : ℝ)..(2 * π), f (x - y) * g y := rfl

lemma freeEnergy_def (β κ : ℝ) (V W ρ : ℝ → ℝ) :
    freeEnergy β κ V W ρ =
      β⁻¹ * (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) +
        (∫ x in (0 : ℝ)..(2 * π), V x * ρ x) +
        (κ / 2) * (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          W (x - y) * ρ x * ρ y) := rfl

lemma mckeanVlasovOp_def (β κ : ℝ) (V W ρ : ℝ → ℝ) :
    mckeanVlasovOp β κ V W ρ = fun x ↦
      β⁻¹ * iteratedDeriv 2 ρ x +
        deriv (fun t ↦ deriv V t * ρ t) x +
        κ * deriv (fun t ↦ periodicConv (deriv W) ρ t * ρ t) x := rfl

lemma mckeanVlasovOp_apply (β κ : ℝ) (V W ρ : ℝ → ℝ) (x : ℝ) :
    mckeanVlasovOp β κ V W ρ x =
      β⁻¹ * iteratedDeriv 2 ρ x +
        deriv (fun t ↦ deriv V t * ρ t) x +
        κ * deriv (fun t ↦ periodicConv (deriv W) ρ t * ρ t) x := rfl

lemma kirkwoodMonroeZ_def (β κ : ℝ) (V W ρ : ℝ → ℝ) :
    kirkwoodMonroeZ β κ V W ρ =
      ∫ y in (0 : ℝ)..(2 * π), Real.exp (-β * (V y + κ * periodicConv W ρ y)) := rfl

lemma kirkwoodMonroeMap_apply (β κ : ℝ) (V W ρ : ℝ → ℝ) (x : ℝ) :
    kirkwoodMonroeMap β κ V W ρ x =
      Real.exp (-β * (V x + κ * periodicConv W ρ x)) / kirkwoodMonroeZ β κ V W ρ := rfl

lemma cosPoly_def (c : ℕ → ℝ) (n : ℕ) :
    cosPoly c n = fun x ↦ ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * x) := rfl

lemma cosPoly_apply (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    cosPoly c n x = ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * x) := rfl

lemma cosineMoment_def (ρ : ℝ → ℝ) (k : ℕ) :
    cosineMoment ρ k = ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) * ρ x := rfl

lemma sineMoment_def (ρ : ℝ → ℝ) (k : ℕ) :
    sineMoment ρ k = ∫ x in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * x) * ρ x := rfl

lemma criticalBeta_def (a : ℕ → ℝ) (n : ℕ) :
    criticalBeta a n = sInf ((fun k ↦ -2 / a k) '' {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ a k < 0}) := rfl

lemma l2Inner_def (f g : ℝ → ℝ) :
    l2Inner f g = ∫ x in (0 : ℝ)..(2 * π), f x * g x := rfl

lemma evenMode_def (m : ℕ) :
    evenMode m = fun x ↦ (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) := rfl

lemma evenMode_apply (m : ℕ) (x : ℝ) :
    evenMode m x = (Real.sqrt π)⁻¹ * Real.cos ((m : ℝ) * x) := rfl

lemma rescaledFokkerPlanckOp_apply (β : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) :
    rescaledFokkerPlanckOp β U ρ x =
      iteratedDeriv 2 ρ x + β * deriv (fun t ↦ deriv U t * ρ t) x := rfl

lemma groundStatePotential_apply (β : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    groundStatePotential β U x =
      β ^ 2 / 4 * (deriv U x) ^ 2 - β / 2 * iteratedDeriv 2 U x := rfl

lemma schrodingerOp_apply (Φ f : ℝ → ℝ) (x : ℝ) :
    schrodingerOp Φ f x = iteratedDeriv 2 f x - Φ x * f x := rfl

/-! ### Canonical `ProbabilityMeasure (AddCircle (2 * π))` bridges -/

/-- Canonical probability measure on `AddCircle (2 * π)` with continuous `2π`-periodic
density `ρ` with respect to Lebesgue measure `volume` on `AddCircle (2 * π)`. -/
noncomputable def periodicDensityMeasure (ρ : ℝ → ℝ) (hper : Function.Periodic ρ (2 * π))
    (hcont : Continuous ρ) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1) :
    ProbabilityMeasure (AddCircle (2 * π)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hlift_cont : Continuous hper.lift := continuous_coinduced_dom.mpr hcont
  refine ⟨volume.withDensity (fun θ ↦ ENNReal.ofReal (hper.lift θ)), ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn_lift : ∀ θ : AddCircle (2 * π), 0 ≤ hper.lift θ := by
    intro θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa [Function.Periodic.lift_coe] using hnn x
  have hint_eq : ∫ θ : AddCircle (2 * π), hper.lift θ = 1 := by
    rw [← AddCircle.intervalIntegral_preimage (T := 2 * π) 0 hper.lift, zero_add]
    simpa [Function.Periodic.lift_coe] using hint
  have hint_able : Integrable hper.lift (volume : Measure (AddCircle (2 * π))) :=
    hlift_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_able (ae_of_all _ hnn_lift), hint_eq,
    ENNReal.ofReal_one]

/-- Integration against `periodicDensityMeasure` reduces to the interval integral on `[0, 2π]`. -/
theorem integral_periodicDensityMeasure (ρ : ℝ → ℝ) (hper : Function.Periodic ρ (2 * π))
    (hcont : Continuous ρ) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (f : AddCircle (2 * π) → ℝ) :
    ∫ θ, f θ ∂(periodicDensityMeasure ρ hper hcont hnn hint : Measure (AddCircle (2 * π))) =
      ∫ x in (0 : ℝ)..(2 * π), f (x : AddCircle (2 * π)) * ρ x := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hlift_cont : Continuous hper.lift := continuous_coinduced_dom.mpr hcont
  have hnn_lift : ∀ θ : AddCircle (2 * π), 0 ≤ hper.lift θ := by
    intro θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa [Function.Periodic.lift_coe] using hnn x
  change ∫ θ, f θ ∂(volume.withDensity (fun θ ↦ ENNReal.ofReal (hper.lift θ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hlift_cont.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun θ : AddCircle (2 * π) ↦ (ENNReal.ofReal (hper.lift θ)).toReal • f θ) =
      fun θ ↦ f θ * hper.lift θ := by
    ext θ
    rw [ENNReal.toReal_ofReal (hnn_lift θ), smul_eq_mul, mul_comm]
  rw [hcongr, ← AddCircle.intervalIntegral_preimage (T := 2 * π) 0 (fun θ ↦ f θ * hper.lift θ),
    zero_add]
  simp only [Function.Periodic.lift_coe]

/-- Equally weighted sum of `k` Dirac measures on `AddCircle (2 * π)` centered at the minima
`2π j / k` (`0 ≤ j < k`) of `W(x) = -cos(k x)`. -/
noncomputable def equidistributedDiracMeasure (k : ℕ) (hk : 0 < k) :
    ProbabilityMeasure (AddCircle (2 * π)) := by
  refine ⟨((k : ENNReal)⁻¹) • ∑ j ∈ Finset.range k,
    Measure.dirac (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π))), ⟨?_⟩⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j ∈ Finset.range k,
      Measure.dirac (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π)))) Set.univ =
      (k : ENNReal) := by
    have hgen : ∀ s : Finset ℕ,
        (∑ j ∈ s, Measure.dirac (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π)))) Set.univ =
        (s.card : ENNReal) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih,
          Finset.card_insert_of_notMem ha, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hgen (Finset.range k), Finset.card_range]
  rw [hsum]
  have hk0 : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact ENNReal.inv_mul_cancel hk0 (ENNReal.natCast_ne_top k)

/-- Integration of a continuous function on `AddCircle (2 * π)` against
`equidistributedDiracMeasure k`. -/
theorem integral_equidistributedDiracMeasure (k : ℕ) (hk : 0 < k)
    (f : AddCircle (2 * π) → ℝ) (hf : Continuous f) :
    ∫ θ, f θ ∂(equidistributedDiracMeasure k hk : Measure (AddCircle (2 * π))) =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        f (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π))) := by
  change ∫ θ, f θ ∂(((k : ENNReal)⁻¹) • ∑ j ∈ Finset.range k,
    Measure.dirac (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π)))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hgen : ∀ s : Finset ℕ,
      ∫ θ, f θ ∂(∑ j ∈ s, Measure.dirac (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π)))) =
        ∑ j ∈ s, f (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : Integrable f
          (Measure.dirac (((2 * π * (a : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π)))) :=
        integrable_dirac eNorm_lt_top
      have h2 : Integrable f
          (∑ j ∈ s, Measure.dirac (((2 * π * (j : ℝ) / (k : ℝ) : ℝ) : AddCircle (2 * π)))) := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact Integrable.add_measure (integrable_dirac eNorm_lt_top) iht
      rw [MeasureTheory.integral_add_measure h1 h2, ih, integral_dirac' f _ hf.stronglyMeasurable]
  exact hgen (Finset.range k)

/-! ### Periodic convolution and `cosPoly` calculus -/

/-- `cosPoly c n` is `2π`-periodic. -/
theorem cosPoly_periodic (c : ℕ → ℝ) (n : ℕ) : Function.Periodic (cosPoly c n) (2 * π) := by
  intro x
  simp only [cosPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℝ) * (2 * π) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- `cosPoly c n` is smooth (`C^∞`). -/
theorem contDiff_cosPoly (c : ℕ → ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cosPoly c n) := by
  unfold cosPoly
  refine ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const ?_
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Derivative of `cosPoly c n`: `W'(x) = -∑_{k=1}^n k c_k sin(k x)`. -/
theorem deriv_cosPoly (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    deriv (cosPoly c n) x = -∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c k * Real.sin ((k : ℝ) * x) := by
  have h : HasDerivAt (fun t ↦ ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * t))
      (∑ k ∈ Finset.Icc 1 n, c k * (-Real.sin ((k : ℝ) * x) * (k : ℝ))) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos ((k : ℝ) * y))
        (-Real.sin ((k : ℝ) * x) * (k : ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((k : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (k : ℝ))
    exact hcos.const_mul (c k)
  change deriv (fun t ↦ ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * t)) x = _
  rw [h.deriv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Second derivative of `cosPoly c n`: `W''(x) = -∑_{k=1}^n k² c_k cos(k x)`. -/
theorem iteratedDeriv_two_cosPoly (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (cosPoly c n) x =
      -∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * c k * Real.cos ((k : ℝ) * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (cosPoly c n) =
      fun t ↦ -∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c k * Real.sin ((k : ℝ) * t) := by
    ext t; exact deriv_cosPoly c n t
  rw [hfun]
  have h : HasDerivAt (fun t ↦ -∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c k * Real.sin ((k : ℝ) * t))
      (-∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c k * (Real.cos ((k : ℝ) * x) * (k : ℝ))) x := by
    refine HasDerivAt.neg (HasDerivAt.fun_sum fun k _ ↦ ?_)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * x) * (k : ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (k : ℝ))
    exact hsin.const_mul ((k : ℝ) * c k)
  rw [h.deriv]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Periodic convolution with a `2π`-periodic kernel is `2π`-periodic. -/
theorem periodicConv_periodic {W ρ : ℝ → ℝ} (hW : Function.Periodic W (2 * π)) :
    Function.Periodic (periodicConv W ρ) (2 * π) := by
  intro x
  simp only [periodicConv]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have : x + 2 * π - y = (x - y) + 2 * π := by ring
  rw [this, hW]

/-- Periodic convolution is commutative for `2π`-periodic functions:
`∫_0^{2π} f(x - y) g(y) dy = ∫_0^{2π} f(y) g(x - y) dy`. -/
theorem periodicConv_comm {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (hg : Function.Periodic g (2 * π)) :
    periodicConv f g = periodicConv g f := by
  ext x
  simp only [periodicConv]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * π)
    (fun z ↦ f z * g (x - z)) x
  simp only [sub_zero, sub_sub_cancel] at hsub
  rw [hsub]
  have hper : Function.Periodic (fun z ↦ f z * g (x - z)) (2 * π) := by
    intro z
    dsimp only
    have h1 : x - (z + 2 * π) = (x - z) - 2 * π := by ring
    rw [hf z, h1, hg.sub_eq]
  have hshift := hper.intervalIntegral_add_eq (x - 2 * π) 0
  have heq1 : x - 2 * π + 2 * π = x := by ring
  rw [heq1, zero_add] at hshift
  rw [hshift]
  refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _

/-- Linearity of interval integrals over finite sums. -/
theorem intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hjt : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
      clear ih hj hf
      induction t using Finset.induction_on with
      | empty => simp
      | insert k u hk ihu =>
        have hku : ∀ i ∈ u, IntervalIntegrable (f i) volume a b :=
          fun i hi ↦ hjt i (Finset.mem_insert_of_mem hi)
        simp_rw [Finset.sum_insert hk]
        exact (hjt k (Finset.mem_insert_self k u)).add (ihu hku)
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t)) hsum, ih hjt]

/-- Convolution of a finite cosine polynomial `W = ∑_{k=1}^n a_k cos(k ·)` with any
interval-integrable function `ρ` decomposes into cosine and sine moments. -/
theorem periodicConv_cosPoly {a : ℕ → ℝ} {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (x : ℝ) :
    periodicConv (cosPoly a n) ρ x =
      ∑ k ∈ Finset.Icc 1 n,
        a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
          sineMoment ρ k * Real.sin ((k : ℝ) * x)) := by
  simp only [periodicConv, cosPoly, Finset.sum_mul]
  rw [intervalIntegral_finset_sum_real]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (fun y : ℝ ↦ a k * Real.cos ((k : ℝ) * (x - y)) * ρ y) =
        fun y ↦ (a k * Real.cos ((k : ℝ) * x)) * (Real.cos ((k : ℝ) * y) * ρ y) +
          (a k * Real.sin ((k : ℝ) * x)) * (Real.sin ((k : ℝ) * y) * ρ y) := by
      ext y
      have hcos : Real.cos ((k : ℝ) * (x - y)) =
          Real.cos ((k : ℝ) * x) * Real.cos ((k : ℝ) * y) +
            Real.sin ((k : ℝ) * x) * Real.sin ((k : ℝ) * y) := by
        rw [mul_sub, Real.cos_sub]
      rw [hcos]; ring
    have hcosCont : Continuous (fun y : ℝ ↦ Real.cos ((k : ℝ) * y)) := by fun_prop
    have hsinCont : Continuous (fun y : ℝ ↦ Real.sin ((k : ℝ) * y)) := by fun_prop
    have hcInt : IntervalIntegrable (fun y : ℝ ↦ Real.cos ((k : ℝ) * y) * ρ y) volume 0 (2 * π) :=
      hρ.continuousOn_mul hcosCont.continuousOn
    have hsInt : IntervalIntegrable (fun y : ℝ ↦ Real.sin ((k : ℝ) * y) * ρ y) volume 0 (2 * π) :=
      hρ.continuousOn_mul hsinCont.continuousOn
    rw [h1, intervalIntegral.integral_add (hcInt.const_mul _) (hsInt.const_mul _)]
    simp only [intervalIntegral.integral_const_mul, cosineMoment, sineMoment]
    ring
  · intro k _
    have hcont : Continuous (fun y : ℝ ↦ a k * Real.cos ((k : ℝ) * (x - y))) := by fun_prop
    exact hρ.continuousOn_mul hcont.continuousOn

/-- For an even `2π`-periodic function `ρ`, all sine moments vanish. -/
theorem sineMoment_eq_zero_of_even {ρ : ℝ → ℝ} (hper : Function.Periodic ρ (2 * π))
    (heven : Function.Even ρ) (k : ℕ) : sineMoment ρ k = 0 := by
  simp only [sineMoment]
  have h1 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * π)
    (fun y ↦ Real.sin ((k : ℝ) * y) * ρ y) (2 * π)
  simp only [sub_zero, sub_self] at h1
  have h2 : (fun y : ℝ ↦ Real.sin ((k : ℝ) * (2 * π - y)) * ρ (2 * π - y)) =
      fun y ↦ -(Real.sin ((k : ℝ) * y) * ρ y) := by
    ext y
    have hsin : Real.sin ((k : ℝ) * (2 * π - y)) = -Real.sin ((k : ℝ) * y) := by
      have : (k : ℝ) * (2 * π - y) = -((k : ℝ) * y) + (k : ℝ) * (2 * π) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have hρ : ρ (2 * π - y) = ρ y := by
      have : 2 * π - y = -y + 2 * π := by ring
      rw [this, hper (-y), heven y]
    rw [hsin, hρ]; ring
  rw [h2, intervalIntegral.integral_neg] at h1
  linarith

/-- Differentiating a periodic convolution under the integral sign:
if `W` is `C¹` and `ρ` is continuous, then `(W ⋆ ρ)' = W' ⋆ ρ`. -/
theorem hasDerivAt_periodicConv {W ρ : ℝ → ℝ} (hW : ContDiff ℝ 1 W) (hρ : Continuous ρ)
    (x₀ : ℝ) :
    HasDerivAt (periodicConv W ρ) (periodicConv (deriv W) ρ x₀) x₀ := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hconv_eq : periodicConv W ρ =
      fun x ↦ ∫ y in Ioc (0 : ℝ) (2 * π), W (x - y) * ρ y := by
    ext x; exact intervalIntegral.integral_of_le hpi
  have hconv'_eq : periodicConv (deriv W) ρ x₀ =
      ∫ y in Ioc (0 : ℝ) (2 * π), deriv W (x₀ - y) * ρ y :=
    intervalIntegral.integral_of_le hpi
  rw [hconv_eq, hconv'_eq]
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hW' : Continuous (deriv W) := hW.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ ↦ deriv W (p.1 - p.2) * ρ p.2)
    ((hW'.comp (continuous_fst.sub continuous_snd)).mul (hρ.comp continuous_snd)).continuousOn
    (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc 0 (2 * π))
  have hbound : ∀ x ∈ Metric.ball x₀ 1, ∀ y ∈ Ioc (0 : ℝ) (2 * π),
      ‖deriv W (x - y) * ρ y‖ ≤ M := by
    intro x hx y hy
    have hxIcc : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith, by linarith⟩
    exact hM (x, y) ⟨hxIcc, Ioc_subset_Icc_self hy⟩
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun x y ↦ W (x - y) * ρ y) (F' := fun x y ↦ deriv W (x - y) * ρ y)
    (bound := fun _ ↦ M) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      ((hW.continuous.comp (continuous_const.sub continuous_id)).mul hρ).aestronglyMeasurable)
    (((hW.continuous.comp (continuous_const.sub continuous_id)).mul
      hρ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((hW'.comp (continuous_const.sub continuous_id)).mul hρ).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy x hx ↦ hbound x hx y hy)
    (integrable_const M)
    (ae_of_all _ fun y x _ ↦ by
      have hdW : HasDerivAt (fun t ↦ W (t - y)) (deriv W (x - y)) x := by
        simpa [Function.comp_def] using (hW.differentiable one_ne_zero (x - y)).hasDerivAt.comp x
          ((hasDerivAt_id x).sub_const y)
      exact hdW.mul_const (ρ y))
  exact hres.2

/-- Derivative identity `deriv (periodicConv W ρ) = periodicConv (deriv W) ρ`. -/
theorem deriv_periodicConv {W ρ : ℝ → ℝ} (hW : ContDiff ℝ 1 W) (hρ : Continuous ρ) :
    deriv (periodicConv W ρ) = periodicConv (deriv W) ρ := by
  ext x
  exact (hasDerivAt_periodicConv hW hρ x).deriv

/-- `periodicConv W ρ` is `C¹` when `W` is `C¹` and `ρ` is continuous. -/
theorem contDiff_one_periodicConv {W ρ : ℝ → ℝ} (hW : ContDiff ℝ 1 W) (hρ : Continuous ρ) :
    ContDiff ℝ 1 (periodicConv W ρ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_periodicConv hW hρ x).differentiableAt, ?_⟩
  rw [deriv_periodicConv hW hρ]
  have hW' : Continuous (deriv W) := hW.continuous_deriv le_rfl
  change Continuous (fun x ↦ ∫ y in (0 : ℝ)..(2 * π), deriv W (x - y) * ρ y)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hW'.comp (continuous_fst.sub continuous_snd)).mul (hρ.comp continuous_snd)) 0 (2 * π)

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h2 : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := by
    convert hf using 1
    norm_num
  exact (contDiff_succ_iff_deriv.mp h2).2.2

/-- `periodicConv W ρ` is `C²` when `W` is `C²` and `ρ` is continuous. -/
theorem contDiff_two_periodicConv {W ρ : ℝ → ℝ} (hW : ContDiff ℝ 2 W) (hρ : Continuous ρ) :
    ContDiff ℝ 2 (periodicConv W ρ) := by
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hW'1 : ContDiff ℝ 1 (deriv W) := contDiff_one_deriv_of_two hW
  have hconv1 : ContDiff ℝ 1 (periodicConv W ρ) := contDiff_one_periodicConv hW1 hρ
  have h2eq : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2eq, contDiff_succ_iff_deriv]
  refine ⟨hconv1.differentiable one_ne_zero, by simp, ?_⟩
  rw [deriv_periodicConv hW1 hρ]
  exact contDiff_one_periodicConv hW'1 hρ

/-- Convolution of `cosPoly a n` with `uniformDensity` is identically `0`. -/
theorem periodicConv_cosPoly_uniformDensity (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    periodicConv (cosPoly a n) uniformDensity x = 0 := by
  have hunif : IntervalIntegrable uniformDensity volume 0 (2 * π) :=
    (continuous_const : Continuous uniformDensity).intervalIntegrable _ _
  rw [periodicConv_cosPoly hunif]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  have hc : cosineMoment uniformDensity k = 0 := by
    simp only [cosineMoment, uniformDensity, intervalIntegral.integral_mul_const,
      integral_cos_nat_mul hk0, zero_mul]
  have hs : sineMoment uniformDensity k = 0 := by
    simp only [sineMoment, uniformDensity, intervalIntegral.integral_mul_const,
      integral_sin_nat_mul, zero_mul]
  rw [hc, hs]; ring

/-- Without confining potential (`V = 0`), `uniformDensity` is always a Kirkwood–Monroe
stationary state for any cosine polynomial interaction `W = cosPoly a n`. -/
theorem isKirkwoodMonroe_uniformDensity (β κ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    IsKirkwoodMonroe β κ 0 (cosPoly a n) uniformDensity := by
  intro x
  simp only [kirkwoodMonroeMap, kirkwoodMonroeZ, Pi.zero_apply,
    periodicConv_cosPoly_uniformDensity, mul_zero, add_zero, Real.exp_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, uniformDensity, one_div]

/-! ### Equivalence of stationary PDE and Kirkwood–Monroe fixed points -/

/-- The Kirkwood–Monroe normalization constant `Z` is strictly positive for continuous
`V, W, ρ`. -/
theorem kirkwoodMonroeZ_pos (β κ : ℝ) {V W ρ : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (hρ : Continuous ρ) :
    0 < kirkwoodMonroeZ β κ V W ρ := by
  unfold kirkwoodMonroeZ
  have hconv : Continuous (periodicConv W ρ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hW.comp (continuous_fst.sub continuous_snd)).mul (hρ.comp continuous_snd)) 0 (2 * π)
  have hcont : Continuous (fun y ↦ Real.exp (-β * (V y + κ * periodicConv W ρ y))) :=
    Real.continuous_exp.comp (continuous_const.mul (hV.add (continuous_const.mul hconv)))
  exact intervalIntegral.integral_pos (by positivity) hcont.continuousOn
    (fun y _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩

/-- Every solution of `IsKirkwoodMonroe` (with `β ≠ 0`, `C²` potentials `V, W`, continuous `ρ`)
satisfies the stationary McKean–Vlasov PDE `IsStationaryPDE`. -/
theorem isStationaryPDE_of_isKirkwoodMonroe {β κ : ℝ} (hβ : β ≠ 0) {V W ρ : ℝ → ℝ}
    (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W) (hρ : Continuous ρ)
    (hKM : IsKirkwoodMonroe β κ V W ρ) :
    IsStationaryPDE β κ V W ρ := by
  intro x
  set Z := kirkwoodMonroeZ β κ V W ρ
  set Ψ : ℝ → ℝ := fun t ↦ V t + κ * periodicConv W ρ t
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hW'1 : ContDiff ℝ 1 (deriv W) := contDiff_one_deriv_of_two hW
  have hΨ : ContDiff ℝ 2 Ψ := hV.add (contDiff_const.mul (contDiff_two_periodicConv hW hρ))
  have hρ_eq : ρ = fun t ↦ Real.exp (-β * Ψ t) / Z := funext hKM
  have hdΨ : ∀ t, deriv Ψ t = deriv V t + κ * periodicConv (deriv W) ρ t := fun t ↦
    ((hV.differentiable (by norm_num) t).hasDerivAt.add
      ((hasDerivAt_periodicConv hW1 hρ t).const_mul κ)).deriv
  have hdρ : ∀ t, deriv ρ t = -β * deriv Ψ t * ρ t := by
    intro t
    rw [hρ_eq]
    have h1 : HasDerivAt (fun s ↦ Real.exp (-β * Ψ s) / Z)
        (Real.exp (-β * Ψ t) * (-β * deriv Ψ t) / Z) t :=
      ((Real.hasDerivAt_exp _).comp t
        ((hΨ.differentiable (by norm_num) t).hasDerivAt.const_mul (-β))).div_const Z
    rw [h1.deriv]; ring
  have hflux_zero : (fun t ↦ β⁻¹ * deriv ρ t + deriv V t * ρ t +
      κ * (periodicConv (deriv W) ρ t * ρ t)) = fun _ ↦ 0 := by
    ext t
    rw [hdρ t, hdΨ t]
    field_simp [hβ]
    ring
  have hρ_diff1 : Differentiable ℝ ρ := by
    rw [hρ_eq]
    exact (Real.differentiable_exp.comp
      ((hΨ.differentiable (by norm_num)).const_mul (-β))).div_const Z
  have hdρ_diff : Differentiable ℝ (deriv ρ) := by
    have : deriv ρ = fun t ↦ -β * deriv Ψ t * ρ t := funext hdρ
    rw [this]
    exact (differentiable_const (-β) |>.mul
      ((contDiff_one_deriv_of_two hΨ).differentiable one_ne_zero)).mul hρ_diff1
  have hV'_diff : Differentiable ℝ (fun t ↦ deriv V t * ρ t) :=
    ((contDiff_one_deriv_of_two hV).differentiable one_ne_zero).mul hρ_diff1
  have hW'_diff : Differentiable ℝ (fun t ↦ periodicConv (deriv W) ρ t * ρ t) :=
    ((contDiff_one_periodicConv hW'1 hρ).differentiable one_ne_zero).mul hρ_diff1
  have hsum_deriv : HasDerivAt
      (fun t ↦ β⁻¹ * deriv ρ t + deriv V t * ρ t + κ * (periodicConv (deriv W) ρ t * ρ t))
      (mckeanVlasovOp β κ V W ρ x) x := by
    unfold mckeanVlasovOp
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hdρ_diff x).hasDerivAt.const_mul β⁻¹).add (hV'_diff x).hasDerivAt).add
      ((hW'_diff x).hasDerivAt.const_mul κ)
  rw [hflux_zero] at hsum_deriv
  exact (hasDerivAt_const x (0 : ℝ)).unique hsum_deriv |>.symm

/-- Conversely, every smooth (`C²`) `2π`-periodic probability density solving
`IsStationaryPDE` (with `β ≠ 0` and `C²` `2π`-periodic `V, W`) solves `IsKirkwoodMonroe`. -/
theorem isKirkwoodMonroe_of_isStationaryPDE {β κ : ℝ} (hβ : β ≠ 0) {V W ρ : ℝ → ℝ}
    (hV : ContDiff ℝ 2 V) (hVper : Function.Periodic V (2 * π))
    (hW : ContDiff ℝ 2 W) (hWper : Function.Periodic W (2 * π))
    (hρ : ContDiff ℝ 2 ρ) (hρper : Function.Periodic ρ (2 * π))
    (hρint : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hPDE : IsStationaryPDE β κ V W ρ) :
    IsKirkwoodMonroe β κ V W ρ := by
  set Ψ : ℝ → ℝ := fun t ↦ V t + κ * periodicConv W ρ t
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hW'1 : ContDiff ℝ 1 (deriv W) := contDiff_one_deriv_of_two hW
  have hΨ : ContDiff ℝ 2 Ψ :=
    hV.add (contDiff_const.mul (contDiff_two_periodicConv hW hρ.continuous))
  have hΨper : Function.Periodic Ψ (2 * π) := fun x ↦ by
    simp only [Ψ, hVper x, periodicConv_periodic hWper x]
  have hdΨ : ∀ t, deriv Ψ t = deriv V t + κ * periodicConv (deriv W) ρ t := fun t ↦
    ((hV.differentiable (by norm_num) t).hasDerivAt.add
      ((hasDerivAt_periodicConv hW1 hρ.continuous t).const_mul κ)).deriv
  set J : ℝ → ℝ := fun t ↦ β⁻¹ * deriv ρ t + deriv Ψ t * ρ t
  have hJ_deriv_zero : ∀ t, deriv J t = 0 := by
    intro t
    have hJe : J = fun s ↦ β⁻¹ * deriv ρ s + deriv V s * ρ s +
        κ * (periodicConv (deriv W) ρ s * ρ s) := by
      ext s; simp only [J, hdΨ s]; ring
    rw [hJe]
    have hdρ_diff : Differentiable ℝ (deriv ρ) :=
      (contDiff_one_deriv_of_two hρ).differentiable one_ne_zero
    have hV'_diff : Differentiable ℝ (fun s ↦ deriv V s * ρ s) :=
      ((contDiff_one_deriv_of_two hV).differentiable one_ne_zero).mul
        (hρ.differentiable (by norm_num))
    have hW'_diff : Differentiable ℝ (fun s ↦ periodicConv (deriv W) ρ s * ρ s) :=
      ((contDiff_one_periodicConv hW'1 hρ.continuous).differentiable one_ne_zero).mul
        (hρ.differentiable (by norm_num))
    have hJ' : HasDerivAt
        (fun s ↦ β⁻¹ * deriv ρ s + deriv V s * ρ s + κ * (periodicConv (deriv W) ρ s * ρ s))
        (mckeanVlasovOp β κ V W ρ t) t := by
      unfold mckeanVlasovOp
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hdρ_diff t).hasDerivAt.const_mul β⁻¹).add (hV'_diff t).hasDerivAt).add
        ((hW'_diff t).hasDerivAt.const_mul κ)
    rw [hJ'.deriv, hPDE t]
  have hJ_const : ∀ t, J t = J 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ by
      have h1 : Differentiable ℝ (deriv ρ) :=
        (contDiff_one_deriv_of_two hρ).differentiable one_ne_zero
      have h2 : Differentiable ℝ (deriv Ψ) :=
        (contDiff_one_deriv_of_two hΨ).differentiable one_ne_zero
      exact ((h1.const_mul β⁻¹).add (h2.mul (hρ.differentiable (by norm_num)))) s)
      hJ_deriv_zero t 0
  set G : ℝ → ℝ := fun t ↦ ρ t * Real.exp (β * Ψ t)
  have hG_deriv : ∀ t, HasDerivAt G (β * J 0 * Real.exp (β * Ψ t)) t := by
    intro t
    have h1 : HasDerivAt G
        (deriv ρ t * Real.exp (β * Ψ t) + ρ t * (Real.exp (β * Ψ t) * (β * deriv Ψ t))) t := by
      simpa [G, Function.comp_def] using (hρ.differentiable (by norm_num) t).hasDerivAt.fun_mul
        ((Real.hasDerivAt_exp (β * Ψ t)).comp t
          ((hΨ.differentiable (by norm_num) t).hasDerivAt.const_mul β))
    have hJ0 : β⁻¹ * deriv ρ t + deriv Ψ t * ρ t = J 0 := hJ_const t
    have hlin : deriv ρ t + β * deriv Ψ t * ρ t = β * J 0 := by
      rw [← hJ0]; field_simp [hβ]
    convert h1 using 1
    linear_combination Real.exp (β * Ψ t) * hlin.symm
  have hGper : Function.Periodic G (2 * π) := fun t ↦ by
    simp only [G, hρper t, hΨper t]
  have hJ0_zero : J 0 = 0 := by
    have hcontE : Continuous (fun t ↦ Real.exp (β * Ψ t)) :=
      Real.continuous_exp.comp (continuous_const.mul hΨ.continuous)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
      (f := G) (f' := fun t ↦ β * J 0 * Real.exp (β * Ψ t))
      (fun t _ ↦ hG_deriv t) ((hcontE.const_mul _).intervalIntegrable _ _)
    have hG_eq : G (2 * π) - G 0 = 0 := by
      have := hGper 0; rw [zero_add] at this; linarith
    rw [hG_eq, intervalIntegral.integral_const_mul] at hftc
    have hpos : 0 < ∫ t in (0 : ℝ)..(2 * π), Real.exp (β * Ψ t) :=
      intervalIntegral.integral_pos (by positivity) hcontE.continuousOn
        (fun y _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩
    have hmul : β * J 0 = 0 := (mul_eq_zero.mp hftc).resolve_right hpos.ne'
    exact (mul_eq_zero.mp hmul).resolve_left hβ
  have hG_const : ∀ t, G t = G 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hG_deriv s).differentiableAt)
      (fun s ↦ by rw [(hG_deriv s).deriv, hJ0_zero, mul_zero, zero_mul]) t 0
  have hρ_formula : ∀ x, ρ x = G 0 * Real.exp (-β * Ψ x) := by
    intro x
    have h1 := hG_const x
    simp only [G] at h1
    have hpos : Real.exp (β * Ψ x) ≠ 0 := (Real.exp_pos _).ne'
    have hexp : (Real.exp (β * Ψ x))⁻¹ = Real.exp (-β * Ψ x) := by
      rw [← Real.exp_neg]; ring_nf
    calc ρ x = ρ x * Real.exp (β * Ψ x) * (Real.exp (β * Ψ x))⁻¹ := by
          field_simp [hpos]
      _ = G 0 * Real.exp (-β * Ψ x) := by rw [h1, hexp]
  have hG0 : G 0 * kirkwoodMonroeZ β κ V W ρ = 1 := by
    calc G 0 * kirkwoodMonroeZ β κ V W ρ
        = ∫ x in (0 : ℝ)..(2 * π), G 0 * Real.exp (-β * Ψ x) := by
            rw [intervalIntegral.integral_const_mul]; rfl
      _ = ∫ x in (0 : ℝ)..(2 * π), ρ x := by
            refine intervalIntegral.integral_congr fun x _ ↦ (hρ_formula x).symm
      _ = 1 := hρint
  intro x
  rw [hρ_formula x, kirkwoodMonroeMap]
  have hG0_eq : G 0 = (kirkwoodMonroeZ β κ V W ρ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hG0
  rw [hG0_eq, inv_mul_eq_div]

end Papers.arxiv_2406_04884
