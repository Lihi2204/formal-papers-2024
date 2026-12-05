module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Weakly Interacting Particle Systems

Formalizes the foundational objects of Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`,
Sections 1–2):
- weakly interacting pair kernels (`IsWeaklyInteracting`) and admissible confining potentials
  (`IsAdmissiblePotential`) on `EuclideanSpace ℝ (Fin d)`;
- the `N`-particle Hamiltonian `hamiltonian`, partition function `partitionFunction`, Gibbs measure
  `gibbsMeasure`, empirical measure `empiricalMeasure`, and zoomed-in local point process
  `localPointProcess`;
- the interaction energy `interactionEnergy`, mean-field functional `meanFieldEnergy`,
  Boltzmann–Gibbs entropy `boltzmannEntropy`, thermal free-energy functional `thermalEnergy`,
  potential field `potentialField`, and first marginal density `firstMarginalDensity`;
- basic Fourier inversion and positivity properties of weakly interacting kernels, together with
  a concrete Gaussian/quadratic witness confirming joint satisfiability.

## Main declarations

- `Papers.«arxiv-2405.02625».Space`: ambient Euclidean space `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2405.02625».IsWeaklyInteracting`: weakly interacting pair kernel predicate.
- `Papers.«arxiv-2405.02625».IsAdmissiblePotential`: admissible confining potential predicate.
- `Papers.«arxiv-2405.02625».hamiltonian`, `partitionFunction`, `gibbsMeasure`,
  `empiricalMeasure`, `localPointProcess`, `interactionEnergy`, `meanFieldEnergy`,
  `boltzmannEntropy`, `thermalEnergy`, `potentialField`, `firstMarginalDensity`.
- `Papers.«arxiv-2405.02625».exists_weaklyInteracting_and_admissiblePotential`: non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2405.02625`):
  - `\label{eq:hamiltonian}`, `\label{eq:empproc}`, `\label{eq:Gibbs}`, `\label{eq:partfunc}`,
    `\label{eq:emp}`, `\label{eq:defmuV}`, `\label{eq:defmutheta}`:
    `hamiltonian`, `localPointProcess`, `gibbsMeasure`, `partitionFunction`,
    `empiricalMeasure`, `interactionEnergy`, `meanFieldEnergy`, `boltzmannEntropy`,
    `thermalEnergy`.
  - `\label{def:weakint}`: `IsWeaklyInteracting`, `IsAdmissiblePotential`.
  - Section 2: `potentialField`, `firstMarginalDensity`.
-/

@[expose] public section

noncomputable section

open Bornology Complex Filter Function InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal Finset FourierTransform NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-- Ambient `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Weakly interacting kernels and admissible confining potentials -/

/-- A pair interaction kernel `g : Space d → ℝ` is *weakly interacting* if it is even, integrable,
continuous, strictly positive Lebesgue-a.e., and has integrable Fourier transform `𝓕 g` whose real
part is strictly positive Lebesgue-a.e. -/
structure IsWeaklyInteracting {d : ℕ} (g : Space d → ℝ) : Prop where
  /-- Symmetry `g(-x) = g(x)`. -/
  even : ∀ x : Space d, g (-x) = g x
  /-- Integrability of `g` with respect to Lebesgue measure. -/
  integrable : Integrable g volume
  /-- Positivity of the real part of the Fourier transform `𝓕 g` almost everywhere. -/
  fourier_pos_ae : ∀ᵐ ξ ∂volume, 0 < (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  /-- Integrability of the Fourier transform `𝓕 g`. -/
  fourier_integrable : Integrable (𝓕 (fun x ↦ (g x : ℂ))) volume
  /-- Positivity of `g` almost everywhere. -/
  pos_ae : ∀ᵐ x ∂volume, 0 < g x
  /-- Continuity of `g` on `Space d`. -/
  continuous : Continuous g

/-- A confining potential `V : Space d → ℝ` is *admissible* with exponential integrability rate
`α₀ > 0` if `V` is lower semicontinuous, nonnegative, coercive at infinity, locally bounded on
compact sets, and satisfies `∫ exp(-α₀ V(x)) dx < ∞`. -/
structure IsAdmissiblePotential {d : ℕ} (V : Space d → ℝ) (α₀ : ℝ) : Prop where
  /-- Positivity of the threshold inverse-temperature parameter `α₀`. -/
  alpha_pos : 0 < α₀
  /-- Lower semicontinuity of `V`. -/
  lsc : LowerSemicontinuous V
  /-- Coercivity `V(x) → +∞` as `‖x‖ → ∞`. -/
  coercive : Tendsto V (cobounded (Space d)) atTop
  /-- Exponential integrability `∫ exp(-α₀ V(x)) dx < ∞`. -/
  exp_integrable : Integrable (fun x : Space d ↦ Real.exp (-α₀ * V x)) volume
  /-- Nonnegativity `V(x) ≥ 0`. -/
  nonneg : ∀ x : Space d, 0 ≤ V x
  /-- Local boundedness of `V` on compact subsets. -/
  bddAbove_compact : ∀ K : Set (Space d), IsCompact K → BddAbove (V '' K)

section KernelProperties

variable {d : ℕ} {g : Space d → ℝ}

/-- The complex-valued Fourier transform of a weakly interacting kernel is purely real. -/
theorem IsWeaklyInteracting.fourier_im_eq_zero (hg : IsWeaklyInteracting g) (ξ : Space d) :
    (𝓕 (fun x ↦ (g x : ℂ)) ξ).im = 0 := by
  have h1 : 𝓕 (fun x ↦ (g x : ℂ)) (-ξ) = 𝓕 (fun x ↦ (g x : ℂ)) ξ := by
    simp only [Real.fourier_eq]
    rw [← (Measure.measurePreserving_neg (volume : Measure (Space d))).integral_comp
      (MeasurableEquiv.neg (Space d)).measurableEmbedding]
    congr 1 with x
    simp only [inner_neg_left, inner_neg_right, neg_neg, hg.even x]
  have h2 : 𝓕 (fun x ↦ (g x : ℂ)) (-ξ) = starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) ξ) := by
    simp only [Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [← integral_conj]
    congr 1 with x
    rw [map_mul, conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_ofNat, inner_neg_right]
  have h3 : starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) ξ) = 𝓕 (fun x ↦ (g x : ℂ)) ξ :=
    h2.symm.trans h1
  have him := congrArg Complex.im h3
  simp only [conj_im] at him
  linarith

/-- Fourier inversion representation of a weakly interacting kernel at every point. -/
theorem IsWeaklyInteracting.eq_integral_fourier (hg : IsWeaklyInteracting g) (x : Space d) :
    (g x : ℂ) = ∫ ξ : Space d, (𝐞 ⟪ξ, x⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
  have hinv := (Complex.continuous_ofReal.comp hg.continuous).fourierInv_fourier_eq
    hg.integrable.ofReal hg.fourier_integrable
  have hx := congrFun hinv x
  simpa only [Real.fourierInv_eq, neg_neg, Function.comp_def] using hx.symm

/-- At the origin, `g(0) = ∫ Re(𝓕 g(ξ)) dξ`. -/
theorem IsWeaklyInteracting.zero_eq_integral_fourier (hg : IsWeaklyInteracting g) :
    g 0 = ∫ ξ : Space d, (𝓕 (fun y ↦ (g y : ℂ)) ξ).re := by
  have h0 := hg.eq_integral_fourier 0
  have hchar : ∀ ξ : Space d, (𝐞 ⟪ξ, (0 : Space d)⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ =
      𝓕 (fun y ↦ (g y : ℂ)) ξ := fun ξ ↦ by
    simp
  simp_rw [hchar] at h0
  have hre := congrArg Complex.re h0
  rw [ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hg.fourier_integrable]
    at hre
  exact hre

/-- Every weakly interacting kernel satisfies `g(0) > 0`. -/
theorem IsWeaklyInteracting.zero_pos (hg : IsWeaklyInteracting g) : 0 < g 0 := by
  rw [hg.zero_eq_integral_fourier]
  have hint : Integrable (fun ξ : Space d ↦ (𝓕 (fun y ↦ (g y : ℂ)) ξ).re) volume :=
    Complex.reCLM.integrable_comp hg.fourier_integrable
  rw [integral_pos_iff_support_of_nonneg_ae (hg.fourier_pos_ae.mono fun _ h ↦ h.le) hint]
  have hsupp : {ξ : Space d | 0 < (𝓕 (fun y ↦ (g y : ℂ)) ξ).re} ⊆
      Function.support fun ξ : Space d ↦ (𝓕 (fun y ↦ (g y : ℂ)) ξ).re :=
    fun _ h ↦ h.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  have hcompl : volume {ξ : Space d | ¬0 < (𝓕 (fun y ↦ (g y : ℂ)) ξ).re} = 0 :=
    ae_iff.mp hg.fourier_pos_ae
  by_contra h0
  push Not at h0
  have huniv : (volume : Measure (Space d)) Set.univ = 0 := by
    have hunion : (Set.univ : Set (Space d)) =
        {ξ | 0 < (𝓕 (fun y ↦ (g y : ℂ)) ξ).re} ∪
          {ξ | ¬0 < (𝓕 (fun y ↦ (g y : ℂ)) ξ).re} := by
      ext ξ; simp [lt_or_ge]
    rw [hunion]
    exact measure_union_null (nonpos_iff_eq_zero.mp h0) hcompl
  exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' huniv

/-- Every weakly interacting kernel is everywhere nonnegative. -/
theorem IsWeaklyInteracting.nonneg (hg : IsWeaklyInteracting g) (x : Space d) : 0 ≤ g x := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : Space d | g y < 0} := isOpen_lt hg.continuous continuous_const
  have hne : ({y : Space d | g y < 0}).Nonempty := ⟨x, hlt⟩
  have hpos : 0 < volume {y : Space d | g y < 0} := hopen.measure_pos volume hne
  have hzero : volume {y : Space d | g y < 0} = 0 := by
    have hae := ae_iff.mp hg.pos_ae
    have hsub : {y : Space d | g y < 0} ⊆ {a : Space d | ¬0 < g a} :=
      fun _ hy ↦ not_lt.mpr hy.le
    exact measure_mono_null hsub hae
  exact hpos.ne' hzero

/-- Every weakly interacting kernel attains its global maximum at the origin: `g(x) ≤ g(0)`. -/
theorem IsWeaklyInteracting.le_zero (hg : IsWeaklyInteracting g) (x : Space d) : g x ≤ g 0 := by
  have hint_norm : Integrable (fun ξ : Space d ↦ ‖(𝐞 ⟪ξ, x⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ‖)
      volume := by
    refine hg.fourier_integrable.norm.congr (ae_of_all _ fun ξ ↦ ?_)
    simp [Circle.norm_smul]
  have h1 : ‖(g x : ℂ)‖ ≤ ∫ ξ : Space d, ‖(𝐞 ⟪ξ, x⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ‖ := by
    rw [hg.eq_integral_fourier x]
    exact norm_integral_le_of_norm_le hint_norm (ae_of_all _ fun _ ↦ le_rfl)
  rw [Complex.norm_real, Real.norm_of_nonneg (hg.nonneg x)] at h1
  have h2 : (∫ ξ : Space d, ‖(𝐞 ⟪ξ, x⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ‖) = g 0 := by
    rw [hg.zero_eq_integral_fourier]
    refine integral_congr_ae (hg.fourier_pos_ae.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [Circle.norm_smul, Complex.norm_def, Complex.normSq_apply, hg.fourier_im_eq_zero ξ]
    simp [Real.sqrt_mul_self hξ.le]
  linarith

end KernelProperties

/-! ### Particle configurations, Hamiltonian, Gibbs measure, and functionals -/

section Definitions

variable {d : ℕ}

/-- Pairwise interacting particle Hamiltonian
`ℋ_N(X_N) = ∑_{i ≠ j} g(x_i - x_j) + N ∑_{i=1}^N V(x_i)`. -/
def hamiltonian (g V : Space d → ℝ) {N : ℕ} (X : Fin N → Space d) : ℝ :=
  (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) + (N : ℝ) * ∑ i : Fin N, V (X i)

/-- Definitional formula for `hamiltonian`. -/
theorem hamiltonian_def (g V : Space d → ℝ) {N : ℕ} (X : Fin N → Space d) :
    hamiltonian g V X =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) + (N : ℝ) * ∑ i : Fin N, V (X i) :=
  rfl

/-- Partition function `Z_{N,β}^V = ∫_{(ℝ^d)^N} exp(-β ℋ_N(X_N)) dX_N`. -/
def partitionFunction (g V : Space d → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  ∫ X : Fin N → Space d, Real.exp (-β * hamiltonian g V X) ∂Measure.pi (fun _ ↦ volume)

/-- Definitional formula for `partitionFunction`. -/
theorem partitionFunction_def (g V : Space d → ℝ) (N : ℕ) (β : ℝ) :
    partitionFunction g V N β =
      ∫ X : Fin N → Space d, Real.exp (-β * hamiltonian g V X) ∂Measure.pi (fun _ ↦ volume) :=
  rfl

/-- Canonical `N`-particle Gibbs measure
`dℙ_{N,β}(X_N) = (Z_{N,β}^V)⁻¹ exp(-β ℋ_N(X_N)) dX_N`. -/
def gibbsMeasure (g V : Space d → ℝ) (N : ℕ) (β : ℝ) : Measure (Fin N → Space d) :=
  (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity fun X ↦
    ENNReal.ofReal (Real.exp (-β * hamiltonian g V X) / partitionFunction g V N β)

/-- Definitional formula for `gibbsMeasure`. -/
theorem gibbsMeasure_def (g V : Space d → ℝ) (N : ℕ) (β : ℝ) :
    gibbsMeasure g V N β =
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity fun X ↦
        ENNReal.ofReal (Real.exp (-β * hamiltonian g V X) / partitionFunction g V N β) :=
  rfl

/-- Normalized empirical measure `emp_N(X_N) = N⁻¹ ∑_{i=1}^N δ_{x_i}`. -/
def empiricalMeasure {N : ℕ} (X : Fin N → Space d) : Measure (Space d) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (X i)

/-- Definitional formula for `empiricalMeasure`. -/
theorem empiricalMeasure_def {N : ℕ} (X : Fin N → Space d) :
    empiricalMeasure X = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (X i) :=
  rfl

/-- Rescaled local point process `Ξ(X_N) = ∑_{i=1}^N δ_{N^{1/d}(x_i - x^*)}`. -/
def localPointProcess (d : ℕ) {N : ℕ} (xStar : Space d) (X : Fin N → Space d) :
    Measure (Space d) :=
  ∑ i : Fin N, Measure.dirac ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))

/-- Definitional formula for `localPointProcess`. -/
theorem localPointProcess_def (d : ℕ) {N : ℕ} (xStar : Space d) (X : Fin N → Space d) :
    localPointProcess d xStar X =
      ∑ i : Fin N, Measure.dirac ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) :=
  rfl

/-- Pairwise interaction energy `ℰ(μ) = ∬ g(x - y) dμ(x) dμ(y)`. -/
def interactionEnergy (g : Space d → ℝ) (μ : Measure (Space d)) : ℝ :=
  ∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod μ)

/-- Definitional formula for `interactionEnergy`. -/
theorem interactionEnergy_def (g : Space d → ℝ) (μ : Measure (Space d)) :
    interactionEnergy g μ = ∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod μ) :=
  rfl

/-- Mean-field energy functional `ℰ_V(μ) = ℰ(μ) + ∫ V dμ`. -/
def meanFieldEnergy (g V : Space d → ℝ) (μ : Measure (Space d)) : ℝ :=
  interactionEnergy g μ + ∫ x : Space d, V x ∂μ

/-- Definitional formula for `meanFieldEnergy`. -/
theorem meanFieldEnergy_def (g V : Space d → ℝ) (μ : Measure (Space d)) :
    meanFieldEnergy g V μ = interactionEnergy g μ + ∫ x : Space d, V x ∂μ :=
  rfl

/-- Boltzmann–Gibbs differential entropy `ent[μ] = ∫ log(dμ/dx) dμ` when `μ ≪ volume` with
integrable `ρ log ρ`, and `⊤` otherwise. -/
def boltzmannEntropy (μ : Measure (Space d)) : EReal :=
  by
    classical
    exact if h : μ ≪ volume ∧
        Integrable
          (fun x : Space d ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
          volume then
      ((∫ x : Space d, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) : ℝ)
    else ⊤

/-- Definitional formula for `boltzmannEntropy`. -/
theorem boltzmannEntropy_def (μ : Measure (Space d)) :
    boltzmannEntropy μ =
      by
        classical
        exact if μ ≪ volume ∧
            Integrable
              (fun x : Space d ↦
                (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
              volume then
          ((∫ x : Space d,
            (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) : ℝ)
        else (⊤ : EReal) := rfl

/-- Thermal free-energy functional `ℰ_θ(μ) = ℰ(μ) + ∫ V dμ + θ⁻¹ ent[μ]`. -/
def thermalEnergy (g V : Space d → ℝ) (θ : ℝ) (μ : Measure (Space d)) : EReal :=
  ((meanFieldEnergy g V μ : ℝ) : EReal) + ((θ⁻¹ : ℝ) : EReal) * boltzmannEntropy μ

/-- Definitional formula for `thermalEnergy`. -/
theorem thermalEnergy_def (g V : Space d → ℝ) (θ : ℝ) (μ : Measure (Space d)) :
    thermalEnergy g V θ μ =
      ((meanFieldEnergy g V μ : ℝ) : EReal) + ((θ⁻¹ : ℝ) : EReal) * boltzmannEntropy μ := rfl

/-- Potential field `h^μ(x) = (g * μ)(x) = ∫ g(x - y) dμ(y)`. -/
def potentialField (g : Space d → ℝ) (μ : Measure (Space d)) (x : Space d) : ℝ :=
  ∫ y : Space d, g (x - y) ∂μ

/-- Definitional formula for `potentialField`. -/
theorem potentialField_def (g : Space d → ℝ) (μ : Measure (Space d)) (x : Space d) :
    potentialField g μ x = ∫ y : Space d, g (x - y) ∂μ :=
  rfl

/-- First marginal density of the `N`-particle Gibbs measure
`ρ(x) = (Z_{N,β}^V)⁻¹ ∫_{(ℝ^d)^{N-1}} exp(-β ℋ_N(x, X_{N-1})) dX_{N-1}`. -/
def firstMarginalDensity (g V : Space d → ℝ) (N : ℕ) (β : ℝ) (x : Space d) : ℝ :=
  (partitionFunction g V (N + 1) β)⁻¹ *
    ∫ Y : Fin N → Space d,
      Real.exp (-β * hamiltonian g V (Fin.cons x Y)) ∂Measure.pi (fun _ ↦ volume)

/-- Definitional formula for `firstMarginalDensity`. -/
theorem firstMarginalDensity_def (g V : Space d → ℝ) (N : ℕ) (β : ℝ) (x : Space d) :
    firstMarginalDensity g V N β x =
      (partitionFunction g V (N + 1) β)⁻¹ *
        ∫ Y : Fin N → Space d,
          Real.exp (-β * hamiltonian g V (Fin.cons x Y)) ∂Measure.pi (fun _ ↦ volume) :=
  rfl

end Definitions

/-! ### Non-vacuity witness: Gaussian kernel and quadratic potential -/

section Witness

private noncomputable def gaussianKernel (d : ℕ) (x : Space d) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2)

private noncomputable def quadraticPotential (d : ℕ) (x : Space d) : ℝ :=
  ‖x‖ ^ 2

private lemma integrable_gaussianKernel (d : ℕ) : Integrable (gaussianKernel d) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Space d) (b := (Real.pi : ℂ)) (by exact_mod_cast Real.pi_pos) 0 (0 : Space d)
  refine (Complex.reCLM.integrable_comp hc).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  have hexp : (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space d), x⟫ : ℂ)) =
      ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_re]
  rfl

private lemma fourier_gaussianKernel (d : ℕ) (ξ : Space d) :
    𝓕 (fun x : Space d ↦ (gaussianKernel d x : ℂ)) ξ =
      (Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℂ) := by
  have hfn : (fun x : Space d ↦ (gaussianKernel d x : ℂ)) =
      fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    simp [gaussianKernel, Complex.ofReal_exp]
  rw [hfn, fourier_gaussian_innerProductSpace (by exact_mod_cast Real.pi_pos) ξ]
  have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 :=
    div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
      ((-Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hdiv, Complex.one_cpow, one_mul, hexp, Complex.ofReal_exp]

/-- Concrete intended-domain witness: in every dimension `d`, the Gaussian kernel
`g(x) = exp(-π ‖x‖²)` is weakly interacting and the quadratic potential `V(x) = ‖x‖²` is
admissible with `α₀ = 1`. -/
theorem exists_weaklyInteracting_and_admissiblePotential (d : ℕ) :
    ∃ (g V : Space d → ℝ) (α₀ : ℝ), IsWeaklyInteracting g ∧ IsAdmissiblePotential V α₀ := by
  refine ⟨gaussianKernel d, quadraticPotential d, 1, ?_, ?_⟩
  · refine
      { even := fun x ↦ by simp [gaussianKernel]
        integrable := integrable_gaussianKernel d
        fourier_pos_ae := ae_of_all _ fun ξ ↦ by
          rw [fourier_gaussianKernel, Complex.ofReal_re]
          exact Real.exp_pos _
        fourier_integrable := by
          have heq : 𝓕 (fun x : Space d ↦ (gaussianKernel d x : ℂ)) =
              fun ξ ↦ (gaussianKernel d ξ : ℂ) := by
            ext ξ; exact fourier_gaussianKernel d ξ
          rw [heq]
          exact (integrable_gaussianKernel d).ofReal
        pos_ae := ae_of_all _ fun x ↦ Real.exp_pos _
        continuous := by unfold gaussianKernel; fun_prop }
  · refine
      { alpha_pos := zero_lt_one
        lsc := (by unfold quadraticPotential; fun_prop :
          Continuous (quadraticPotential d)).lowerSemicontinuous
        coercive := by
          unfold quadraticPotential
          exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
        exp_integrable := by
          have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
            (V := Space d) (b := (1 : ℂ)) zero_lt_one 0 (0 : Space d)
          refine (Complex.reCLM.integrable_comp hc).congr (ae_of_all _ fun x ↦ ?_)
          dsimp only [Function.comp_def, Complex.reCLM_apply]
          have hexp : (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space d), x⟫ : ℂ)) =
              ((-1 * quadraticPotential d x : ℝ) : ℂ) := by
            simp only [quadraticPotential]; push_cast; ring
          rw [hexp, Complex.exp_ofReal_re]
        nonneg := fun x ↦ sq_nonneg _
        bddAbove_compact := fun K hK ↦
          (hK.image (by unfold quadraticPotential; fun_prop)).bddAbove }

end Witness

end Papers.arxiv_2405_02625
