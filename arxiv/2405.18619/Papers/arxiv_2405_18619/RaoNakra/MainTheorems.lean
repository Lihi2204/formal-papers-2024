module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18619.AbstractSystem.AuxiliarySemigroup
public import Papers.arxiv_2405_18619.AbstractSystem.StabilityEtaPos
public import Papers.arxiv_2405_18619.AbstractSystem.StabilityEtaZero
public import Papers.arxiv_2405_18619.RaoNakra.Operator

public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Concrete Rao–Nakra Sandwich Beam Main Theorems (Sections 2–4)

Completes the concrete PDE formalization of Sections 2–4 of Ammari, Komornik, Sepúlveda, and Vera
(`arXiv:2405.18619v1`, `AKSO-RAO-NAKRA-2023.tex`):

- **Section 2**: `theorem21_mbodje_diffusive_representation` (`Theorem 2.1` / `\label{theorem51}`),
  `theorem21_mbodje_caputo_representation`, and `lemma22_mbodje_resolvent_integral`
  (`Lemma 2.2` / `\label{lemma22}`).
- **Section 3**: Concrete augmented space `RaoNakraAugmentedSpace` (`\eqref{301}`–`\eqref{302}`),
  auxiliary space `RaoNakraAuxSpace` (`\eqref{301bis}`–`\eqref{302bis}`), semigroups
  `raoNakraAuxSemigroup` and `raoNakraSemigroup`, `proposition31_raoNakra_aux_wellposed`
  (`Proposition 3.1` / `\label{606}`, `\eqref{607}`–`\eqref{608}`), and
  `proposition32_raoNakra_wellposed` (`Proposition 3.2` / `\label{proposition301}`,
  `\eqref{607bis}`–`\eqref{608bis}`).
- **Section 4.1 (`η = 0`)**: `raoNakraGenerator_eta_zero_spectral_properties`,
  `raoNakraSemigroup_eta_zero_stronglyStable`, `theorem41_battyChillTomilov` (`Theorem 4.1` /
  `\label{TBC}`), `proposition42_raoNakra_eta_zero_decay` (`Proposition 4.2` / `\eqref{eta}`),
  and the two graph-norm-only counterexamples `literal_theorem41_graphNorm_only_counterexample`
  and `literal_raoNakra_eta_zero_graphNorm_only_counterexample`.
- **Section 4.2 (`η > 0`)**: `raoNakraAuxSemigroup_exponentiallyStable` (`‖e^{t𝒜₀}‖ ≤ C e^{-δt}`),
  `proposition43_raoNakra_eta_pos_decay` (`Proposition 4.3` / `\label{corollary905}`).
- **Intended-domain non-vacuity**: `raoNakra_section55_params_nonvacuity` at `ℓ = 1`,
  `ϑ = χ = ζ = k = γ = 1`, `α = 1 / 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Sobolev
open scoped NNReal Topology InnerProductSpace Sobolev

namespace Papers.arxiv_2405_18619

open TauCeti.Semigroups

/-! ### Section 1: Section 2 Diffusive Fractional Calculus (`Theorem 2.1`, `Lemma 2.2`) -/

section Section2Fractional

/-- **Theorem 2.1 (`\label{theorem51}`)**: for `0 < α < 1`, `η ≥ 0`, and `U` continuous on
`[0, ∞)`, the diffusive state `φ(t, ξ) = mbodjeDiffusiveState α η U t ξ` satisfies `φ(0, ξ) = 0`,
the ODE `φ_t(t, ξ) + (ξ² + η) φ(t, ξ) = |ξ|^{(2α-1)/2} U(t)` for `t > 0`, and the weighted
output integral `(sin(απ)/π) ∫ |ξ|^{(2α-1)/2} φ(t, ξ) dξ = I^{1 - α, η} U(t)` (reducing to the
standard fractional integral `I^{1 - α} U(t)` when `η = 0`). -/
theorem theorem21_mbodje_diffusive_representation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {U : ℝ → E} (hU : ContinuousOn U (Ici 0)) :
    (∀ ξ : ℝ, mbodjeDiffusiveState α η U 0 ξ = 0) ∧
      (∀ t : ℝ, 0 < t → ∀ ξ : ℝ,
        HasDerivAt (fun s ↦ mbodjeDiffusiveState α η U s ξ)
          (-(ξ ^ 2 + η) • mbodjeDiffusiveState α η U t ξ + mbodjeWeight α ξ • U t) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η U t ξ =
          riemannLiouvilleExpIntegral (1 - α) η U t) ∧
      (∀ t : ℝ, 0 ≤ t →
        mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α 0 U t ξ =
          riemannLiouvilleIntegral (1 - α) 0 U t) := by
  refine ⟨fun ξ ↦ mbodjeDiffusiveState_at_zero α η U ξ,
    fun t ht ξ ↦ mbodjeDiffusiveState_hasDerivAt hU ht ξ, ?_, ?_⟩
  · intro t ht
    exact mbodje_diffusive_expIntegral hα0 hα1 ht (hU.mono Icc_subset_Ici_self)
  · intro t ht
    exact mbodje_diffusive_rlIntegral_zero hα0 hα1 ht (hU.mono Icc_subset_Ici_self)

/-- **Diffusive realization of the exponentially weighted Caputo derivative `\eqref{204}`**:
for `U ∈ C¹([0, t]; E)` and `0 < α < 1`, the diffusive integral driven by `U'` equals
`∂_t^{α, η} U(t)`. -/
theorem theorem21_mbodje_caputo_representation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α η t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t)
    {U : ℝ → E} (hU : ContDiffOn ℝ 1 U (Icc 0 t)) :
    mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η (deriv U) t ξ =
      caputoExpDeriv α η U t :=
  mbodje_diffusive_caputoExpDeriv hα0 hα1 ht hU

/-- **Lemma 2.2 (`\label{lemma22}`)**: for `0 < α < 1` and `z ∈ ℂ` with `Re z + η > 0` or
`Im z ≠ 0`, `∫_ℝ |ξ|^{2α - 1} / (ξ² + η + z) dξ = (π / sin(α π)) (η + z)^{α - 1}`. -/
theorem lemma22_mbodje_resolvent_integral {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z) =
      ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) * ((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ) := by
  rw [integral_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz, mbodjeConstant_def,
    ← Complex.ofReal_inv, inv_div]

end Section2Fractional

/-! ### Section 2: Concrete Rao–Nakra Spaces, Semigroups, and Energy Laws (`Section 3`) -/

section ConcreteSetting

variable (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ) (hζ : 0 < ζ) (hk : 0 ≤ k)

/-- Concrete augmented energy Hilbert space
`ℋ = H¹₀(0, ℓ; ℂ)² × H²₀(0, ℓ; ℂ) × (L²(0, ℓ; ℂ))³ × L²(ℝ; (L²(0, ℓ; ℂ))³)`
from `\eqref{301}`–`\eqref{302}`. -/
abbrev RaoNakraAugmentedSpace (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :=
  FractionalDampedSpace (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (RaoNakraStateSpace ℓ) α hα0 hα1

/-- Concrete auxiliary viscous energy Hilbert space
`ℋ₀ = H¹₀(0, ℓ; ℂ)² × H²₀(0, ℓ; ℂ) × (L²(0, ℓ; ℂ))³` from `\eqref{301bis}`–`\eqref{302bis}`. -/
abbrev RaoNakraAuxSpace :=
  WithLp 2 (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk × RaoNakraStateSpace ℓ)

variable {ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk}

/-- Concrete augmented fractional generator `𝒜` (`\eqref{304}`) on `RaoNakraAugmentedSpace`. -/
def raoNakraGenerator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ) :
    RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1 →ₗ.[ℂ]
      RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1 :=
  fractionalDampedGenerator raoNakraInclusion_injective
    (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) hα0 hα1 η

theorem raoNakraGenerator_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (η : ℝ) :
    raoNakraGenerator (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) (γ := γ)
        hα0 hα1 η =
      fractionalDampedGenerator raoNakraInclusion_injective
        (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) hα0 hα1 η := by
  unfold raoNakraGenerator; rfl

/-- Concrete augmented contraction semigroup `(e^{t 𝒜})_{t ≥ 0}` on
`RaoNakraAugmentedSpace`. -/
def raoNakraSemigroup {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) :
    ContractionSemigroup (RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1) :=
  fractionalDampedSemigroup raoNakraInclusion_injective raoNakraOperator_symm
    raoNakraOperator_surjective hα0 hα1 hη
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion

theorem raoNakraSemigroup_def {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) :
    raoNakraSemigroup (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
        (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 hη =
      fractionalDampedSemigroup raoNakraInclusion_injective raoNakraOperator_symm
        raoNakraOperator_surjective hα0 hα1 hη
        (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain)
        denseRange_raoNakraInclusion := by
  unfold raoNakraSemigroup; rfl

/-- Concrete auxiliary viscous generator `𝒜₀` (`\eqref{304bis}`) on `RaoNakraAuxSpace`. -/
def raoNakraAuxGenerator (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →ₗ.[ℂ]
      RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :=
  auxiliaryWaveGenerator raoNakraInclusion_injective
    (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)

theorem raoNakraAuxGenerator_def :
    raoNakraAuxGenerator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk =
      auxiliaryWaveGenerator raoNakraInclusion_injective
        (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  unfold raoNakraAuxGenerator; rfl

/-- Concrete auxiliary viscous contraction semigroup `(e^{t 𝒜₀})_{t ≥ 0}` on
`RaoNakraAuxSpace`. -/
def raoNakraAuxSemigroup (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    ContractionSemigroup (RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
  auxiliaryWaveSemigroup
    (j := raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (L := raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    raoNakraInclusion_injective raoNakraOperator_symm raoNakraOperator_surjective
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion

theorem raoNakraAuxSemigroup_def :
    raoNakraAuxSemigroup ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk =
      auxiliaryWaveSemigroup
        (j := raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
        (L := raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
        raoNakraInclusion_injective raoNakraOperator_symm raoNakraOperator_surjective
        (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain)
        denseRange_raoNakraInclusion := by
  unfold raoNakraAuxSemigroup; rfl

private lemma raoNakra_diff_l2_norm_sq_eq (Φ : Lp (RaoNakraStateSpace ℓ) 2 (volume : Measure ℝ)) :
    ‖Φ‖ ^ 2 = ∫ ξ : ℝ, ‖(Φ ξ).u‖ ^ 2 + ‖(Φ ξ).v‖ ^ 2 + ‖(Φ ξ).w‖ ^ 2 := by
  have hre : (⟪Φ, Φ⟫_ℂ).re = ‖Φ‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) Φ
  rw [← hre, L2.inner_def,
    show (∫ ξ : ℝ, ⟪Φ ξ, Φ ξ⟫_ℂ) = ((∫ ξ : ℝ, ‖Φ ξ‖ ^ 2 : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast),
    Complex.ofReal_re]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ RaoNakraStateSpace.norm_sq_eq (Φ ξ))

/-- Exact componentwise squared energy norm on `RaoNakraAuxSpace` (`\eqref{302bis}` /
`\eqref{607}`). -/
theorem raoNakraAuxSpace_norm_sq_eq (U : RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ‖U‖ ^ 2 =
      ‖(WithLp.ofLp U).2.u‖ ^ 2 + ‖(WithLp.ofLp U).2.v‖ ^ 2 + ‖(WithLp.ofLp U).2.w‖ ^ 2 +
      ϑ * ‖H10Complex.derivL 0 ℓ (WithLp.ofLp U).1.u‖ ^ 2 +
      χ * ‖H10Complex.derivL 0 ℓ (WithLp.ofLp U).1.v‖ ^ 2 +
      ζ * ‖H20Complex.deriv2L 0 ℓ (WithLp.ofLp U).1.w‖ ^ 2 +
      k * ‖(WithLp.ofLp U).1.shearStrain‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(WithLp.ofLp U).1‖ ^ 2 + ‖(WithLp.ofLp U).2‖ ^ 2 = _
  rw [RaoNakraEnergySpace.norm_sq_eq, RaoNakraStateSpace.norm_sq_eq]
  ring

/-- Exact componentwise squared energy norm on `RaoNakraAugmentedSpace` (`\eqref{302}` /
`\eqref{607bis}`). -/
theorem raoNakraAugmentedSpace_norm_sq_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (U : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1) :
    ‖U‖ ^ 2 =
      ‖U.vel.u‖ ^ 2 + ‖U.vel.v‖ ^ 2 + ‖U.vel.w‖ ^ 2 +
      ϑ * ‖H10Complex.derivL 0 ℓ U.pos.u‖ ^ 2 + χ * ‖H10Complex.derivL 0 ℓ U.pos.v‖ ^ 2 +
      ζ * ‖H20Complex.deriv2L 0 ℓ U.pos.w‖ ^ 2 + k * ‖U.pos.shearStrain‖ ^ 2 +
      mbodjeConstant α *
        ∫ ξ : ℝ, ‖(U.diff ξ).u‖ ^ 2 + ‖(U.diff ξ).v‖ ^ 2 + ‖(U.diff ξ).w‖ ^ 2 := by
  rw [FractionalDampedSpace.norm_sq_eq, RaoNakraEnergySpace.norm_sq_eq,
    RaoNakraStateSpace.norm_sq_eq, raoNakra_diff_l2_norm_sq_eq]
  ring

/-- **Proposition 3.1 (`\label{606}`, `\eqref{607}`–`\eqref{608}`)**:
`raoNakraAuxGenerator` generates the unique contraction semigroup `raoNakraAuxSemigroup` on
`RaoNakraAuxSpace`; orbits starting in `D(𝒜₀)` are unique classical solutions in
`C([0, ∞); D(𝒜₀)) ∩ C¹([0, ∞); ℋ₀)`; general orbits lie in `C([0, ∞); ℋ₀)`; and the energy
`E₀(t) = (1/2) ‖S₀(t) U₀‖²` is nonincreasing with
`dE₀/dt = -(‖U̇(t)‖² + ‖V̇(t)‖² + ‖Ẇ(t)‖²)` (`\eqref{608}`). -/
theorem proposition31_raoNakra_aux_wellposed :
    let 𝒜₀ := raoNakraAuxGenerator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
    let C₀ := raoNakraAuxSemigroup ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
    let S₀ := C₀.toStronglyContinuousSemigroup
    (S₀.generator = 𝒜₀.restrictScalars ℝ) ∧
      (∃! C : ContractionSemigroup (RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk),
        C.toStronglyContinuousSemigroup.generator = 𝒜₀.restrictScalars ℝ) ∧
      (∀ U₀ : 𝒜₀.domain,
        IsClassicalSolution S₀.generator (U₀ : RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
          (fun t ↦ S₀.realOperator t U₀) ∧
        (∀ v : ℝ → RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk,
          IsClassicalSolution S₀.generator (U₀ : RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
            v →
          EqOn v (fun t ↦ S₀.realOperator t U₀) (Ici 0)) ∧
        (∀ t : ℝ, 0 < t →
          HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S₀.realOperator s U₀‖ ^ 2)
            (-(‖(WithLp.ofLp (S₀.realOperator t U₀)).2.u‖ ^ 2 +
              ‖(WithLp.ofLp (S₀.realOperator t U₀)).2.v‖ ^ 2 +
              ‖(WithLp.ofLp (S₀.realOperator t U₀)).2.w‖ ^ 2)) t)) ∧
      (∀ U₀ : RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk,
        ContinuousOn (fun t : ℝ ↦ S₀.realOperator t U₀) (Ici 0) ∧
        AntitoneOn (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖S₀.realOperator t U₀‖ ^ 2) (Ici 0)) := by
  intro 𝒜₀ C₀ S₀
  have hgen : S₀.generator = 𝒜₀.restrictScalars ℝ := by
    dsimp only [S₀, C₀, 𝒜₀]
    rw [raoNakraAuxSemigroup_def, raoNakraAuxGenerator_def]
    exact dampedWaveSemigroup_generator raoNakraInclusion_injective raoNakraOperator_symm
      raoNakraOperator_surjective (auxiliary_hB_acc (RaoNakraStateSpace ℓ))
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  have huniq : ∃! C : ContractionSemigroup (RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk),
      C.toStronglyContinuousSemigroup.generator = 𝒜₀.restrictScalars ℝ := by
    dsimp only [𝒜₀]
    rw [raoNakraAuxGenerator_def]
    exact dampedWaveSemigroup_unique raoNakraInclusion_injective raoNakraOperator_symm
      raoNakraOperator_surjective (auxiliary_hB_acc (RaoNakraStateSpace ℓ))
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  refine ⟨hgen, huniq, fun U₀ ↦ ⟨?_, fun v hv t ht ↦ hv.eq_realOperator ht, fun t ht ↦ ?_⟩,
      fun U₀ ↦ ⟨S₀.realOperator_continuousOn_Ici U₀, ?_⟩⟩
  · have hmem : (U₀ : RaoNakraAuxSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) ∈ S₀.domain :=
      (S₀.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.2
    exact S₀.isClassicalSolution_realOperator ⟨U₀, hmem⟩
  · have hderiv := hasDerivAt_half_norm_sq_auxiliaryWaveSemigroup raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain)
      denseRange_raoNakraInclusion U₀ ht
    refine hderiv.congr_deriv ?_
    rw [RaoNakraStateSpace.norm_sq_eq]; rfl
  · exact antitoneOn_half_norm_sq_auxiliaryWaveSemigroup raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain)
      denseRange_raoNakraInclusion U₀

/-- **Proposition 3.2 (`\label{proposition301}`, `\eqref{607bis}`–`\eqref{608bis}`)**:
for `0 < α < 1` and `η ≥ 0`, `raoNakraGenerator` generates the unique contraction semigroup
`raoNakraSemigroup` on `RaoNakraAugmentedSpace`; orbits starting in `D(𝒜)` are unique classical
solutions in `C([0, ∞); D(𝒜)) ∩ C¹([0, ∞); ℋ)`; general orbits lie in `C([0, ∞); ℋ)`; and
the augmented energy `E(t) = (1/2) ‖S(t) U₀‖²` is nonincreasing with derivative matching
`\eqref{608bis}`. -/
theorem proposition32_raoNakra_wellposed {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) :
    let 𝒜 := raoNakraGenerator (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 η
    let C := raoNakraSemigroup (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 hη
    let S := C.toStronglyContinuousSemigroup
    (S.generator = 𝒜.restrictScalars ℝ) ∧
      (∃! C' : ContractionSemigroup
          (RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1),
        C'.toStronglyContinuousSemigroup.generator = 𝒜.restrictScalars ℝ) ∧
      (∀ U₀ : 𝒜.domain,
        IsClassicalSolution S.generator
          (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)
          (fun t ↦ S.realOperator t U₀) ∧
        (∀ v : ℝ → RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1,
          IsClassicalSolution S.generator
            (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1) v →
          EqOn v (fun t ↦ S.realOperator t U₀) (Ici 0)) ∧
        (∀ t : ℝ, 0 < t →
          HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s U₀‖ ^ 2)
            (-mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) *
              (‖((S.realOperator t U₀).diff ξ).u‖ ^ 2 +
                ‖((S.realOperator t U₀).diff ξ).v‖ ^ 2 +
                ‖((S.realOperator t U₀).diff ξ).w‖ ^ 2)) t)) ∧
      (∀ U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1,
        ContinuousOn (fun t : ℝ ↦ S.realOperator t U₀) (Ici 0) ∧
        AntitoneOn (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator t U₀‖ ^ 2) (Ici 0)) := by
  intro 𝒜 C S
  have hgen : S.generator = 𝒜.restrictScalars ℝ :=
    fractionalDampedSemigroup_generator raoNakraInclusion_injective raoNakraOperator_symm
      raoNakraOperator_surjective hα0 hα1 hη
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  have huniq : ∃! C' : ContractionSemigroup
        (RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1),
      C'.toStronglyContinuousSemigroup.generator = 𝒜.restrictScalars ℝ :=
    fractionalDampedSemigroup_unique raoNakraInclusion_injective raoNakraOperator_symm
      raoNakraOperator_surjective hα0 hα1 hη
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  refine ⟨hgen, huniq, fun U₀ ↦ ⟨?_, fun v hv t ht ↦ hv.eq_realOperator ht, fun t ht ↦ ?_⟩,
      fun U₀ ↦ ⟨S.realOperator_continuousOn_Ici U₀, ?_⟩⟩
  · have hmem : (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1) ∈
        S.domain :=
      (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.2
    exact S.isClassicalSolution_realOperator ⟨U₀, hmem⟩
  · let U₀' : (fractionalDampedGenerator raoNakraInclusion_injective
        (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) hα0 hα1 η).domain :=
      ⟨U₀.1, by rw [← raoNakraGenerator_def]; exact U₀.2⟩
    have hderiv := hasDerivAt_half_norm_sq_fractionalDampedSemigroup raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 hη
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
      U₀' ht
    dsimp only [S, C]
    rw [raoNakraSemigroup_def]
    refine hderiv.congr_deriv ?_
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [RaoNakraStateSpace.norm_sq_eq]
  · exact antitoneOn_half_norm_sq_fractionalDampedSemigroup raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 hη
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion U₀

end ConcreteSetting

/-! ### Section 3: Non-Uniform Stabilization at `η = 0` (`Section 4.1`) -/

section Section4EtaZero

variable {ℓ ϑ χ ζ k γ : ℝ} {hℓ : 0 < ℓ} {hϑ : 0 < ϑ} {hχ : 0 < χ} {hζ : 0 < ζ} {hk : 0 ≤ k}

/-- **Section 4.1 spectral properties at `η = 0`**: compact inclusion `V ↪ H`, trivial kernel
`ker 𝒜 = ⊥`, `0 ∉ ρ(𝒜)`, and `iℝ \ {0} ⊆ ρ(𝒜)` with quantitative imaginary-axis bounds. -/
theorem raoNakraGenerator_eta_zero_spectral_properties {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let 𝒜 := raoNakraGenerator (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 0
    IsCompactOperator (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) ∧
      LinearPMap.ker 𝒜 = ⊥ ∧
      (0 : ℂ) ∉ LinearPMap.resolventSet 𝒜 ∧
      (∀ ω : ℝ, ω ≠ 0 → ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet 𝒜) := by
  intro 𝒜
  have : Nontrivial (RaoNakraStateSpace ℓ) := nontrivial_raoNakraStateSpace hℓ
  refine ⟨isCompactOperator_raoNakraInclusion,
    ker_fractionalDampedGenerator_eq_bot raoNakraInclusion_injective raoNakraOperator_symm
      hα0 hα1 le_rfl,
    zero_notMem_resolventSet_fractionalDampedGenerator_eta_zero raoNakraInclusion_injective
      (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) hα0 hα1, ?_⟩
  exact (resolvent_bound_imag_eta_zero raoNakraInclusion_injective raoNakraOperator_symm
    raoNakraOperator_surjective hα0 hα1 (raoNakraCoercivityConst_pos hℓ hϑ)
    (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)).1

/-- **Strong stability at `η = 0` (`AKSO-RAO-NAKRA-2023.tex:630-632`)**: for every
`U₀ ∈ RaoNakraAugmentedSpace`, `‖e^{t 𝒜} U₀‖ → 0` as `t → ∞`. -/
theorem raoNakraSemigroup_eta_zero_stronglyStable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S := (raoNakraSemigroup (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1
      le_rfl).toStronglyContinuousSemigroup
    S.IsStronglyStable ∧ ∀ U₀, Tendsto (fun t : ℝ ↦ ‖S.realOperator t U₀‖) atTop (𝓝 0) := by
  intro S
  have hst : S.IsStronglyStable := isStronglyStable_fractionalDampedSemigroup_eta_zero
    raoNakraInclusion_injective raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1
    (raoNakraCoercivityConst_pos hℓ hϑ) (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  exact ⟨hst, fun U₀ ↦ tendsto_zero_iff_norm_tendsto_zero.mp (hst U₀)⟩

/-- **Theorem 4.1 (`\label{TBC}`, Batty–Chill–Tomilov 2016 Theorem 8.4 — repaired intersection
norm on `D(H) ∩ R(H)`)**: for any bounded complex-linear `C₀`-semigroup `S` on a Hilbert space `X`
with `iℝ \ {0} ⊆ ρ(H)`, `‖R(iω, H)‖ = O(|ω|^{-β})` as `ω → 0` (`β ≥ 1`), and
`‖R(iω, H)‖ = O(|ω|^γ)` as `|ω| → ∞`, there exists `C > 0` such that
`‖S(t) (H w)‖ ≤ C t^{-1/max(β, γ)} (‖w‖ + ‖H w‖ + ‖H² w‖)` for all `t > 0` and `w ∈ D(H²)`. -/
theorem theorem41_battyChillTomilov {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M β γ : ℝ} (hb : S.HasGrowthBound 0 M) (hβ : 1 ≤ β)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet)
    (hlow : ∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K₁ * |ω| ^ γ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      ∀ (w : (S.complexGenerator hS).domain)
        (hz : S.complexGenerator hS w ∈ (S.complexGenerator hS).domain),
      ‖S.realOperator t (S.complexGenerator hS w)‖ ≤
        (C / t ^ (1 / max β γ)) *
          (‖(w : X)‖ + ‖S.complexGenerator hS w‖ +
            ‖S.complexGenerator hS ⟨S.complexGenerator hS w, hz⟩‖) :=
  let ⟨C, hC_pos, _, hpos⟩ :=
    S.battyChillTomilov_of_mem_domain_and_range hS hb hβ h_imag hlow hhigh
  ⟨C, hC_pos, hpos⟩

/-- **Proposition 4.2 (`\eqref{eta}`, repaired with intersection norm `‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖`)**:
at `η = 0`, `raoNakraSemigroup` satisfies both the sharp `O((1 + t)⁻¹)` / `O(t⁻¹)` operator-norm
decay and the `D(𝒜) ∩ range 𝒜` vector/energy bounds (`O((1 + t)⁻¹)` for `t ≥ 0` and `O(t^{-1/2})`
for `t > 0`). -/
theorem proposition42_raoNakra_eta_zero_decay {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let 𝒜 := raoNakraGenerator (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 0
    let S := (raoNakraSemigroup (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1
      le_rfl).toStronglyContinuousSemigroup
    (∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(S.realOperator t).comp
          (((LinearPMap.resolvent 𝒜 1 - 1) ∘L LinearPMap.resolvent 𝒜 1).restrictScalars ℝ)‖ ≤
        C * (1 + t)⁻¹) ∧
      (∃ C > 0,
        (∀ (t : ℝ), 0 ≤ t → ∀ (w : 𝒜.domain) (hz : 𝒜 w ∈ 𝒜.domain),
          ‖S.realOperator t (𝒜 w)‖ ≤
            C * (1 + t)⁻¹ *
              (‖(w : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ +
                ‖𝒜 w‖ + ‖𝒜 ⟨𝒜 w, hz⟩‖)) ∧
        (∀ (t : ℝ), 0 < t → ∀ (w : 𝒜.domain) (hz : 𝒜 w ∈ 𝒜.domain),
          ‖S.realOperator t (𝒜 w)‖ ≤
            (C / Real.sqrt t) *
              (‖(w : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ +
                ‖𝒜 w‖ + ‖𝒜 ⟨𝒜 w, hz⟩‖))) ∧
      (∃ C > 0,
        (∀ (t : ℝ), 0 ≤ t → ∀ (w : 𝒜.domain) (hz : 𝒜 w ∈ 𝒜.domain),
          (1 / 2 : ℝ) * ‖S.realOperator t (𝒜 w)‖ ^ 2 ≤
            (C / (1 + t) ^ 2) *
              (‖(w : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ +
                ‖𝒜 w‖ + ‖𝒜 ⟨𝒜 w, hz⟩‖) ^ 2) ∧
        (∀ (t : ℝ), 0 < t → ∀ (w : 𝒜.domain) (hz : 𝒜 w ∈ 𝒜.domain),
          (1 / 2 : ℝ) * ‖S.realOperator t (𝒜 w)‖ ^ 2 ≤
            (C / t) *
              (‖(w : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ +
                ‖𝒜 w‖ + ‖𝒜 ⟨𝒜 w, hz⟩‖) ^ 2)) := by
  intro 𝒜 S
  refine ⟨(operator_norm_decay_fractionalDampedSemigroup_eta_zero raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 (raoNakraCoercivityConst_pos hℓ hϑ)
      (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain)
      denseRange_raoNakraInclusion).1,
    polynomial_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range
      raoNakraInclusion_injective raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1
      (raoNakraCoercivityConst_pos hℓ hϑ)
      (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion,
    energy_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range
      raoNakraInclusion_injective raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1
      (raoNakraCoercivityConst_pos hℓ hϑ)
      (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion⟩

/-- **Counterexample to the literal graph-norm-only `Theorem 4.1` (`\label{TBC}`)**:
the fractional damped oscillator at `α = 1 / 2`, `η = 0` on `ℂ` is a contraction semigroup
satisfying all spectral and resolvent hypotheses of `Theorem 4.1` with `β = 1`, `γ = 1 / 2 > 0`,
`1 / max β γ = 1`, yet no constant `C > 0` satisfies
`‖S(t) U₀‖ ≤ (C / t) (‖U₀‖ + ‖𝒜 U₀‖)` on `D(𝒜) ∩ range 𝒜`. -/
theorem literal_theorem41_graphNorm_only_counterexample :
    let hj : Function.Injective (ContinuousLinearMap.id ℂ ℂ) := fun _ _ h ↦ h
    let L : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤
    let hL_symm : ∀ (u : L.domain) (w : ℂ),
        ⟪ContinuousLinearMap.id ℂ ℂ w, L u⟫_ℂ = ⟪w, (u : ℂ)⟫_ℂ := fun _ _ ↦ rfl
    let hL_surj : Function.Surjective L := fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    let hdenseL : Dense (L.domain : Set ℂ) := dense_univ
    let hdensej : DenseRange (ContinuousLinearMap.id ℂ ℂ) := fun x ↦ subset_closure ⟨x, rfl⟩
    let 𝒜 := fractionalDampedGenerator hj L hα0 hα1 0
    let Csg := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
    let S := Csg.toStronglyContinuousSemigroup
    have hS : S.IsComplexLinear :=
      fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
    have hgen : S.complexGenerator hS = 𝒜 :=
      fractionalDampedSemigroup_complexGenerator hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
    LinearPMap.ker (S.complexGenerator hS) = ⊥ ∧
      (0 : ℂ) ∉ LinearPMap.resolventSet (S.complexGenerator hS) ∧
      (∀ ω : ℝ, ω ≠ 0 → ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
      (∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤
          K₀ * |ω| ^ (-(1 : ℝ))) ∧
      (∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤
          K₁ * |ω| ^ (1 / 2 : ℝ)) ∧
      ¬ ∃ C > 0, ∀ (t : ℝ), 0 < t → ∀ (U₀ : 𝒜.domain),
        (U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) ∈ LinearMap.range 𝒜.toFun →
          ‖S.realOperator t (U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ ≤
            (C / t ^ (1 / max (1 : ℝ) (1 / 2 : ℝ))) *
              (‖(U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 U₀‖) := by
  intro hj L hL_symm hL_surj hα0 hα1 hdenseL hdensej 𝒜 Csg S hS hgen
  have hw := fractionalDampedOscillator_eta_zero_witness
  obtain ⟨himag, ⟨K₀, _, hlow⟩, ⟨K₁, _, hhigh⟩⟩ :=
    resolvent_bound_imag_eta_zero hj hL_symm hL_surj hα0 hα1 zero_lt_one (fun u ↦ by simp)
  rw [show fractionalDampedGenerator hj L hα0 hα1 0 = 𝒜 from rfl] at himag hlow hhigh
  rw [← hgen] at himag hlow hhigh
  refine ⟨hgen ▸ hw.1, hgen ▸ hw.2.1, himag, ⟨1, zero_lt_one, K₀, hlow⟩,
    ⟨1, zero_lt_one, K₁, fun ω hω ↦
      (hhigh ω hω).trans_eq (by rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num])⟩, ?_⟩
  rintro ⟨C, hC_pos, hbound⟩
  apply hw.2.2.2
  refine ⟨max C 1, by positivity, fun t ht U₀ hrange ↦ ?_⟩
  have hmax : max (1 : ℝ) (1 / 2) = 1 := by norm_num
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have h1_le : (1 : ℝ) ≤ max C 1 := le_max_right C 1
  rcases le_or_gt 1 t with ht1 | ht1
  · have hsqrt_le : Real.sqrt t ≤ t := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [Real.sq_sqrt ht.le]; nlinarith
    have hinv : t⁻¹ ≤ (Real.sqrt t)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr ht) hsqrt_le
    have hb := hbound t ht U₀ hrange
    rw [hmax, div_one, Real.rpow_one, div_eq_mul_inv C t] at hb
    calc ‖S.realOperator t (U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖
        ≤ C * t⁻¹ * (‖(U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 U₀‖) := hb
      _ ≤ (max C 1 * (Real.sqrt t)⁻¹) *
            (‖(U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 U₀‖) := by gcongr
      _ = (max C 1 / Real.sqrt t) *
            (‖(U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 U₀‖) := by
          rw [div_eq_mul_inv (max C 1) (Real.sqrt t)]
  · have hsqrt_lt : Real.sqrt t < 1 := by
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      rw [Real.sq_sqrt ht.le]; simpa using ht1
    have h1_lt : (1 : ℝ) ≤ max C 1 / Real.sqrt t := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht), one_mul]; exact hsqrt_lt.le.trans h1_le
    have hcontr : ‖S.realOperator t (U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ ≤
        ‖(U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ :=
      ((S.realOperator t).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (Csg.contracting_real t) (norm_nonneg _)).trans_eq
          (one_mul _))
    exact hcontr.trans ((le_add_of_nonneg_right (norm_nonneg (𝒜 U₀))).trans
      (le_mul_of_one_le_left (by positivity) h1_lt))

/-- **Counterexample to the literal graph-norm-only `Proposition 4.2` (`\eqref{eta}`)**:
for every Rao–Nakra sandwich beam (`ℓ, ϑ, χ, ζ > 0`, `k ≥ 0`, `0 < α < 1`) at `η = 0`, no
constant `C > 0` satisfies `‖e^{t 𝒜} U₀‖ ≤ (C / √t) (‖U₀‖ + ‖𝒜 U₀‖)` on `D(𝒜) ∩ range 𝒜`. -/
theorem literal_raoNakra_eta_zero_graphNorm_only_counterexample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    let 𝒜 := raoNakraGenerator (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 0
    let S := (raoNakraSemigroup (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1
      le_rfl).toStronglyContinuousSemigroup
    ¬ ∃ C > 0, ∀ (t : ℝ), 0 < t → ∀ (U₀ : 𝒜.domain),
      (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1) ∈
          LinearMap.range 𝒜.toFun →
        ‖S.realOperator t
            (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ ≤
          (C / Real.sqrt t) *
            (‖(U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ + ‖𝒜 U₀‖) := by
  have : Nontrivial (RaoNakraStateSpace ℓ) := nontrivial_raoNakraStateSpace hℓ
  exact not_battyChillTomilov_graphNorm_only_fractionalDamped raoNakraInclusion_injective
    raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion

end Section4EtaZero

/-! ### Section 4: Auxiliary Exponential Stability and `η > 0` Decay (`Section 4.2`) -/

section Section4EtaPos

variable {ℓ ϑ χ ζ k γ : ℝ} {hℓ : 0 < ℓ} {hϑ : 0 < ϑ} {hχ : 0 < χ} {hζ : 0 < ζ} {hk : 0 ≤ k}

/-- **Section 4.2 auxiliary exponential stability (`AKSO-RAO-NAKRA-2023.tex:667-670`)**:
the concrete auxiliary viscous Rao–Nakra semigroup `raoNakraAuxSemigroup` is uniformly
exponentially stable: there exist `C > 0` and `δ > 0` such that
`‖e^{t 𝒜₀}‖ ≤ C e^{-δ t}` for all `t ≥ 0`. -/
theorem raoNakraAuxSemigroup_exponentiallyStable :
    let S₀ := (raoNakraAuxSemigroup ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toStronglyContinuousSemigroup
    S₀.IsUniformlyExponentiallyStable ∧
      ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → ‖S₀.realOperator t‖ ≤ C * Real.exp (-δ * t) := by
  intro S₀
  have hexp : S₀.IsUniformlyExponentiallyStable :=
    isUniformlyExponentiallyStable_auxiliaryWaveSemigroup raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective (raoNakraCoercivityConst_pos hℓ hϑ)
      (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  obtain ⟨δ, hδ_pos, M, hb⟩ := S₀.isUniformlyExponentiallyStable_iff.mp hexp
  have hM_pos : 0 < max M 1 := by positivity
  refine ⟨hexp, max M 1, hM_pos, δ, hδ_pos, fun t ht ↦ (hb.bound t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_pos _).le

/-- **Proposition 4.3 (`\label{corollary905}`)**: for `η > 0`, the concrete Rao–Nakra fractional
semigroup `raoNakraSemigroup` is polynomially stable of order `1 / (1 - α)`: there exists `C > 0`
such that `‖e^{t 𝒜} U₀‖ ≤ (C / (1 + t)^{1/(1-α)}) ‖U₀‖_{D(𝒜)}` (`t ≥ 0`) and
`E(t) ≤ (C / (1 + t)^{2/(1-α)}) ‖U₀‖_{D(𝒜)}²` (`t > 0`) for all `U₀ ∈ D(𝒜)` (generalizing
the zero-diffusive energy estimate of `\label{corollary905}`). -/
theorem proposition43_raoNakra_eta_pos_decay {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) :
    let 𝒜 := raoNakraGenerator (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 η
    let S := (raoNakraSemigroup (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1
      hη.le).toStronglyContinuousSemigroup
    S.IsPolynomiallyStableOfOrder (1 / (1 - α)) ∧
      (∃ C > 0, ∀ (U₀ : 𝒜.domain) (t : ℝ), 0 ≤ t →
        ‖S.realOperator t
            (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ ≤
          (C / (1 + t) ^ (1 / (1 - α))) *
            (‖(U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ + ‖𝒜 U₀‖)) ∧
      (∃ C > 0, ∀ (U₀ : 𝒜.domain) (t : ℝ), 0 < t →
        (1 / 2 : ℝ) * ‖S.realOperator t
            (U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ ^ 2 ≤
          (C / (1 + t) ^ (2 / (1 - α))) *
            (‖(U₀ : RaoNakraAugmentedSpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk α hα0 hα1)‖ +
              ‖𝒜 U₀‖) ^ 2) := by
  intro 𝒜 S
  obtain ⟨C₂, hC₂_pos, hE⟩ := energy_decay_fractionalDampedSemigroup_eta_pos
    (raoNakraInclusion_injective (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk))
    raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 hη
    (raoNakraCoercivityConst_pos hℓ hϑ)
    (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  refine ⟨isPolynomiallyStableOfOrder_fractionalDampedSemigroup raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 hη
      (raoNakraCoercivityConst_pos hℓ hϑ)
      (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion,
    polynomial_decay_fractionalDampedSemigroup_eta_pos raoNakraInclusion_injective
      raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 hη
      (raoNakraCoercivityConst_pos hℓ hϑ)
      (fun u ↦ raoNakraCoercivityConst_mul_norm_inclusion_le u)
      (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion,
    ⟨C₂, hC₂_pos, fun U₀ t ht ↦ hE ⟨U₀.1, by rw [← raoNakraGenerator_def]; exact U₀.2⟩ t ht.le⟩⟩

end Section4EtaPos

/-! ### Section 5: Intended-Domain Non-Vacuity Check on Section 5.5 Beam Parameters -/

section NonVacuityWitness

/-- **Concrete intended-domain joint-satisfiability and non-vacuity check** at the Section 5.5
parameters `ℓ = 1`, `ϑ = χ = ζ = k = γ = 1`, `α = 1 / 2`: exhibits an explicit nonzero
classical domain state `U₀ ∈ D(𝒜)` (`U₀.diff = 0`) and a nonzero `𝒜 w ∈ D(𝒜) ∩ range 𝒜`, while
simultaneously certifying operator self-adjointness, auxiliary exponential stability, `η = 0` strong
stability and polynomial decay (plus literal graph-norm refutation), and `η = 1` polynomial
stability of order `(1 - 1 / 2)⁻¹ = 2`. -/
theorem raoNakra_section55_params_nonvacuity :
    let hℓ : (0 : ℝ) < 1 := zero_lt_one
    let hϑ : (0 : ℝ) < 1 := zero_lt_one
    let hχ : (0 : ℝ) < 1 := zero_lt_one
    let hζ : (0 : ℝ) < 1 := zero_lt_one
    let hk : (0 : ℝ) ≤ 1 := zero_le_one
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    let A := raoNakraL2Operator 1 1 1 1 1 1 hℓ hϑ hχ hζ hk
    let 𝒜₀ := raoNakraGenerator (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 0
    let S₀ := (raoNakraSemigroup (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1
      le_rfl).toStronglyContinuousSemigroup
    let 𝒜₁ := raoNakraGenerator (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 1
    let S₁ := (raoNakraSemigroup (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1
      zero_le_one).toStronglyContinuousSemigroup
    IsSelfAdjoint A ∧
      (raoNakraAuxSemigroup 1 1 1 1 1 1 hℓ hϑ hχ hζ hk
        ).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
      S₀.IsStronglyStable ∧
      S₁.IsPolynomiallyStableOfOrder 2 ∧
      (∃ U₀ : 𝒜₁.domain,
        (U₀ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) ≠ 0 ∧
        U₀.1.diff = 0) ∧
      (∃ w : 𝒜₀.domain, 𝒜₀ w ∈ 𝒜₀.domain ∧ 𝒜₀ w ≠ 0) := by
  intro hℓ hϑ hχ hζ hk hα0 hα1 A 𝒜₀ S₀ 𝒜₁ S₁
  obtain ⟨u, hu_ne⟩ := H2H10Complex.exists_neg_deriv2L_ne_zero
  let Xpos : RaoNakraEnergySpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk :=
    raoNakraDomainEmbed 1 1 1 1 1 1 hℓ hϑ hχ hζ hk ((u, 0), 0)
  have hXpos_mem : Xpos ∈ (raoNakraOperator 1 1 1 1 1 1 hℓ hϑ hχ hζ hk).domain :=
    mem_raoNakraOperator_domain_of_mk u 0 0
  have hXpos_ne : Xpos ≠ 0 := by
    intro h0
    have hu0 : H2H10Complex.toH10ComplexL 0 1 u = 0 :=
      (raoNakraDomainEmbed_u ((u, 0), 0)).symm.trans (congrArg RaoNakraEnergySpace.u h0)
    have hu_eq : u = 0 := H2H10Complex.toH10ComplexL_injective 0 1 (hu0.trans (map_zero _).symm)
    exact hu_ne (by rw [hu_eq, map_zero, neg_zero])
  have hzero_xi : MemLp (fun ξ : ℝ ↦ ξ • (0 : Lp (RaoNakraStateSpace 1) 2 volume) ξ) 2 volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq ((Lp.coeFn_zero _ 2 volume).mono fun ξ hξ ↦ by
      change (0 : RaoNakraStateSpace 1) = ξ • (0 : Lp (RaoNakraStateSpace 1) 2 volume) ξ
      rw [hξ, Pi.zero_apply, smul_zero])
  have hzero_diff : MemLp (fun ξ : ℝ ↦ -((ξ ^ 2 + (1 : ℝ) : ℝ) : ℂ) •
      (0 : Lp (RaoNakraStateSpace 1) 2 volume) ξ +
      (mbodjeWeight (1 / 2) ξ : ℝ) • raoNakraInclusion 1 1 1 1 1 1 hℓ hϑ hχ hζ hk 0) 2
      volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq ((Lp.coeFn_zero _ 2 volume).mono fun ξ hξ ↦ by
      change (0 : RaoNakraStateSpace 1) =
        -((ξ ^ 2 + (1 : ℝ) : ℝ) : ℂ) • (0 : Lp (RaoNakraStateSpace 1) 2 volume) ξ +
        (mbodjeWeight (1 / 2) ξ : ℝ) • raoNakraInclusion 1 1 1 1 1 1 hℓ hϑ hχ hζ hk 0
      rw [hξ, Pi.zero_apply, map_zero, smul_zero, smul_zero, add_zero])
  let U₀_mem := mk_mem_fractionalDampedGenerator_domain raoNakraInclusion_injective
    (raoNakraOperator 1 1 1 1 1 1 hℓ hϑ hχ hζ hk) hα0 hα1 1 ⟨Xpos, hXpos_mem⟩ 0 0
    hzero_xi hzero_diff
  let U₀ : 𝒜₁.domain := ⟨⟨Xpos, raoNakraInclusion 1 1 1 1 1 1 hℓ hϑ hχ hζ hk 0, 0⟩, by
    dsimp only [𝒜₁]; rw [raoNakraGenerator_def]; exact U₀_mem⟩
  have hU₀_ne :
      (U₀ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) ≠ 0 := by
    intro h0; exact hXpos_ne (congrArg FractionalDampedSpace.pos h0)
  have hCsg0 := fractionalDampedSemigroup_isComplexLinear
    (raoNakraInclusion_injective (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk))
    raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 le_rfl
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  have hgen0 := fractionalDampedSemigroup_complexGenerator
    (raoNakraInclusion_injective (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
      (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk))
    raoNakraOperator_symm raoNakraOperator_surjective hα0 hα1 le_rfl
    (by rw [raoNakraOperator_domain]; exact dense_raoNakraDomain) denseRange_raoNakraInclusion
  have h1_mem : (1 : ℂ) ∈ 𝒜₀.resolventSet := by
    dsimp only [𝒜₀]
    rw [raoNakraGenerator_def, ← hgen0]
    exact StronglyContinuousSemigroup.mem_resolventSet_complexGenerator _ hCsg0
      (ContractionSemigroup.hasGrowthBound _) (by simp)
  let x₀ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1 := ⟨Xpos, 0, 0⟩
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hXpos_ne (congrArg FractionalDampedSpace.pos h)
  let w₀ : 𝒜₀.domain := ⟨𝒜₀.resolvent 1 x₀, LinearPMap.resolvent_mem_domain h1_mem x₀⟩
  let w : 𝒜₀.domain := ⟨𝒜₀.resolvent 1 w₀, LinearPMap.resolvent_mem_domain h1_mem w₀⟩
  have hw₀_eq : (w₀ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) -
      𝒜₀ w₀ = x₀ := by
    simpa [w₀] using LinearPMap.smul_sub_apply_resolvent h1_mem x₀
  have hw_eq : (w : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) -
      𝒜₀ w = w₀ := by
    simpa [w] using LinearPMap.smul_sub_apply_resolvent h1_mem w₀
  have hAw_eq : 𝒜₀ w =
      (w : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) - w₀ := by
    rw [← hw_eq]; abel
  have hz : 𝒜₀ w ∈ 𝒜₀.domain := by rw [hAw_eq]; exact 𝒜₀.domain.sub_mem w.2 w₀.2
  have hw_ne : 𝒜₀ w ≠ 0 := by
    intro hAw0
    let w' : (fractionalDampedGenerator
        (raoNakraInclusion_injective (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
          (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk))
        (raoNakraOperator 1 1 1 1 1 1 hℓ hϑ hχ hζ hk) hα0 hα1 0).domain :=
      ⟨w.1, by rw [← raoNakraGenerator_def]; exact w.2⟩
    have hw_ker : (w : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) ∈
        LinearPMap.ker (fractionalDampedGenerator
          (raoNakraInclusion_injective (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
            (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk))
          (raoNakraOperator 1 1 1 1 1 1 hℓ hϑ hχ hζ hk) hα0 hα1 0) :=
      LinearPMap.mem_ker_iff.mpr ⟨w', rfl, by
        have hcongr : ∀ {T₁ T₂ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2)
              hα0 hα1 →ₗ.[ℂ]
              RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1}
            (h : T₁ = T₂) (x₁ : T₁.domain) (x₂ : T₂.domain),
            (x₁ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) = x₂ →
            T₁ x₁ = T₂ x₂ := by
          rintro T _ rfl ⟨x, hx⟩ ⟨_, _⟩ rfl; rfl
        exact (hcongr (raoNakraGenerator_def hα0 hα1 0).symm w' w rfl).trans hAw0⟩
    rw [ker_fractionalDampedGenerator_eq_bot
      (raoNakraInclusion_injective (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1) (γ := 1)
        (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk))
      raoNakraOperator_symm hα0 hα1 le_rfl,
      Submodule.mem_bot] at hw_ker
    have hw₀_zero : (w₀ : RaoNakraAugmentedSpace 1 1 1 1 1 1 hℓ hϑ hχ hζ hk (1 / 2) hα0 hα1) =
        0 := by
      rw [← hw_eq, hw_ker, hAw0, sub_zero]
    have hw₀_sub0 : w₀ = 0 := Subtype.ext hw₀_zero
    apply hx₀_ne
    rw [← hw₀_eq, hw₀_zero, hw₀_sub0, LinearPMap.map_zero, sub_zero]
  refine ⟨raoNakraL2Operator_isSelfAdjoint,
    (raoNakraAuxSemigroup_exponentiallyStable (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1)
      (γ := 1) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)).1,
    (raoNakraSemigroup_eta_zero_stronglyStable (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1)
      (γ := 1) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1).1,
    ?_, ⟨U₀, hU₀_ne, rfl⟩, ⟨w, hz, hw_ne⟩⟩
  simpa only [show (1 / (1 - (1 / 2 : ℝ)) : ℝ) = 2 by norm_num] using
    (proposition43_raoNakra_eta_pos_decay (ℓ := 1) (ϑ := 1) (χ := 1) (ζ := 1) (k := 1)
      (γ := 1) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) hα0 hα1 zero_lt_one).1

end NonVacuityWitness

end Papers.arxiv_2405_18619

end
