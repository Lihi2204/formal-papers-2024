module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09805.DiffusionOperators
public import Papers.arxiv_2409_09805.Observability
public import Papers.arxiv_2409_09805.SemiObservability

/-!
# Reaction-Diffusion Mutual Control Systems on $L^2(\Omega)$

This module formalizes the main PDE existence, uniqueness, and localization theorems of Section 5
(*Application*) of Radu Precup and Andrei Stan, *On equilibrium in control problems with
applications to evolution systems* (`arXiv:2409.09805v1`), together with infinite-dimensional
reaction-diffusion PDE non-vacuity witnesses on $\Omega = (0, 1) \subset \mathbb{R}^1$, under
standard Lean axioms:

1. **Reaction-diffusion semi-observability matrix `M(θ)`** (`diffusionSemiObsMatrix`), specializing
   `semiObsMatrix` to the contraction bound `C_A = 1` of the Dirichlet Laplacian semigroup on
   $L^2(\Omega)$.
2. **Reaction-diffusion semi-observability theorems on bounded open $\Omega \subset E$**:
   - Case $(\mathrm{c}_1)$ (`existsUnique_diffusion_semiObservability_c1`): unique mild solution
     `(u, v)` with prescribed `v(0) = β` under global pointwise Lipschitz nonlinearities via
     Perov's fixed-point theorem;
   - Case $(\mathrm{c}_2)$ (`exists_localized_diffusion_semiObservability_c2`,
     `exists_diffusion_semiObservability_c2`): localized mild solution `(u, v)` under continuous
     linear-growth nonlinearities via Schauder's fixed-point theorem with $L^2$ growth constants
     $a_{13} = c_f \, m(\Omega)^{1/2}$ and $a_{23} = c_g \, m(\Omega)^{1/2}$;
   - Case $(\mathrm{c}_3)$ (`exists_localized_and_unique_snd_diffusion_semiObservability_c3`,
     `exists_diffusion_semiObservability_c3`): mild solution `(u, v)` localized in both components
     and uniquely determined in `v` for fixed `u` via Avramescu's fixed-point theorem.
3. **Reaction-diffusion observability theorem** (`exists_diffusion_observability`) applying the
   Section 3 observability fixed-point theorem to `dirichletSemigroupL2 Ω`.
4. **Infinite-dimensional PDE non-vacuity witnesses on $\Omega = (0, 1) \subset \mathbb{R}^1$**:
   `exists_example_diffusion_c1`, `exists_example_diffusion_c2` (with a continuous non-Lipschitz
   square-root nonlinearity), `exists_example_diffusion_c3`, and
   `exists_example_diffusion_observability` (using exact spectral decay
   `‖S(1)‖ = exp(-π²) < 1`).

## Main declarations

* `Papers.arxiv_2409_09805.diffusionSemiObsMatrix`,
  `Papers.arxiv_2409_09805.existsUnique_diffusion_semiObservability_c1`,
  `Papers.arxiv_2409_09805.exists_localized_diffusion_semiObservability_c2`,
  `Papers.arxiv_2409_09805.exists_diffusion_semiObservability_c2`,
  `Papers.arxiv_2409_09805.exists_localized_and_unique_snd_diffusion_semiObservability_c3`,
  `Papers.arxiv_2409_09805.exists_diffusion_semiObservability_c3`,
  `Papers.arxiv_2409_09805.exists_diffusion_observability`
* `Papers.arxiv_2409_09805.exists_example_diffusion_c1`,
  `Papers.arxiv_2409_09805.exists_example_diffusion_c2`,
  `Papers.arxiv_2409_09805.exists_example_diffusion_c3`,
  `Papers.arxiv_2409_09805.exists_example_diffusion_observability`

## Source correspondence

From `main.tex` (`arXiv:2409.09805v1`, Section 5, lines 1183--1268):

* Reaction-diffusion system `(5.1)` (`\label{aplicatie}`, lines 1187--1194) with proportional
  mutual controllability condition `(5.2)` (`\label{5.1'}`, lines 1196--1200) on bounded open
  $\Omega \subset \mathbb{R}^n$:
  `IsMutualControlMildSolution` on `TauCeti.PDE.dirichletSemigroupL2 Ω` and `superpositionL2`.
* Reaction-diffusion matrix $M(\theta)$ (lines 1254--1263): `diffusionSemiObsMatrix`.
* Semi-observability existence, uniqueness, and localization conclusions under $(\mathrm{c}_1)$,
  $(\mathrm{c}_2)$, and $(\mathrm{c}_3)$ with $a_{13} = c_f m(\Omega)^{1/2}$ and
  $a_{23} = c_g m(\Omega)^{1/2}$ (lines 1247--1268):
  `existsUnique_diffusion_semiObservability_c1`,
  `exists_localized_diffusion_semiObservability_c2`, `exists_diffusion_semiObservability_c2`,
  `exists_localized_and_unique_snd_diffusion_semiObservability_c3`,
  `exists_diffusion_semiObservability_c3`.

## Formalization Notes

None in Section 5 itself (the localization bounds in $(\mathrm{c}_2)$ and $(\mathrm{c}_3)$ use the
repaired Section 4 constant `semiObsConst₁` incorporating the factor `T` on `(1 + 1 / a) * a₁₃`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09805

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### 1. Reaction-diffusion semi-observability matrix (`C_A = 1`) -/

/-- The `2 × 2` Bielecki-weighted semi-observability matrix `M(θ)` for the Dirichlet reaction-
diffusion system on `L²(Ω)`, specializing `semiObsMatrix` to contraction constant `C_A = 1`. -/
def diffusionSemiObsMatrix (T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  semiObsMatrix T 1 a k a₁₁ a₁₂ a₂₁ a₂₂ θ

/-- Definitional identification of `diffusionSemiObsMatrix` with `semiObsMatrix` at `C_A = 1`. -/
theorem diffusionSemiObsMatrix_def (T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ =
      semiObsMatrix T 1 a k a₁₁ a₁₂ a₂₁ a₂₂ θ := by rfl

@[simp, grind =]
theorem diffusionSemiObsMatrix_zero_zero (T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 0 =
      1 / a + (1 + 1 / a) * T * a₁₁ + (k / a) * T * a₂₁ := by
  simp [diffusionSemiObsMatrix]

@[simp, grind =]
theorem diffusionSemiObsMatrix_zero_one (T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ 0 1 =
      ((1 + 1 / a) * a₁₂ + (k / a) * a₂₂) * expPosFactor T θ := by
  simp [diffusionSemiObsMatrix]

@[simp, grind =]
theorem diffusionSemiObsMatrix_one_zero (T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 0 = T * a₂₁ := by
  simp [diffusionSemiObsMatrix]

@[simp, grind =]
theorem diffusionSemiObsMatrix_one_one (T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ) :
    diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ 1 1 = a₂₂ * expNegFactor T θ := by
  simp [diffusionSemiObsMatrix]

/-- Entrywise nonnegativity of `diffusionSemiObsMatrix` under nonnegative parameters. -/
theorem diffusionSemiObsMatrix_nonneg {T a k a₁₁ a₁₂ a₂₁ a₂₂ θ : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) :
    ∀ i j, 0 ≤ diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ i j :=
  semiObsMatrix_nonneg hT zero_le_one ha hk ha₁₁ ha₁₂ ha₂₁ ha₂₂

/-! ### 2. Reaction-diffusion mutual control theorems on bounded open $\Omega \subset E$ -/

section ReactionDiffusionTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Existence and uniqueness of a mild solution `(u, v)` to the coupled Dirichlet reaction-
diffusion system on `L²(Ω)` with mutual controllability `u(T) - a u(0) = k (v(T) - b v(0))` and
prescribed initial state `v(0) = β` under global pointwise Lipschitz nonlinearities `f, g` and
convergence to zero of `diffusionSemiObsMatrix` for some `θ ≥ 0` (valid for arbitrary `b : ℝ`). -/
theorem existsUnique_diffusion_semiObservability_c1
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T a k a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (b : ℝ)
    (hT : 0 < T) (ha : 0 < a) (hk : 0 < k)
    {f g : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hf_lip : ∀ p p' q q' : ℝ, |f p q - f p' q'| ≤ a₁₁ * |p - p'| + a₁₂ * |q - q'|)
    (hg_lip : ∀ p p' q q' : ℝ, |g p q - g p' q'| ≤ a₂₁ * |p - p'| + a₂₂ * |q - q'|)
    (hM_conv : ∃ θ ≥ 0, IsConvergentToZero (diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃! p : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))) ×
        C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsMutualControlMildSolution
        (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le a b k
        (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip))
        (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
        p.1 p.2 ∧
      p.2 (iccZero hT.le) = β :=
  existsUnique_mutualControlMildSolution_semiObservability
    (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup b hT ha hk
    (fun t _ ↦ norm_dirichletSemigroupL2_realOperator_le_one Ω t)
    ha₁₁ ha₁₂ ha₂₁ ha₂₂
    (norm_superpositionL2_sub_le hΩ hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip)
      ha₁₁ ha₁₂ hf_lip)
    (norm_superpositionL2_sub_le hΩ hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip)
      ha₂₁ ha₂₂ hg_lip)
    hM_conv β

/-- Localized existence of a mild solution `(u, v)` to the coupled Dirichlet reaction-diffusion
system on `L²(Ω)` with `v(0) = β` under continuous pointwise linear-growth nonlinearities `f, g`
with `L²(Ω)` affine constants `c_f * m(Ω)^{1/2}` and `c_g * m(Ω)^{1/2}` via Schauder's fixed-point
theorem. -/
theorem exists_localized_diffusion_semiObservability_c2
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T a b k a₁₁ a₁₂ c_f a₂₁ a₂₂ c_g θ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hθ : 0 ≤ θ)
    {f g : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (hc_f : 0 ≤ c_f)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (hc_g : 0 ≤ c_g)
    (hf_bound : ∀ p q : ℝ, |f p q| ≤ a₁₁ * |p| + a₁₂ * |q| + c_f)
    (hg_bound : ∀ p q : ℝ, |g p q| ≤ a₂₁ * |p| + a₂₂ * |q| + c_g)
    (hM_conv : IsConvergentToZero (diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ u v : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsMutualControlMildSolution
        (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le a b k
        (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
        (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_linearGrowth hg_bound))
        u v ∧
      v (iccZero hT.le) = β ∧
      ∀ R₁ R₂ : ℝ,
        (∀ i : Fin 2,
          ((1 - diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ)⁻¹.mulVec
            ![semiObsConst₁ T 1 a b k (c_f * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2))
                (c_g * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2)) ‖β‖,
              semiObsConst₂ T 1 (c_g * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2)) ‖β‖]) i ≤
            (![R₁, R₂] : Fin 2 → ℝ) i) →
        ∀ t : Set.Icc (0 : ℝ) T, ‖u t‖ ≤ R₁ ∧ ‖v t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hm_nn : 0 ≤ (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  exact exists_localized_mutualControlMildSolution_semiObservability_schauder
    (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT ha hb hk hθ
    (fun t _ ↦ norm_dirichletSemigroupL2_realOperator_le_one Ω t)
    (continuous_uncurry_superpositionL2 hΩ f hf_cont
      (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
    (continuous_uncurry_superpositionL2 hΩ g hg_cont
      (hasPointwiseLinearGrowth_of_linearGrowth hg_bound))
    ha₁₁ ha₁₂ (mul_nonneg hc_f hm_nn) ha₂₁ ha₂₂ (mul_nonneg hc_g hm_nn)
    (norm_superpositionL2_le hΩ hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound)
      ha₁₁ ha₁₂ hc_f hf_bound)
    (norm_superpositionL2_le hΩ hg_cont (hasPointwiseLinearGrowth_of_linearGrowth hg_bound)
      ha₂₁ ha₂₂ hc_g hg_bound)
    (isCompactSemigroup_dirichletSemigroupL2 hΩ) hM_conv β

/-- Existence of a mild solution `(u, v)` to the coupled Dirichlet reaction-diffusion system on
`L²(Ω)` with `v(0) = β` under continuous pointwise linear-growth nonlinearities `f, g` and some
`θ ≥ 0` making `diffusionSemiObsMatrix` convergent to zero. -/
theorem exists_diffusion_semiObservability_c2
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T a b k a₁₁ a₁₂ c_f a₂₁ a₂₂ c_g : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    {f g : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (hc_f : 0 ≤ c_f)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (hc_g : 0 ≤ c_g)
    (hf_bound : ∀ p q : ℝ, |f p q| ≤ a₁₁ * |p| + a₁₂ * |q| + c_f)
    (hg_bound : ∀ p q : ℝ, |g p q| ≤ a₂₁ * |p| + a₂₂ * |q| + c_g)
    (hM_conv : ∃ θ ≥ 0, IsConvergentToZero (diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ u v : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsMutualControlMildSolution
        (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le a b k
        (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
        (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_linearGrowth hg_bound))
        u v ∧
      v (iccZero hT.le) = β := by
  obtain ⟨θ, hθ, hconv⟩ := hM_conv
  obtain ⟨u, v, hsol, hv0, -⟩ :=
    exists_localized_diffusion_semiObservability_c2 hΩ hT ha hb hk hθ hf_cont hg_cont
      ha₁₁ ha₁₂ hc_f ha₂₁ ha₂₂ hc_g hf_bound hg_bound hconv β
  exact ⟨u, v, hsol, hv0⟩

/-- Existence, componentwise localization, and second-component uniqueness of a mild solution
`(u, v)` to the coupled Dirichlet reaction-diffusion system on `L²(Ω)` with `v(0) = β` when `f` is
continuous with pointwise linear growth and `g` is globally pointwise Lipschitz, via Avramescu's
fixed-point theorem. -/
theorem exists_localized_and_unique_snd_diffusion_semiObservability_c3
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T a b k a₁₁ a₁₂ c_f a₂₁ a₂₂ θ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hθ : 0 ≤ θ)
    {f g : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (hc_f : 0 ≤ c_f)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hf_bound : ∀ p q : ℝ, |f p q| ≤ a₁₁ * |p| + a₁₂ * |q| + c_f)
    (hg_lip : ∀ p p' q q' : ℝ, |g p q - g p' q'| ≤ a₂₁ * |p - p'| + a₂₂ * |q - q'|)
    (hM_conv : IsConvergentToZero (diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    let F := superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound)
    let G := superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip)
    ∃ u v : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsMutualControlMildSolution
        (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le a b k F G u v ∧
      v (iccZero hT.le) = β ∧
      (∀ v' : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
        v' = semiObsOp₂ (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le
          G (continuous_uncurry_superpositionL2 hΩ g hg_cont
              (hasPointwiseLinearGrowth_of_lipschitz hg_lip)) β u v' →
          v' = v) ∧
      ∀ R₁ R₂ : ℝ,
        (∀ i : Fin 2,
          ((1 - diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ)⁻¹.mulVec
            ![semiObsConst₁ T 1 a b k (c_f * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2))
                ‖G 0 0‖ ‖β‖,
              semiObsConst₂ T 1 ‖G 0 0‖ ‖β‖]) i ≤ (![R₁, R₂] : Fin 2 → ℝ) i) →
        ∀ t : Set.Icc (0 : ℝ) T, ‖u t‖ ≤ R₁ ∧ ‖v t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hm_nn : 0 ≤ (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  exact exists_localized_and_unique_snd_semiObservability_avramescu
    (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT ha hb hk hθ
    (fun t _ ↦ norm_dirichletSemigroupL2_realOperator_le_one Ω t)
    (continuous_uncurry_superpositionL2 hΩ f hf_cont
      (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
    ha₁₁ ha₁₂ (mul_nonneg hc_f hm_nn) ha₂₁ ha₂₂
    (norm_superpositionL2_le hΩ hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound)
      ha₁₁ ha₁₂ hc_f hf_bound)
    (norm_superpositionL2_sub_le hΩ hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip)
      ha₂₁ ha₂₂ hg_lip)
    (isCompactSemigroup_dirichletSemigroupL2 hΩ) hM_conv β

/-- Existence of a mild solution `(u, v)` to the coupled Dirichlet reaction-diffusion system on
`L²(Ω)` with `v(0) = β` when `f` is continuous with pointwise linear growth, `g` is globally
pointwise Lipschitz, and `diffusionSemiObsMatrix` converges to zero for some `θ ≥ 0`. -/
theorem exists_diffusion_semiObservability_c3
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T a b k a₁₁ a₁₂ c_f a₂₁ a₂₂ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    {f g : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (hc_f : 0 ≤ c_f)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hf_bound : ∀ p q : ℝ, |f p q| ≤ a₁₁ * |p| + a₁₂ * |q| + c_f)
    (hg_lip : ∀ p p' q q' : ℝ, |g p q - g p' q'| ≤ a₂₁ * |p - p'| + a₂₂ * |q - q'|)
    (hM_conv : ∃ θ ≥ 0, IsConvergentToZero (diffusionSemiObsMatrix T a k a₁₁ a₁₂ a₂₁ a₂₂ θ))
    (β : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ u v : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsMutualControlMildSolution
        (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le a b k
        (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
        (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
        u v ∧
      v (iccZero hT.le) = β := by
  obtain ⟨θ, hθ, hconv⟩ := hM_conv
  obtain ⟨u, v, hsol, hv0, -⟩ :=
    exists_localized_and_unique_snd_diffusion_semiObservability_c3 hΩ hT ha hb hk hθ
      hf_cont hg_cont ha₁₁ ha₁₂ hc_f ha₂₁ ha₂₂ hf_bound hg_lip hconv β
  exact ⟨u, v, hsol, hv0⟩

/-- Existence of a mild solution `(u, v)` to the coupled Dirichlet reaction-diffusion observability
problem on `L²(Ω)` under globally Lipschitz nonlinearities `f, g` with uniformly bounded difference
`|f(p, q) - k g(p, q)| ≤ c_fg`, convergence to zero of `observabilityMatrix`, and spectral decay
`‖S(T)‖ < 2 / (1 / a + 1 / b)`. -/
theorem exists_diffusion_observability
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T a b k a₁₁ a₁₂ a₂₁ a₂₂ c_fg : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    {f g : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (hc_fg : 0 ≤ c_fg)
    (hf_lip : ∀ p p' q q' : ℝ, |f p q - f p' q'| ≤ a₁₁ * |p - p'| + a₁₂ * |q - q'|)
    (hg_lip : ∀ p p' q q' : ℝ, |g p q - g p' q'| ≤ a₂₁ * |p - p'| + a₂₂ * |q - q'|)
    (hfg_bdd : ∀ p q : ℝ, |f p q - k * g p q| ≤ c_fg)
    (hM_conv : IsConvergentToZero (observabilityMatrix T 1 a b k a₁₁ a₁₂ a₂₁ a₂₂))
    (hST_norm :
      ‖(TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator T‖ <
        2 / (1 / a + 1 / b)) :
    ∃ u v : C(Set.Icc (0 : ℝ) T, Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsMutualControlMildSolution
        (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT.le a b k
        (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip))
        (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
        u v := by
  let H := Lp ℝ 2 (volume.restrict (Ω : Set E))
  let F := superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip)
  let G := superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip)
  let h : ℝ → ℝ → ℝ := fun p q ↦ f p q - k * g p q
  have hh_cont : Continuous (Function.uncurry h) :=
    hf_cont.sub (continuous_const.mul hg_cont)
  have hh_bound : ∀ p q : ℝ, |h p q| ≤ 0 * |p| + 0 * |q| + c_fg := fun p q ↦ by
    simpa only [zero_mul, zero_add] using hfg_bdd p q
  have hh_growth : HasPointwiseLinearGrowth h := hasPointwiseLinearGrowth_of_linearGrowth hh_bound
  have hFG_range_bdd : IsBounded (Set.range (fun p : H × H ↦ F p.1 p.2 - k • G p.1 p.2)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨c_fg * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2), ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩
    have heq : F u v - k • G u v = superpositionL2 hΩ h hh_cont hh_growth u v := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (F u v) (k • G u v), Lp.coeFn_smul k (G u v),
        coeFn_superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip) u v,
        coeFn_superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip) u v,
        coeFn_superpositionL2 hΩ h hh_cont hh_growth u v] with x hsub hsm hfu hgv hhu
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hfu, hgv, hhu]
    dsimp only
    rw [heq]
    simpa only [zero_mul, zero_add] using
      norm_superpositionL2_le hΩ hh_cont hh_growth le_rfl le_rfl hc_fg hh_bound u v
  exact exists_mutualControlMildSolution_observability
    (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup hT ha hb hk
    (fun t _ ↦ norm_dirichletSemigroupL2_realOperator_le_one Ω t)
    ha₁₁ ha₁₂ ha₂₁ ha₂₂
    (norm_superpositionL2_sub_le hΩ hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip)
      ha₁₁ ha₁₂ hf_lip)
    (norm_superpositionL2_sub_le hΩ hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip)
      ha₂₁ ha₂₂ hg_lip)
    hFG_range_bdd hM_conv (isCompactSemigroup_dirichletSemigroupL2 hΩ) hST_norm

end ReactionDiffusionTheorems

/-! ### 3. Infinite-dimensional PDE non-vacuity witnesses on $\Omega = (0, 1)$ -/

section PDENonVacuity

private def sqrtCapNonlin (p q : ℝ) : ℝ :=
  (1 / 10 : ℝ) * p + Real.sqrt (min |q| 1) + 1

private lemma continuous_uncurry_sqrtCapNonlin : Continuous (Function.uncurry sqrtCapNonlin) := by
  have h1 : Continuous (fun pq : ℝ × ℝ ↦ (1 / 10 : ℝ) * pq.1) := continuous_const.mul continuous_fst
  have h2 : Continuous (fun pq : ℝ × ℝ ↦ Real.sqrt (min |pq.2| 1)) :=
    Real.continuous_sqrt.comp ((continuous_abs.comp continuous_snd).min continuous_const)
  exact (h1.add h2).add continuous_const

private lemma abs_sqrtCapNonlin_le (p q : ℝ) :
    |sqrtCapNonlin p q| ≤ (1 / 10 : ℝ) * |p| + 0 * |q| + 2 := by
  have hmin_le : min |q| 1 ≤ 1 := min_le_right |q| 1
  have hsqrt_nn : 0 ≤ Real.sqrt (min |q| 1) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (min |q| 1) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmin_le
  have htri1 : |(1 / 10 : ℝ) * p + Real.sqrt (min |q| 1) + 1| ≤
      |(1 / 10 : ℝ) * p| + |Real.sqrt (min |q| 1) + 1| := by
    simpa only [add_assoc] using abs_add_le ((1 / 10 : ℝ) * p) (Real.sqrt (min |q| 1) + 1)
  have hmul : |(1 / 10 : ℝ) * p| = (1 / 10 : ℝ) * |p| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hpos2 : |Real.sqrt (min |q| 1) + 1| = Real.sqrt (min |q| 1) + 1 :=
    abs_of_nonneg (by linarith)
  dsimp only [sqrtCapNonlin]
  linarith

private lemma not_lipschitz_snd_sqrtCapNonlin :
    ¬ ∃ L : ℝ, ∀ q : ℝ, |sqrtCapNonlin 0 q - sqrtCapNonlin 0 0| ≤ L * |q - 0| := by
  rintro ⟨L, hL⟩
  let M : ℝ := max L 1
  have hM1 : 1 ≤ M := le_max_right L 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let r : ℝ := 1 / (2 * M)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le_half : r ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  let q₀ : ℝ := r ^ 2
  have hq₀_nn : 0 ≤ q₀ := sq_nonneg r
  have hq₀_le1 : q₀ ≤ 1 := by dsimp [q₀]; nlinarith
  have hval : sqrtCapNonlin 0 q₀ - sqrtCapNonlin 0 0 = r := by
    dsimp [sqrtCapNonlin]
    rw [abs_of_nonneg hq₀_nn, min_eq_left hq₀_le1, abs_zero, min_eq_left zero_le_one,
      Real.sqrt_zero, Real.sqrt_sq hr_pos.le]
    ring
  have hstep := hL q₀
  rw [hval, sub_zero, abs_of_nonneg hr_pos.le, abs_of_nonneg hq₀_nn] at hstep
  have hLM : L * q₀ ≤ M * q₀ := mul_le_mul_of_nonneg_right (le_max_left L 1) hq₀_nn
  have hMr : M * q₀ = (1 / 2 : ℝ) * r := by
    dsimp [q₀, r]
    field_simp [hM_pos.ne']
  linarith

private def clampUnit (p : ℝ) : ℝ := max (-1) (min 1 p)

private lemma abs_clampUnit_le (p : ℝ) : |clampUnit p| ≤ 1 :=
  abs_le.mpr ⟨le_max_left (-1) (min 1 p), max_le (by norm_num) (min_le_left 1 p)⟩

private lemma abs_clampUnit_sub_le (p p' : ℝ) : |clampUnit p - clampUnit p'| ≤ |p - p'| := by
  have h1 : LipschitzWith 1 (fun r : ℝ ↦ min (1 : ℝ) r) :=
    LipschitzWith.const_min LipschitzWith.id 1
  have h2 : LipschitzWith 1 clampUnit := LipschitzWith.const_max h1 (-1)
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h2.dist_le_mul p p'

/-- Infinite-dimensional reaction-diffusion non-vacuity witness on `L²((0, 1))` for the Lipschitz
semi-observability theorem `existsUnique_diffusion_semiObservability_c1` with inhomogeneous coupled
nonlinearities (`f 0 0 = 1 ≠ 0`). -/
theorem exists_example_diffusion_c1 :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := TauCeti.PDE.isBounded_intervalDomain
    ∃ (f g : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
      (hg_cont : Continuous (Function.uncurry g))
      (hf_lip : ∀ p p' q q' : ℝ,
        |f p q - f p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'|)
      (hg_lip : ∀ p p' q q' : ℝ,
        |g p q - g p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'|),
      f 0 0 ≠ 0 ∧
      IsConvergentToZero (diffusionSemiObsMatrix 1 2 1 (1 / 10) (1 / 10) (1 / 10) (1 / 10) 0) ∧
      ∀ β : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
        ∃! p : C(Set.Icc (0 : ℝ) 1,
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))) ×
            C(Set.Icc (0 : ℝ) 1,
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          IsMutualControlMildSolution
            (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
            zero_le_one 2 1 1
            (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip))
            (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
            p.1 p.2 ∧
          p.2 (iccZero zero_le_one) = β := by
  intro Ω hΩ
  let f : ℝ → ℝ → ℝ := fun p q ↦ (1 / 10 : ℝ) * p + (1 / 10 : ℝ) * q + 1
  let g : ℝ → ℝ → ℝ := fun p q ↦ (1 / 10 : ℝ) * p + (1 / 10 : ℝ) * q
  have hf_lip : ∀ p p' q q' : ℝ,
      |f p q - f p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'| := fun p p' q q' ↦ by
    have hsub : f p q - f p' q' = (1 / 10 : ℝ) * (p - p') + (1 / 10 : ℝ) * (q - q') := by
      dsimp [f]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hg_lip : ∀ p p' q q' : ℝ,
      |g p q - g p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'| := fun p p' q q' ↦ by
    have hsub : g p q - g p' q' = (1 / 10 : ℝ) * (p - p') + (1 / 10 : ℝ) * (q - q') := by
      dsimp [g]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hf_cont : Continuous (Function.uncurry f) :=
    continuous_uncurry_real_of_lipschitz (by norm_num) (by norm_num) hf_lip
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_uncurry_real_of_lipschitz (by norm_num) (by norm_num) hg_lip
  have hM_nn : ∀ i j,
      0 ≤ diffusionSemiObsMatrix 1 2 1 (1 / 10) (1 / 10) (1 / 10) (1 / 10) 0 i j :=
    diffusionSemiObsMatrix_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hM_conv :
      IsConvergentToZero (diffusionSemiObsMatrix 1 2 1 (1 / 10) (1 / 10) (1 / 10) (1 / 10) 0) := by
    rw [isConvergentToZero_fin_two_entry_iff hM_nn]
    norm_num [expPosFactor_zero, expNegFactor_zero]
  refine ⟨f, g, hf_cont, hg_cont, hf_lip, hg_lip, by dsimp [f]; norm_num, hM_conv, fun β ↦ ?_⟩
  exact existsUnique_diffusion_semiObservability_c1 hΩ 1 zero_lt_one two_pos zero_lt_one
    hf_cont hg_cont (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_lip hg_lip
    ⟨0, le_rfl, hM_conv⟩ β

/-- Infinite-dimensional reaction-diffusion non-vacuity witness on `L²((0, 1))` for the Schauder
semi-observability theorem `exists_localized_diffusion_semiObservability_c2` using a continuous
linear-growth nonlinearity `f` that is genuinely non-Lipschitz in its second argument. -/
theorem exists_example_diffusion_c2 :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := TauCeti.PDE.isBounded_intervalDomain
    ∃ (f g : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
      (hg_cont : Continuous (Function.uncurry g))
      (hf_bound : ∀ p q : ℝ, |f p q| ≤ (1 / 10 : ℝ) * |p| + 0 * |q| + 2)
      (hg_bound : ∀ p q : ℝ, |g p q| ≤ (1 / 10 : ℝ) * |p| + (1 / 10 : ℝ) * |q| + 0),
      (¬ ∃ L : ℝ, ∀ q : ℝ, |f 0 q - f 0 0| ≤ L * |q - 0|) ∧
      IsConvergentToZero (diffusionSemiObsMatrix 1 2 1 (1 / 10) 0 (1 / 10) (1 / 10) 0) ∧
      ∀ β : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
        ∃ u v : C(Set.Icc (0 : ℝ) 1,
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          IsMutualControlMildSolution
            (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
            zero_le_one 2 1 1
            (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
            (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_linearGrowth hg_bound))
            u v ∧
          v (iccZero zero_le_one) = β := by
  intro Ω hΩ
  let f : ℝ → ℝ → ℝ := sqrtCapNonlin
  let g : ℝ → ℝ → ℝ := fun p q ↦ (1 / 10 : ℝ) * p + (1 / 10 : ℝ) * q
  have hg_cont : Continuous (Function.uncurry g) :=
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have hg_bound : ∀ p q : ℝ, |g p q| ≤ (1 / 10 : ℝ) * |p| + (1 / 10 : ℝ) * |q| + 0 := fun p q ↦ by
    dsimp [g]
    rw [add_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hM_nn : ∀ i j,
      0 ≤ diffusionSemiObsMatrix 1 2 1 (1 / 10) 0 (1 / 10) (1 / 10) 0 i j :=
    diffusionSemiObsMatrix_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hM_conv :
      IsConvergentToZero (diffusionSemiObsMatrix 1 2 1 (1 / 10) 0 (1 / 10) (1 / 10) 0) := by
    rw [isConvergentToZero_fin_two_entry_iff hM_nn]
    norm_num [expPosFactor_zero, expNegFactor_zero]
  refine ⟨f, g, continuous_uncurry_sqrtCapNonlin, hg_cont, abs_sqrtCapNonlin_le, hg_bound,
    not_lipschitz_snd_sqrtCapNonlin, hM_conv, fun β ↦ ?_⟩
  exact exists_diffusion_semiObservability_c2 hΩ zero_lt_one two_pos zero_lt_one zero_lt_one
    continuous_uncurry_sqrtCapNonlin hg_cont (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) abs_sqrtCapNonlin_le hg_bound ⟨0, le_rfl, hM_conv⟩ β

/-- Infinite-dimensional reaction-diffusion non-vacuity witness on `L²((0, 1))` for the Avramescu
semi-observability theorem `exists_localized_and_unique_snd_diffusion_semiObservability_c3` with
non-Lipschitz continuous `f` and Lipschitz `g`. -/
theorem exists_example_diffusion_c3 :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := TauCeti.PDE.isBounded_intervalDomain
    ∃ (f g : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
      (hg_cont : Continuous (Function.uncurry g))
      (hf_bound : ∀ p q : ℝ, |f p q| ≤ (1 / 10 : ℝ) * |p| + 0 * |q| + 2)
      (hg_lip : ∀ p p' q q' : ℝ,
        |g p q - g p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'|),
      (¬ ∃ L : ℝ, ∀ q : ℝ, |f 0 q - f 0 0| ≤ L * |q - 0|) ∧
      IsConvergentToZero (diffusionSemiObsMatrix 1 2 1 (1 / 10) 0 (1 / 10) (1 / 10) 0) ∧
      ∀ β : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
        ∃ u v : C(Set.Icc (0 : ℝ) 1,
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          IsMutualControlMildSolution
            (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
            zero_le_one 2 1 1
            (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_linearGrowth hf_bound))
            (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
            u v ∧
          v (iccZero zero_le_one) = β ∧
          (∀ v' : C(Set.Icc (0 : ℝ) 1,
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
            v' = semiObsOp₂ (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
              zero_le_one
              (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
              (continuous_uncurry_superpositionL2 hΩ g hg_cont
                (hasPointwiseLinearGrowth_of_lipschitz hg_lip)) β u v' →
            v' = v) := by
  intro Ω hΩ
  let f : ℝ → ℝ → ℝ := sqrtCapNonlin
  let g : ℝ → ℝ → ℝ := fun p q ↦ (1 / 10 : ℝ) * p + (1 / 10 : ℝ) * q
  have hg_lip : ∀ p p' q q' : ℝ,
      |g p q - g p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'| := fun p p' q q' ↦ by
    have hsub : g p q - g p' q' = (1 / 10 : ℝ) * (p - p') + (1 / 10 : ℝ) * (q - q') := by
      dsimp [g]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_uncurry_real_of_lipschitz (by norm_num) (by norm_num) hg_lip
  have hM_nn : ∀ i j,
      0 ≤ diffusionSemiObsMatrix 1 2 1 (1 / 10) 0 (1 / 10) (1 / 10) 0 i j :=
    diffusionSemiObsMatrix_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hM_conv :
      IsConvergentToZero (diffusionSemiObsMatrix 1 2 1 (1 / 10) 0 (1 / 10) (1 / 10) 0) := by
    rw [isConvergentToZero_fin_two_entry_iff hM_nn]
    norm_num [expPosFactor_zero, expNegFactor_zero]
  refine ⟨f, g, continuous_uncurry_sqrtCapNonlin, hg_cont, abs_sqrtCapNonlin_le, hg_lip,
    not_lipschitz_snd_sqrtCapNonlin, hM_conv, fun β ↦ ?_⟩
  obtain ⟨u, v, hsol, hv0, hv_uniq, -⟩ :=
    exists_localized_and_unique_snd_diffusion_semiObservability_c3 hΩ zero_lt_one two_pos
      zero_lt_one zero_lt_one le_rfl continuous_uncurry_sqrtCapNonlin hg_cont (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) abs_sqrtCapNonlin_le hg_lip hM_conv β
  exact ⟨u, v, hsol, hv0, hv_uniq⟩

/-- Infinite-dimensional reaction-diffusion non-vacuity witness on `L²((0, 1))` for the PDE
observability theorem `exists_diffusion_observability`, using the exact first Dirichlet eigenvalue
`λ₁((0, 1)) = π²` to verify `‖S(1)‖ = exp(-π²) < 2 / (1 / 1 + 1 / 1)`. -/
theorem exists_example_diffusion_observability :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := TauCeti.PDE.isBounded_intervalDomain
    ∃ (f g : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
      (hg_cont : Continuous (Function.uncurry g))
      (hf_lip : ∀ p p' q q' : ℝ,
        |f p q - f p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 20 : ℝ) * |q - q'|)
      (hg_lip : ∀ p p' q q' : ℝ,
        |g p q - g p' q'| ≤ (1 / 20 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'|),
      f 0 0 ≠ 0 ∧
      (∀ p q : ℝ, |f p q - 1 * g p q| ≤ 11 / 10) ∧
      IsConvergentToZero (observabilityMatrix 1 1 1 1 1 (1 / 10) (1 / 20) (1 / 20) (1 / 10)) ∧
      ‖(TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator 1‖ <
        2 / (1 / 1 + 1 / 1) ∧
      ∃ u v : C(Set.Icc (0 : ℝ) 1,
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
        IsMutualControlMildSolution
          (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
          zero_le_one 1 1 1
          (superpositionL2 hΩ f hf_cont (hasPointwiseLinearGrowth_of_lipschitz hf_lip))
          (superpositionL2 hΩ g hg_cont (hasPointwiseLinearGrowth_of_lipschitz hg_lip))
          u v := by
  intro Ω hΩ
  let f : ℝ → ℝ → ℝ := fun p q ↦ (1 / 10 : ℝ) * clampUnit p + (1 / 20 : ℝ) * clampUnit q + 1
  let g : ℝ → ℝ → ℝ := fun p q ↦ (1 / 20 : ℝ) * clampUnit p + (1 / 10 : ℝ) * clampUnit q
  have hf_lip : ∀ p p' q q' : ℝ,
      |f p q - f p' q'| ≤ (1 / 10 : ℝ) * |p - p'| + (1 / 20 : ℝ) * |q - q'| := fun p p' q q' ↦ by
    have hsub : f p q - f p' q' =
        (1 / 10 : ℝ) * (clampUnit p - clampUnit p') +
          (1 / 20 : ℝ) * (clampUnit q - clampUnit q') := by dsimp [f]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le p p') (by norm_num))
      (mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le q q') (by norm_num))
  have hg_lip : ∀ p p' q q' : ℝ,
      |g p q - g p' q'| ≤ (1 / 20 : ℝ) * |p - p'| + (1 / 10 : ℝ) * |q - q'| := fun p p' q q' ↦ by
    have hsub : g p q - g p' q' =
        (1 / 20 : ℝ) * (clampUnit p - clampUnit p') +
          (1 / 10 : ℝ) * (clampUnit q - clampUnit q') := by dsimp [g]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le p p') (by norm_num))
      (mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le q q') (by norm_num))
  have hf_cont : Continuous (Function.uncurry f) :=
    continuous_uncurry_real_of_lipschitz (by norm_num) (by norm_num) hf_lip
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_uncurry_real_of_lipschitz (by norm_num) (by norm_num) hg_lip
  have hfg_bdd : ∀ p q : ℝ, |f p q - 1 * g p q| ≤ 11 / 10 := fun p q ↦ by
    have hdiff : f p q - 1 * g p q =
        (1 / 20 : ℝ) * clampUnit p - (1 / 20 : ℝ) * clampUnit q + 1 := by dsimp [f, g]; ring
    rw [hdiff]
    have h1 := abs_clampUnit_le p
    have h2 := abs_clampUnit_le q
    have htri1 := abs_add_le ((1 / 20 : ℝ) * clampUnit p - (1 / 20 : ℝ) * clampUnit q) 1
    have htri2 := abs_sub ((1 / 20 : ℝ) * clampUnit p) ((1 / 20 : ℝ) * clampUnit q)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)] at htri2
    rw [abs_of_nonneg zero_le_one] at htri1
    linarith
  have hM_nn : ∀ i j,
      0 ≤ observabilityMatrix 1 1 1 1 1 (1 / 10) (1 / 20) (1 / 20) (1 / 10) i j :=
    observabilityMatrix_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM_conv :
      IsConvergentToZero (observabilityMatrix 1 1 1 1 1 (1 / 10) (1 / 20) (1 / 20) (1 / 10)) := by
    rw [isConvergentToZero_fin_two_entry_iff hM_nn]
    norm_num
  have hST_norm :
      ‖(TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator 1‖ <
        2 / (1 / 1 + 1 / 1) := by
    rw [norm_dirichletSemigroupL2_intervalDomain zero_lt_one zero_le_one]
    have hpi_pos : 0 < (π / (1 - (0 : ℝ))) ^ 2 := sq_pos_of_pos (by positivity [Real.pi_pos])
    have hexp_lt : Real.exp ((-1 : ℝ) * (π / (1 - 0)) ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine ⟨f, g, hf_cont, hg_cont, hf_lip, hg_lip, by dsimp [f, clampUnit]; norm_num, hfg_bdd,
    hM_conv, hST_norm, ?_⟩
  exact exists_diffusion_observability hΩ zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hf_cont hg_cont (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf_lip hg_lip hfg_bdd hM_conv hST_norm

end PDENonVacuity

end Papers.arxiv_2409_09805

end

end
