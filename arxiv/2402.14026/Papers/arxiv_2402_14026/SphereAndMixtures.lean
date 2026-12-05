module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Probability Tools for
   Sequential Random Projection", arXiv:2402.14026, https://arxiv.org/abs/2402.14026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BetaSubgaussian
public import PaperLib.Probability.Martingale.MixtureSelfNormalized
public import Papers.arxiv_2402_14026.Defs

import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Beta Sub-Gaussianity, Uniform Sphere Bounds, and Self-Normalized Mixtures

This module formalizes the distributional lemmas, method-of-mixtures supermartingale expectation
bounds, anytime self-normalized concentration inequality, and matrix-vector projection identity
for `arXiv:2402.14026` (*Probability Tools for Sequential Random Projection*, Yingru Li).

## Main declarations

- `Papers.arxiv_2402_14026.beta_mgf_bound`,
  `Papers.arxiv_2402_14026.symmetric_beta_subgaussian`,
  `Papers.arxiv_2402_14026.symmetric_beta_map_centered_subgaussian`: variance and one-sided /
  symmetric sub-Gaussian moment-generating bounds for Beta laws.
- `Papers.arxiv_2402_14026.sphere_inner_product_beta_law`: symmetric Beta distribution of
  one-dimensional unit projections of a uniform random vector on `𝕊^{M - 1}` (`M ≥ 2`).
- `Papers.arxiv_2402_14026.uniform_sphere_unit_norm_and_subgaussian`,
  `Papers.arxiv_2402_14026.uniform_sphere_coe_unit_norm_and_subgaussian`: almost-sure unit norm
  and `√(1 / M)`-sub-Gaussianity for uniform random vectors on `𝕊^{M - 1}`.
- `Papers.arxiv_2402_14026.mixture_fixed_time_expectation_le_one`,
  `Papers.arxiv_2402_14026.mixture_stopped_expectation_le_one`: fixed-time and stopped
  expectation bounds for parameter-integrated nonnegative supermartingales.
- `Papers.arxiv_2402_14026.anytime_self_normalized_bound`,
  `Papers.arxiv_2402_14026.anytime_self_normalized_bound_sqrt`: time-uniform self-normalized
  supermartingale concentration inequality (`t ≥ 1`).
- `Papers.arxiv_2402_14026.projMatrix_mulVec_dataVec_eq`,
  `Papers.arxiv_2402_14026.norm_sq_projMatrix_mulVec_dataVec`,
  `Papers.arxiv_2402_14026.norm_sq_dataVec`,
  `Papers.arxiv_2402_14026.matrix_vector_seq_proj_iff`: equivalence between matrix-vector
  projection norm inequalities and cumulative sequential random projection sums.

## Source correspondence

Corresponds to `arXiv:2402.14026`:
- `sections/tools.tex:35-39` & `appendix/additional.tex:3-20`:
  `beta_mgf_bound`, `symmetric_beta_subgaussian`, `symmetric_beta_map_centered_subgaussian`.
- `appendix/additional.tex:22-48`: `sphere_inner_product_beta_law`.
- `sections/tools.tex:41-49`: `uniform_sphere_unit_norm_and_subgaussian`,
  `uniform_sphere_coe_unit_norm_and_subgaussian`.
- `appendix/mixtures.tex:18-30`:
  `mixture_fixed_time_expectation_le_one`, `mixture_stopped_expectation_le_one`.
- `sections/proofs.tex:95-107` & `appendix/mixtures.tex:32-77`:
  `anytime_self_normalized_bound`, `anytime_self_normalized_bound_sqrt`.
- `sections/tools.tex:79-89`:
  `projMatrix_mulVec_dataVec_eq`, `norm_sq_projMatrix_mulVec_dataVec`, `norm_sq_dataVec`,
  `matrix_vector_seq_proj_iff`.

## Formalization Notes

See `README.md#formalization-notes`:
- `appendix/mixtures.tex:18-30` (`\label{lem:mixture-bounded-expect}`, Part 2): specializes the
  time-varying mixing sequence `(h_t)` to a constant mixing probability measure `h`
  (`mixture_stopped_expectation_le_one`), accompanied by the counterexample
  `time_varying_mixture_stopped_counterexample`.
- `sections/proofs.tex:95-107`: specializes the time-varying
  positive sequence `(L_t)_{t ≥ 1}` to a constant `L > 0` (`anytime_self_normalized_bound`,
  `anytime_self_normalized_bound_sqrt`), accompanied by the counterexample
  `time_varying_L_anytime_bound_counterexample`.
-/

public section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14026

/-! ### 1. Beta Moment-Generating Bounds and Uniform Sphere Sub-Gaussianity -/

section BetaAndSphere

/-- **MGF of Beta distribution**: for `0 < β ≤ α` and a random variable
`X ~ Beta(α, β)`, the variance is `α * β / ((α + β) ^ 2 * (α + β + 1))` and the centered
moment-generating function satisfies `E[exp(λ (X - E[X]))] ≤ exp(λ ^ 2 * Var(X) / 2)` for all
`λ ≥ 0`. -/
theorem beta_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    (hX : HasLaw X (betaMeasure α β) P) :
    variance X P = α * β / ((α + β) ^ 2 * (α + β + 1)) ∧
      ∀ lam : ℝ, 0 ≤ lam →
        ∫ ω, Real.exp (lam * (X ω - ∫ ω', X ω' ∂P)) ∂P ≤
          Real.exp (lam ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) / 2) := by
  have hα : 0 < α := hβ.trans_le hβα
  have hvar : variance X P = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
    rw [hX.variance_eq, variance_id_betaMeasure hα hβ]
  refine ⟨hvar, fun lam hlam ↦ ?_⟩
  have hmean : ∫ ω', X ω' ∂P = α / (α + β) := by
    rw [hX.integral_eq]
    exact integral_id_betaMeasure hα hβ
  have hmgf := hX.mgf_sub_mean_betaMeasure_le_of_le_of_nonneg hβ hβα hlam
  rw [mgf, variance_id_betaMeasure hα hβ] at hmgf
  rw [hmean]
  convert hmgf using 2
  ring

/-- **Symmetric Beta sub-Gaussianity**: for `0 < a` and `X ~ Beta(a, a)`, the centered variable
`X - 1 / 2` is `√(1 / (4 * (2 * a + 1)))`-sub-Gaussian. -/
theorem symmetric_beta_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX : HasLaw X (betaMeasure a a) P) :
    IsSubgaussianScalar (fun ω ↦ X ω - 1 / 2) (Real.sqrt (1 / (4 * (2 * a + 1)))) P := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hsub := hX.hasSubgaussianMGF_sub_half_betaMeasure_self ha
  have hsq : (⟨Real.sqrt (1 / (4 * (2 * a + 1))) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      ⟨1 / (4 * (2 * a + 1)), by positivity⟩ :=
    NNReal.coe_injective (Real.sq_sqrt (by positivity))
  rwa [hsq]

/-- **Rescaled symmetric Beta sub-Gaussianity on `[-1, 1]`**: for `0 < a` and
`Z ~ 2 * Beta(a, a) - 1`, `Z` is `√(1 / (2 * a + 1))`-sub-Gaussian. -/
theorem symmetric_beta_map_centered_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hZ : HasLaw Z ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) P) :
    IsSubgaussianScalar Z (Real.sqrt (1 / (2 * a + 1))) P := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hsub := hZ.hasSubgaussianMGF_map_centered_betaMeasure ha
  have hsq : (⟨Real.sqrt (1 / (2 * a + 1)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      ⟨1 / (2 * a + 1), by positivity⟩ :=
    NNReal.coe_injective (Real.sq_sqrt (by positivity))
  rwa [hsq]

/-- **Inner product law on the unit sphere**: for `2 ≤ M`, any fixed unit
vector `u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1`, and a uniform random unit vector `v` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1`, the inner product `⟪u, v⟫` has law
`2 * Beta((M - 1) / 2, (M - 1) / 2) - 1`. -/
theorem sphere_inner_product_beta_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 2 ≤ M) {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1}
    (hv : HasLaw v (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))) P)
    {u : EuclideanSpace ℝ (Fin M)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1) :
    HasLaw (fun ω ↦ inner ℝ u (v ω : EuclideanSpace ℝ (Fin M)))
      ((betaMeasure (((M : ℝ) - 1) / 2) (((M : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)) P := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hM
  have hinner := hv.inner_uniformSphereMeasure hd u
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  simpa [finrank_euclideanSpace, Fintype.card_fin, hu1] using hinner

/-- **Uniform sphere unit-norm and sub-Gaussianity (`\label{ex:sphere}`, ambient law form)**: an
ambient random vector `z : Ω → EuclideanSpace ℝ (Fin M)` distributed as the pushforward of
`uniformSphereMeasure (EuclideanSpace ℝ (Fin M))` is almost surely unit-norm and
`√(1 / M)`-sub-Gaussian. -/
theorem uniform_sphere_unit_norm_and_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {z : Ω → EuclideanSpace ℝ (Fin M)}
    (hz : HasLaw z
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 → EuclideanSpace ℝ (Fin M))) P) :
    IsAlmostSureUnitNorm z P ∧ IsSubgaussianVector z (Real.sqrt (1 / (M : ℝ))) P := by
  refine ⟨?_, Real.sqrt_nonneg _, fun v hv ↦ ?_⟩
  · have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin M) | ‖y‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [isAlmostSureUnitNorm_def, ← ae_map_iff hz.aemeasurable hmeas, hz.map_eq,
      ae_map_iff measurable_subtype_coe.aemeasurable hmeas]
    exact ae_of_all _ fun x ↦ mem_sphere_zero_iff_norm.mp x.2
  · refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hvec := hz.isSubgaussianVec_map_coe_uniformSphereMeasure
    have hmgf := hvec.hasSubgaussianMGF_inner_of_norm_le_one (mem_sphere_zero_iff_norm.mp hv).le
    have hsq : (⟨Real.sqrt (1 / (M : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
        ⟨1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) : ℝ), by positivity⟩ :=
      NNReal.coe_injective (by
        change Real.sqrt (1 / (M : ℝ)) ^ 2 =
          1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) : ℝ)
        rw [Real.sq_sqrt (by positivity), finrank_euclideanSpace, Fintype.card_fin])
    rwa [hsq]

/-- **Uniform sphere unit-norm and sub-Gaussianity (`\label{ex:sphere}`, sphere-valued form)**: for
a sphere-valued uniform random vector `u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1`,
its ambient embedding `fun ω ↦ (u ω : EuclideanSpace ℝ (Fin M))` is almost surely unit-norm and
`√(1 / M)`-sub-Gaussian. -/
theorem uniform_sphere_coe_unit_norm_and_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1}
    (hu : HasLaw u (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))) P) :
    IsAlmostSureUnitNorm (fun ω ↦ (u ω : EuclideanSpace ℝ (Fin M))) P ∧
      IsSubgaussianVector (fun ω ↦ (u ω : EuclideanSpace ℝ (Fin M)))
        (Real.sqrt (1 / (M : ℝ))) P := by
  refine ⟨ae_of_all _ fun ω ↦ mem_sphere_zero_iff_norm.mp (u ω).2,
    Real.sqrt_nonneg _, fun v hv ↦ ⟨Real.sqrt_nonneg _, ?_⟩⟩
  have hvec := hu.isSubgaussianVec_uniformSphereMeasure_fin
  have hmgf := hvec.hasSubgaussianMGF_inner_of_norm_le_one (mem_sphere_zero_iff_norm.mp hv).le
  have hsq : (⟨Real.sqrt (1 / (M : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      ⟨1 / (M : ℝ), by positivity⟩ :=
    NNReal.coe_injective (Real.sq_sqrt (by positivity))
  rwa [hsq]

end BetaAndSphere

/-! ### 2. Method of Mixtures and Self-Normalized Concentration -/

section MixturesAndSelfNormalized

/-- **Fixed-time mixture expectation bound (`\label{lem:mixture-bounded-expect}`, part 1)**: for
any sequence of mixing probability measures `(h_t)` and any `t ≥ 1`, if `(M_t(θ), ℱ_t)_{t ≥ 1}` is
a nonnegative supermartingale with `E[M_1(θ)] ≤ 1` for `h_t`-a.e. `θ`, then
`M̄_t = ∫ θ, M_t(θ) dh_t(θ)` is `P`-integrable with `E[M̄_t] ≤ 1`. -/
theorem mixture_fixed_time_expectation_le_one {Ω Θ : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Θ] {P : Measure Ω} {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration P ℱ]
    (h : ℕ → Measure Θ) [∀ n, IsProbabilityMeasure (h n)] {M : ℕ → Ω → Θ → ℝ}
    {t : ℕ} (ht : 1 ≤ t)
    (hmeas : AEStronglyMeasurable (Function.uncurry (M t)) (P.prod (h t)))
    (hnn : ∀ ω θ, 0 ≤ M t ω θ)
    (hsm : ∀ᵐ θ ∂h t, Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hinit : ∀ᵐ θ ∂h t, ∫ ω, M 1 ω θ ∂P ≤ 1) :
    Integrable (MeasureTheory.mixtureProcess M (h t) t) P ∧
      ∫ ω, MeasureTheory.mixtureProcess M (h t) t ω ∂P ≤ 1 :=
  MeasureTheory.integral_mixtureProcess_le_one_of_supermartingale_shift_one
    h ht hmeas hnn hsm hinit

/-- **Stopped mixture expectation bound (`\label{lem:mixture-bounded-expect}`, part 2)**: for a
fixed mixing probability measure `h` and any `ℱ`-stopping time `τ ≥ 1`, both the stopped slice
`M_τ(θ) 1_{τ < ∞}` and the stopped mixture `M̄_τ 1_{τ < ∞}` have expectation at most `1`. -/
theorem mixture_stopped_expectation_le_one {Ω Θ : Type*} {m₀ : MeasurableSpace Ω}
    [mΘ : MeasurableSpace Θ] {P : Measure Ω} {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration P ℱ]
    {h : Measure Θ} [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ}
    (hmeas : ∀ k, Measurable[(ℱ (k + 1)).prod mΘ] (Function.uncurry (M (k + 1))))
    (hnn : ∀ k ω θ, 0 ≤ M (k + 1) ω θ)
    (hsm : ∀ θ, Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hinit : ∀ θ, ∫ ω, M 1 ω θ ∂P ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hle : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) :
    (∀ θ, ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω' ↦ M n ω' θ) τ) ω ∂P ≤ 1) ∧
      ∫ ω, {ω | τ ω ≠ ⊤}.indicator
        (stoppedValue (MeasureTheory.mixtureProcess M h) τ) ω ∂P ≤ 1 := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · exact MeasureTheory.integral_stoppedValue_slice_indicator_le_one_of_one_le
      (hsm θ) (fun k ↦ ae_of_all _ fun ω ↦ hnn k ω θ) (hinit θ) hτ hle
  · exact MeasureTheory.integral_stoppedValue_mixtureProcess_indicator_le_one_of_one_le
      hmeas hnn (ae_of_all _ hsm) (ae_of_all _ hinit) hτ hle

/-- **Anytime self-normalized concentration bound**: if
`exp(λ A_t - (λ^2 / 2) B_t^2)` is a supermartingale on `{t ≥ 1}` with initial expectation at most
`1` for every `λ ∈ ℝ`, then for any `δ > 0` and `L > 0`,
`P(∀ t ≥ 1, |A_t| ≤ selfNormBoundary δ L B_t) ≥ 1 - δ`. -/
theorem anytime_self_normalized_bound {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : IsAdaptedFrom ℱ 1 A) (hB : IsAdaptedFrom ℱ 1 B)
    (hsm : ∀ lam : ℝ, Supermartingale
      (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2)) (ℱ.shift 1) P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    1 - δ ≤ P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ L (B t ω)} :=
  ProbabilityTheory.one_sub_le_measureReal_forall_one_le_abs_le_selfNormBoundary
    (fun k ↦ hA (k + 1) (Nat.le_add_left 1 k))
    (fun k ↦ hB (k + 1) (Nat.le_add_left 1 k))
    hsm hinit hδ hL

/-- Explicit square-root-logarithm form of `anytime_self_normalized_bound`. -/
theorem anytime_self_normalized_bound_sqrt {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : IsAdaptedFrom ℱ 1 A) (hB : IsAdaptedFrom ℱ 1 B)
    (hsm : ∀ lam : ℝ, Supermartingale
      (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2)) (ℱ.shift 1) P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    1 - δ ≤ P.real {ω | ∀ t ≥ 1, |A t ω| ≤
      Real.sqrt (2 * ((B t ω) ^ 2 + L) *
        Real.log ((1 / δ) * Real.sqrt ((B t ω) ^ 2 + L) / Real.sqrt L))} := by
  simp_rw [← selfNormBoundary_def]
  exact anytime_self_normalized_bound hA hB hsm hinit hδ hL

/-- **Counterexample to time-varying mixing measures at stopping times
(`README.md#formalization-notes` §1,
`appendix/mixtures.tex:18-30`)**: exhibits a two-point probability space, a unit-mean nonnegative
martingale family `(M_n(θ))`, a time-varying sequence of probability measures `(h_n)`, and a
bounded stopping time `1 ≤ τ ≤ 2` such that `E[M̄_τ] = 2 > 1`. -/
theorem time_varying_mixture_stopped_counterexample :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → Bool → ℝ) (h : ℕ → Measure Bool) (τ : Bool → WithTop ℕ),
      IsProbabilityMeasure P ∧
      (∀ n, IsProbabilityMeasure (h n)) ∧
      ℱ 0 = ⊥ ∧
      (∀ n ω θ, 0 ≤ M n ω θ) ∧
      (∀ θ, Martingale (fun n ω ↦ M n ω θ) ℱ P) ∧
      (∀ n θ, ∫ ω, M n ω θ ∂P = 1) ∧
      IsStoppingTime ℱ τ ∧
      (∀ ω, (1 : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ 2) ∧
      ∫ ω, stoppedValue (fun n ω' ↦ MeasureTheory.mixtureProcess M (h n) n ω') τ ω ∂P = 2 :=
  MeasureTheory.exists_time_varying_mixture_stoppedValue_gt_one

/-- **Counterexample to time-varying `(L_t)_{t ≥ 1}` in the anytime self-normalized bound
(`README.md#formalization-notes` §2, `sections/proofs.tex:95-107`)**: for `L_t = t` on a standard
Gaussian random walk
`A_t = ∑_{i=1}^t Z_i`, `B_t = √t`, the time-uniform boundary holds with probability `0 < 1 - δ`
for every `δ ∈ (0, 1)`. -/
theorem time_varying_L_anytime_bound_counterexample :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (A B : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, StronglyMeasurable[ℱ n] (A n)) ∧
      (∀ n, StronglyMeasurable[ℱ n] (B n)) ∧
      (∀ lam : ℝ, Martingale
        (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2))
        (ℱ.shift 1) P) ∧
      (∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P = 1) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ (t : ℝ) (B t ω)} = 0 ∧
        P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ (t : ℝ) (B t ω)} < 1 - δ :=
  ProbabilityTheory.exists_time_varying_L_violates_anytime_selfNorm

end MixturesAndSelfNormalized

/-! ### 3. Matrix-Vector Sequential Projection Identity -/

section MatrixVectorProjection

/-- The Euclidean-embedded matrix-vector product `Π_t x_t` equals `∑_{i=0}^t x_i z_i`. -/
theorem projMatrix_mulVec_dataVec_eq {M : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (x : ℕ → ℝ) (t : ℕ) :
    WithLp.toLp 2 (projMatrix z t *ᵥ WithLp.ofLp (dataVec x t)) =
      projSum (fun i _ ↦ x i) (fun i _ ↦ z i) t () := by
  ext m
  change (projMatrix z t *ᵥ WithLp.ofLp (dataVec x t)) m =
    (WithLp.ofLp (projSum (fun i _ ↦ x i) (fun i _ ↦ z i) t ())) m
  simp only [Matrix.mulVec, dotProduct, projMatrix_apply, dataVec_apply,
    projSum_def, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ x i * z i m) (t + 1)]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Squared Euclidean norm of `Π_t x_t` equals `‖∑_{i=0}^t x_i z_i‖ ^ 2`. -/
theorem norm_sq_projMatrix_mulVec_dataVec {M : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (x : ℕ → ℝ) (t : ℕ) :
    ‖WithLp.toLp 2 (projMatrix z t *ᵥ WithLp.ofLp (dataVec x t))‖ ^ 2 =
      ‖projSum (fun i _ ↦ x i) (fun i _ ↦ z i) t ()‖ ^ 2 := by
  rw [projMatrix_mulVec_dataVec_eq]

/-- Squared Euclidean norm of `x_t = (x_0, ..., x_t)^⊤` equals `S_t = ∑_{i=0}^t x_i ^ 2`. -/
theorem norm_sq_dataVec (x : ℕ → ℝ) (t : ℕ) :
    ‖dataVec x t‖ ^ 2 = sqSum (fun i _ ↦ x i) t () := by
  rw [EuclideanSpace.norm_sq_eq, sqSum_def, ← Fin.sum_univ_eq_sum_range (fun i ↦ (x i) ^ 2) (t + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dataVec_apply, Real.norm_eq_abs, sq_abs]

/-- **Matrix-vector sequential random projection equivalence**:
`(1 - ε) ‖x_t‖_2^2 ≤ ‖Π_t x_t‖_2^2 ≤ (1 + ε) ‖x_t‖_2^2` is equivalent to
`(1 - ε) ∑_{i=0}^t x_i^2 ≤ ‖∑_{i=0}^t x_i z_i‖_2^2 ≤ (1 + ε) ∑_{i=0}^t x_i^2`. -/
theorem matrix_vector_seq_proj_iff {M : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (x : ℕ → ℝ) (ε : ℝ) (t : ℕ) :
    ((1 - ε) * ‖dataVec x t‖ ^ 2 ≤
        ‖WithLp.toLp 2 (projMatrix z t *ᵥ WithLp.ofLp (dataVec x t))‖ ^ 2 ∧
      ‖WithLp.toLp 2 (projMatrix z t *ᵥ WithLp.ofLp (dataVec x t))‖ ^ 2 ≤
        (1 + ε) * ‖dataVec x t‖ ^ 2) ↔
    ((1 - ε) * sqSum (fun i _ ↦ x i) t () ≤
        ‖projSum (fun i _ ↦ x i) (fun i _ ↦ z i) t ()‖ ^ 2 ∧
      ‖projSum (fun i _ ↦ x i) (fun i _ ↦ z i) t ()‖ ^ 2 ≤
        (1 + ε) * sqSum (fun i _ ↦ x i) t ()) := by
  rw [norm_sq_projMatrix_mulVec_dataVec, norm_sq_dataVec]

end MatrixVectorProjection

end Papers.arxiv_2402_14026
