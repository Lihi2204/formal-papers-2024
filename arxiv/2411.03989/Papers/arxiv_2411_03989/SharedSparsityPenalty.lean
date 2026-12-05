module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Continuous Shared-Sparsity Regularization and Analytic Smoothing Bounds

Formalization of the continuous shared-sparsity regularizer, weighted probability densities,
Monte Carlo sample penalty, and continuous full-space Lagrangian from Sections 1 and 2.1 of
Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain optimization
problems with shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged revision), proved
under standard Lean axioms.

## Main declarations

- **Shared-sparsity penalties, weighted densities, and continuous Lagrangian**:
  `sharedSparsityPenalty`, `weightedDensityMeasure`, `isProbabilityMeasure_weightedDensityMeasure`,
  `integral_weightedDensityMeasure`, `monteCarloPenalty`,
  `sharedSparsityPenalty_uniformOn_eq_monteCarloPenalty`,
  `monteCarloPenalty_eq_sharedSparsityPenalty_of_memLp`, `contLagrangian`, and
  `contLagrangian_eq_sub_inner`.
- **Analytic properties on finite spatial measure spaces**: `integrable_sqrt_slice_sq`,
  `convexOn_sharedSparsityPenalty`, `abs_sharedSparsityPenalty_sub_le`,
  `lipschitzWith_sharedSparsityPenalty`, `continuous_sharedSparsityPenalty`,
  `sharedSparsityPenalty_zero_le`, `sharedSparsityPenalty_sub_zero_le`, and
  `sharedSparsityPenalty_zero_eps_eq_zero_iff`.
- **Sharpness of bounded spatial domain**: `exists_memLp_not_integrable_sqrt_slice_sq_real`
  exhibiting `u ∈ L²(ℝ × Unit)` whose stochastic `L²`-slice norm fails to be `volume`-integrable.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 253–260 (`\eqref{eq:R0}`), 298–303 (`\eqref{eq:Reps}`), 345–349 (`\eqref{eq:lagr-cont}`),
  370–372 (`\eqref{eq:RepsN}`): `sharedSparsityPenalty`, `weightedDensityMeasure`,
  `monteCarloPenalty`, `contLagrangian`, `sharedSparsityPenalty_zero_eps_eq_zero_iff`.
- `sparsity2.tex` lines 298–303, 579–587: `integrable_sqrt_slice_sq`,
  `convexOn_sharedSparsityPenalty`, `abs_sharedSparsityPenalty_sub_le`,
  `lipschitzWith_sharedSparsityPenalty`, `continuous_sharedSparsityPenalty`,
  `sharedSparsityPenalty_zero_le`, `sharedSparsityPenalty_sub_zero_le`,
  `exists_memLp_not_integrable_sqrt_slice_sq_real`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03989

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Shared-Sparsity Penalty, Density Measures, Monte Carlo, and Continuous Lagrangian -/

section PenaltiesAndLagrangian

/-- The `ε`-smoothed shared-sparsity penalty
`β * ∫ x, √(∫ ξ, u(x, ξ)^2 ∂μ_ξ + ε^2) ∂μ_x` on `Lp ℝ 2 (μ_x.prod μ_ξ)`.
Setting `ε = 0` recovers the unsmoothed `L¹(D; L²(Ξ))` shared-sparsity penalty. -/
def sharedSparsityPenalty {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) (β ε : ℝ) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) : ℝ :=
  β * ∫ x, Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x

lemma sharedSparsityPenalty_def {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) (β ε : ℝ) :
    sharedSparsityPenalty μ_x μ_ξ β ε =
      fun u ↦ β * ∫ x, Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x := by rfl

@[simp, grind =]
lemma sharedSparsityPenalty_apply {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) (β ε : ℝ) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    sharedSparsityPenalty μ_x μ_ξ β ε u =
      β * ∫ x, Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x := by rfl

/-- At `ε = 0`, `sharedSparsityPenalty` reduces to the unsmoothed `L¹(D; L²(Ξ))` penalty. -/
theorem sharedSparsityPenalty_zero_eps {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) (β : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    sharedSparsityPenalty μ_x μ_ξ β 0 u =
      β * ∫ x, Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) ∂μ_x := by
  simp [sharedSparsityPenalty_apply]

/-- `sharedSparsityPenalty` is invariant under replacing `ε` by `-ε`. -/
theorem sharedSparsityPenalty_neg_eps {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) (β ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    sharedSparsityPenalty μ_x μ_ξ β (-ε) u = sharedSparsityPenalty μ_x μ_ξ β ε u := by
  simp [sharedSparsityPenalty_apply]

/-- For `0 ≤ β`, `sharedSparsityPenalty` is nonnegative everywhere. -/
theorem sharedSparsityPenalty_nonneg {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    0 ≤ sharedSparsityPenalty μ_x μ_ξ β ε u := by
  rw [sharedSparsityPenalty_apply]
  exact mul_nonneg hβ (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)

/-- The measure `μ₀.withDensity (fun ξ ↦ ENNReal.ofReal (ρ ξ))` induced by a probability
density function `ρ` with respect to a reference measure `μ₀`. -/
def weightedDensityMeasure {Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (ρ : Ω_ξ → ℝ) (μ₀ : Measure Ω_ξ) : Measure Ω_ξ :=
  μ₀.withDensity fun ξ ↦ ENNReal.ofReal (ρ ξ)

lemma weightedDensityMeasure_def {Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (ρ : Ω_ξ → ℝ) (μ₀ : Measure Ω_ξ) :
    weightedDensityMeasure ρ μ₀ = μ₀.withDensity fun ξ ↦ ENNReal.ofReal (ρ ξ) := by rfl

@[simp, grind =]
lemma weightedDensityMeasure_apply {Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (ρ : Ω_ξ → ℝ) (μ₀ : Measure Ω_ξ) {s : Set Ω_ξ} (hs : MeasurableSet s) :
    weightedDensityMeasure ρ μ₀ s = ∫⁻ ξ in s, ENNReal.ofReal (ρ ξ) ∂μ₀ := by
  rw [weightedDensityMeasure_def, withDensity_apply _ hs]

/-- If `∫⁻ ξ, ENNReal.ofReal (ρ ξ) ∂μ₀ = 1`, then `weightedDensityMeasure ρ μ₀` is a probability
measure. -/
theorem isProbabilityMeasure_weightedDensityMeasure_of_lintegral {Ω_ξ : Type*}
    [MeasurableSpace Ω_ξ] (ρ : Ω_ξ → ℝ) (μ₀ : Measure Ω_ξ)
    (h1 : ∫⁻ ξ, ENNReal.ofReal (ρ ξ) ∂μ₀ = 1) :
    IsProbabilityMeasure (weightedDensityMeasure ρ μ₀) :=
  ⟨by rw [weightedDensityMeasure_apply _ _ MeasurableSet.univ, setLIntegral_univ, h1]⟩

/-- If `ρ` is `μ₀`-a.e. nonnegative, integrable, and integrates to `1`, then
`weightedDensityMeasure ρ μ₀` is a probability measure. -/
theorem isProbabilityMeasure_weightedDensityMeasure {Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    {ρ : Ω_ξ → ℝ} {μ₀ : Measure Ω_ξ} (hρ_nonneg : 0 ≤ᵐ[μ₀] ρ) (hρ_int : Integrable ρ μ₀)
    (hρ_one : ∫ ξ, ρ ξ ∂μ₀ = 1) :
    IsProbabilityMeasure (weightedDensityMeasure ρ μ₀) := by
  refine isProbabilityMeasure_weightedDensityMeasure_of_lintegral ρ μ₀ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hρ_int hρ_nonneg, hρ_one, ENNReal.ofReal_one]

/-- Integration against `weightedDensityMeasure ρ μ₀` weights the integrand by `ρ` when `ρ` is
`μ₀`-a.e. measurable and `μ₀`-a.e. nonnegative. -/
theorem integral_weightedDensityMeasure {Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    {ρ : Ω_ξ → ℝ} {μ₀ : Measure Ω_ξ} (hρ_meas : AEMeasurable ρ μ₀) (hρ_nonneg : 0 ≤ᵐ[μ₀] ρ)
    (g : Ω_ξ → ℝ) :
    ∫ ξ, g ξ ∂weightedDensityMeasure ρ μ₀ = ∫ ξ, ρ ξ * g ξ ∂μ₀ := by
  have hden : (fun ξ ↦ ENNReal.ofReal (ρ ξ)) = fun ξ ↦ ((Real.toNNReal (ρ ξ) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  rw [weightedDensityMeasure_def, hden,
    integral_withDensity_eq_integral_smul₀ hρ_meas.real_toNNReal]
  refine integral_congr_ae ?_
  filter_upwards [hρ_nonneg] with ξ hξ
  rw [NNReal.smul_def, Real.coe_toNNReal (ρ ξ) hξ, smul_eq_mul]

/-- The `N`-sample Monte Carlo shared-sparsity penalty
`β * ∫ x, √((1 / N) * ∑ j, u x j ^ 2 + ε ^ 2) ∂μ_x`. -/
def monteCarloPenalty {Ω_x : Type*} [MeasurableSpace Ω_x]
    (μ_x : Measure Ω_x) {N : ℕ} (β ε : ℝ) (u : Ω_x → Fin N → ℝ) : ℝ :=
  β * ∫ x, Real.sqrt ((N : ℝ)⁻¹ * (∑ j : Fin N, (u x j) ^ 2) + ε ^ 2) ∂μ_x

lemma monteCarloPenalty_def {Ω_x : Type*} [MeasurableSpace Ω_x]
    (μ_x : Measure Ω_x) {N : ℕ} (β ε : ℝ) :
    monteCarloPenalty μ_x (N := N) β ε =
      fun u ↦ β * ∫ x, Real.sqrt ((N : ℝ)⁻¹ * (∑ j : Fin N, (u x j) ^ 2) + ε ^ 2) ∂μ_x := by rfl

@[simp, grind =]
lemma monteCarloPenalty_apply {Ω_x : Type*} [MeasurableSpace Ω_x]
    (μ_x : Measure Ω_x) {N : ℕ} (β ε : ℝ) (u : Ω_x → Fin N → ℝ) :
    monteCarloPenalty μ_x β ε u =
      β * ∫ x, Real.sqrt ((N : ℝ)⁻¹ * (∑ j : Fin N, (u x j) ^ 2) + ε ^ 2) ∂μ_x := by rfl

/-- The uniform probability measure on `Fin N` coincides with `(N : ℝ≥0∞)⁻¹ • Measure.count`. -/
theorem uniformOn_fin_eq_inv_smul_count (N : ℕ) :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin N)) =
      (N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N)) := by
  ext s _
  rw [ProbabilityTheory.uniformOn_univ, smul_apply, smul_eq_mul,
    Fintype.card_fin, div_eq_mul_inv, mul_comm]

/-- Any `u : Lp ℝ 2 (μ_x.prod (uniformOn Set.univ))` evaluates `sharedSparsityPenalty` as the
Monte Carlo average `monteCarloPenalty` over its `N` coordinate slices. -/
theorem sharedSparsityPenalty_uniformOn_eq_monteCarloPenalty {Ω_x : Type*} [MeasurableSpace Ω_x]
    (μ_x : Measure Ω_x) {N : ℕ} (β ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))))) :
    sharedSparsityPenalty μ_x (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))) β ε u =
      monteCarloPenalty μ_x β ε (fun x j ↦ u (x, j)) := by
  simp only [sharedSparsityPenalty_apply, monteCarloPenalty_apply,
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]

/-- Any family of `N` spatial `L²(μ_x)` sample slices embeds into `Lp ℝ 2 (μ_x.prod μ_unif)`
so that `monteCarloPenalty` equals `sharedSparsityPenalty` against the uniform sample law. -/
theorem monteCarloPenalty_eq_sharedSparsityPenalty_of_memLp {Ω_x : Type*} [MeasurableSpace Ω_x]
    (μ_x : Measure Ω_x) {N : ℕ} (β ε : ℝ) (u : Ω_x → Fin N → ℝ)
    (hu : ∀ j : Fin N, MemLp (fun x ↦ u x j) 2 μ_x) :
    ∃ u_lp : Lp ℝ 2 (μ_x.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N)))),
      monteCarloPenalty μ_x β ε u =
        sharedSparsityPenalty μ_x (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N)))
          β ε u_lp := by
  let μ_unif : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  let term : Fin N → Ω_x × Fin N → ℝ := fun j p ↦ if p.2 = j then u p.1 j else 0
  have hterm : ∀ j : Fin N, MemLp (term j) 2 (μ_x.prod μ_unif) := by
    intro j
    have hcomp : MemLp (fun p : Ω_x × Fin N ↦ u p.1 j) 2 (μ_x.prod μ_unif) :=
      (hu j).comp_fst μ_unif
    have hm : AEStronglyMeasurable (term j) (μ_x.prod μ_unif) := by
      have hind : Measurable (fun p : Ω_x × Fin N ↦ if p.2 = j then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_eq.preimage measurable_snd) measurable_const measurable_const
      refine (hind.aestronglyMeasurable.mul hcomp.aestronglyMeasurable).congr ?_
      filter_upwards with p
      by_cases hp : p.2 = j <;> simp [term, hp]
    refine hcomp.of_le_mul (c := 1) hm (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.2 = j <;> simp [term, hp]
  have hsum_s : ∀ s : Finset (Fin N),
      MemLp (fun p : Ω_x × Fin N ↦ ∑ j ∈ s, term j p) 2 (μ_x.prod μ_unif) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hcons : (fun p : Ω_x × Fin N ↦ ∑ j ∈ Finset.cons a s ha, term j p) =
          term a + fun p ↦ ∑ j ∈ s, term j p := by
        ext p; simp [ha]
      rw [hcons]
      exact (hterm a).add ih
  have hsum_mem : MemLp (fun p : Ω_x × Fin N ↦ ∑ j : Fin N, term j p) 2 (μ_x.prod μ_unif) :=
    hsum_s Finset.univ
  have h_eq_sum : (fun p : Ω_x × Fin N ↦ u p.1 p.2) = fun p ↦ ∑ j : Fin N, term j p := by
    ext p; simp [term]
  have hmem : MemLp (fun p : Ω_x × Fin N ↦ u p.1 p.2) 2 (μ_x.prod μ_unif) := by
    rwa [h_eq_sum]
  refine ⟨hmem.toLp (fun p : Ω_x × Fin N ↦ u p.1 p.2), ?_⟩
  rw [sharedSparsityPenalty_uniformOn_eq_monteCarloPenalty, monteCarloPenalty_apply,
    monteCarloPenalty_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hmem.coeFn_toLp] with x hx
  congr 2
  have hsum_ae : ∑ j : Fin N, (hmem.toLp (fun p : Ω_x × Fin N ↦ u p.1 p.2) (x, j)) ^ 2 =
      ∑ j : Fin N, (u x j) ^ 2 := by
    by_cases hN : N = 0
    · subst hN; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_pos : μ_unif {j} ≠ 0 := by
        dsimp only [μ_unif]
        rw [uniformOn_fin_eq_inv_smul_count, smul_apply, smul_eq_mul,
          Measure.count_singleton, mul_one, Ne, ENNReal.inv_eq_zero]
        exact ENNReal.natCast_ne_top N
      have hpx : hmem.toLp (fun p : Ω_x × Fin N ↦ u p.1 p.2) (x, j) = u x j := by
        by_contra hne
        have hsub : ({j} : Set (Fin N)) ⊆ {k | ¬ hmem.toLp (fun p ↦ u p.1 p.2) (x, k) = u x k} :=
          fun k hk ↦ by rcases hk with rfl; exact hne
        exact hj_pos (measure_mono_null hsub hx)
      rw [hpx]
  rw [hsum_ae]

/-- The continuous full-space Lagrangian
`∫ ξ, J y ξ ∂μ_ξ + ∫ ξ, S u ξ ∂μ_ξ + sharedSparsityPenalty μ_x μ_ξ β ε u -
  ∫ x, ∫ ξ, λ(x,ξ) * c(y,u)(x,ξ) ∂μ_ξ ∂μ_x` on `Lp ℝ 2 (μ_x.prod μ_ξ)`. -/
def contLagrangian {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    (J S : Lp ℝ 2 (μ_x.prod μ_ξ) → Ω_ξ → ℝ)
    (c : Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ))
    (β ε : ℝ) (y u lam : Lp ℝ 2 (μ_x.prod μ_ξ)) : ℝ :=
  (∫ ξ, J y ξ ∂μ_ξ) + (∫ ξ, S u ξ ∂μ_ξ) + sharedSparsityPenalty μ_x μ_ξ β ε u -
    ∫ x, ∫ ξ, lam (x, ξ) * (c y u) (x, ξ) ∂μ_ξ ∂μ_x

lemma contLagrangian_def {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    (J S : Lp ℝ 2 (μ_x.prod μ_ξ) → Ω_ξ → ℝ)
    (c : Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ))
    (β ε : ℝ) :
    contLagrangian μ_x μ_ξ J S c β ε = fun y u lam ↦
      (∫ ξ, J y ξ ∂μ_ξ) + (∫ ξ, S u ξ ∂μ_ξ) + sharedSparsityPenalty μ_x μ_ξ β ε u -
        ∫ x, ∫ ξ, lam (x, ξ) * (c y u) (x, ξ) ∂μ_ξ ∂μ_x := by rfl

@[simp, grind =]
lemma contLagrangian_apply {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    (J S : Lp ℝ 2 (μ_x.prod μ_ξ) → Ω_ξ → ℝ)
    (c : Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ))
    (β ε : ℝ) (y u lam : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    contLagrangian μ_x μ_ξ J S c β ε y u lam =
      (∫ ξ, J y ξ ∂μ_ξ) + (∫ ξ, S u ξ ∂μ_ξ) + sharedSparsityPenalty μ_x μ_ξ β ε u -
        ∫ x, ∫ ξ, lam (x, ξ) * (c y u) (x, ξ) ∂μ_ξ ∂μ_x := by rfl

/-- Over `SFinite` factor measures, the residual pairing in `contLagrangian` equals the `L²`
inner product `⟪lam, c y u⟫_ℝ`. -/
theorem contLagrangian_eq_sub_inner {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) [SFinite μ_x] [SFinite μ_ξ]
    (J S : Lp ℝ 2 (μ_x.prod μ_ξ) → Ω_ξ → ℝ)
    (c : Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ))
    (β ε : ℝ) (y u lam : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    contLagrangian μ_x μ_ξ J S c β ε y u lam =
      (∫ ξ, J y ξ ∂μ_ξ) + (∫ ξ, S u ξ ∂μ_ξ) + sharedSparsityPenalty μ_x μ_ξ β ε u -
        ⟪lam, c y u⟫_ℝ := by
  rw [contLagrangian_apply, L2.inner_def]
  have hint : Integrable (fun z : Ω_x × Ω_ξ ↦ lam z * (c y u) z) (μ_x.prod μ_ξ) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) lam (c y u)
  rw [← integral_prod _ hint]
  simp [mul_comm]

end PenaltiesAndLagrangian

/-! ### 2. Integrability, Minkowski Convexity, Lipschitz Continuity, and Smoothing Error -/

section AnalyticProperties

private lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set F := ∫ x, (f x) ^ 2 ∂μ
  set G := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hF : 0 ≤ F := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * F - 2 * t * C + G := by
    intro t
    have hnonneg : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x - g x) ^ 2) =
        fun x ↦ t ^ 2 * (f x) ^ 2 + (-(2 * t) * (f x * g x)) + (g x) ^ 2 := by
      ext x; ring
    rw [hexp, integral_add ((hf2.const_mul (t ^ 2)).fun_add (hfg.const_mul (-(2 * t)))) hg2,
      integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (-(2 * t))),
      integral_const_mul, integral_const_mul] at hnonneg
    linarith
  have hdisc : C ^ 2 ≤ F * G := by
    rcases eq_or_lt_of_le hF with hF0 | hFpos
    · have hC0 : C = 0 := by
        by_contra hCne
        have hlin := hquad ((G + 1) / (2 * C))
        rw [← hF0, mul_zero, zero_sub] at hlin
        have hneg : -2 * ((G + 1) / (2 * C)) * C + G = -1 := by field_simp [hCne]; ring
        linarith
      rw [hC0, ← hF0]; norm_num
    · have hval := hquad (C / F)
      have hsimp : (C / F) ^ 2 * F - 2 * (C / F) * C + G = (F * G - C ^ 2) / F := by
        field_simp [hFpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hsq : |C| ≤ Real.sqrt (F * G) := Real.abs_le_sqrt hdisc
  rwa [Real.sqrt_mul hF G] at hsq

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) :=
  (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hf2 hg2 hfg)

private lemma sqrt_sq_add_eps_convex_step {A B C a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hC : C ≤ A * B) :
    Real.sqrt (a ^ 2 * A ^ 2 + 2 * a * b * C + b ^ 2 * B ^ 2 + ε ^ 2) ≤
      a * Real.sqrt (A ^ 2 + ε ^ 2) + b * Real.sqrt (B ^ 2 + ε ^ 2) := by
  have hcs : A * B + ε ^ 2 ≤ Real.sqrt (A ^ 2 + ε ^ 2) * Real.sqrt (B ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (ε * (A - B))]
  have hrhs : 0 ≤ a * Real.sqrt (A ^ 2 + ε ^ 2) + b * Real.sqrt (B ^ 2 + ε ^ 2) := by positivity
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  have heps : ε ^ 2 = (a + b) ^ 2 * ε ^ 2 := by rw [hab, one_pow, one_mul]
  have hmul : 2 * a * b * (C + ε ^ 2) ≤
      2 * a * b * (Real.sqrt (A ^ 2 + ε ^ 2) * Real.sqrt (B ^ 2 + ε ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsqA : Real.sqrt (A ^ 2 + ε ^ 2) ^ 2 = A ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hsqB : Real.sqrt (B ^ 2 + ε ^ 2) ^ 2 = B ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma abs_sqrt_sq_add_sub_le {A B D ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h1 : A ^ 2 ≤ B ^ 2 + 2 * B * D + D ^ 2) (h2 : B ^ 2 ≤ A ^ 2 + 2 * A * D + D ^ 2) :
    |Real.sqrt (A ^ 2 + ε ^ 2) - Real.sqrt (B ^ 2 + ε ^ 2)| ≤ D := by
  have hAB : |A - B| ≤ D := by
    rw [abs_le]
    constructor
    · nlinarith [Real.le_sqrt_of_sq_le (by linarith : B ^ 2 ≤ (A + D) ^ 2),
        Real.sqrt_sq (by linarith : 0 ≤ A + D)]
    · nlinarith [Real.le_sqrt_of_sq_le (by linarith : A ^ 2 ≤ (B + D) ^ 2),
        Real.sqrt_sq (by linarith : 0 ≤ B + D)]
  have hcs : A * B + ε ^ 2 ≤ Real.sqrt (A ^ 2 + ε ^ 2) * Real.sqrt (B ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (ε * (A - B))]
  have hsqA : Real.sqrt (A ^ 2 + ε ^ 2) ^ 2 = A ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hsqB : Real.sqrt (B ^ 2 + ε ^ 2) ^ 2 = B ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_sq : (Real.sqrt (A ^ 2 + ε ^ 2) - Real.sqrt (B ^ 2 + ε ^ 2)) ^ 2 ≤ D ^ 2 := by
    have h1' : (Real.sqrt (A ^ 2 + ε ^ 2) - Real.sqrt (B ^ 2 + ε ^ 2)) ^ 2 ≤ (A - B) ^ 2 := by
      nlinarith
    have h2' : (A - B) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs (A - B)]
      exact sq_le_sq' (by linarith [abs_nonneg (A - B)]) hAB
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hdiff_sq hD)

/-- For any `u ∈ L²(μ_x × μ_ξ)` over a finite spatial measure `μ_x`, the slice norm
`x ↦ √(∫ ξ, u(x, ξ)^2 ∂μ_ξ + ε^2)` is `μ_x`-integrable. -/
theorem integrable_sqrt_slice_sq {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) [IsFiniteMeasure μ_x] [SFinite μ_ξ]
    (ε : ℝ) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    Integrable (fun x ↦ Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2)) μ_x := by
  have hu2 : Integrable (fun z : Ω_x × Ω_ξ ↦ (u z) ^ 2) (μ_x.prod μ_ξ) :=
    (Lp.memLp u).integrable_sq
  have hint : Integrable (fun x ↦ (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) μ_x :=
    hu2.integral_prod_left.fun_add (integrable_const (ε ^ 2))
  refine (hint.fun_add (integrable_const (1 : ℝ))).mono
    (Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable) ?_
  filter_upwards with x
  have h0 : 0 ≤ (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2 :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg ε)
  have hsqrt : Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ≤
      ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith)]
  exact hsqrt

/-- On a finite spatial measure space `μ_x`, `sharedSparsityPenalty μ_x μ_ξ β ε` is convex for
any `0 ≤ β` and any `ε : ℝ`. -/
theorem convexOn_sharedSparsityPenalty {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) :
    ConvexOn ℝ Set.univ (sharedSparsityPenalty μ_x μ_ξ β ε) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, sharedSparsityPenalty_apply]
  set w : Lp ℝ 2 (μ_x.prod μ_ξ) := a • u + b • v
  have h_ae_w : ∀ᵐ z ∂(μ_x.prod μ_ξ), w z = a * u z + b * v z := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
      with z hz hzu hzv
    simpa [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzu, hzv] using hz
  have hu2 : Integrable (fun z ↦ (u z) ^ 2) (μ_x.prod μ_ξ) := (Lp.memLp u).integrable_sq
  have hv2 : Integrable (fun z ↦ (v z) ^ 2) (μ_x.prod μ_ξ) := (Lp.memLp v).integrable_sq
  have huv : Integrable (fun z ↦ u z * v z) (μ_x.prod μ_ξ) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) u v
  have hw2 : Integrable (fun z ↦ (w z) ^ 2) (μ_x.prod μ_ξ) := (Lp.memLp w).integrable_sq
  have h_mono : ∫ x, Real.sqrt ((∫ ξ, (w (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x ≤
      ∫ x, a * Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) +
        b * Real.sqrt ((∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x := by
    refine integral_mono_ae (integrable_sqrt_slice_sq μ_x μ_ξ ε w)
      (((integrable_sqrt_slice_sq μ_x μ_ξ ε u).const_mul a).fun_add
        ((integrable_sqrt_slice_sq μ_x μ_ξ ε v).const_mul b)) ?_
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae_w, hu2.prod_right_ae, hv2.prod_right_ae,
      huv.prod_right_ae, hw2.prod_right_ae] with x hxw hxu hxv hxuv _
    have hW_eq : ∫ ξ, (w (x, ξ)) ^ 2 ∂μ_ξ =
        a ^ 2 * (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + 2 * a * b * (∫ ξ, u (x, ξ) * v (x, ξ) ∂μ_ξ) +
          b ^ 2 * (∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ) := by
      have hcong : ∫ ξ, (w (x, ξ)) ^ 2 ∂μ_ξ =
          ∫ ξ, a ^ 2 * (u (x, ξ)) ^ 2 + 2 * a * b * (u (x, ξ) * v (x, ξ)) +
            b ^ 2 * (v (x, ξ)) ^ 2 ∂μ_ξ := by
        refine integral_congr_ae ?_
        filter_upwards [hxw] with ξ hξ
        rw [hξ]; ring
      rw [hcong, integral_add ((hxu.const_mul _).fun_add (hxuv.const_mul _)) (hxv.const_mul _),
        integral_add (hxu.const_mul _) (hxuv.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hW_eq]
    have hU0 : 0 ≤ ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ := integral_nonneg fun _ ↦ sq_nonneg _
    have hV0 : 0 ≤ ∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ := integral_nonneg fun _ ↦ sq_nonneg _
    have hcs := integral_mul_le_sqrt_mul_sqrt hxu hxv hxuv
    simpa [Real.sq_sqrt hU0, Real.sq_sqrt hV0] using
      sqrt_sq_add_eps_convex_step ha hb hab hcs
  rw [integral_add ((integrable_sqrt_slice_sq μ_x μ_ξ ε u).const_mul a)
      ((integrable_sqrt_slice_sq μ_x μ_ξ ε v).const_mul b),
    integral_const_mul, integral_const_mul] at h_mono
  calc β * ∫ x, Real.sqrt ((∫ ξ, (w (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x
      ≤ β * (a * ∫ x, Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x +
          b * ∫ x, Real.sqrt ((∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x) :=
        mul_le_mul_of_nonneg_left h_mono hβ
    _ = a * (β * ∫ x, Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x) +
          b * (β * ∫ x, Real.sqrt ((∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) ∂μ_x) := by ring

/-- Pointwise Lipschitz bound for `sharedSparsityPenalty`:
`|R_ε(u) - R_ε(v)| ≤ β * √(μ_x(univ)) * ‖u - v‖` for `0 ≤ β`. -/
theorem abs_sharedSparsityPenalty_sub_le {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (u v : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    |sharedSparsityPenalty μ_x μ_ξ β ε u - sharedSparsityPenalty μ_x μ_ξ β ε v| ≤
      β * Real.sqrt (μ_x.real Set.univ) * ‖u - v‖ := by
  simp only [sharedSparsityPenalty_apply, ← mul_sub, abs_mul, abs_of_nonneg hβ]
  set d : Lp ℝ 2 (μ_x.prod μ_ξ) := u - v
  have h_ae_sub : ∀ᵐ z ∂(μ_x.prod μ_ξ), d z = u z - v z := Lp.coeFn_sub u v
  have hu2 : Integrable (fun z ↦ (u z) ^ 2) (μ_x.prod μ_ξ) := (Lp.memLp u).integrable_sq
  have hv2 : Integrable (fun z ↦ (v z) ^ 2) (μ_x.prod μ_ξ) := (Lp.memLp v).integrable_sq
  have hd2 : Integrable (fun z ↦ (d z) ^ 2) (μ_x.prod μ_ξ) := (Lp.memLp d).integrable_sq
  have hud : Integrable (fun z ↦ u z * d z) (μ_x.prod μ_ξ) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) u d
  have hvd : Integrable (fun z ↦ v z * d z) (μ_x.prod μ_ξ) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) v d
  set gu : Ω_x → ℝ := fun x ↦ Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2)
  set gv : Ω_x → ℝ := fun x ↦ Real.sqrt ((∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2)
  set gd : Ω_x → ℝ := fun x ↦ Real.sqrt (∫ ξ, (d (x, ξ)) ^ 2 ∂μ_ξ)
  have hgu : Integrable gu μ_x := integrable_sqrt_slice_sq μ_x μ_ξ ε u
  have hgv : Integrable gv μ_x := integrable_sqrt_slice_sq μ_x μ_ξ ε v
  have hgd : Integrable gd μ_x := by
    simpa [gd] using integrable_sqrt_slice_sq μ_x μ_ξ 0 d
  have h_pt_le : |∫ x, gu x - gv x ∂μ_x| ≤ ∫ x, gd x ∂μ_x := by
    refine le_trans abs_integral_le_integral_abs (integral_mono_ae (hgu.sub hgv).abs hgd ?_)
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae_sub, hu2.prod_right_ae, hv2.prod_right_ae,
      hd2.prod_right_ae, hud.prod_right_ae, hvd.prod_right_ae]
      with x hxd hxu hxv hxd2 hxud hxvd
    set A := Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ)
    set B := Real.sqrt (∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ)
    set D := Real.sqrt (∫ ξ, (d (x, ξ)) ^ 2 ∂μ_ξ)
    have hU0 : 0 ≤ ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ := integral_nonneg fun _ ↦ sq_nonneg _
    have hV0 : 0 ≤ ∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ := integral_nonneg fun _ ↦ sq_nonneg _
    have hD0 : 0 ≤ ∫ ξ, (d (x, ξ)) ^ 2 ∂μ_ξ := integral_nonneg fun _ ↦ sq_nonneg _
    have hA2 : A ^ 2 = ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ := Real.sq_sqrt hU0
    have hB2 : B ^ 2 = ∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ := Real.sq_sqrt hV0
    have hD2 : D ^ 2 = ∫ ξ, (d (x, ξ)) ^ 2 ∂μ_ξ := Real.sq_sqrt hD0
    have hu_exp : A ^ 2 = B ^ 2 + 2 * ∫ ξ, v (x, ξ) * d (x, ξ) ∂μ_ξ + D ^ 2 := by
      have hcong : ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ =
          ∫ ξ, (v (x, ξ)) ^ 2 + 2 * (v (x, ξ) * d (x, ξ)) + (d (x, ξ)) ^ 2 ∂μ_ξ := by
        refine integral_congr_ae ?_
        filter_upwards [hxd] with ξ hξ
        have huv_eq : u (x, ξ) = v (x, ξ) + d (x, ξ) := by linarith
        rw [huv_eq]; ring
      rw [hA2, hB2, hD2, hcong, integral_add (hxv.fun_add (hxvd.const_mul 2)) hxd2,
        integral_add hxv (hxvd.const_mul 2), integral_const_mul]
    have hv_exp : B ^ 2 = A ^ 2 - 2 * ∫ ξ, u (x, ξ) * d (x, ξ) ∂μ_ξ + D ^ 2 := by
      have hcong : ∫ ξ, (v (x, ξ)) ^ 2 ∂μ_ξ =
          ∫ ξ, (u (x, ξ)) ^ 2 + (-2) * (u (x, ξ) * d (x, ξ)) + (d (x, ξ)) ^ 2 ∂μ_ξ := by
        refine integral_congr_ae ?_
        filter_upwards [hxd] with ξ hξ
        have hvu_eq : v (x, ξ) = u (x, ξ) - d (x, ξ) := by linarith
        rw [hvu_eq]; ring
      rw [hA2, hB2, hD2, hcong, integral_add (hxu.fun_add (hxud.const_mul (-2))) hxd2,
        integral_add hxu (hxud.const_mul (-2)), integral_const_mul]
      ring
    have hcs1 : ∫ ξ, v (x, ξ) * d (x, ξ) ∂μ_ξ ≤ B * D :=
      integral_mul_le_sqrt_mul_sqrt hxv hxd2 hxvd
    have hcs2 : -(∫ ξ, u (x, ξ) * d (x, ξ) ∂μ_ξ) ≤ A * D :=
      (neg_le_abs _).trans (abs_integral_mul_le_sqrt_mul_sqrt hxu hxd2 hxud)
    have h1 : A ^ 2 ≤ B ^ 2 + 2 * B * D + D ^ 2 := by linarith
    have h2 : B ^ 2 ≤ A ^ 2 + 2 * A * D + D ^ 2 := by linarith
    have habs := abs_sqrt_sq_add_sub_le (ε := ε)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h1 h2
    rw [hA2, hB2] at habs
    simpa only [Pi.abs_apply, Pi.sub_apply, gu, gv, gd] using habs
  have hgd_cs : ∫ x, gd x ∂μ_x ≤ Real.sqrt (μ_x.real Set.univ) * ‖d‖ := by
    have h12 : Integrable (fun _ : Ω_x ↦ (1 : ℝ) ^ 2) μ_x := integrable_const _
    have hgd2 : Integrable (fun x ↦ (gd x) ^ 2) μ_x := by
      refine hd2.integral_prod_left.congr ?_
      filter_upwards with x
      have h0 : 0 ≤ ∫ ξ, (d (x, ξ)) ^ 2 ∂μ_ξ := integral_nonneg fun _ ↦ sq_nonneg _
      simp [gd, Real.sq_sqrt h0]
    have h1gd : Integrable (fun x ↦ (1 : ℝ) * gd x) μ_x := by simpa using hgd
    have hcs := integral_mul_le_sqrt_mul_sqrt h12 hgd2 h1gd
    have h_univ : ∫ _ : Ω_x, (1 : ℝ) ^ 2 ∂μ_x = μ_x.real Set.univ := by simp
    have h_norm : ∫ x, (gd x) ^ 2 ∂μ_x = ‖d‖ ^ 2 := by
      have h_eq : ∫ x, (gd x) ^ 2 ∂μ_x = ∫ x, ∫ ξ, (d (x, ξ)) ^ 2 ∂μ_ξ ∂μ_x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [h_eq, ← integral_prod _ hd2, ← real_inner_self_eq_norm_sq d, L2.inner_def]
      simp [sq]
    rw [h_univ, h_norm, Real.sqrt_sq (norm_nonneg d)] at hcs
    simpa using hcs
  rw [← integral_sub hgu hgv]
  have hbound : |∫ x, gu x - gv x ∂μ_x| ≤ Real.sqrt (μ_x.real Set.univ) * ‖d‖ :=
    h_pt_le.trans hgd_cs
  calc β * |∫ x, gu x - gv x ∂μ_x|
      ≤ β * (Real.sqrt (μ_x.real Set.univ) * ‖d‖) := mul_le_mul_of_nonneg_left hbound hβ
    _ = β * Real.sqrt (μ_x.real Set.univ) * ‖u - v‖ := by ring

/-- Global Lipschitz continuity of `sharedSparsityPenalty` with constant
`β * √(μ_x(univ))` when `0 ≤ β`. -/
theorem lipschitzWith_sharedSparsityPenalty {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) :
    LipschitzWith (NNReal.mk (β * Real.sqrt (μ_x.real Set.univ)) (by positivity))
      (sharedSparsityPenalty μ_x μ_ξ β ε) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using
    abs_sharedSparsityPenalty_sub_le μ_x μ_ξ hβ ε u v

/-- Norm-topology continuity of `sharedSparsityPenalty` on `Lp ℝ 2 (μ_x.prod μ_ξ)`. -/
theorem continuous_sharedSparsityPenalty {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] (β ε : ℝ) :
    Continuous (sharedSparsityPenalty μ_x μ_ξ β ε) := by
  have h1 : Continuous (sharedSparsityPenalty μ_x μ_ξ 1 ε) :=
    (lipschitzWith_sharedSparsityPenalty μ_x μ_ξ zero_le_one ε).continuous
  have hfac : sharedSparsityPenalty μ_x μ_ξ β ε =
      fun u ↦ β * sharedSparsityPenalty μ_x μ_ξ 1 ε u := by
    ext u; simp [sharedSparsityPenalty_apply]
  rw [hfac]
  exact continuous_const.mul h1

/-- Monotonicity of smoothing: `R_0(u) ≤ R_ε(u)` for `0 ≤ β`. -/
theorem sharedSparsityPenalty_zero_le {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    sharedSparsityPenalty μ_x μ_ξ β 0 u ≤ sharedSparsityPenalty μ_x μ_ξ β ε u := by
  rw [sharedSparsityPenalty_zero_eps, sharedSparsityPenalty_apply]
  have hu0 : Integrable (fun x ↦ Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ)) μ_x := by
    simpa using integrable_sqrt_slice_sq μ_x μ_ξ 0 u
  refine mul_le_mul_of_nonneg_left
    (integral_mono hu0 (integrable_sqrt_slice_sq μ_x μ_ξ ε u) fun x ↦ ?_) hβ
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- Quantitative smoothing error bound:
`R_ε(u) - R_0(u) ≤ β * |ε| * μ_x.real Set.univ` for `0 ≤ β`. -/
theorem sharedSparsityPenalty_sub_zero_le {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ)
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    sharedSparsityPenalty μ_x μ_ξ β ε u - sharedSparsityPenalty μ_x μ_ξ β 0 u ≤
      β * |ε| * μ_x.real Set.univ := by
  rw [sharedSparsityPenalty_apply, sharedSparsityPenalty_zero_eps, ← mul_sub]
  have hu_eps := integrable_sqrt_slice_sq μ_x μ_ξ ε u
  have hu_zero : Integrable (fun x ↦ Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ)) μ_x := by
    simpa using integrable_sqrt_slice_sq μ_x μ_ξ 0 u
  rw [← integral_sub hu_eps hu_zero]
  have hmono : ∫ x, (Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) -
      Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ)) ∂μ_x ≤ ∫ _ : Ω_x, |ε| ∂μ_x := by
    refine integral_mono (hu_eps.sub hu_zero) (integrable_const |ε|) fun x ↦ ?_
    set s := ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ
    have hs : 0 ≤ s := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq : Real.sqrt (s + ε ^ 2) ≤ Real.sqrt s + |ε| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
      nlinarith [sq_abs ε, mul_nonneg (Real.sqrt_nonneg s) (abs_nonneg ε)]
    linarith
  have hconst : ∫ _ : Ω_x, |ε| ∂μ_x = |ε| * μ_x.real Set.univ := by simp [mul_comm]
  calc β * ∫ x, (Real.sqrt ((∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ) + ε ^ 2) -
          Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ)) ∂μ_x
      ≤ β * (|ε| * μ_x.real Set.univ) := mul_le_mul_of_nonneg_left (hconst ▸ hmono) hβ
    _ = β * |ε| * μ_x.real Set.univ := by ring

/-- Exact shared-sparsity definiteness: for `0 < β`, the unsmoothed penalty
`sharedSparsityPenalty μ_x μ_ξ β 0 u` vanishes if and only if `u = 0` in `Lp ℝ 2 (μ_x.prod μ_ξ)`. -/
theorem sharedSparsityPenalty_zero_eps_eq_zero_iff {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) [IsFiniteMeasure μ_x]
    [SFinite μ_ξ] {β : ℝ} (hβ : 0 < β) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    sharedSparsityPenalty μ_x μ_ξ β 0 u = 0 ↔ u = 0 := by
  rw [sharedSparsityPenalty_zero_eps, mul_eq_zero, or_iff_right hβ.ne']
  constructor
  · intro hint
    have hint_sqrt : Integrable (fun x ↦ Real.sqrt (∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ)) μ_x := by
      simpa using integrable_sqrt_slice_sq μ_x μ_ξ 0 u
    have hae_sqrt := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.sqrt_nonneg _) hint_sqrt).mp hint
    have hae_slice : ∀ᵐ x ∂μ_x, ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ = 0 := by
      filter_upwards [hae_sqrt] with x hx
      exact (Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _)).mp hx
    have hprod : ∫ z, (u z) ^ 2 ∂(μ_x.prod μ_ξ) = 0 := by
      rw [integral_prod _ (Lp.memLp u).integrable_sq]
      exact integral_eq_zero_of_ae hae_slice
    have hnorm_sq : ‖u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
      simpa [sq, real_inner_self_eq_norm_sq] using hprod
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  · rintro rfl
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (μ_x.prod μ_ξ))] with x hx
    have hslice : ∫ ξ, ((0 : Lp ℝ 2 (μ_x.prod μ_ξ)) (x, ξ)) ^ 2 ∂μ_ξ = 0 := by
      refine integral_eq_zero_of_ae ?_; filter_upwards [hx] with ξ hξ; rw [hξ]; simp
    rw [hslice, Real.sqrt_zero]; rfl

end AnalyticProperties

/-! ### 3. Sharpness of the Bounded Spatial Domain Hypothesis -/

section BoundedDomainSharpness

/-- On the unbounded spatial domain `(ℝ, volume)` coupled with `Measure.dirac ()` on `Unit`,
there exists `u ∈ Lp ℝ 2 (volume.prod (Measure.dirac ()))` whose stochastic `L²`-slice norm
`x ↦ √(∫ ξ, u(x, ξ)^2 ∂(Measure.dirac ()))` (as well as every `ε`-smoothed slice integrand) fails
to be `volume`-integrable, proving that boundedness (`IsFiniteMeasure μ_x`) is genuinely needed. -/
theorem exists_memLp_not_integrable_sqrt_slice_sq_real :
    ∃ u : Lp ℝ 2 ((volume : Measure ℝ).prod (Measure.dirac ())),
      ¬ Integrable
        (fun x : ℝ ↦ Real.sqrt (∫ ξ : Unit, (u (x, ξ)) ^ 2 ∂Measure.dirac ()))
        (volume : Measure ℝ) ∧
      ∀ ε : ℝ, ¬ Integrable
        (fun x : ℝ ↦ Real.sqrt ((∫ ξ : Unit, (u (x, ξ)) ^ 2 ∂Measure.dirac ()) + ε ^ 2))
        (volume : Measure ℝ) := by
  let g : ℝ → ℝ := (Ioi (1 : ℝ)).indicator fun x : ℝ ↦ x ^ (-3 / 4 : ℝ)
  have hg_meas : Measurable g :=
    (measurable_id.pow_const (-3 / 4 : ℝ)).indicator measurableSet_Ioi
  have hg2_eq : (fun x : ℝ ↦ (g x) ^ 2) =
      (Ioi (1 : ℝ)).indicator fun x : ℝ ↦ x ^ (-3 / 2 : ℝ) := by
    ext x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · have hx0 : 0 ≤ x := le_trans zero_le_one (mem_Ioi.mp hx).le
      simp only [g, indicator_of_mem hx, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx0]
      norm_num
    · simp [g, indicator_of_notMem hx]
  have hg2_int : Integrable (fun x : ℝ ↦ (g x) ^ 2) (volume : Measure ℝ) := by
    rw [hg2_eq, integrable_indicator_iff measurableSet_Ioi,
      integrableOn_Ioi_rpow_iff zero_lt_one]
    norm_num
  have hg_memLp : MemLp g 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg2_int
  have hf_memLp : MemLp (fun p : ℝ × Unit ↦ g p.1) 2
      ((volume : Measure ℝ).prod (Measure.dirac ())) :=
    hg_memLp.comp_fst (Measure.dirac ())
  let u : Lp ℝ 2 ((volume : Measure ℝ).prod (Measure.dirac ())) :=
    hf_memLp.toLp (fun p : ℝ × Unit ↦ g p.1)
  have hnot_eps : ∀ ε : ℝ, ¬ Integrable
      (fun x : ℝ ↦ Real.sqrt ((∫ ξ : Unit, (u (x, ξ)) ^ 2 ∂Measure.dirac ()) + ε ^ 2))
      (volume : Measure ℝ) := by
    intro ε hint
    have hae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), u (x, ()) = g x := by
      filter_upwards [Measure.ae_ae_of_ae_prod hf_memLp.coeFn_toLp] with x hx
      exact (ae_dirac_iff (α := Unit) (a := ()) MeasurableSet.of_discrete).mp hx
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-3 / 4 : ℝ)) (Ioi 1) (volume : Measure ℝ) := by
      refine hint.integrableOn.mono'
        (measurable_id.pow_const (-3 / 4 : ℝ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with x hux hx1
      have hx0 : 0 ≤ x := le_trans zero_le_one (mem_Ioi.mp hx1).le
      have hpos : 0 ≤ x ^ (-3 / 4 : ℝ) := Real.rpow_nonneg hx0 _
      rw [Real.norm_of_nonneg hpos, integral_dirac, hux]
      simp only [g, indicator_of_mem hx1]
      calc x ^ (-3 / 4 : ℝ)
          = Real.sqrt ((x ^ (-3 / 4 : ℝ)) ^ 2) := (Real.sqrt_sq hpos).symm
        _ ≤ Real.sqrt ((x ^ (-3 / 4 : ℝ)) ^ 2 + ε ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hlt := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hrpow_int
    norm_num at hlt
  refine ⟨u, ?_, hnot_eps⟩
  intro hint0
  exact hnot_eps 0 (by simpa using hint0)

end BoundedDomainSharpness

end Papers.arxiv_2411_03989
