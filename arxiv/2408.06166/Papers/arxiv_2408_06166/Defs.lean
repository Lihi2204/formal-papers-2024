module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v2),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance

/-!
# Adversarial Hypothesis Testing Definitions and Gaussian Perturbation Geometry

This module formalizes the foundational definitions, kernel coupling machinery, Euclidean
perturbation sets, and standard Gaussian coordinate bridges for adversarial hypothesis testing on
random samples in Gleb Smirnov, *Detecting adversarial attacks on random samples*
(`arXiv:2408.06166v2`).

Given a null distribution `μ` on a measurable space `α` and a Borel acceptance region `Ω` for the
null hypothesis `H₀`, an adaptive (white-box) adversary observing a sample `x` selects a perturbed
sample `x'` via a Markov kernel `κ : Kernel α α`. We formalize the false alarm (Type I) and false
negative (Type II) error rates, the Minkowski-difference upper bound on the false negative rate
without assuming Borel measurability of `Ω - Θ`, and a general piecewise invariant-coupling attack
kernel used to construct undetectable sphere and sparse ternary attacks.

On `EuclideanSpace ℝ (Fin n)`, we formalize the coordinate sparsity ratio, the sparse ternary
perturbation set `{-a, 0, a}^n` with bounded sparsity ratio, the hypercube vertex perturbation set
`{-a, a}^n`, coordinate sum-of-squares characterizations of spheres and closed balls, and coordinate
marginal and joint independence bridges for `stdGaussian (EuclideanSpace ℝ (Fin n))`.

## Main declarations

* `Papers.«arxiv-2408.06166».falseAlarmRate`: Type I error rate `μ.real Ωᶜ` (`falseAlarmRate_def`,
  `falseAlarmRate_empty`, `falseAlarmRate_univ`, `falseAlarmRate_nonneg`, `falseAlarmRate_le_one`,
  `falseAlarmRate_eq_one_sub`).
* `Papers.«arxiv-2408.06166».falseNegativeRate`: Type II error rate `(μ.bind κ).real Ω` against an
  attack kernel `κ` (`falseNegativeRate_def`, `falseNegativeRate_empty`, `falseNegativeRate_univ`,
  `falseNegativeRate_nonneg`, `falseNegativeRate_le_one`, `falseNegativeRate_of_invariant`).
* `Papers.«arxiv-2408.06166».falseNegativeRate_le_measureReal_sub` and
  `Papers.«arxiv-2408.06166».measureReal_add_mem_le_measureReal_sub`: Minkowski-difference upper
  bounds `falseNegativeRate μ κ Ω ≤ μ.real (Ω - Θ)` and
  `P.real {ω | X ω + θ ω ∈ Ω} ≤ μ.real (Ω - Θ)`, together with
  `Papers.«arxiv-2408.06166».mem_sub_iff_exists_add_mem` and
  `Papers.«arxiv-2408.06166».add_eq_sub_of_neg_eq_self`.
* `Papers.«arxiv-2408.06166».piecewiseAttackKernel`: piecewise attack kernel coupling
  `Kernel.id ×ₖ κ₀` to a measure-preserving transition on a good event `T` and a fallback
  perturbation `f` off `T` (`piecewiseAttackKernel_def`,
  `instIsMarkovKernelPiecewiseAttackKernel`, `piecewiseAttackKernel_apply_eq_one`,
  `falseNegativeRate_add_falseAlarmRate_piecewiseAttackKernel_ge`).
* `Papers.«arxiv-2408.06166».sparsityRatio`: coordinate zero-fraction `#{i : θ i = 0} / n` on
  `EuclideanSpace ℝ (Fin n)` (`sparsityRatio_def`, `sparsityRatio_nonneg`, `sparsityRatio_le_one`,
  `sparsityRatio_zero`, `sparsityRatio_const_ne_zero`, `measurable_sparsityRatio`).
* `Papers.«arxiv-2408.06166».sparsePerturbationSet`: sparse ternary perturbation set
  `{θ | (∀ i, θ i ∈ {-a, 0, a}) ∧ sparsityRatio θ < s}` (`sparsePerturbationSet_def`,
  `mem_sparsePerturbationSet_iff`, `finite_sparsePerturbationSet`,
  `measurableSet_sparsePerturbationSet`, `nonempty_sparsePerturbationSet`).
* `Papers.«arxiv-2408.06166».hypercubePerturbationSet`: hypercube vertex set
  `{θ | ∀ i, θ i ∈ {-a, a}}` (`hypercubePerturbationSet_def`,
  `mem_hypercubePerturbationSet_iff`, `finite_hypercubePerturbationSet`,
  `measurableSet_hypercubePerturbationSet`, `nonempty_hypercubePerturbationSet`,
  `ncard_hypercubePerturbationSet`, `neg_hypercubePerturbationSet`,
  `add_hypercubePerturbationSet_eq_sub`).
* `Papers.«arxiv-2408.06166».mem_sphere_zero_iff_sum_sq`,
  `Papers.«arxiv-2408.06166».mem_closedBall_zero_half_iff_sum_sq`,
  `Papers.«arxiv-2408.06166».map_ofLp_stdGaussian`,
  `Papers.«arxiv-2408.06166».hasLaw_eval_stdGaussian`, and
  `Papers.«arxiv-2408.06166».iIndepFun_eval_stdGaussian`: Euclidean sphere/ball coordinate formulas
  and standard Gaussian coordinate marginal and independence bridges.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v2`):

* Section 1 (`\label{intro}`, lines 108–124): `Papers.«arxiv-2408.06166».falseAlarmRate` and
  `Papers.«arxiv-2408.06166».falseNegativeRate`.
* Section 1 (`\label{intro}`, lines 134–143):
  `Papers.«arxiv-2408.06166».mem_sub_iff_exists_add_mem`,
  `Papers.«arxiv-2408.06166».add_eq_sub_of_neg_eq_self`,
  `Papers.«arxiv-2408.06166».falseNegativeRate_le_measureReal_sub`, and
  `Papers.«arxiv-2408.06166».measureReal_add_mem_le_measureReal_sub`.
* Section 1 (`\label{intro}`, lines 146–151): `Papers.«arxiv-2408.06166».sparsityRatio` and
  `Papers.«arxiv-2408.06166».sparsePerturbationSet`.
* Section 1 (`\label{intro}`, lines 275–284):
  `Papers.«arxiv-2408.06166».hypercubePerturbationSet`,
  `Papers.«arxiv-2408.06166».ncard_hypercubePerturbationSet`,
  `Papers.«arxiv-2408.06166».neg_hypercubePerturbationSet`, and
  `Papers.«arxiv-2408.06166».add_hypercubePerturbationSet_eq_sub`.
* Section 1 (`\label{intro}`, lines 301–308):
  `Papers.«arxiv-2408.06166».mem_sphere_zero_iff_sum_sq` and
  `Papers.«arxiv-2408.06166».mem_closedBall_zero_half_iff_sum_sq`.
* Sections 2 & 5 (`\label{ell2}`, lines 363–368; `\label{generator}`, lines 607–623):
  `Papers.«arxiv-2408.06166».piecewiseAttackKernel`,
  `Papers.«arxiv-2408.06166».piecewiseAttackKernel_apply_eq_one`, and
  `Papers.«arxiv-2408.06166».falseNegativeRate_add_falseAlarmRate_piecewiseAttackKernel_ge`.
-/

public section

namespace Papers.arxiv_2408_06166

open MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory

/-! ### Adversarial Hypothesis Testing Error Rates & Kernel Couplings -/

section ErrorRates

variable {α : Type*} [MeasurableSpace α]

/-- The false alarm (Type I error) rate `P(accept H₁ | H₀) = μ(Ωᶜ)` of an acceptance region `Ω`
under a null measure `μ`. -/
noncomputable def falseAlarmRate (μ : Measure α) (Ω : Set α) : ℝ :=
  μ.real Ωᶜ

/-- Unfolding identity for `falseAlarmRate`. -/
theorem falseAlarmRate_def (μ : Measure α) (Ω : Set α) :
    falseAlarmRate μ Ω = μ.real Ωᶜ := by
  rfl

@[simp, grind =]
theorem falseAlarmRate_empty (μ : Measure α) [IsProbabilityMeasure μ] :
    falseAlarmRate μ ∅ = 1 := by
  simp [falseAlarmRate]

@[simp, grind =]
theorem falseAlarmRate_univ (μ : Measure α) :
    falseAlarmRate μ Set.univ = 0 := by
  simp [falseAlarmRate]

/-- The false alarm rate is always nonnegative. -/
theorem falseAlarmRate_nonneg (μ : Measure α) (Ω : Set α) :
    0 ≤ falseAlarmRate μ Ω := by
  exact measureReal_nonneg

/-- Under a probability measure, the false alarm rate is at most `1`. -/
theorem falseAlarmRate_le_one (μ : Measure α) [IsProbabilityMeasure μ] (Ω : Set α) :
    falseAlarmRate μ Ω ≤ 1 := by
  simp [falseAlarmRate]

/-- For a measurable acceptance region `Ω` under a probability measure `μ`, the false alarm rate
equals `1 - μ.real Ω`. -/
theorem falseAlarmRate_eq_one_sub {μ : Measure α} [IsProbabilityMeasure μ] {Ω : Set α}
    (hΩ : MeasurableSet Ω) :
    falseAlarmRate μ Ω = 1 - μ.real Ω := by
  exact probReal_compl_eq_one_sub hΩ

/-- The false negative (Type II error) rate `P(accept H₀ | H₁) = (μ.bind κ)(Ω)` of an acceptance
region `Ω` against an attack kernel `κ` under null measure `μ`. -/
noncomputable def falseNegativeRate (μ : Measure α) (κ : Kernel α α) (Ω : Set α) : ℝ :=
  (μ.bind κ).real Ω

/-- Unfolding identity for `falseNegativeRate`. -/
theorem falseNegativeRate_def (μ : Measure α) (κ : Kernel α α) (Ω : Set α) :
    falseNegativeRate μ κ Ω = (μ.bind κ).real Ω := by
  rfl

@[simp, grind =]
theorem falseNegativeRate_empty (μ : Measure α) (κ : Kernel α α) :
    falseNegativeRate μ κ ∅ = 0 := by
  simp [falseNegativeRate]

@[simp, grind =]
theorem falseNegativeRate_univ (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    falseNegativeRate μ κ Set.univ = 1 := by
  simp [falseNegativeRate]

/-- The false negative rate is always nonnegative. -/
theorem falseNegativeRate_nonneg (μ : Measure α) (κ : Kernel α α) (Ω : Set α) :
    0 ≤ falseNegativeRate μ κ Ω := by
  exact measureReal_nonneg

/-- For a probability measure `μ` and a Markov kernel `κ`, the false negative rate is at most
`1`. -/
theorem falseNegativeRate_le_one (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α α) [IsMarkovKernel κ] (Ω : Set α) :
    falseNegativeRate μ κ Ω ≤ 1 := by
  simp [falseNegativeRate]

/-- If `μ` is invariant under the attack kernel `κ`, the false negative rate on `Ω` equals the
null measure `μ.real Ω`. -/
theorem falseNegativeRate_of_invariant {μ : Measure α} {κ : Kernel α α}
    (h : κ.Invariant μ) (Ω : Set α) :
    falseNegativeRate μ κ Ω = μ.real Ω := by
  rw [falseNegativeRate, h.def]

end ErrorRates

section MinkowskiDifference

/-- A point `x` belongs to the Minkowski difference `Ω - Θ` in an additive group if and only if
`x + θ ∈ Ω` for some `θ ∈ Θ`. -/
theorem mem_sub_iff_exists_add_mem {G : Type*} [AddGroup G] {Ω Θ : Set G} {x : G} :
    x ∈ Ω - Θ ↔ ∃ θ ∈ Θ, x + θ ∈ Ω := by
  constructor
  · rintro ⟨y, hy, θ, hθ, rfl⟩
    exact ⟨θ, hθ, by simpa using hy⟩
  · rintro ⟨θ, hθ, hxθ⟩
    exact ⟨x + θ, hxθ, θ, hθ, add_sub_cancel_right x θ⟩

/-- When a perturbation set `Θ` is centrally symmetric (`-Θ = Θ`), the Minkowski sum `Ω + Θ`
coincides with the Minkowski difference `Ω - Θ`. -/
theorem add_eq_sub_of_neg_eq_self {G : Type*} [AddGroup G] (Ω : Set G) {Θ : Set G}
    (hΘ : -Θ = Θ) :
    Ω + Θ = Ω - Θ := by
  rw [sub_eq_add_neg, hΘ]

/-- If a Markov attack kernel `κ` almost surely takes perturbations in a measurable set `Θ`
(`κ x {x' | x' - x ∈ Θ} = 1` for every `x`), then for every measurable acceptance region `Ω`,
`falseNegativeRate μ κ Ω ≤ μ.real (Ω - Θ)` without requiring measurability of `Ω - Θ`. -/
theorem falseNegativeRate_le_measureReal_sub {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] {κ : Kernel G G} [IsMarkovKernel κ]
    {Θ Ω : Set G} (hΘ : MeasurableSet Θ) (hΩ : MeasurableSet Ω)
    (hκ : ∀ x, κ x {x' | x' - x ∈ Θ} = 1) :
    falseNegativeRate μ κ Ω ≤ μ.real (Ω - Θ) := by
  rw [falseNegativeRate_def, Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
  rw [Measure.bind_apply hΩ κ.aemeasurable, MeasureTheory.measure_eq_iInf (μ := μ) (Ω - Θ)]
  refine le_iInf₂ fun t ht_sub ↦ le_iInf fun ht ↦ ?_
  calc
    ∫⁻ x, κ x Ω ∂μ ≤ ∫⁻ x, t.indicator 1 x ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      by_cases hxt : x ∈ t
      · simp only [Set.indicator_of_mem hxt, Pi.one_apply]
        exact prob_le_one
      · simp only [Set.indicator_of_notMem hxt, nonpos_iff_eq_zero]
        have hx_not : x ∉ Ω - Θ := fun hx ↦ hxt (ht_sub hx)
        let S : Set G := {x' | x' - x ∈ Θ}
        have hS : MeasurableSet S := (continuous_sub_right x).measurable hΘ
        have hsub : Ω ⊆ Sᶜ := by
          intro x' hx' hx'S
          apply hx_not
          rw [mem_sub_iff_exists_add_mem]
          exact ⟨x' - x, hx'S, by simpa [add_sub_cancel] using hx'⟩
        have hSc : κ x Sᶜ = 0 := by
          rw [prob_compl_eq_zero_iff hS]
          exact hκ x
        exact measure_mono_null hsub hSc
    _ = μ t := lintegral_indicator_one ht

/-- Random-variable Minkowski-difference upper bound: if `X` has law `μ` under a probability
measure `P` and `θ ω ∈ Θ` almost surely, then `P.real {ω | X ω + θ ω ∈ Ω} ≤ μ.real (Ω - Θ)`
without requiring measurability of `Ω - Θ`. -/
theorem measureReal_add_mem_le_measureReal_sub {G : Type*} [AddGroup G] [MeasurableSpace G]
    {μ : Measure G} {Θ Ω : Set G} {W : Type*} [MeasurableSpace W] {P : Measure W}
    [IsProbabilityMeasure P] {X θ : W → G} (hX : HasLaw X μ P) (hθ : ∀ᵐ ω ∂P, θ ω ∈ Θ) :
    P.real {ω | X ω + θ ω ∈ Ω} ≤ μ.real (Ω - Θ) := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.1 inferInstance
  have htop : μ (Ω - Θ) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [hμ.measure_univ]) (measure_mono (Set.subset_univ _))
  rw [Measure.real, Measure.real]
  refine ENNReal.toReal_mono htop ?_
  rw [MeasureTheory.measure_eq_iInf (μ := μ) (Ω - Θ)]
  refine le_iInf₂ fun t ht_sub ↦ le_iInf fun ht ↦ ?_
  have hae : ({ω | X ω + θ ω ∈ Ω} : Set W) ≤ᵐ[P] X ⁻¹' t := by
    filter_upwards [hθ] with ω hθω hω
    exact ht_sub (mem_sub_iff_exists_add_mem.2 ⟨θ ω, hθω, hω⟩)
  calc
    P {ω | X ω + θ ω ∈ Ω} ≤ P (X ⁻¹' t) := measure_mono_ae hae
    _ = μ t := hX.measure_eq ht

end MinkowskiDifference

section PiecewiseAttackKernel

variable {α : Type*} [MeasurableSpace α]

private lemma measurable_piecewiseAttackFn {T : Set (α × α)} (hT : MeasurableSet T)
    {f : α → α} (hf : Measurable f) :
    Measurable (fun p : α × α ↦ by classical exact if p ∈ T then p.2 else f p.1) := by
  classical
  have h : Measurable (fun p : α × α ↦ if p ∈ T then p.2 else (f ∘ Prod.fst) p) :=
    Measurable.ite hT measurable_snd (hf.comp measurable_fst)
  convert h using 1
  ext p
  by_cases hp : p ∈ T <;> simp [hp]

/-- Piecewise invariant-coupling attack kernel: given a baseline kernel `κ₀ : Kernel α α`, a
measurable good event `T ⊆ α × α`, and a measurable fallback map `f : α → α`, samples `(x, y)` from
`Kernel.id ×ₖ κ₀` and outputs `y` when `(x, y) ∈ T` and `f x` otherwise. -/
noncomputable def piecewiseAttackKernel (κ₀ : Kernel α α) (T : Set (α × α))
    (hT : MeasurableSet T) (f : α → α) (hf : Measurable f) : Kernel α α :=
  Kernel.mapOfMeasurable (Kernel.id ×ₖ κ₀)
    (fun p : α × α ↦ by classical exact if p ∈ T then p.2 else f p.1)
    (measurable_piecewiseAttackFn hT hf)

/-- Unfolding identity expressing `piecewiseAttackKernel` via `Kernel.map`. -/
theorem piecewiseAttackKernel_def (κ₀ : Kernel α α) (T : Set (α × α))
    (hT : MeasurableSet T) (f : α → α) (hf : Measurable f) :
    piecewiseAttackKernel κ₀ T hT f hf =
      (Kernel.id ×ₖ κ₀).map
        (fun p : α × α ↦ by classical exact if p ∈ T then p.2 else f p.1) := by
  rw [piecewiseAttackKernel, Kernel.mapOfMeasurable_eq_map]

/-- The piecewise attack kernel associated to a Markov kernel `κ₀` is a Markov kernel. -/
instance instIsMarkovKernelPiecewiseAttackKernel (κ₀ : Kernel α α) [IsMarkovKernel κ₀]
    (T : Set (α × α)) (hT : MeasurableSet T) (f : α → α) (hf : Measurable f) :
    IsMarkovKernel (piecewiseAttackKernel κ₀ T hT f hf) := by
  rw [piecewiseAttackKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_piecewiseAttackFn hT hf)

/-- Pointwise support guarantee for `piecewiseAttackKernel`: if `p.2 ∈ R p.1` on `T` and
`f x ∈ R x` everywhere, then `piecewiseAttackKernel κ₀ T hT f hf x (R x) = 1` for every `x`. -/
theorem piecewiseAttackKernel_apply_eq_one {κ₀ : Kernel α α} [IsMarkovKernel κ₀]
    {T : Set (α × α)} {hT : MeasurableSet T} {f : α → α} {hf : Measurable f}
    {R : α → Set α} (hR : ∀ x, MeasurableSet (R x))
    (hTR : ∀ p ∈ T, p.2 ∈ R p.1) (hfR : ∀ x, f x ∈ R x) (x : α) :
    piecewiseAttackKernel κ₀ T hT f hf x (R x) = 1 := by
  let g : α × α → α := fun p ↦ by classical exact if p ∈ T then p.2 else f p.1
  have hg : Measurable g := measurable_piecewiseAttackFn hT hf
  rw [piecewiseAttackKernel_def, Kernel.map_apply' _ hg x (hR x),
    Kernel.id_prod_apply' κ₀ x (hg (hR x))]
  have huniv : Prod.mk x ⁻¹' (g ⁻¹' R x) = Set.univ := by
    classical
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, g]
    by_cases hxy : (x, y) ∈ T
    · simp [hxy, hTR (x, y) hxy]
    · simp [hxy, hfR x]
  rw [huniv, measure_univ]

/-- Lower bound on the sum of Type II and Type I error rates under `piecewiseAttackKernel`:
when `κ₀` preserves the null probability measure `μ`, the sum of error rates on any measurable
acceptance region `Ω` is at least `(μ ⊗ₘ κ₀).real T`. -/
theorem falseNegativeRate_add_falseAlarmRate_piecewiseAttackKernel_ge
    {μ : Measure α} [IsProbabilityMeasure μ] {κ₀ : Kernel α α} [IsMarkovKernel κ₀]
    {T : Set (α × α)} {hT : MeasurableSet T} {f : α → α} {hf : Measurable f}
    (hinv : κ₀.Invariant μ) {Ω : Set α} (hΩ : MeasurableSet Ω) :
    (μ ⊗ₘ κ₀).real T ≤
      falseNegativeRate μ (piecewiseAttackKernel κ₀ T hT f hf) Ω + falseAlarmRate μ Ω := by
  let g : α × α → α := fun p ↦ by classical exact if p ∈ T then p.2 else f p.1
  have hg : Measurable g := measurable_piecewiseAttackFn hT hf
  have hbind : μ.bind (piecewiseAttackKernel κ₀ T hT f hf) = (μ ⊗ₘ κ₀).map g := by
    rw [piecewiseAttackKernel_def, ← Measure.map_comp μ (Kernel.id ×ₖ κ₀) hg,
      ← Measure.compProd_eq_comp_prod μ κ₀]
  have hfnr :
      (μ ⊗ₘ κ₀).real (T ∩ Prod.snd ⁻¹' Ω) ≤
        falseNegativeRate μ (piecewiseAttackKernel κ₀ T hT f hf) Ω := by
    rw [falseNegativeRate_def, hbind, map_measureReal_apply hg hΩ]
    refine measureReal_mono fun p hp ↦ ?_
    classical
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hp ⊢
    simp [g, hp.1, hp.2]
  have hsnd : (μ ⊗ₘ κ₀).real (Prod.snd ⁻¹' Ω) = μ.real Ω := by
    rw [← map_measureReal_apply measurable_snd hΩ]
    change (μ ⊗ₘ κ₀).snd.real Ω = μ.real Ω
    rw [Measure.snd_compProd μ κ₀, hinv.def]
  have hcov : Prod.snd ⁻¹' Ω ⊆ (T ∩ Prod.snd ⁻¹' Ω) ∪ Tᶜ := fun p hp ↦ by
    by_cases hpT : p ∈ T
    · exact Or.inl ⟨hpT, hp⟩
    · exact Or.inr hpT
  have hunion :
      μ.real Ω ≤ (μ ⊗ₘ κ₀).real (T ∩ Prod.snd ⁻¹' Ω) + (1 - (μ ⊗ₘ κ₀).real T) := by
    rw [← hsnd, ← probReal_compl_eq_one_sub hT]
    exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
  rw [falseAlarmRate_eq_one_sub hΩ]
  linarith

end PiecewiseAttackKernel

/-! ### Euclidean Perturbation Sets, Sparsity Ratio & Standard Gaussian Coordinate Bridges -/

section EuclideanPerturbations

/-- The sparsity ratio `#{i : θ i = 0} / n` of a perturbation vector
`θ ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sparsityRatio {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ θ i = 0).card : ℝ) / (n : ℝ)

/-- Unfolding identity for `sparsityRatio`. -/
theorem sparsityRatio_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    sparsityRatio θ = ((Finset.univ.filter fun i : Fin n ↦ θ i = 0).card : ℝ) / (n : ℝ) := by
  rfl

/-- The sparsity ratio is always nonnegative. -/
theorem sparsityRatio_nonneg {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sparsityRatio θ := by
  rw [sparsityRatio_def]
  positivity

/-- The sparsity ratio is always at most `1`. -/
theorem sparsityRatio_le_one {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    sparsityRatio θ ≤ 1 := by
  rw [sparsityRatio_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hcard : (Finset.univ.filter fun i : Fin n ↦ θ i = 0).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ θ i = 0)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    exact (div_le_one hn_pos).2 (Nat.cast_le.2 hcard)

/-- For `0 < n`, the zero perturbation vector has sparsity ratio `1`. -/
theorem sparsityRatio_zero {n : ℕ} (hn : 0 < n) :
    sparsityRatio (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [sparsityRatio_def, div_self hn']

/-- A constant nonzero vector `(a, …, a)` has sparsity ratio `0`. -/
theorem sparsityRatio_const_ne_zero {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    sparsityRatio (WithLp.toLp 2 fun _ : Fin n ↦ a) = 0 := by
  simp [sparsityRatio_def, ha]

/-- Coordinate sparsity ratio is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem measurable_sparsityRatio {n : ℕ} :
    Measurable (sparsityRatio (n := n)) := by
  have h_eq :
      sparsityRatio (n := n) =
        fun θ : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) (θ i)) / (n : ℝ) := by
    ext θ
    rw [sparsityRatio_def]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : θ i = 0 <;> simp [h0]
  rw [h_eq]
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hcoord : Measurable (fun θ : EuclideanSpace ℝ (Fin n) ↦ θ i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurable_const.indicator (measurableSet_singleton (0 : ℝ))).comp hcoord

/-- The set of sparse ternary perturbations `θ ∈ {-a, 0, a}^n` with `sparsityRatio θ < s`. -/
def sparsePerturbationSet (n : ℕ) (a s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | (∀ i, θ i ∈ ({-a, 0, a} : Set ℝ)) ∧ sparsityRatio θ < s}

/-- Unfolding identity for `sparsePerturbationSet`. -/
theorem sparsePerturbationSet_def (n : ℕ) (a s : ℝ) :
    sparsePerturbationSet n a s =
      {θ | (∀ i, θ i ∈ ({-a, 0, a} : Set ℝ)) ∧ sparsityRatio θ < s} := by
  rfl

@[simp, grind =]
theorem mem_sparsePerturbationSet_iff {n : ℕ} {a s : ℝ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ sparsePerturbationSet n a s ↔
      (∀ i, θ i ∈ ({-a, 0, a} : Set ℝ)) ∧ sparsityRatio θ < s := by
  rfl

/-- The sparse ternary perturbation set is finite. -/
theorem finite_sparsePerturbationSet (n : ℕ) (a s : ℝ) :
    (sparsePerturbationSet n a s).Finite := by
  have hfin_pi :
      (Set.pi Set.univ fun _ : Fin n ↦ ({-a, 0, a} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ by simp
  refine (hfin_pi.image (WithLp.toLp 2)).subset fun θ hθ ↦ ?_
  exact ⟨WithLp.ofLp θ, fun i _ ↦ hθ.1 i, rfl⟩

/-- The sparse ternary perturbation set is Borel measurable. -/
theorem measurableSet_sparsePerturbationSet (n : ℕ) (a s : ℝ) :
    MeasurableSet (sparsePerturbationSet n a s) := by
  exact (finite_sparsePerturbationSet n a s).measurableSet

/-- Whenever `0 < s` and `a ≠ 0`, `sparsePerturbationSet n a s` is nonempty, witnessed by the
constant vector `(a, …, a)`. -/
theorem nonempty_sparsePerturbationSet {n : ℕ} {a s : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (sparsePerturbationSet n a s).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ a), ?_⟩
  rw [mem_sparsePerturbationSet_iff, sparsityRatio_const_ne_zero ha]
  exact ⟨fun _ ↦ by simp, hs⟩

/-- The hypercube vertex perturbation set `{-a, a}^n` in `EuclideanSpace ℝ (Fin n)`. -/
def hypercubePerturbationSet (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∀ i, θ i ∈ ({-a, a} : Set ℝ)}

/-- Unfolding identity for `hypercubePerturbationSet`. -/
theorem hypercubePerturbationSet_def (n : ℕ) (a : ℝ) :
    hypercubePerturbationSet n a = {θ | ∀ i, θ i ∈ ({-a, a} : Set ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_hypercubePerturbationSet_iff {n : ℕ} {a : ℝ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ hypercubePerturbationSet n a ↔ ∀ i, θ i ∈ ({-a, a} : Set ℝ) := by
  rfl

/-- The hypercube perturbation set `{-a, a}^n` is finite. -/
theorem finite_hypercubePerturbationSet (n : ℕ) (a : ℝ) :
    (hypercubePerturbationSet n a).Finite := by
  have hfin_pi : (Set.pi Set.univ fun _ : Fin n ↦ ({-a, a} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ by simp
  refine (hfin_pi.image (WithLp.toLp 2)).subset fun θ hθ ↦ ?_
  exact ⟨WithLp.ofLp θ, fun i _ ↦ hθ i, rfl⟩

/-- The hypercube perturbation set `{-a, a}^n` is Borel measurable. -/
theorem measurableSet_hypercubePerturbationSet (n : ℕ) (a : ℝ) :
    MeasurableSet (hypercubePerturbationSet n a) := by
  exact (finite_hypercubePerturbationSet n a).measurableSet

/-- The hypercube perturbation set `{-a, a}^n` is nonempty. -/
theorem nonempty_hypercubePerturbationSet (n : ℕ) (a : ℝ) :
    (hypercubePerturbationSet n a).Nonempty := by
  exact ⟨WithLp.toLp 2 (fun _ : Fin n ↦ a), fun _ ↦ by simp⟩

/-- For `a ≠ 0`, the hypercube perturbation set `{-a, a}^n` has cardinality `2 ^ n`. -/
theorem ncard_hypercubePerturbationSet {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (hypercubePerturbationSet n a).ncard = 2 ^ n := by
  classical
  let e : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
    fun b ↦ WithLp.toLp 2 (fun i ↦ if b i then a else -a)
  have hne : a ≠ -a := fun h ↦ ha (by linarith)
  have hinj : Function.Injective e := by
    intro b₁ b₂ hb
    ext i
    have hi : (if b₁ i then a else -a) = if b₂ i then a else -a :=
      congr_fun (congr_arg WithLp.ofLp hb) i
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all [hne.symm]
  have hrange : Set.range e = hypercubePerturbationSet n a := by
    ext θ
    simp only [Set.mem_range, mem_hypercubePerturbationSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl⟩ i
      by_cases hbi : b i <;> simp [e, hbi]
    · intro hθ
      refine ⟨fun i ↦ decide (θ i = a), ?_⟩
      ext i
      rcases hθ i with hi | hi
      · simp [e, hi, hne.symm]
      · simp [e, hi]
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj]
  simp [Set.ncard_univ]

/-- The hypercube perturbation set `{-a, a}^n` is centrally symmetric under negation. -/
theorem neg_hypercubePerturbationSet (n : ℕ) (a : ℝ) :
    -hypercubePerturbationSet n a = hypercubePerturbationSet n a := by
  ext θ
  simp only [Set.mem_neg, mem_hypercubePerturbationSet_iff, PiLp.neg_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine forall_congr' fun i ↦ ?_
  rw [neg_eq_iff_eq_neg, neg_neg, neg_eq_iff_eq_neg, or_comm]

/-- Because `hypercubePerturbationSet n a` is centrally symmetric, its Minkowski sum with any
region `Ω` coincides with its Minkowski difference `Ω - hypercubePerturbationSet n a`. -/
theorem add_hypercubePerturbationSet_eq_sub (n : ℕ) (a : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Ω + hypercubePerturbationSet n a = Ω - hypercubePerturbationSet n a := by
  exact add_eq_sub_of_neg_eq_self Ω (neg_hypercubePerturbationSet n a)

/-- For `0 ≤ R`, membership in the Euclidean sphere of radius `R` centered at the origin is
characterized by `∑ i, θ i ^ 2 = R ^ 2`. -/
theorem mem_sphere_zero_iff_sum_sq {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R ↔ ∑ i, θ i ^ 2 = R ^ 2 := by
  rw [EuclideanSpace.sphere_zero_eq R hR, Set.mem_ofPred_eq]

/-- For `0 ≤ R`, membership in the closed Euclidean ball of radius `R / 2` centered at the origin
is characterized by `∑ i, x i ^ 2 ≤ R ^ 2 / 4`. -/
theorem mem_closedBall_zero_half_iff_sum_sq {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 2) ↔ ∑ i, x i ^ 2 ≤ R ^ 2 / 4 := by
  rw [EuclideanSpace.closedBall_zero_eq (R / 2) (by positivity), Set.mem_ofPred_eq]
  ring_nf

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin n))` forward along `WithLp.ofLp` yields the
product measure of `n` independent `N(0, 1)` laws. -/
theorem map_ofLp_stdGaussian (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map WithLp.ofLp =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
  exact Measure.map_id

/-- Each coordinate evaluation `x ↦ x i` has standard normal law `gaussianReal 0 1` under
`stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem hasLaw_eval_stdGaussian {n : ℕ} (i : Fin n) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hpi :
      HasLaw (WithLp.ofLp (p := 2) (V := Fin n → ℝ))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨(WithLp.measurable_ofLp 2 _).aemeasurable, map_ofLp_stdGaussian n⟩
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw.fun_comp
    hpi

/-- The coordinate evaluations `x ↦ x i` are mutually independent under
`stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem iIndepFun_eval_stdGaussian (n : ℕ) :
    iIndepFun (fun (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) ↦ x i)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [iIndepFun_iff_hasLaw_pi_pi hasLaw_eval_stdGaussian]
  exact ⟨(WithLp.measurable_ofLp 2 _).aemeasurable, map_ofLp_stdGaussian n⟩

end EuclideanPerturbations

end Papers.arxiv_2408_06166

end
