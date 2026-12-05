module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06744.PoissonCovariance

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poissonized Law of Large Numbers and Continuum Energy Convergence in Probability

In-probability continuum limit of the sampled and Poissonized Kuramoto energies, Poissonized law of
large numbers for single-vertex neighbor sums, twisted-state energy limit `q ^ 2 / 12`, and
compiling counterexamples for the prefactor and circle-periodicity discrepancies in De Vita,
Fernández Bonder, and Groisman, *The energy landscape of the Kuramoto model in random geometric
graphs in a circle* (`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `tendsto_integral_sampleKuramotoEnergy`, `tendsto_variance_sampleKuramotoEnergy_zero`.
- `tendsto_measureReal_abs_sampleKuramotoEnergy_sub`,
  `tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv`,
  `tendsto_measureReal_abs_sampleKuramotoEnergy_sortedCircleSample_sub`,
  `tendsto_measureReal_abs_poissonKuramotoEnergy_sub`.
- `variance_avg_poissonVertexSum_tendsto_zero`, `tendsto_measureReal_abs_avg_poissonVertexSum_sub`,
  `tendsto_measureReal_abs_sampleKuramotoEnergy_twisted_sub`.
- `not_tendsto_sampleKuramotoEnergy_id_one_div_twelve_pi`,
  `tendsto_sampleKuramotoEnergy_half_id_atTop_in_prob`,
  `not_exists_tendsto_sampleKuramotoEnergy_half_id`.

## Source correspondence

- `main_arxiv.tex`, lines 365–371, 481, 533–550, 611–614.

## Formalization Notes

- Statement prefactor at line 369 and line 613: omitting the factor `1 / 2`
  at line 481 yields `(1 / (12 * π)) * ∫_0^{2π} |u'|^2` instead of the true limit
  `(1 / (24 * π)) * ∫_0^{2π} |u'|^2` (`q ^ 2 / 12` for `u_q(x) = q x`), disproved on `u(x) = x` by
  `not_tendsto_sampleKuramotoEnergy_id_one_div_twelve_pi`.
- Circle-periodicity seam condition (`Circle.exp (u (2 * π)) = Circle.exp (u 0)` from line 279,
  omitted in the standalone statement at line 367): without seam compatibility, `u(x) = x / 2` has
  `E_n(u) → +∞` in probability (`tendsto_sampleKuramotoEnergy_half_id_atTop_in_prob`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset ODE
open scoped ENNReal NNReal Topology ProbabilityTheory

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 4. Continuum energy limit in probability (Proposition 3.1), LLN, and twisted states -/

/-- **Continuum expectation limit of `sampleKuramotoEnergy`**. -/
theorem tendsto_integral_sampleKuramotoEnergy {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, sampleKuramotoEnergy n (ε n) u ω ∂circleSampleMeasure n) atTop
      (𝓝 ((1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2)) := by
  have hε_gt0 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε
      (tendsto_zero_of_regime hε_sq) ((eventually_pos_of_regime hε_log).mono fun _ h ↦ h)
  have hfac : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ))
  have hprod := hfac.mul ((tendsto_mul_integral_one_sub_cos_nhdsGT_zero_deriv hu hper).comp hε_gt0)
  rw [show (1 / 2 : ℝ) * ((1 / (12 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2) =
      (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log] with n hn hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [integral_sampleKuramotoEnergy n (ε n) (hu.of_le one_le_two).continuousOn, kuramotoScale_def]
  dsimp only [Function.comp_def]; field_simp [hn_pos.ne', hpos.ne']

/-- **Variance decay of `sampleKuramotoEnergy`** under `circleSampleMeasure n`. -/
theorem tendsto_variance_sampleKuramotoEnergy_zero {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Tendsto (fun n : ℕ ↦ Var[sampleKuramotoEnergy n (ε n) u; circleSampleMeasure n])
      atTop (𝓝 0) := by
  have hub : Tendsto (fun n : ℕ ↦ derivSqSup u ^ 2 *
      ((Real.pi / 8) * ((n : ℝ) ^ 2 * ε n)⁻¹ + (1 / 4) * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp (tendsto_sq_mul_atTop_of_regime hε_log)).const_mul
      (Real.pi / 8)).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 4 : ℝ))).const_mul
      (derivSqSup u ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos)] with n hn hpos hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact (variance_sampleKuramotoEnergy_le hn ⟨hpos, hlt.le⟩ hu hper).trans_eq
    (by field_simp [hn_pos.ne', hpos.ne'])

/-- **Proposition 3.1 (`\label{conv.grad}`, `derivWithin` form)**: in-probability continuum limit of
`sampleKuramotoEnergy n (ε n) u` to `(1 / (24 * π)) * ∫_0^{2π} (derivWithin u [0, 2π] x) ^ 2 dx`. -/
theorem tendsto_measureReal_abs_sampleKuramotoEnergy_sub {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | δ ≤ |sampleKuramotoEnergy n (ε n) u ω -
        (1 / (24 * Real.pi)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), (derivWithin u (Set.Icc 0 (2 * Real.pi)) x) ^ 2|})
      atTop (𝓝 0) := by
  rw [integral_derivWithin_sq_eq_integral_deriv_sq]
  set L := (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)) := hu.of_le one_le_two
  have hvar := (tendsto_variance_sampleKuramotoEnergy_zero hε_sq hε_log hu1 hper).div_const
    ((δ / 2) ^ 2)
  rw [zero_div] at hvar
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_integral_sampleKuramotoEnergy hε_sq hε_log hu hper)).eventually
    (gt_mem_nhds (half_pos hδ))] with n hmean_lt
  rw [Real.norm_eq_abs] at hmean_lt
  have hsub : {ω | δ ≤ |sampleKuramotoEnergy n (ε n) u ω - L|} ⊆
      {ω | δ / 2 ≤ |sampleKuramotoEnergy n (ε n) u ω -
        (circleSampleMeasure n)[sampleKuramotoEnergy n (ε n) u]|} := fun ω hω ↦ by
    have htri := abs_sub_le (sampleKuramotoEnergy n (ε n) u ω)
      ((circleSampleMeasure n)[sampleKuramotoEnergy n (ε n) u]) L
    change δ ≤ _ at hω; change δ / 2 ≤ _; linarith
  refine (measureReal_mono hsub).trans ?_; rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq (memLp_sampleKuramotoEnergy n (ε n) hu1.continuousOn) (half_pos hδ))

/-- **Proposition 3.1 (`\label{conv.grad}`, `deriv` form)**: in-probability continuum limit of
`sampleKuramotoEnergy n (ε n) u` to `(1 / (24 * π)) * ∫_0^{2π} (deriv u x) ^ 2 dx`. -/
theorem tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | δ ≤ |sampleKuramotoEnergy n (ε n) u ω -
        (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2|})
      atTop (𝓝 0) := by
  rw [← integral_derivWithin_sq_eq_integral_deriv_sq]
  exact tendsto_measureReal_abs_sampleKuramotoEnergy_sub hε_sq hε_log hu hper hδ

/-- **Proposition 3.1 on counterclockwise-sorted circle samples**. -/
theorem tendsto_measureReal_abs_sampleKuramotoEnergy_sortedCircleSample_sub {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | δ ≤ |sampleKuramotoEnergy n (ε n) u (sortedCircleSample ω) -
        (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2|})
      atTop (𝓝 0) := by
  simp_rw [sampleKuramotoEnergy_sortedCircleSample]
  exact tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv hε_sq hε_log hu hper hδ

/-- **Continuum limit of the Poissonized Kuramoto energy in probability**. -/
theorem tendsto_measureReal_abs_poissonKuramotoEnergy_sub {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (poissonProcessMeasure n).real
      {p | δ ≤ |poissonKuramotoEnergy n (ε n) u p -
        (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2|})
      atTop (𝓝 0) := by
  set L := (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)) := hu.of_le one_le_two
  have hsum0 := (tendsto_measureReal_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy hε_sq
    hε_log hu1 hper (half_pos hδ)).add
    (tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv hε_sq hε_log hu hper (half_pos hδ))
  rw [add_zero] at hsum0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  let proj : PoissonCircleSpace → (Fin n → Circle2Pi) := fun p i ↦ p.1.2 i.val
  have hmp : MeasurePreserving proj (poissonProcessMeasure n) (circleSampleMeasure n) := by
    have hfst : MeasurePreserving Prod.fst (poissonProcessMeasure n)
        ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) :=
      by rw [poissonProcessMeasure_def]; exact measurePreserving_fst
    exact (measurePreserving_prefix_infiniteCircleMeasure n).comp (measurePreserving_snd.comp hfst)
  let S : Set (Fin n → Circle2Pi) := {ω | δ / 2 ≤ |sampleKuramotoEnergy n (ε n) u ω - L|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      ((measurable_sampleKuramotoEnergy n (ε n) hu1.continuousOn).sub measurable_const))
  have hsub : {p | δ ≤ |poissonKuramotoEnergy n (ε n) u p - L|} ⊆
      {p | δ / 2 ≤ |poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2|} ∪
        proj ⁻¹' S := fun p hp ↦ by
    have htri := abs_sub_le (poissonKuramotoEnergy n (ε n) u p)
      (prefixKuramotoEnergy n n (ε n) u p.1.2) L
    by_cases h1 : δ / 2 ≤
        |poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2|
    · exact Or.inl h1
    · refine Or.inr ?_; change δ / 2 ≤ |sampleKuramotoEnergy n (ε n) u (proj p) - L|
      rw [← prefixKuramotoEnergy_self n (ε n) u p.1.2]; change δ ≤ _ at hp; linarith
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_eq ?_
  rw [measureReal_def, measureReal_def, hmp.measure_preimage hS_meas.nullMeasurableSet]; rfl

/-- **Variance decay of the `n`-term average of `poissonVertexSum`** from Lemma 3.2. -/
theorem variance_avg_poissonVertexSum_tendsto_zero {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Tendsto (fun n : ℕ ↦ Var[fun p ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, poissonVertexSum n (ε n) u i p;
        poissonProcessMeasure n]) atTop (𝓝 0) := by
  have hub : Tendsto (fun n : ℕ ↦ (derivSqSup u) ^ 2 * (n : ℝ)⁻¹ +
      (4 * (derivSqSup u) ^ 2 / Real.pi) * ε n) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      ((derivSqSup u) ^ 2)).add
      ((tendsto_zero_of_regime hε_sq).const_mul (4 * (derivSqSup u) ^ 2 / Real.pi))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    eventually_integral_sq_poissonVertexSum_le hε_sq hε_log hu hper,
    eventually_abs_covariance_poissonVertexSum_le hε_sq hε_log hu hper] with n hn hpos hsq hcov
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [show (fun p ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, poissonVertexSum n (ε n) u i p) =
      fun p ↦ (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, poissonVertexSum n (ε n) u i) p by
    ext p; rw [Finset.sum_apply], variance_const_mul]
  refine (mul_le_mul_of_nonneg_left (variance_sum_range_le (by positivity)
    (fun i _ ↦ memLp_poissonVertexSum n (ε n) hu.continuousOn i) (fun i _ ↦ hsq i)
    (fun _ _ _ _ hij ↦ (le_abs_self _).trans (hcov hij))) (sq_nonneg _)).trans_eq ?_
  field_simp [hn_pos.ne', Real.pi_ne_zero]

/-- **Lemma 3.3**: in-probability convergence of the Poissonized vertex-sum average
`(1 / n) * ∑ i ∈ range p.1.1, Z_i^n` to `(1 / (12 * π)) * ∫_0^{2π} (deriv u x) ^ 2 dx`. -/
theorem tendsto_measureReal_abs_avg_poissonVertexSum_sub {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (poissonProcessMeasure n).real
      {p | δ ≤ |(1 / (n : ℝ)) * (∑ i ∈ Finset.range p.1.1, poissonVertexSum n (ε n) u i p) -
        (1 / (12 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2|})
      atTop (𝓝 0) := by
  refine (tendsto_measureReal_abs_poissonKuramotoEnergy_sub hε_sq hε_log hu hper
    (half_pos hδ)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  congr 1; ext p
  have h2 := poissonKuramotoEnergy_eq_half_sum_poissonVertexSum (by omega : n ≠ 0) (ε n) u p
  have hmul : (1 / (n : ℝ)) * (∑ i ∈ Finset.range p.1.1, poissonVertexSum n (ε n) u i p) =
      2 * poissonKuramotoEnergy n (ε n) u p := by rw [h2]; ring
  change (δ / 2 ≤ _) ↔ (δ ≤ _)
  rw [hmul, show 2 * poissonKuramotoEnergy n (ε n) u p -
      (1 / (12 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2 =
      2 * (poissonKuramotoEnergy n (ε n) u p -
        (1 / (24 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith

/-- **Twisted-state continuum energy limit (`u_q(x) = q * x`, lines 611–614)**: limit
`q ^ 2 / 12`. -/
theorem tendsto_measureReal_abs_sampleKuramotoEnergy_twisted_sub {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    (q : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | δ ≤ |sampleKuramotoEnergy n (ε n) (fun x : ℝ ↦ (q : ℝ) * x) ω - (q : ℝ) ^ 2 / 12|})
      atTop (𝓝 0) := by
  have hu : ContDiffOn ℝ 2 (fun x : ℝ ↦ (q : ℝ) * x) (Set.Icc 0 (2 * Real.pi)) := by fun_prop
  have hper : Circle.exp ((q : ℝ) * (2 * Real.pi)) = Circle.exp ((q : ℝ) * 0) := by
    rw [Circle.exp_int_mul_two_pi, mul_zero, Circle.exp_zero]
  have hint : (1 / (24 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), (deriv (fun y : ℝ ↦ (q : ℝ) * y) x) ^ 2) =
      (q : ℝ) ^ 2 / 12 := by
    rw [show (fun x : ℝ ↦ (deriv (fun y : ℝ ↦ (q : ℝ) * y) x) ^ 2) = fun _ ↦ (q : ℝ) ^ 2 by
        ext x; rw [((hasDerivAt_id' x).const_mul (q : ℝ)).deriv, mul_one],
      intervalIntegral.integral_const, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring
  rw [← hint]
  exact tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv hε_sq hε_log hu hper hδ

/-! ### 5. Compiling counterexamples for the Proposition 3.1 prefactor and periodicity errata -/

private lemma false_of_tendsto_zero_cover {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {A B : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 0))
    (hcov : ∀ n ω, ω ∈ A n ∨ ω ∈ B n) : False := by
  have hsum := hA.add hB; rw [add_zero] at hsum
  have hge1 : ∀ n, (1 : ℝ) ≤ (μ n).real (A n) + (μ n).real (B n) := fun n ↦ by
    rw [← probReal_univ (μ := μ n)]
    exact (measureReal_mono fun ω _ ↦ hcov n ω).trans (measureReal_union_le _ _)
  linarith [ge_of_tendsto hsum (Eventually.of_forall hge1)]

/-- **Erratum 1 counterexample (Proposition 3.1 prefactor)**: for `u = id` and `ε_n = n ^ (-3 / 4)`,
`sampleKuramotoEnergy n (ε_n) id` does NOT converge in probability to
`(1 / (12 * π)) * ∫_0^{2π} (deriv id x) ^ 2 dx` (`= 1 / 6`), because its true limit is `1 / 12`. -/
theorem not_tendsto_sampleKuramotoEnergy_id_one_div_twelve_pi :
    ∃ δ > 0, ¬ Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | δ ≤ |sampleKuramotoEnergy n ((n : ℝ) ^ (-(3 / 4 : ℝ))) id ω -
        (1 / (12 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv id x) ^ 2|})
      atTop (𝓝 0) := by
  refine ⟨1 / 30, by norm_num, fun hwrong ↦ ?_⟩
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))
  have htrue : Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | (1 / 30 : ℝ) ≤ |sampleKuramotoEnergy n (ε n) id ω - 1 / 12|}) atTop (𝓝 0) := by
    have h1 := tendsto_measureReal_abs_sampleKuramotoEnergy_twisted_sub
      tendsto_mul_rpow_neg_three_quarters_sq_zero
      tendsto_mul_rpow_neg_three_quarters_div_log_atTop 1 (δ := 1 / 30) (by norm_num)
    have hid : (fun x : ℝ ↦ ((1 : ℤ) : ℝ) * x) = id := by ext x; simp
    norm_num [hid] at h1; exact h1
  have hval : (1 / (12 * Real.pi)) * (∫ x in (0 : ℝ)..(2 * Real.pi), (deriv id x) ^ 2) = 1 / 6 := by
    rw [show (fun x : ℝ ↦ (deriv id x) ^ 2) = fun _ ↦ 1 by
        ext x; rw [(hasDerivAt_id x).deriv]; ring,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    field_simp [Real.pi_ne_zero]; ring
  rw [hval] at hwrong
  exact false_of_tendsto_zero_cover circleSampleMeasure htrue hwrong fun n ω ↦ by
    by_cases h : (1 / 30 : ℝ) ≤ |sampleKuramotoEnergy n (ε n) id ω - 1 / 12|
    · exact Or.inl h
    · refine Or.inr ?_; change (1 / 30 : ℝ) ≤ |sampleKuramotoEnergy n (ε n) id ω - 1 / 6|
      have htri := abs_sub_le (1 / 6 : ℝ) (sampleKuramotoEnergy n (ε n) id ω) (1 / 12 : ℝ)
      rw [abs_sub_comm (1 / 6 : ℝ) (sampleKuramotoEnergy n (ε n) id ω)] at htri
      norm_num at htri; linarith [not_le.mp h]

private lemma half_id_arc_edgeTerm_ge_one {r : ℝ} (hr0 : 0 < r) (hr_pi : r ≤ Real.pi / 2)
    {x y : Circle2Pi} (hx : angleRep (x - 0) ∈ Set.Ioo 0 (r / 3))
    (hy : angleRep (y - ((-(r / 3) : ℝ) : Circle2Pi)) ∈ Set.Ioo 0 (r / 3)) :
    x ≠ y ∧ 1 ≤ edgeTerm r (fun t : ℝ ↦ t / 2) x y := by
  rw [sub_zero] at hx
  set α := angleRep x; set β := angleRep y
  have hβ_Ico : β ∈ Set.Ico 0 (2 * Real.pi) := angleRep_mem_Ico y
  have hβ_gt : 2 * Real.pi - r / 3 < β := by
    by_contra hnot; have hle := not_lt.mp hnot
    have hsh : y - ((-(r / 3) : ℝ) : Circle2Pi) = ((β + r / 3 : ℝ) : Circle2Pi) := by
      conv_lhs => rw [← coe_angleRep y]
      rw [← QuotientAddGroup.mk_sub]; congr 1; ring
    rw [hsh] at hy
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [show β + r / 3 = 2 * Real.pi by linarith, AddCircle.coe_period (2 * Real.pi),
        angleRep_zero] at hy; exact lt_irrefl 0 hy.1
    · rw [angleRep_coe_of_mem ⟨by linarith [hβ_Ico.1], by linarith⟩] at hy
      linarith [hβ_Ico.1, hy.2]
  set θ := α + (2 * Real.pi - β)
  have hθ_pos : 0 < θ := by linarith [hx.1, hβ_Ico.2]
  have hθ_lt : θ < 2 * r / 3 := by linarith [hx.2, hβ_gt]
  have hdist : dist x y < r := by
    have hxy_coe : x - y = ((θ : ℝ) : Circle2Pi) := by
      calc x - y = ((α : ℝ) : Circle2Pi) +
              (((2 * Real.pi : ℝ) : Circle2Pi) - ((β : ℝ) : Circle2Pi)) := by
            rw [coe_angleRep x, coe_angleRep y, AddCircle.coe_period (2 * Real.pi)]; abel
        _ = ((θ : ℝ) : Circle2Pi) := by rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
    rw [dist_eq_norm, hxy_coe, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
    · rw [abs_of_pos hθ_pos]; linarith
    · rw [abs_of_pos hθ_pos, abs_of_pos Real.two_pi_pos]; linarith
  refine ⟨fun hxy ↦ by subst hxy; linarith [hx.2], ?_⟩
  rw [edgeTerm_def]; simp only [hdist, ↓reduceIte]
  rw [show β / 2 - α / 2 = Real.pi - θ / 2 by dsimp only [θ]; ring, Real.cos_pi_sub]
  linarith [Real.cos_nonneg_of_mem_Icc (x := θ / 2) ⟨by linarith, by linarith⟩]

/-- **Erratum 2 counterexample (`u(x) = x / 2` diverges to `+∞` in probability)** when circle
compatibility `Circle.exp (u (2 * π)) = Circle.exp (u 0)` is omitted. -/
theorem tendsto_sampleKuramotoEnergy_half_id_atTop_in_prob (M : ℝ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | sampleKuramotoEnergy n ((n : ℝ) ^ (-(3 / 4 : ℝ))) (fun x : ℝ ↦ x / 2) ω ≤ M})
      atTop (𝓝 0) := by
  classical
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))
  let u : ℝ → ℝ := fun x ↦ x / 2
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  have hε_log := tendsto_mul_rpow_neg_three_quarters_div_log_atTop
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_regime tendsto_mul_rpow_neg_three_quarters_sq_zero
  have htail0 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) * ε n / (48 * Real.pi))))
      atTop (𝓝 0) := by
    have htop := (tendsto_mul_atTop_of_regime hε_log).atTop_mul_const
      (by positivity : 0 < (48 * Real.pi)⁻¹)
    dsimp only [ε]
    simpa [Function.comp_def, div_eq_mul_inv] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)).const_mul 2
  have hinv_top : Tendsto (fun n : ℕ ↦ 1 / (288 * Real.pi * ε n)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hε0.const_mul (288 * Real.pi))
      ((eventually_pos_of_regime hε_log).mono fun _ hpos ↦ mul_pos (by positivity) hpos))).congr
      fun _ ↦ (one_div _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    hε0.eventually (gt_mem_nhds (half_pos Real.pi_pos)),
    hinv_top.eventually_gt_atTop M] with n hn hr0 hr_pi hM_lt
  let arc (z : Circle2Pi) : Set Circle2Pi := {x | angleRep (x - z) ∈ Set.Ioo 0 (ε n / 3)}
  let tailEv (z : Circle2Pi) : Set (Fin n → Circle2Pi) :=
    {ω | (#(Finset.univ.filter fun i : Fin n ↦ ω i ∈ arc z) : ℝ) ≤
      (1 - 1 / 2) * (Fintype.card (Fin n) * μ.real (arc z))}
  have harc_μ : ∀ z, μ.real (arc z) = ε n / (6 * Real.pi) := fun z ↦
    (haarAddCircle_real_angleRep_sub_mem_Ioo z ⟨by positivity, by linarith⟩).trans (by ring)
  have htail_bd : ∀ z, (circleSampleMeasure n).real (tailEv z) ≤
      Real.exp (-((n : ℝ) * ε n / (48 * Real.pi))) := fun z ↦ by
    rw [circleSampleMeasure_def]
    have hbd := ProbabilityTheory.measureReal_card_filter_mem_le_one_sub_mul_le_exp (ι := Fin n) μ
      (s := arc z) (measurableSet_angleRep_sub_mem_Ioo z (ε n / 3)) (δ := 1 / 2) (by norm_num)
    rw [Fintype.card_fin, harc_μ z] at hbd
    refine (le_of_eq ?_).trans (hbd.trans_eq (by congr 1; ring))
    congr 1; ext ω; change (_ ≤ _) ↔ (_ ≤ _); simp only [Fintype.card_fin, harc_μ z]
  let zB : Circle2Pi := ((-(ε n / 3) : ℝ) : Circle2Pi)
  have hsub : {ω | sampleKuramotoEnergy n (ε n) u ω ≤ M} ⊆ tailEv 0 ∪ tailEv zB := fun ω hω ↦ by
    by_contra hnot; rcases not_or.mp hnot with ⟨hnA, hnB⟩
    have hcard_gt : ∀ z, ω ∉ tailEv z →
        (n : ℝ) * ε n / (12 * Real.pi) <
          (#(Finset.univ.filter fun i : Fin n ↦ ω i ∈ arc z) : ℝ) := fun z hnz ↦ by
      change ¬ _ ≤ _ at hnz; have hlt := not_le.mp hnz; rw [Fintype.card_fin, harc_μ z] at hlt
      linarith [show (1 - 1 / 2 : ℝ) * ((n : ℝ) * (ε n / (6 * Real.pi))) =
        (n : ℝ) * ε n / (12 * Real.pi) by ring]
    let SA := Finset.univ.filter (fun i : Fin n ↦ ω i ∈ arc 0)
    let SB := Finset.univ.filter (fun i : Fin n ↦ ω i ∈ arc zB)
    have hprod_sub : SA ×ˢ SB ⊆ (Finset.univ : Finset (Fin n)).offDiag := fun ⟨i, j⟩ hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨hiA, hjB⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, fun h ↦
        (half_id_arc_edgeTerm_ge_one hr0 hr_pi.le (Finset.mem_filter.mp hiA).2
          (Finset.mem_filter.mp hjB).2).1 (h ▸ rfl)⟩
    have hsum_ge : (#SA : ℝ) * (#SB : ℝ) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, edgeTerm (ε n) u (ω p.1) (ω p.2) := by
      calc (#SA : ℝ) * (#SB : ℝ) = ∑ _p ∈ SA ×ˢ SB, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, mul_one]
        _ ≤ ∑ p ∈ SA ×ˢ SB, edgeTerm (ε n) u (ω p.1) (ω p.2) := Finset.sum_le_sum fun ⟨i, j⟩ hij ↦
            (half_id_arc_edgeTerm_ge_one hr0 hr_pi.le
              (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
              (Finset.mem_filter.mp (Finset.mem_product.mp hij).2).2).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hprod_sub fun _ _ _ ↦
            edgeTerm_nonneg _ _ _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hE_ge : 1 / (288 * Real.pi * ε n) ≤ sampleKuramotoEnergy n (ε n) u ω := by
      rw [sampleKuramotoEnergy_eq_offDiag_sum, kuramotoScale_def]
      calc 1 / (288 * Real.pi * ε n) = (Real.pi / ((n : ℝ) ^ 2 * ε n ^ 3) / 2) *
              (((n : ℝ) * ε n / (12 * Real.pi)) * ((n : ℝ) * ε n / (12 * Real.pi))) := by
            field_simp [hn_pos.ne', hr0.ne', Real.pi_ne_zero]; ring
        _ ≤ (Real.pi / ((n : ℝ) ^ 2 * ε n ^ 3) / 2) * ((#SA : ℝ) * (#SB : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hcard_gt 0 hnA).le (hcard_gt zB hnB).le
              (by positivity) (by positivity)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith [show sampleKuramotoEnergy n (ε n) u ω ≤ M from hω]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith [htail_bd 0, htail_bd zB])

/-- **Erratum 2 corollary**: `sampleKuramotoEnergy n (n ^ (-3 / 4)) (fun x ↦ x / 2)` does not
converge in `(circleSampleMeasure n)`-probability to any finite real number `L`. -/
theorem not_exists_tendsto_sampleKuramotoEnergy_half_id :
    ¬ ∃ L : ℝ, ∀ δ > 0, Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | δ ≤ |sampleKuramotoEnergy n ((n : ℝ) ^ (-(3 / 4 : ℝ))) (fun x : ℝ ↦ x / 2) ω - L|})
      atTop (𝓝 0) := by
  rintro ⟨L, hL⟩
  exact false_of_tendsto_zero_cover circleSampleMeasure (hL 1 one_pos)
    (tendsto_sampleKuramotoEnergy_half_id_atTop_in_prob (L + 1)) fun n ω ↦ by
      by_cases h : 1 ≤
          |sampleKuramotoEnergy n ((n : ℝ) ^ (-(3 / 4 : ℝ))) (fun x : ℝ ↦ x / 2) ω - L|
      · exact Or.inl h
      · refine Or.inr ?_; change _ ≤ L + 1; linarith [(abs_lt.mp (not_le.mp h)).2]

end Papers.arxiv_2402_06744
