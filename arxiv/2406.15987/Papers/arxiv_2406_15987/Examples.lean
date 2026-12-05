module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2406_15987.Defs

import PaperLib.Probability.PopoviciuVariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Generalized Measures of Population Synchrony: Example State Spaces

Examples of population synchrony normalization constants, maximal-variance distributions, and
explicit synchrony computations from Section 4 (`\label{sec:examples}`, Examples 1–3) of
Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of
Population Synchrony* (`arXiv:2406.15987v1`).

## Main declarations

- Example 1: `frechetVariance_Icc_le`,
  `frechetVariance_Icc_eq_iff`, `syncNormConst_Icc`, `uniformIccMeasure`,
  `frechetVariance_uniformIcc`, and `populationSynchrony_uniformIcc`.
- Example 2: `hypercube`, `isCompact_hypercube`,
  `frechetVariance_hypercube_le`, `hypercubeCornersUniform`,
  `frechetVariance_hypercubeCornersUniform`, and `syncNormConst_hypercube`.
- Example 3: `dist_unitAddCircle_coe`,
  `dist_unitAddCircle_coe_Icc`, `dist_unitAddCircle_le_half`, `integral_dist_sq_haarAddCircle`,
  `frechetVariance_haarAddCircle`, `frechetVariance_unitAddCircle_le`,
  `frechetVariance_unitAddCircle_eq_iff`, `syncNormConst_unitAddCircle`, and
  `syncNormConst_unitAddCircle_sq`.

## Source correspondence

- Example 1 (Compact Intervals, lines 373–380):
  `frechetVariance_Icc_le`, `frechetVariance_Icc_eq_iff`, `syncNormConst_Icc`,
  `uniformIccMeasure`, `frechetVariance_uniformIcc`, `populationSynchrony_uniformIcc`.
- Example 2 (Compact Subsets of $\mathbb{R}^n$, lines 396–408):
  `hypercube`, `isCompact_hypercube`, `frechetVariance_hypercube_le`, `hypercubeCornersUniform`,
  `frechetVariance_hypercubeCornersUniform`, `syncNormConst_hypercube`.
- Example 3 (The Circle, Proposition 5, lines 452–466):
  `dist_unitAddCircle_coe`, `dist_unitAddCircle_coe_Icc`, `dist_unitAddCircle_le_half`,
  `integral_dist_sq_haarAddCircle`, `frechetVariance_haarAddCircle`,
  `frechetVariance_unitAddCircle_le`, `frechetVariance_unitAddCircle_eq_iff`,
  `syncNormConst_unitAddCircle`, `syncNormConst_unitAddCircle_sq`.

## Formalization Notes

- Example 1 (`\label{exp:compact_interval}`, `arXiv:2406.15987v1`, line 378): for the uniform
  distribution $\pi$ on $[a, b]$ with $a < b$, the paper correctly obtains
  $\mathrm{Var}(\pi) = (b - a)^2 / 12$ and $\nu_{[a, b]} = (b - a) / 2$, but states
  $F(\pi) = (\sqrt{3} - 1) / 3$; substituting $\mathrm{Var}(\pi)^{1/2} = (b - a) / (2\sqrt{3})$
  into Eq. `\eqref{eq:synchrony}` gives
  $F_{[a, b]}(\pi) = 1 - 1 / \sqrt{3} = (\sqrt{3} - 1) / \sqrt{3}$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2406_15987

section VarianceHelpers

private lemma integrable_of_continuous {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_sub_const_sq_eq_variance_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂μ = Var[X; μ] + (μ[X] - c) ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hfun : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ X ω ^ 2 - (2 * c) * X ω + c ^ 2 := by
    ext ω; ring
  rw [hfun,
    integral_add (f := fun ω ↦ X ω ^ 2 - (2 * c) * X ω) (g := fun _ ↦ c ^ 2)
      (hX2.sub (hX1.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub hX2 (hX1.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
    one_smul, ProbabilityTheory.variance_eq_sub hX]
  change μ[X ^ 2] - (2 * c) * μ[X] + c ^ 2 = (μ[X ^ 2] - μ[X] ^ 2) + (μ[X] - c) ^ 2
  ring

private lemma integral_mem_Icc_of_forall_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {a b : ℝ} (hmem : ∀ ω, X ω ∈ Set.Icc a b) :
    ∫ ω, X ω ∂μ ∈ Set.Icc a b :=
  ⟨by simpa using integral_mono (integrable_const a) hX fun ω ↦ (hmem ω).1,
   by simpa using integral_mono hX (integrable_const b) fun ω ↦ (hmem ω).2⟩

end VarianceHelpers

section CompactInterval

private lemma memLp_subtype_Icc {a b : ℝ} (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ] :
    MemLp (Subtype.val : Set.Icc a b → ℝ) 2 μ :=
  memLp_of_bounded (Filter.Eventually.of_forall fun x ↦ x.2)
    continuous_subtype_val.aestronglyMeasurable 2

private lemma frechetVariance_Icc_eq_variance {a b : ℝ} (hab : a ≤ b)
    (π : ProbabilityMeasure (Set.Icc a b)) :
    frechetVariance (π : Measure (Set.Icc a b)) =
      Var[(Subtype.val : Set.Icc a b → ℝ); (π : Measure (Set.Icc a b))] := by
  let μ := (π : Measure (Set.Icc a b))
  have hm_mem : ∫ x : Set.Icc a b, (x : ℝ) ∂μ ∈ Set.Icc a b :=
    integral_mem_Icc_of_forall_mem_Icc μ (integrable_of_continuous μ continuous_subtype_val)
      fun x ↦ x.2
  let mPt : Set.Icc a b := ⟨∫ x : Set.Icc a b, (x : ℝ) ∂μ, hm_mem⟩
  have hmemLp : MemLp (Subtype.val : Set.Icc a b → ℝ) 2 μ := memLp_subtype_Icc μ
  have hint_eq (α : Set.Icc a b) :
      ∫ x : Set.Icc a b, dist x α ^ 2 ∂μ =
        Var[(Subtype.val : Set.Icc a b → ℝ); μ] + (μ[Subtype.val] - (α : ℝ)) ^ 2 := by
    have hdist : (fun x : Set.Icc a b ↦ dist x α ^ 2) =
        fun x : Set.Icc a b ↦ ((x : ℝ) - (α : ℝ)) ^ 2 := by
      ext x; rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
    rw [hdist]
    exact integral_sub_const_sq_eq_variance_add μ hmemLp (α : ℝ)
  have hm_eq : ∫ x : Set.Icc a b, dist x mPt ^ 2 ∂μ =
      Var[(Subtype.val : Set.Icc a b → ℝ); μ] := by
    rw [hint_eq mPt]; simp [mPt]
  refine le_antisymm ((frechetVariance_le_integral μ mPt).trans_eq hm_eq) ?_
  have : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  rw [frechetVariance_def]
  refine le_ciInf fun α ↦ ?_
  rw [hint_eq α]
  linarith [sq_nonneg (μ[Subtype.val] - (α : ℝ))]

/-- **Example 1**: For any probability measure `π` on a compact
interval `[a, b]` (`a ≤ b`), `frechetVariance π ≤ (b - a) ^ 2 / 4` (Popoviciu's inequality). -/
theorem frechetVariance_Icc_le {a b : ℝ} (hab : a ≤ b) (π : ProbabilityMeasure (Set.Icc a b)) :
    frechetVariance (π : Measure (Set.Icc a b)) ≤ (b - a) ^ 2 / 4 := by
  let μ := (π : Measure (Set.Icc a b))
  rw [frechetVariance_Icc_eq_variance hab π]
  have hbound : Var[(Subtype.val : Set.Icc a b → ℝ); μ] ≤ ((b - a) / 2) ^ 2 :=
    ProbabilityTheory.variance_le_sq_of_bounded
      (Filter.Eventually.of_forall fun x : Set.Icc a b ↦ x.2)
      measurable_subtype_coe.aemeasurable
  linarith [show ((b - a) / 2) ^ 2 = (b - a) ^ 2 / 4 by ring]

/-- **Example 1**: For `a < b`, a probability measure `π` on
`[a, b]` attains the maximal Fréchet variance `(b - a) ^ 2 / 4` if and only if
`π = (1 / 2) δ_a + (1 / 2) δ_b`. -/
theorem frechetVariance_Icc_eq_iff {a b : ℝ} (hab : a < b)
    (π : ProbabilityMeasure (Set.Icc a b)) :
    frechetVariance (π : Measure (Set.Icc a b)) = (b - a) ^ 2 / 4 ↔
      (π : Measure (Set.Icc a b)) =
        (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨a, left_mem_Icc.2 hab.le⟩ +
          (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨b, right_mem_Icc.2 hab.le⟩ := by
  let μ := (π : Measure (Set.Icc a b))
  let a₀ : Set.Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  let b₀ : Set.Icc a b := ⟨b, right_mem_Icc.2 hab.le⟩
  let ν : Measure (Set.Icc a b) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac b₀
  have hne : a₀ ≠ b₀ := fun h ↦ hab.ne (congrArg Subtype.val h)
  rw [frechetVariance_Icc_eq_variance hab.le π,
    show (b - a) ^ 2 / 4 = ((b - a) / 2) ^ 2 by ring,
    ProbabilityTheory.variance_eq_sq_of_bounded_iff hab
      (Filter.Eventually.of_forall fun x : Set.Icc a b ↦ x.2)
      measurable_subtype_coe.aemeasurable]
  have hsetA : {x : Set.Icc a b | (x : ℝ) = a} = {a₀} := by ext x; simp [a₀, Subtype.ext_iff]
  have hsetB : {x : Set.Icc a b | (x : ℝ) = b} = {b₀} := by ext x; simp [b₀, Subtype.ext_iff]
  rw [hsetA, hsetB]
  constructor
  · rintro ⟨ha_half, hb_half⟩
    have hsplit (m : Measure (Set.Icc a b)) [IsProbabilityMeasure m] (ha : m {a₀} = 1 / 2)
        (hb : m {b₀} = 1 / 2) (s : Set (Set.Icc a b)) (hs : MeasurableSet s) :
        m s = m (s ∩ {a₀}) + m (s ∩ {b₀}) := by
      have hm_pair : MeasurableSet ({a₀, b₀} : Set (Set.Icc a b)) :=
        (measurableSet_singleton b₀).insert a₀
      have hpair : m {a₀, b₀} = 1 := by
        rw [show ({a₀, b₀} : Set (Set.Icc a b)) = {a₀} ∪ {b₀} by rfl,
          measure_union (Set.disjoint_singleton.2 hne) (measurableSet_singleton b₀),
          ha, hb, ENNReal.add_halves]
      have hcompl : m ({a₀, b₀}ᶜ) = 0 := by
        have hp := prob_compl_eq_one_sub (μ := m) hm_pair
        rwa [hpair, tsub_self] at hp
      have hdisj : Disjoint (s ∩ {a₀}) (s ∩ {b₀}) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      have hunion : s ∩ {a₀, b₀} = (s ∩ {a₀}) ∪ (s ∩ {b₀}) := by
        ext x; simp [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, and_or_left]
      have hsub : s \ {a₀, b₀} ⊆ ({a₀, b₀}ᶜ) := fun _ hx ↦ hx.2
      have hm := (measure_inter_add_sdiff s hm_pair (μ := m)).symm
      rwa [measure_mono_null hsub hcompl, add_zero, hunion,
        measure_union hdisj (hs.inter (measurableSet_singleton b₀))] at hm
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp only [ν, add_apply, smul_apply, Measure.dirac_apply', MeasurableSet.univ,
        Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1⟩
    refine Measure.ext fun s hs ↦ ?_
    have hpt (p : Set.Icc a b) (hμp : μ {p} = 1 / 2) (hνp : ν {p} = 1 / 2) :
        μ (s ∩ {p}) = ν (s ∩ {p}) := by
      by_cases hmem : p ∈ s
      · simp [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hmem), hμp, hνp]
      · have hempty : s ∩ {p} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hx ↦ hmem (hx.2 ▸ hx.1)
        simp [hempty]
    rw [hsplit μ ha_half hb_half s hs,
      hsplit ν (by simp [ν, hne]) (by simp [ν, hne.symm]) s hs,
      hpt a₀ ha_half (by simp [ν, hne]), hpt b₀ hb_half (by simp [ν, hne.symm])]
  · intro hμ
    exact ⟨by rw [hμ]; simp [a₀, hab.ne], by rw [hμ]; simp [b₀, hab.ne']⟩

/-- **Example 1**: The synchrony normalization constant of the
compact interval `[a, b]` (`a ≤ b`) is `(b - a) / 2`. -/
theorem syncNormConst_Icc {a b : ℝ} (hab : a ≤ b) :
    syncNormConst (Set.Icc a b) = (b - a) / 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [syncNormConst_eq_zero_of_subsingleton]
  · let a₀ : Set.Icc a b := ⟨a, left_mem_Icc.2 hab⟩
    let b₀ : Set.Icc a b := ⟨b, right_mem_Icc.2 hab⟩
    let μstar : Measure (Set.Icc a b) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac a₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac b₀
    have hprob : IsProbabilityMeasure μstar := ⟨by
      simp only [μstar, add_apply, smul_apply, Measure.dirac_apply', MeasurableSet.univ,
        Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1⟩
    let πstar : ProbabilityMeasure (Set.Icc a b) := ⟨μstar, hprob⟩
    have : Nonempty (ProbabilityMeasure (Set.Icc a b)) := ⟨πstar⟩
    have hvar : frechetVariance (πstar : Measure (Set.Icc a b)) = (b - a) ^ 2 / 4 :=
      (frechetVariance_Icc_eq_iff hlt πstar).2 rfl
    have hsqrt_star :
        Real.sqrt (frechetVariance (πstar : Measure (Set.Icc a b))) = (b - a) / 2 := by
      rw [hvar, show (b - a) ^ 2 / 4 = ((b - a) / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    refine le_antisymm ?_ (hsqrt_star ▸ sqrt_frechetVariance_le_syncNormConst πstar)
    rw [syncNormConst_def]
    refine ciSup_le fun π ↦ ?_
    calc Real.sqrt (frechetVariance (π : Measure (Set.Icc a b)))
        ≤ Real.sqrt (((b - a) / 2) ^ 2) :=
          Real.sqrt_le_sqrt ((frechetVariance_Icc_le hab π).trans_eq (by ring))
      _ = (b - a) / 2 := Real.sqrt_sq (by linarith)

/-- Uniform probability measure on a nondegenerate compact interval `[a, b]` (`a < b`). -/
def uniformIccMeasure (a b : ℝ) (hab : a < b) : ProbabilityMeasure (Set.Icc a b) :=
  ⟨(ENNReal.ofReal (b - a))⁻¹ • volume.comap (Subtype.val : Set.Icc a b → ℝ), ⟨by
    have hlen : 0 < b - a := sub_pos.2 hab
    have hvol :
        (volume.comap (Subtype.val : Set.Icc a b → ℝ)) Set.univ = ENNReal.ofReal (b - a) := by
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
        Subtype.range_coe, Real.volume_Icc]
    rw [smul_apply, hvol, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hlen).ne' ENNReal.ofReal_ne_top]⟩⟩

/-- Definitional unfolding of `uniformIccMeasure`. -/
theorem uniformIccMeasure_def (a b : ℝ) (hab : a < b) :
    (uniformIccMeasure a b hab : Measure (Set.Icc a b)) =
      (ENNReal.ofReal (b - a))⁻¹ • volume.comap (Subtype.val : Set.Icc a b → ℝ) := by
  rfl

private lemma integral_uniformIccMeasure {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ x : Set.Icc a b, f (x : ℝ) ∂(uniformIccMeasure a b hab : Measure (Set.Icc a b)) =
      (b - a)⁻¹ * ∫ x in a..b, f x := by
  have hlen : 0 < b - a := sub_pos.2 hab
  have hmap :
      (uniformIccMeasure a b hab : Measure (Set.Icc a b)).map (Subtype.val : Set.Icc a b → ℝ) =
        (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) := by
    rw [uniformIccMeasure_def, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      map_comap_subtype_coe measurableSet_Icc]
  have hf_int :
      Integrable f ((uniformIccMeasure a b hab : Measure (Set.Icc a b)).map Subtype.val) := by
    rw [hmap]
    exact hf.integrableOn_Icc.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlen).ne')
  have heq :
      ∫ x : Set.Icc a b, f (x : ℝ) ∂(uniformIccMeasure a b hab : Measure (Set.Icc a b)) =
        ∫ x : ℝ, f x ∂((uniformIccMeasure a b hab : Measure (Set.Icc a b)).map Subtype.val) :=
    (integral_map (μ := (uniformIccMeasure a b hab : Measure (Set.Icc a b)))
      measurable_subtype_coe.aemeasurable hf_int.aestronglyMeasurable).symm
  rw [heq, hmap, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hlen.le,
    smul_eq_mul, intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]

/-- **Example 1**: The uniform distribution on `[a, b]` (`a < b`)
has Fréchet variance `(b - a) ^ 2 / 12`. -/
theorem frechetVariance_uniformIcc {a b : ℝ} (hab : a < b) :
    frechetVariance (uniformIccMeasure a b hab : Measure (Set.Icc a b)) = (b - a) ^ 2 / 12 := by
  let μ := (uniformIccMeasure a b hab : Measure (Set.Icc a b))
  have hlen : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hmean : ∫ x : Set.Icc a b, (x : ℝ) ∂μ = (a + b) / 2 := by
    rw [integral_uniformIccMeasure hab (fun x : ℝ ↦ x) continuousOn_id, integral_id]
    field_simp [hlen]; ring
  have hsq : ∫ x : Set.Icc a b, (x : ℝ) ^ 2 ∂μ = (a ^ 2 + a * b + b ^ 2) / 3 := by
    rw [integral_uniformIccMeasure hab (fun x : ℝ ↦ x ^ 2) (continuous_pow 2).continuousOn,
      integral_pow]
    field_simp [hlen]; ring
  rw [frechetVariance_Icc_eq_variance hab.le (uniformIccMeasure a b hab),
    ProbabilityTheory.variance_eq_sub (memLp_subtype_Icc μ)]
  change (∫ x : Set.Icc a b, (x : ℝ) ^ 2 ∂μ) - (∫ x : Set.Icc a b, (x : ℝ) ∂μ) ^ 2 = _
  rw [hsq, hmean]; ring

/-- **Example 1**: The uniform distribution on `[a, b]` (`a < b`)
has population synchrony `1 - 1 / Real.sqrt 3` (correcting the source's `(\sqrt{3} - 1) / 3`
formula typo to `(\sqrt{3} - 1) / \sqrt{3} = 1 - 1 / \sqrt{3}`). -/
theorem populationSynchrony_uniformIcc {a b : ℝ} (hab : a < b) :
    populationSynchrony (uniformIccMeasure a b hab : Measure (Set.Icc a b)) =
      1 - 1 / Real.sqrt 3 := by
  have hlen : 0 < b - a := sub_pos.2 hab
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [populationSynchrony_eq_one_sub, frechetVariance_uniformIcc hab, syncNormConst_Icc hab.le,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlen.le, h12]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hlen.ne', hsqrt3]

end CompactInterval

section EuclideanHypercube

/-- The closed `n`-dimensional hypercube `[a, b]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def hypercube (a b : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc a b}

/-- Definitional unfolding of `hypercube`. -/
theorem hypercube_def (a b : ℝ) (n : ℕ) :
    hypercube a b n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc a b} := by
  rfl

/-- Membership characterization for `hypercube`. -/
@[simp]
theorem mem_hypercube_iff {a b : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hypercube a b n ↔ ∀ i, x i ∈ Set.Icc a b := by
  rfl

/-- Every hypercube `[a, b]^n` in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem isCompact_hypercube (a b : ℝ) (n : ℕ) : IsCompact (hypercube a b n) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc a b) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : hypercube a b n =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc a b) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ?_, WithLp.toLp_ofLp 2 x⟩
      intro i _
      exact hx i
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i (Set.mem_univ i)
  rw [himg]
  exact hpi.image (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ)

private def hypercubeCoord {a b : ℝ} {n : ℕ} (i : Fin n) (x : hypercube a b n) : ℝ :=
  (x : EuclideanSpace ℝ (Fin n)) i

private lemma continuous_hypercubeCoord {a b : ℝ} {n : ℕ} (i : Fin n) :
    Continuous (hypercubeCoord (a := a) (b := b) i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val

private lemma integrable_hypercubeCoord {a b : ℝ} {n : ℕ} (μ : Measure (hypercube a b n))
    [IsFiniteMeasure μ] (i : Fin n) :
    Integrable (hypercubeCoord (a := a) (b := b) i) μ :=
  have : CompactSpace (hypercube a b n) :=
    isCompact_iff_compactSpace.mp (isCompact_hypercube a b n)
  integrable_of_continuous μ (continuous_hypercubeCoord i)

private lemma memLp_hypercubeCoord {a b : ℝ} {n : ℕ} (μ : Measure (hypercube a b n))
    [IsFiniteMeasure μ] (i : Fin n) :
    MemLp (hypercubeCoord (a := a) (b := b) i) 2 μ :=
  memLp_of_bounded (Filter.Eventually.of_forall fun x ↦ x.2 i)
    (continuous_hypercubeCoord i).aestronglyMeasurable 2

private lemma frechetVariance_hypercube_eq_sum_variance {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (π : ProbabilityMeasure (hypercube a b n)) :
    frechetVariance (π : Measure (hypercube a b n)) =
      ∑ i : Fin n, Var[hypercubeCoord (a := a) (b := b) i; (π : Measure (hypercube a b n))] := by
  let μ := (π : Measure (hypercube a b n))
  have : CompactSpace (hypercube a b n) :=
    isCompact_iff_compactSpace.mp (isCompact_hypercube a b n)
  have hm_mem : ∀ i : Fin n, ∫ x : hypercube a b n, hypercubeCoord i x ∂μ ∈ Set.Icc a b :=
    fun i ↦ integral_mem_Icc_of_forall_mem_Icc μ (integrable_hypercubeCoord μ i) fun x ↦ x.2 i
  let m : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ ∫ x : hypercube a b n, hypercubeCoord i x ∂μ
  let mPt : hypercube a b n := ⟨m, hm_mem⟩
  have hsq_integrable (α : hypercube a b n) (i : Fin n) :
      Integrable (fun x : hypercube a b n ↦
        (hypercubeCoord i x - (α : EuclideanSpace ℝ (Fin n)) i) ^ 2) μ :=
    integrable_of_continuous μ (((continuous_hypercubeCoord i).sub continuous_const).pow 2)
  have hint_eq (α : hypercube a b n) :
      ∫ x : hypercube a b n, dist x α ^ 2 ∂μ =
        ∑ i : Fin n, (Var[hypercubeCoord (a := a) (b := b) i; μ] +
          (μ[hypercubeCoord i] - (α : EuclideanSpace ℝ (Fin n)) i) ^ 2) := by
    have hdist : (fun x : hypercube a b n ↦ dist x α ^ 2) =
        fun x : hypercube a b n ↦
          ∑ i : Fin n, (hypercubeCoord i x - (α : EuclideanSpace ℝ (Fin n)) i) ^ 2 := by
      ext x
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.dist_eq, sq_abs]
      rfl
    rw [hdist, integral_finsetSum Finset.univ fun i _ ↦ hsq_integrable α i]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_sub_const_sq_eq_variance_add μ (memLp_hypercubeCoord μ i)
        ((α : EuclideanSpace ℝ (Fin n)) i)
  have hm_eq : ∫ x : hypercube a b n, dist x mPt ^ 2 ∂μ =
      ∑ i : Fin n, Var[hypercubeCoord (a := a) (b := b) i; μ] := by
    rw [hint_eq mPt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi : (mPt : EuclideanSpace ℝ (Fin n)) i = μ[hypercubeCoord i] := rfl
    rw [hmi, sub_self, zero_pow two_ne_zero, add_zero]
  refine le_antisymm ((frechetVariance_le_integral μ mPt).trans_eq hm_eq) ?_
  have : Nonempty (hypercube a b n) := ⟨⟨WithLp.toLp 2 (fun _ ↦ a), fun _ ↦ left_mem_Icc.2 hab⟩⟩
  rw [frechetVariance_def]
  refine le_ciInf fun α ↦ ?_
  rw [hint_eq α]
  exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (sq_nonneg _)

/-- **Example 2**: For every `n : ℕ`, `a ≤ b`, and probability
measure `π` on the hypercube `[a, b]^n ⊂ EuclideanSpace ℝ (Fin n)`,
`frechetVariance π ≤ n * (b - a) ^ 2 / 4`. -/
theorem frechetVariance_hypercube_le {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (π : ProbabilityMeasure (hypercube a b n)) :
    frechetVariance (π : Measure (hypercube a b n)) ≤ (n : ℝ) * (b - a) ^ 2 / 4 := by
  let μ := (π : Measure (hypercube a b n))
  rw [frechetVariance_hypercube_eq_sum_variance hab n π]
  calc ∑ i : Fin n, Var[hypercubeCoord (a := a) (b := b) i; μ]
      ≤ ∑ _i : Fin n, ((b - a) / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦
        ProbabilityTheory.variance_le_sq_of_bounded
          (Filter.Eventually.of_forall fun x : hypercube a b n ↦ x.2 i)
          (continuous_hypercubeCoord i).measurable.aemeasurable
    _ = (n : ℝ) * (b - a) ^ 2 / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Corner point of `[a, b]^n` encoded by a Boolean vector `σ : Fin n → Bool`. -/
def hypercubeCorner (a b : ℝ) (hab : a ≤ b) (n : ℕ) (σ : Fin n → Bool) :
    hypercube a b n :=
  ⟨WithLp.toLp 2 (fun i ↦ if σ i then b else a), fun i ↦ by
    dsimp [PiLp.toLp_apply]
    split_ifs
    · exact right_mem_Icc.2 hab
    · exact left_mem_Icc.2 hab⟩

/-- Coercion of `hypercubeCorner` to `EuclideanSpace ℝ (Fin n)`. -/
theorem hypercubeCorner_def (a b : ℝ) (hab : a ≤ b) (n : ℕ) (σ : Fin n → Bool) :
    (hypercubeCorner a b hab n σ : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun i ↦ if σ i then b else a) := by
  rfl

/-- Coordinate evaluation of a hypercube corner. -/
@[simp]
theorem hypercubeCorner_apply (a b : ℝ) (hab : a ≤ b) (n : ℕ) (σ : Fin n → Bool) (i : Fin n) :
    (hypercubeCorner a b hab n σ : EuclideanSpace ℝ (Fin n)) i = if σ i then b else a := by
  rfl

/-- Uniform probability measure concentrating equal mass `2⁻¹ ^ n` on each of the `2 ^ n` corners
of the hypercube `[a, b]^n`. -/
def hypercubeCornersUniform (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    ProbabilityMeasure (hypercube a b n) :=
  ⟨((2 : ℝ≥0∞) ^ n)⁻¹ •
      Measure.sum (fun σ : Fin n → Bool ↦ Measure.dirac (hypercubeCorner a b hab n σ)),
    ⟨by
      have hne : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      have htop : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      rw [smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp [Fintype.card_bool, Fintype.card_fin, ENNReal.inv_mul_cancel hne htop]⟩⟩

/-- Definitional unfolding of `hypercubeCornersUniform`. -/
theorem hypercubeCornersUniform_def (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    (hypercubeCornersUniform a b hab n : Measure (hypercube a b n)) =
      ((2 : ℝ≥0∞) ^ n)⁻¹ •
        Measure.sum (fun σ : Fin n → Bool ↦ Measure.dirac (hypercubeCorner a b hab n σ)) := by
  rfl

private lemma integral_hypercubeCornersUniform {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    {f : hypercube a b n → ℝ} (hf : Continuous f) :
    ∫ x : hypercube a b n, f x ∂(hypercubeCornersUniform a b hab n : Measure (hypercube a b n)) =
      (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, f (hypercubeCorner a b hab n σ) := by
  have : CompactSpace (hypercube a b n) :=
    isCompact_iff_compactSpace.mp (isCompact_hypercube a b n)
  let μsum := Measure.sum fun σ : Fin n → Bool ↦ Measure.dirac (hypercubeCorner a b hab n σ)
  have hfin : IsFiniteMeasure μsum := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]; simp⟩
  have hint_sum : Integrable f μsum := integrable_of_continuous μsum hf
  rw [hypercubeCornersUniform_def, integral_smul_measure, integral_sum_measure hint_sum,
    tsum_fintype, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul,
    inv_pow]
  refine congrArg ((2 ^ n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  exact integral_dirac' f (hypercubeCorner a b hab n σ) hf.stronglyMeasurable

private def flipBoolCoord {n : ℕ} (i : Fin n) (σ : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ if j = i then !(σ j) else σ j

private lemma involutive_flipBoolCoord {n : ℕ} (i : Fin n) :
    Function.Involutive (flipBoolCoord i) := by
  intro σ; ext j
  by_cases hj : j = i
  · subst hj; simp [flipBoolCoord]
  · simp [flipBoolCoord, hj]

/-- **Example 2**: For every `n : ℕ` and `a ≤ b`, the
uniform corner measure `hypercubeCornersUniform a b hab n` attains the maximal Fréchet variance
`n * (b - a) ^ 2 / 4`. -/
theorem frechetVariance_hypercubeCornersUniform {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    frechetVariance (hypercubeCornersUniform a b hab n : Measure (hypercube a b n)) =
      (n : ℝ) * (b - a) ^ 2 / 4 := by
  let μ := (hypercubeCornersUniform a b hab n : Measure (hypercube a b n))
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [frechetVariance_hypercube_eq_sum_variance hab n (hypercubeCornersUniform a b hab n)]
  have hvar (i : Fin n) : Var[hypercubeCoord (a := a) (b := b) i; μ] = (b - a) ^ 2 / 4 := by
    let valσ (σ : Fin n → Bool) : ℝ := if σ i then b else a
    have hmean_double : 2 * ∑ σ : Fin n → Bool, valσ σ = (2 : ℝ) ^ n * (a + b) := by
      have heqv : ∑ σ : Fin n → Bool, valσ (flipBoolCoord i σ) = ∑ σ : Fin n → Bool, valσ σ :=
        Fintype.sum_equiv (involutive_flipBoolCoord i).toPerm
          (fun σ ↦ valσ (flipBoolCoord i σ)) valσ fun _ ↦ rfl
      calc 2 * ∑ σ : Fin n → Bool, valσ σ
          = ∑ σ : Fin n → Bool, valσ σ + ∑ σ : Fin n → Bool, valσ (flipBoolCoord i σ) := by
            rw [heqv, two_mul]
        _ = ∑ σ : Fin n → Bool, (valσ σ + valσ (flipBoolCoord i σ)) :=
            Finset.sum_add_distrib.symm
        _ = ∑ _σ : Fin n → Bool, (a + b) := Finset.sum_congr rfl fun σ _ ↦ by
            dsimp [valσ, flipBoolCoord]; simp only [↓reduceIte]
            cases hσ : σ i <;> simp [add_comm]
        _ = (2 : ℝ) ^ n * (a + b) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hmean : ∫ x : hypercube a b n, hypercubeCoord i x ∂μ = (a + b) / 2 := by
      rw [integral_hypercubeCornersUniform hab n (continuous_hypercubeCoord i)]
      have hcorner (σ : Fin n → Bool) :
          hypercubeCoord (a := a) (b := b) i (hypercubeCorner a b hab n σ) = valσ σ := rfl
      simp_rw [hcorner]
      calc (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, valσ σ
          = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (a + b) / 2) := by congr 1; linarith
        _ = (a + b) / 2 := by rw [inv_pow]; field_simp [h2n]
    have hcont_sq : Continuous fun x : hypercube a b n ↦ (hypercubeCoord i x - (a + b) / 2) ^ 2 :=
      ((continuous_hypercubeCoord i).sub continuous_const).pow 2
    rw [ProbabilityTheory.variance_eq_integral
      (continuous_hypercubeCoord i).measurable.aemeasurable]
    change ∫ x : hypercube a b n, (hypercubeCoord i x - μ[hypercubeCoord i]) ^ 2 ∂μ = _
    rw [show μ[hypercubeCoord i] = (a + b) / 2 from hmean,
      integral_hypercubeCornersUniform hab n hcont_sq]
    have hterm (σ : Fin n → Bool) :
        (hypercubeCoord (a := a) (b := b) i (hypercubeCorner a b hab n σ) - (a + b) / 2) ^ 2 =
          (b - a) ^ 2 / 4 := by
      change (valσ σ - (a + b) / 2) ^ 2 = (b - a) ^ 2 / 4
      dsimp [valσ]
      by_cases hσ : σ i = true <;> simp [hσ] <;> ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    field_simp [h2n]
  rw [Finset.sum_congr rfl fun i _ ↦ hvar i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Example 2**: The synchrony normalization constant of the
hypercube `[a, b]^n` in `EuclideanSpace ℝ (Fin n)` is `Real.sqrt n * (b - a) / 2` for every
`n : ℕ` and `a ≤ b`. -/
theorem syncNormConst_hypercube {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    syncNormConst (hypercube a b n) = Real.sqrt n * (b - a) / 2 := by
  have : CompactSpace (hypercube a b n) :=
    isCompact_iff_compactSpace.mp (isCompact_hypercube a b n)
  let πstar := hypercubeCornersUniform a b hab n
  have : Nonempty (ProbabilityMeasure (hypercube a b n)) := ⟨πstar⟩
  have hsqrt_val : Real.sqrt ((n : ℝ) * (b - a) ^ 2 / 4) = Real.sqrt n * (b - a) / 2 := by
    rw [show (n : ℝ) * (b - a) ^ 2 / 4 = (n : ℝ) * ((b - a) / 2) ^ 2 by ring,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by linarith)]
    ring
  have hsqrt_star :
      Real.sqrt (frechetVariance (πstar : Measure (hypercube a b n))) =
        Real.sqrt n * (b - a) / 2 := by
    rw [frechetVariance_hypercubeCornersUniform hab n, hsqrt_val]
  refine le_antisymm ?_ (hsqrt_star ▸ sqrt_frechetVariance_le_syncNormConst πstar)
  rw [syncNormConst_def]
  refine ciSup_le fun π ↦ ?_
  exact (Real.sqrt_le_sqrt (frechetVariance_hypercube_le hab n π)).trans_eq hsqrt_val

end EuclideanHypercube

section CircleExample

/-- On `UnitAddCircle = AddCircle (1 : ℝ)`, the distance between representatives `x, y ∈ [0, 1]`
equals `min |x - y| (1 - |x - y|)`. -/
theorem dist_unitAddCircle_coe_Icc {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = min |x - y| (1 - |x - y|) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  have hlo : -1 ≤ x - y := by linarith [hx.1, hy.2]
  have hhi : x - y ≤ 1 := by linarith [hx.2, hy.1]
  rcases eq_or_lt_of_le hhi with h1 | hlt1
  · rw [h1]
    simp
  · rcases eq_or_lt_of_le hlo with hm1 | hgtm1
    · rw [← hm1]
      have hf : Int.fract (-1 : ℝ) = 0 := by
        rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.fract_intCast]
      rw [hf]
      norm_num
    · rcases le_or_gt 0 (x - y) with hnn | hneg
      · rw [Int.fract_eq_self.2 ⟨hnn, hlt1⟩, abs_of_nonneg hnn]
      · have hpos1 : 0 ≤ x - y + 1 := by linarith
        have hlt2 : x - y + 1 < 1 := by linarith
        have hfract : Int.fract (x - y) = x - y + 1 := by
          rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨hpos1, hlt2⟩]
        rw [hfract, abs_of_neg hneg]
        simpa [sub_eq_add_neg, add_comm] using min_comm (1 + (x - y)) (-(x - y))

/-- On `UnitAddCircle = AddCircle (1 : ℝ)`, the distance between representatives `x, y ∈ [0, 1)`
equals `min |x - y| (1 - |x - y|)`. -/
theorem dist_unitAddCircle_coe {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = min |x - y| (1 - |x - y|) :=
  dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy)

/-- Any two points on `UnitAddCircle` have distance at most `1 / 2`. -/
theorem dist_unitAddCircle_le_half (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x - y)

private lemma dist_unitAddCircle_coe_zero_sq {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    dist (x : UnitAddCircle) 0 ^ 2 = x ^ 2 := by
  have habs : |x| ≤ |1| / 2 := by
    rw [abs_one, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [dist_zero_right, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 habs, sq_abs]

/-- For every `α : UnitAddCircle`, `∫ x, dist x α ^ 2 ∂AddCircle.haarAddCircle = 1 / 12`. -/
theorem integral_dist_sq_haarAddCircle (α : UnitAddCircle) :
    ∫ x : UnitAddCircle, dist x α ^ 2 ∂AddCircle.haarAddCircle = 1 / 12 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hshift :
      ∫ x : UnitAddCircle, dist x α ^ 2 ∂AddCircle.haarAddCircle =
        ∫ x : UnitAddCircle, dist x 0 ^ 2 ∂AddCircle.haarAddCircle := by
    have hfun : (fun x : UnitAddCircle ↦ dist x α ^ 2) =
        fun x : UnitAddCircle ↦ dist (x + (-α)) 0 ^ 2 := by
      ext x
      rw [dist_eq_norm, dist_zero_right, ← sub_eq_add_neg]
    rw [hfun]
    exact integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
      (fun x : UnitAddCircle ↦ dist x 0 ^ 2) (-α)
  rw [hshift, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage (-1 / 2 : ℝ) (fun x : UnitAddCircle ↦ dist x 0 ^ 2)]
  have htop : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [htop]
  have hcongr :
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), dist (x : UnitAddCircle) 0 ^ 2 =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact dist_unitAddCircle_coe_zero_sq hx
  rw [hcongr, integral_pow]
  norm_num

/-- The normalized Haar measure on `UnitAddCircle` has Fréchet variance `1 / 12`. -/
theorem frechetVariance_haarAddCircle :
    frechetVariance (AddCircle.haarAddCircle : Measure UnitAddCircle) = 1 / 12 := by
  rw [frechetVariance_def]
  simp_rw [integral_dist_sq_haarAddCircle]
  exact ciInf_const

private lemma integral_haar_integral_dist_sq (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] :
    ∫ α : UnitAddCircle, (∫ x : UnitAddCircle, dist x α ^ 2 ∂μ)
        ∂AddCircle.haarAddCircle = 1 / 12 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hint_prod :
      Integrable (Function.uncurry fun α x : UnitAddCircle ↦ dist x α ^ 2)
        (AddCircle.haarAddCircle.prod μ) :=
    integrable_of_continuous (AddCircle.haarAddCircle.prod μ)
      ((continuous_snd.dist continuous_fst).pow 2)
  rw [integral_integral_swap hint_prod]
  have hinner (x : UnitAddCircle) :
      ∫ α : UnitAddCircle, dist x α ^ 2 ∂AddCircle.haarAddCircle = 1 / 12 := by
    simp_rw [dist_comm x]
    exact integral_dist_sq_haarAddCircle x
  simp_rw [hinner]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Example 3, Proposition 5**: For every probability measure
`π` on `UnitAddCircle`, `frechetVariance π ≤ frechetVariance AddCircle.haarAddCircle`. -/
theorem frechetVariance_unitAddCircle_le (π : ProbabilityMeasure UnitAddCircle) :
    frechetVariance (π : Measure UnitAddCircle) ≤
      frechetVariance (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let μ := (π : Measure UnitAddCircle)
  let haar : Measure UnitAddCircle := AddCircle.haarAddCircle
  have houter_int :
      Integrable (fun α : UnitAddCircle ↦ ∫ x : UnitAddCircle, dist x α ^ 2 ∂μ) haar :=
    integrable_of_continuous haar (continuous_integral_dist_sq μ)
  have hle :
      frechetVariance μ ≤ ∫ α : UnitAddCircle, (∫ x : UnitAddCircle, dist x α ^ 2 ∂μ) ∂haar := by
    calc frechetVariance μ
        = ∫ _ : UnitAddCircle, frechetVariance μ ∂haar := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ α : UnitAddCircle, (∫ x : UnitAddCircle, dist x α ^ 2 ∂μ) ∂haar :=
          integral_mono (integrable_const _) houter_int fun α ↦ frechetVariance_le_integral μ α
  rw [integral_haar_integral_dist_sq μ] at hle
  exact hle.trans_eq frechetVariance_haarAddCircle.symm

private lemma fourierCoeff_dist_sq_ne_zero (n : ℤ) :
    fourierCoeff (fun u : UnitAddCircle ↦ ((dist u 0 ^ 2 : ℝ) : ℂ)) n ≠ 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  by_cases hn : n = 0
  · subst hn
    have h0 :
        fourierCoeff (fun u : UnitAddCircle ↦ ((dist u 0 ^ 2 : ℝ) : ℂ)) 0 =
          ((1 / 12 : ℝ) : ℂ) := by
      rw [fourierCoeff]
      have hf : (fun t : UnitAddCircle ↦ fourier (-(0 : ℤ)) t • ((dist t 0 ^ 2 : ℝ) : ℂ)) =
          fun t : UnitAddCircle ↦ ((dist t 0 ^ 2 : ℝ) : ℂ) := by ext t; simp
      rw [hf, integral_complex_ofReal, integral_dist_sq_haarAddCircle 0]
    rw [h0]; norm_num
  · have hab : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
    have hcoeff :
        fourierCoeff (fun u : UnitAddCircle ↦ ((dist u 0 ^ 2 : ℝ) : ℂ)) n =
          fourierCoeffOn hab (fun x : ℝ ↦ (x : ℂ) ^ 2) n := by
      rw [fourierCoeff_eq_intervalIntegral _ n (-1 / 2 : ℝ), fourierCoeffOn_eq_integral,
        show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num,
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      congr 1
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [smul_eq_mul, smul_eq_mul, dist_unitAddCircle_coe_zero_sq hx, Complex.ofReal_pow]
    rw [hcoeff]
    have hderiv_sq :
        ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      convert hd.pow 2 using 1; ring
    have hint_lin : IntervalIntegrable (fun t : ℝ ↦ 2 * (t : ℂ)) volume (-1 / 2) (1 / 2) :=
      (continuous_const.mul Complex.continuous_ofReal).intervalIntegrable _ _
    have hstep1 := fourierCoeffOn_of_hasDerivAt hab hn hderiv_sq hint_lin
    have hdiff1 : ((1 / 2 : ℝ) : ℂ) ^ 2 - ((-1 / 2 : ℝ) : ℂ) ^ 2 = 0 := by norm_num
    rw [hdiff1, mul_zero, zero_sub] at hstep1
    have hderiv_lin :
        ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ)) (2 : ℂ) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa using hd.const_mul (2 : ℂ)
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℂ)) volume (-1 / 2) (1 / 2) :=
      continuous_const.intervalIntegrable _ _
    have hstep2 := fourierCoeffOn_of_hasDerivAt hab hn hderiv_lin hint_const
    have hdiff2 : 2 * ((1 / 2 : ℝ) : ℂ) - 2 * ((-1 / 2 : ℝ) : ℂ) = 2 := by norm_num
    have hconst_zero : fourierCoeffOn hab (fun _ : ℝ ↦ (2 : ℂ)) n = 0 := by
      have hT : Fact (0 < (1 / 2 : ℝ) - (-1 / 2)) := ⟨by norm_num⟩
      rw [fourierCoeffOn_eq_integral]
      have h1 :
          (1 / ((1 / 2 : ℝ) - (-1 / 2))) •
              ∫ x in (-1 / 2 : ℝ)..(1 / 2),
                fourier (T := (1 / 2 : ℝ) - (-1 / 2)) (-n) x • (2 : ℂ) =
            fourierCoeff (T := (1 / 2 : ℝ) - (-1 / 2))
              (fun _ : AddCircle ((1 / 2 : ℝ) - (-1 / 2)) ↦ (2 : ℂ)) n := by
        rw [fourierCoeff_eq_intervalIntegral (hT := hT) _ n (-1 / 2 : ℝ)]; simp
      rw [h1, @fourierCoeff_const _ hT]; simp [hn]
    rw [hdiff2, hconst_zero, mul_zero, sub_zero] at hstep2
    rw [hstep1, hstep2]
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.2 hn)
    have hfour :
        fourier (T := (1 / 2 : ℝ) - (-1 / 2)) (-n) ((-1 / 2 : ℝ) : ℝ) ≠ 0 := by
      rw [fourier_coe_apply]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (div_ne_zero one_ne_zero hden)
      (neg_ne_zero.2 (mul_ne_zero (by norm_num)
        (mul_ne_zero (div_ne_zero one_ne_zero hden) (mul_ne_zero hfour (by norm_num)))))

/-- **Example 3, Proposition 5**: A probability measure `π` on
`UnitAddCircle` achieves `frechetVariance π = frechetVariance AddCircle.haarAddCircle` if and
only if `π = AddCircle.haarAddCircle`. -/
theorem frechetVariance_unitAddCircle_eq_iff (π : ProbabilityMeasure UnitAddCircle) :
    frechetVariance (π : Measure UnitAddCircle) =
        frechetVariance (AddCircle.haarAddCircle : Measure UnitAddCircle) ↔
      (π : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  constructor
  · intro hvar
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let μ := (π : Measure UnitAddCircle)
    let haar : Measure UnitAddCircle := AddCircle.haarAddCircle
    rw [frechetVariance_haarAddCircle] at hvar
    let g : UnitAddCircle → ℝ := fun α ↦ (∫ x : UnitAddCircle, dist x α ^ 2 ∂μ) - 1 / 12
    have hg_cont : Continuous g := (continuous_integral_dist_sq μ).sub continuous_const
    have hg_nonneg : 0 ≤ g := fun α ↦ by
      dsimp [g]; linarith [frechetVariance_le_integral μ α]
    have hg_int_zero : ∫ α : UnitAddCircle, g α ∂haar = 0 := by
      have houter := integrable_of_continuous haar (continuous_integral_dist_sq μ)
      dsimp [g]
      rw [integral_sub houter (integrable_const _), integral_haar_integral_dist_sq μ,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hg_zero : ∀ α : UnitAddCircle, g α = 0 := by
      by_contra! hne
      rcases hne with ⟨α₀, hα₀⟩
      have hpos_int : 0 < ∫ α : UnitAddCircle, g α ∂haar :=
        integral_pos_of_integrable_nonneg_ne_zero hg_cont
          (integrable_of_continuous haar hg_cont) hg_nonneg hα₀
      linarith
    have hmoment_eq (α : UnitAddCircle) :
        ∫ x : UnitAddCircle, ((dist x α ^ 2 : ℝ) : ℂ) ∂μ =
          ∫ x : UnitAddCircle, ((dist x α ^ 2 : ℝ) : ℂ) ∂haar := by
      have hg0 : ∫ x : UnitAddCircle, dist x α ^ 2 ∂μ = 1 / 12 := sub_eq_zero.1 (hg_zero α)
      rw [integral_complex_ofReal, integral_complex_ofReal, hg0, integral_dist_sq_haarAddCircle α]
    have hfubini_fourier (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] (n : ℤ) :
        ∫ α : UnitAddCircle,
            fourier (-n) α * (∫ x : UnitAddCircle, ((dist x α ^ 2 : ℝ) : ℂ) ∂ν) ∂haar =
          (∫ x : UnitAddCircle, fourier (-n) x ∂ν) *
            fourierCoeff (fun u : UnitAddCircle ↦ ((dist u 0 ^ 2 : ℝ) : ℂ)) n := by
      have hint_prod :
          Integrable (Function.uncurry fun α x : UnitAddCircle ↦
            fourier (-n) α * ((dist x α ^ 2 : ℝ) : ℂ)) (haar.prod ν) := by
        have hcont :
            Continuous (Function.uncurry fun α x : UnitAddCircle ↦
              fourier (-n) α * ((dist x α ^ 2 : ℝ) : ℂ)) :=
          ((fourier (-n)).continuous.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp
              (by fun_prop : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
                dist p.2 p.1 ^ 2))
        exact integrable_of_continuous (haar.prod ν) hcont
      have hpull :
          (fun α : UnitAddCircle ↦
            fourier (-n) α * (∫ x : UnitAddCircle, ((dist x α ^ 2 : ℝ) : ℂ) ∂ν)) =
            fun α : UnitAddCircle ↦
              ∫ x : UnitAddCircle, fourier (-n) α * ((dist x α ^ 2 : ℝ) : ℂ) ∂ν := by
        ext α; exact (integral_const_mul (fourier (-n) α) _).symm
      rw [hpull, integral_integral_swap hint_prod]
      have hinner (x : UnitAddCircle) :
          ∫ α : UnitAddCircle, fourier (-n) α * ((dist x α ^ 2 : ℝ) : ℂ) ∂haar =
            fourier (-n) x *
              fourierCoeff (fun u : UnitAddCircle ↦ ((dist u 0 ^ 2 : ℝ) : ℂ)) n := by
        have hshift :
            ∫ α : UnitAddCircle, fourier (-n) α * ((dist x α ^ 2 : ℝ) : ℂ) ∂haar =
              ∫ u : UnitAddCircle,
                fourier (-n) (x + u) * ((dist x (x + u) ^ 2 : ℝ) : ℂ) ∂haar :=
          (integral_add_left_eq_self (μ := haar)
            (fun α : UnitAddCircle ↦ fourier (-n) α * ((dist x α ^ 2 : ℝ) : ℂ)) x).symm
        have hsimpl :
            (fun u : UnitAddCircle ↦
              fourier (-n) (x + u) * ((dist x (x + u) ^ 2 : ℝ) : ℂ)) =
              fun u : UnitAddCircle ↦
                fourier (-n) x * (fourier (-n) u * ((dist u 0 ^ 2 : ℝ) : ℂ)) := by
          ext u
          have hfour : fourier (-n) (x + u) = fourier (-n) x * fourier (-n) u := by
            simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
          have hdist : dist x (x + u) = dist u 0 := by
            rw [dist_eq_norm, dist_zero_right, sub_add_cancel_left, norm_neg]
          rw [hfour, hdist, mul_assoc]
        rw [hshift, hsimpl, integral_const_mul]; rfl
      simp_rw [hinner]
      exact integral_mul_const _ _
    have hfour_eq (m : ℤ) :
        ∫ x : UnitAddCircle, fourier m x ∂μ =
          ∫ x : UnitAddCircle, fourier m x ∂haar := by
      have heq_n :
          ∫ α : UnitAddCircle,
              fourier (-(-m)) α * (∫ x : UnitAddCircle, ((dist x α ^ 2 : ℝ) : ℂ) ∂μ) ∂haar =
            ∫ α : UnitAddCircle,
              fourier (-(-m)) α *
                (∫ x : UnitAddCircle, ((dist x α ^ 2 : ℝ) : ℂ) ∂haar) ∂haar := by
        congr 1; ext α; rw [hmoment_eq α]
      rw [hfubini_fourier μ (-m), hfubini_fourier haar (-m)] at heq_n
      simpa using mul_right_cancel₀ (fourierCoeff_dist_sq_ne_zero (-m)) heq_n
    have hspan :
        ∀ f ∈ Submodule.span ℂ (Set.range (fourier (T := 1))),
          ∫ x : UnitAddCircle, (f : UnitAddCircle → ℂ) x ∂μ =
            ∫ x : UnitAddCircle, (f : UnitAddCircle → ℂ) x ∂haar := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem g hg => rcases hg with ⟨m, rfl⟩; exact hfour_eq m
      | zero => simp
      | add f₁ f₂ _ _ ih₁ ih₂ =>
          change ∫ x, (f₁ x + f₂ x) ∂μ = ∫ x, (f₁ x + f₂ x) ∂haar
          rw [integral_add (integrable_of_continuous μ f₁.continuous)
              (integrable_of_continuous μ f₂.continuous),
            integral_add (integrable_of_continuous haar f₁.continuous)
              (integrable_of_continuous haar f₂.continuous), ih₁, ih₂]
      | smul c f _ ih =>
          change ∫ x, c • f x ∂μ = ∫ x, c • f x ∂haar
          rw [integral_smul, integral_smul, ih]
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let fℂ : C(UnitAddCircle, ℂ) :=
      ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hdense :
        fℂ ∈ (Submodule.span ℂ (Set.range (fourier (T := 1)))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]; trivial
    have hdiff_eps : ∀ ε : ℝ, 0 < ε →
        ‖∫ x : UnitAddCircle, fℂ x ∂μ - ∫ x : UnitAddCircle, fℂ x ∂haar‖ ≤ 2 * ε := by
      intro ε hε
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense
      obtain ⟨g, hg_mem, hdist⟩ := hdense ε hε
      have hpt (x : UnitAddCircle) : ‖fℂ x - g x‖ ≤ ε :=
        (ContinuousMap.norm_coe_le_norm (fℂ - g) x).trans (by simpa [dist_eq_norm] using hdist.le)
      have hb1 : ‖∫ x : UnitAddCircle, fℂ x ∂μ - ∫ x : UnitAddCircle, g x ∂μ‖ ≤ ε := by
        rw [← integral_sub (integrable_of_continuous μ fℂ.continuous)
          (integrable_of_continuous μ g.continuous)]
        calc ‖∫ x : UnitAddCircle, (fℂ x - g x) ∂μ‖
            ≤ ∫ x : UnitAddCircle, ‖fℂ x - g x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : UnitAddCircle, ε ∂μ :=
              integral_mono (integrable_of_continuous μ (fℂ.continuous.sub g.continuous)).norm
                (integrable_const ε) hpt
          _ = ε := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hb2 : ‖∫ x : UnitAddCircle, g x ∂haar - ∫ x : UnitAddCircle, fℂ x ∂haar‖ ≤ ε := by
        rw [← integral_sub (integrable_of_continuous haar g.continuous)
          (integrable_of_continuous haar fℂ.continuous)]
        calc ‖∫ x : UnitAddCircle, (g x - fℂ x) ∂haar‖
            ≤ ∫ x : UnitAddCircle, ‖g x - fℂ x‖ ∂haar := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : UnitAddCircle, ε ∂haar :=
              integral_mono (integrable_of_continuous haar (g.continuous.sub fℂ.continuous)).norm
                (integrable_const ε) fun x ↦ by simpa [norm_sub_rev] using hpt x
          _ = ε := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hid :
          ∫ x : UnitAddCircle, fℂ x ∂μ - ∫ x : UnitAddCircle, fℂ x ∂haar =
            (∫ x : UnitAddCircle, fℂ x ∂μ - ∫ x : UnitAddCircle, g x ∂μ) +
              (∫ x : UnitAddCircle, g x ∂haar - ∫ x : UnitAddCircle, fℂ x ∂haar) := by
        rw [hspan g hg_mem]; ring
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith)
    have hzero_norm :
        ‖∫ x : UnitAddCircle, fℂ x ∂μ - ∫ x : UnitAddCircle, fℂ x ∂haar‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      exact (hdiff_eps (δ / 2) (half_pos hδ)).trans_eq (by ring)
    have hℂ : ∫ x : UnitAddCircle, (f x : ℂ) ∂μ = ∫ x : UnitAddCircle, (f x : ℂ) ∂haar :=
      sub_eq_zero.1 (norm_eq_zero.1 hzero_norm)
    rw [integral_complex_ofReal, integral_complex_ofReal] at hℂ
    exact Complex.ofReal_inj.1 hℂ
  · intro h; rw [h]

private lemma sqrt_one_twelfth : Real.sqrt (1 / 12 : ℝ) = Real.sqrt 3 / 6 := by
  have hsq : (Real.sqrt 3 / 6) ^ 2 = 1 / 12 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith [show (Real.sqrt 3 / 6) ^ 2 = Real.sqrt 3 ^ 2 / 36 by ring]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- **Example 3**: The synchrony normalization constant of the
unit circle `UnitAddCircle` is `Real.sqrt 3 / 6`. -/
theorem syncNormConst_unitAddCircle :
    syncNormConst UnitAddCircle = Real.sqrt 3 / 6 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let πstar : ProbabilityMeasure UnitAddCircle := ⟨AddCircle.haarAddCircle, inferInstance⟩
  have hsqrt_star :
      Real.sqrt (frechetVariance (πstar : Measure UnitAddCircle)) = Real.sqrt 3 / 6 := by
    change Real.sqrt (frechetVariance (AddCircle.haarAddCircle : Measure UnitAddCircle)) = _
    rw [frechetVariance_haarAddCircle, sqrt_one_twelfth]
  refine le_antisymm ?_ (hsqrt_star ▸ sqrt_frechetVariance_le_syncNormConst πstar)
  rw [syncNormConst_def]
  refine ciSup_le fun π ↦ ?_
  have hle := (frechetVariance_unitAddCircle_le π).trans_eq frechetVariance_haarAddCircle
  exact (Real.sqrt_le_sqrt hle).trans_eq sqrt_one_twelfth

/-- **Example 3**: The squared synchrony normalization constant of
`UnitAddCircle` is `1 / 12`. -/
theorem syncNormConst_unitAddCircle_sq :
    syncNormConst UnitAddCircle ^ 2 = 1 / 12 := by
  rw [syncNormConst_unitAddCircle]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 3 / 6) ^ 2 = Real.sqrt 3 ^ 2 / 36 by ring]

end CircleExample

end Papers.arxiv_2406_15987

end
