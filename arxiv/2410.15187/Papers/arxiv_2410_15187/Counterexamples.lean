module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.AsymptoticNormality
public import Papers.arxiv_2410_15187.VarianceCounterexample
public import Papers.arxiv_2410_15187.Examples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples for Section 2–3 Boundary Conditions (`arXiv:2410.15187v1`)

Constructs Lean-verified counterexamples on genuine canonical carriers establishing the exact
necessity of the regularity hypotheses in `arXiv:2410.15187v1`:
1. `unboundedL1Weight` and `unboundedL1Weight_prop1_counterexample`: an `L¹`, Hermitian,
   a.e.-continuous weight on `[-π, π]` whose `polyspectralMean` is `0` for standard Gaussian white
   noise, while `E[Re M̂_g(f_1)] ≥ 2π T² → ∞`, showing boundedness on `[-π, π]` is indispensable
   in Propositions 1–2.
2. `perturbedWhiteNoise` and `secondOrderStationary_theo1_counterexample`: an independent
   zero-mean, second-order stationary (`IsMomentStationaryUpTo 2`), finite-all-moments process
   satisfying `Assumption A[r]` for all `r ≥ 2` (obtained by placing a Rademacher variable at
   `t = 0` and standard Gaussians at `t ≠ 0`), for which `asympVar X P 1 = 0` while
   `√T (Re M̂_1(f_1) - Re M_1(f_1))` converges in distribution to `N(0, 8π²)` rather than
   `N(0, 0)`, showing that higher-order stationarity is indispensable in Theorem 1.
3. `example1_noncircular_counterexample`, `example1_k2_submanifold_counterexample`, and
   `example2_k3_submanifold_counterexample`: concrete counterexamples for the non-circular `k = 1`
   claim and the omitted zero-sum resonant sub-manifolds in Section 2 Examples 1 and 2.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open TauCeti.Probability

/-! ### 0. Shared Gaussian White-Noise Helpers -/
section GaussianWhiteNoiseHelpers

private lemma isProbabilityMeasure_gaussianWhiteNoiseSeq' :
    IsProbabilityMeasure gaussianWhiteNoiseSeq := by
  rw [gaussianWhiteNoiseSeq_def]; exact isProbabilityMeasure_iidSeqMeasure

private lemma gaussianWhiteNoise_apply (t : ℤ) (ω : ℤ → ℝ) :
    gaussianWhiteNoise t ω = ω t := by
  rw [gaussianWhiteNoise_def, twoSidedLinearProcess_apply, tsum_eq_single (0 : ℤ)]
  · simp [rademacherFilter_apply, coordInnov_apply]
  · intro j hj; simp [rademacherFilter_apply, hj]

private lemma gaussianWhiteNoise_eq_coordInnov (t : ℤ) :
    gaussianWhiteNoise t = coordInnov t :=
  funext fun ω ↦ gaussianWhiteNoise_apply t ω

private lemma identDistrib_eval_gaussianWhiteNoiseSeq (t : ℤ) :
    IdentDistrib (fun ω : ℤ → ℝ ↦ ω t) id gaussianWhiteNoiseSeq (gaussianReal 0 1) := by
  have : IsProbabilityMeasure gaussianWhiteNoiseSeq := isProbabilityMeasure_gaussianWhiteNoiseSeq'
  rw [gaussianWhiteNoiseSeq_def]
  exact ((isTwoSidedIID_coordInnov (μ := gaussianReal 0 1)).identDistrib t).trans
    (identDistrib_coordInnov_zero (μ := gaussianReal 0 1))

private lemma map_eval_gaussianWhiteNoiseSeq (t : ℤ) :
    gaussianWhiteNoiseSeq.map (fun ω : ℤ → ℝ ↦ ω t) = gaussianReal 0 1 := by
  simpa [Measure.map_id] using (identDistrib_eval_gaussianWhiteNoiseSeq t).map_eq

private lemma memLp_eval_gaussianWhiteNoiseSeq (p : ℕ) (t : ℤ) :
    MemLp (fun ω : ℤ → ℝ ↦ ω t) (p : ℝ≥0∞) gaussianWhiteNoiseSeq :=
  (identDistrib_eval_gaussianWhiteNoiseSeq t).symm.memLp_snd (memLp_id_gaussianReal p)

private lemma integral_eval_gaussianWhiteNoiseSeq (t : ℤ) :
    ∫ ω, ω t ∂gaussianWhiteNoiseSeq = 0 := by
  have hlaw := identDistrib_eval_gaussianWhiteNoiseSeq t
  have hint := integral_map hlaw.aemeasurable_fst measurable_id.aestronglyMeasurable
  rw [map_eval_gaussianWhiteNoiseSeq t] at hint
  simpa [integral_id_gaussianReal] using hint.symm

private lemma integral_mul_eval_gaussianWhiteNoiseSeq (t s : ℤ) :
    ∫ ω, ω t * ω s ∂gaussianWhiteNoiseSeq = if t = s then 1 else 0 := by
  have : IsProbabilityMeasure gaussianWhiteNoiseSeq := isProbabilityMeasure_gaussianWhiteNoiseSeq'
  by_cases h : t = s
  · subst h
    have hlaw := identDistrib_eval_gaussianWhiteNoiseSeq t
    have hint := integral_map hlaw.aemeasurable_fst
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
    rw [map_eval_gaussianWhiteNoiseSeq t] at hint
    have hsq : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [ite_eq_left rfl]
    calc ∫ ω, ω t * ω t ∂gaussianWhiteNoiseSeq
        = ∫ ω, (ω t) ^ 2 ∂gaussianWhiteNoiseSeq := by simp only [sq]
      _ = ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 := hint.symm
      _ = 1 := hsq
  · have hindep : IndepFun (fun ω : ℤ → ℝ ↦ ω t) (fun ω : ℤ → ℝ ↦ ω s)
        gaussianWhiteNoiseSeq := by
      rw [gaussianWhiteNoiseSeq_def]
      exact (isTwoSidedIID_coordInnov (μ := gaussianReal 0 1)).iIndepFun.indepFun h
    have hm1 := (identDistrib_eval_gaussianWhiteNoiseSeq t).aemeasurable_fst.aestronglyMeasurable
    have hm2 := (identDistrib_eval_gaussianWhiteNoiseSeq s).aemeasurable_fst.aestronglyMeasurable
    rw [IndepFun.integral_fun_mul_eq_mul_integral hindep hm1 hm2,
      integral_eval_gaussianWhiteNoiseSeq t, zero_mul, ite_eq_right h]

end GaussianWhiteNoiseHelpers

/-! ### 1. Unbounded `L¹` Weight Counterexample to Unbounded Proposition 1 / 2 -/
section UnboundedL1Counterexample

/-- An `L¹`, Hermitian, a.e.-continuous, unbounded weight supported on the countable set
`{±2π / n : n ≥ 2}`, taking value `n^3` at `±2π / n`. -/
noncomputable def unboundedL1Weight (θ : Fin 1 → ℝ) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, 2 ≤ n ∧ |θ 0| = 2 * Real.pi / (n : ℝ) then
    (((Classical.choose h : ℕ) ^ 3 : ℝ) : ℂ)
  else 0

theorem unboundedL1Weight_def :
    unboundedL1Weight = fun θ : Fin 1 → ℝ ↦ by
      classical
      exact if h : ∃ n : ℕ, 2 ≤ n ∧ |θ 0| = 2 * Real.pi / (n : ℝ) then
        (((Classical.choose h : ℕ) ^ 3 : ℝ) : ℂ)
      else 0 := rfl

private lemma unboundedL1Weight_eq_of_abs {θ : Fin 1 → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hθ : |θ 0| = 2 * Real.pi / (n : ℝ)) :
    unboundedL1Weight θ = (((n : ℝ) ^ 3 : ℝ) : ℂ) := by
  rw [unboundedL1Weight]
  split_ifs with hex
  · let c : ℕ := Classical.choose hex
    have hspec : 2 ≤ c ∧ |θ 0| = 2 * Real.pi / (c : ℝ) := Classical.choose_spec hex
    have hpos_c : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have heq_r : (c : ℝ) = (n : ℝ) := by
      have h1 : 2 * Real.pi / (c : ℝ) = 2 * Real.pi / (n : ℝ) :=
        hspec.2.symm.trans hθ
      have h2 : (2 * Real.pi) * (n : ℝ) = (2 * Real.pi) * (c : ℝ) := by
        have := (div_eq_div_iff hpos_c.ne' hpos_n.ne').mp h1; linarith
      exact (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2).symm
    have hc : Classical.choose hex = n := Nat.cast_injective heq_r
    rw [hc]
  · exact absurd ⟨n, hn, hθ⟩ hex

private lemma unboundedL1Weight_im_eq_zero (θ : Fin 1 → ℝ) : (unboundedL1Weight θ).im = 0 := by
  rw [unboundedL1Weight]; split_ifs
  · exact Complex.ofReal_im _
  · exact Complex.zero_im

private lemma unboundedL1Weight_re_nonneg (θ : Fin 1 → ℝ) : 0 ≤ (unboundedL1Weight θ).re := by
  rw [unboundedL1Weight]; split_ifs
  · rw [Complex.ofReal_re]; positivity
  · simp

theorem isHermitianWeight_unboundedL1Weight : IsHermitianWeight unboundedL1Weight :=
  (isHermitianWeight_def _).mpr fun θ ↦ by
    apply Complex.ext
    · simp only [conj_re]
      by_cases h : ∃ n : ℕ, 2 ≤ n ∧ |θ 0| = 2 * Real.pi / (n : ℝ)
      · obtain ⟨n, hn, hθ⟩ := h
        rw [unboundedL1Weight_eq_of_abs hn hθ,
          unboundedL1Weight_eq_of_abs hn (by simpa [Pi.neg_apply, abs_neg] using hθ)]
      · have h' : ¬ ∃ n : ℕ, 2 ≤ n ∧ |(-θ) 0| = 2 * Real.pi / (n : ℝ) := by
          simpa [Pi.neg_apply, abs_neg] using h
        rw [unboundedL1Weight, dite_eq_right h, unboundedL1Weight, dite_eq_right h']
    · simp [unboundedL1Weight_im_eq_zero]

private def unboundedL1BadSet : Set (Fin 1 → ℝ) :=
  {θ | θ 0 = 0} ∪ ⋃ n : ℕ, {θ | |θ 0| = 2 * Real.pi / (n : ℝ)}

private lemma torusMeasure_unboundedL1BadSet_eq_zero :
    torusMeasure 1 unboundedL1BadSet = 0 := by
  let S₀ : Set ℝ :=
    {0} ∪ ⋃ n : ℕ, {2 * Real.pi / (n : ℝ), -(2 * Real.pi / (n : ℝ))}
  have hS₀_cnt : S₀.Countable :=
    (Set.countable_singleton (0 : ℝ)).union
      (Set.countable_iUnion fun n ↦ (Set.toFinite _).countable)
  have hS₀_vol : (volume : Measure ℝ) S₀ = 0 := hS₀_cnt.measure_zero volume
  have hsub : unboundedL1BadSet ⊆ (fun θ : Fin 1 → ℝ ↦ θ 0) ⁻¹' S₀ := by
    intro θ hθ
    rcases hθ with h0 | hU
    · exact Or.inl h0
    · rcases Set.mem_iUnion.mp hU with ⟨n, hn⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, eq_or_eq_neg_of_abs_eq hn⟩)
  refine measure_mono_null hsub ?_
  rw [torusMeasure_def]
  exact Measure.pi_eval_preimage_null (fun _ : Fin 1 ↦ (volume : Measure ℝ)) hS₀_vol

theorem isAEContinuousOnTorus_unboundedL1Weight : IsAEContinuousOnTorus unboundedL1Weight := by
  rw [isAEContinuousOnTorus_def]
  have hzero : ((torusMeasure 1).restrict (torusBox 1)) unboundedL1BadSet = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans torusMeasure_unboundedL1BadSet_eq_zero.le)
      bot_le
  refine ae_iff.mpr (measure_mono_null (fun θ hbad ↦ ?_) hzero)
  by_contra hθ
  apply hbad
  have h0 : θ 0 ≠ 0 := fun h ↦ hθ (Or.inl h)
  have habs_pos : 0 < |θ 0| := abs_pos.mpr h0
  -- Choose `N` so `2π / n < |θ 0| / 2` for all `n ≥ N`.
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.pi / |θ 0|)
  let F : Finset ℕ := (Finset.range (N + 1)).filter fun n ↦ 2 ≤ n
  -- Positive distance from `|θ 0|` to `0` and all finitely many `2π / n` with `n ∈ F`.
  have hdist_pos : ∃ δ : ℝ, 0 < δ ∧ δ < |θ 0| / 2 ∧
      ∀ n ∈ F, δ < |(|θ 0| - 2 * Real.pi / (n : ℝ))| := by
    let vals : Finset ℝ := insert (|θ 0| / 2)
      (F.image fun n : ℕ ↦ |(|θ 0| - 2 * Real.pi / (n : ℝ))|)
    have hne : vals.Nonempty := Finset.insert_nonempty _ _
    let m : ℝ := vals.min' hne
    have hm_pos : 0 < m := by
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · positivity
      · rcases Finset.mem_image.mp hv' with ⟨n, _, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦
          hθ (Or.inr (Set.mem_iUnion.mpr ⟨n, heq⟩)))
    refine ⟨m / 2, half_pos hm_pos,
      by linarith [Finset.min'_le vals _ (Finset.mem_insert_self _ _)], fun n hn ↦ ?_⟩
    have hle := Finset.min'_le vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hn))
    linarith
  obtain ⟨δ, hδ_pos, hδ_half, hδ_F⟩ := hdist_pos
  have hzero_ball : ∀ φ ∈ Metric.ball θ δ, unboundedL1Weight φ = 0 := fun φ hφ ↦ by
    rw [unboundedL1Weight]; refine dite_eq_right ?_
    rintro ⟨n, hn, hφn⟩
    have hdiff : |φ 0 - θ 0| < δ := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist φ θ 0).trans_lt (Metric.mem_ball.mp hφ)
    have habs_diff : |(|φ 0| - |θ 0|)| < δ :=
      (abs_abs_sub_abs_le_abs_sub (φ 0) (θ 0)).trans_lt hdiff
    by_cases hnF : n ∈ F
    · have := hδ_F n hnF
      rw [hφn] at habs_diff
      rw [abs_sub_comm] at habs_diff
      linarith
    · have hn_gt : (N : ℝ) < (n : ℝ) := by
        have hnot : ¬ n < N + 1 := fun hlt ↦
          hnF (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn⟩)
        exact_mod_cast (by omega : N < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsmall : 2 * Real.pi / (n : ℝ) < |θ 0| / 2 := by
        rw [div_lt_iff₀ hn_pos]
        have h4 : 4 * Real.pi < (N : ℝ) * |θ 0| := (div_lt_iff₀ habs_pos).mp hN
        nlinarith [habs_pos]
      rw [hφn] at habs_diff
      have := (abs_lt.mp habs_diff).1
      linarith
  exact (continuousAt_const (y := (0 : ℂ))).congr
    (Filter.Eventually.mono (Metric.ball_mem_nhds θ hδ_pos) fun φ hφ ↦ (hzero_ball φ hφ).symm)

theorem integrableOn_unboundedL1Weight :
    IntegrableOn unboundedL1Weight (torusBox 1) (torusMeasure 1) := by
  have hae : unboundedL1Weight =ᵐ[(torusMeasure 1).restrict (torusBox 1)] 0 := by
    have hzero : ((torusMeasure 1).restrict (torusBox 1)) unboundedL1BadSet = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans torusMeasure_unboundedL1BadSet_eq_zero.le)
        bot_le
    refine ae_iff.mpr (measure_mono_null (fun θ hne ↦ ?_) hzero)
    by_contra hθ
    apply hne
    rw [unboundedL1Weight]; refine dite_eq_right ?_
    rintro ⟨n, _, heq⟩; exact hθ (Or.inr (Set.mem_iUnion.mpr ⟨n, heq⟩))
  exact (integrableOn_zero).congr_fun_ae hae.symm

private lemma integral_re_higherPeriodogram_one_gaussian {T : ℕ} (hT : 1 ≤ T) (a : ℝ) :
    ∫ ω, (higherPeriodogram T 1 gaussianWhiteNoise (fun _ ↦ a) ω).re
      ∂gaussianWhiteNoiseSeq = 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hre (ω : ℤ → ℝ) :
      (higherPeriodogram T 1 gaussianWhiteNoise (fun _ ↦ a) ω).re =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T,
          ω (t : ℤ) * ω (s : ℤ) * Real.cos (a * ((t : ℝ) - (s : ℝ))) := by
    rw [higherPeriodogram_eq_mul_last, Fin.prod_univ_one, Fin.sum_univ_one,
      sampleDFT_def, sampleDFT_def]
    simp_rw [gaussianWhiteNoise_apply]
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Complex.re_sum]
    have hmul : (T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T,
          ((ω (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ))) *
          ((ω (s : ℤ) : ℂ) * Complex.exp (-Complex.I * ((-a : ℝ) : ℂ) * (s : ℂ))) =
        ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T,
          (((T : ℝ)⁻¹ * (ω (t : ℤ) * ω (s : ℤ)) : ℝ) : ℂ) *
            Complex.exp (((-(a * ((t : ℝ) - (s : ℝ))) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : (T : ℂ)⁻¹ * ((ω (t : ℤ) : ℂ) * (ω (s : ℤ) : ℂ)) =
          (((T : ℝ)⁻¹ * (ω (t : ℤ) * ω (s : ℤ)) : ℝ) : ℂ) := by push_cast; ring
      have h2 : -Complex.I * (a : ℂ) * (t : ℂ) + -Complex.I * ((-a : ℝ) : ℂ) * (s : ℂ) =
          ((-(a * ((t : ℝ) - (s : ℝ))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [mul_mul_mul_comm, ← Complex.exp_add, ← mul_assoc, h1, h2]
    rw [← Complex.re_sum, ← Finset.mul_sum, hmul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Real.cos_neg]
    ring_nf
  simp_rw [hre]
  rw [integral_const_mul]
  have hind (t s : ℤ) : Integrable (fun ω : ℤ → ℝ ↦ ω t * ω s) gaussianWhiteNoiseSeq :=
    (by simpa using memLp_eval_gaussianWhiteNoiseSeq 2 t :
      MemLp (fun ω : ℤ → ℝ ↦ ω t) 2 gaussianWhiteNoiseSeq).integrable_mul
      (by simpa using memLp_eval_gaussianWhiteNoiseSeq 2 s)
  have hsum_int :
      ∫ ω, (∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T,
          ω (t : ℤ) * ω (s : ℤ) * Real.cos (a * ((t : ℝ) - (s : ℝ)))) ∂gaussianWhiteNoiseSeq =
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, ∑ s ∈ Finset.Icc 1 T,
          ω (t : ℤ) * ω (s : ℤ) * Real.cos (a * ((t : ℝ) - (s : ℝ))) ∂gaussianWhiteNoiseSeq :=
    integral_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun s _ ↦ (hind (t : ℤ) (s : ℤ)).mul_const _
  rw [hsum_int]
  have hts (t s : ℕ) :
      ∫ ω, ω (t : ℤ) * ω (s : ℤ) * Real.cos (a * ((t : ℝ) - (s : ℝ))) ∂gaussianWhiteNoiseSeq =
        if t = s then 1 else 0 := by
    rw [integral_mul_const, integral_mul_eval_gaussianWhiteNoiseSeq (t : ℤ) (s : ℤ)]
    by_cases h : t = s
    · subst h; simp
    · simp [h, show (t : ℤ) ≠ (s : ℤ) by exact_mod_cast h]
  have hsum : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ∑ s ∈ Finset.Icc 1 T,
        ω (t : ℤ) * ω (s : ℤ) * Real.cos (a * ((t : ℝ) - (s : ℝ))) ∂gaussianWhiteNoiseSeq =
      (T : ℝ) := by
    calc ∑ t ∈ Finset.Icc 1 T, ∫ ω, ∑ s ∈ Finset.Icc 1 T,
            ω (t : ℤ) * ω (s : ℤ) * Real.cos (a * ((t : ℝ) - (s : ℝ))) ∂gaussianWhiteNoiseSeq
        = ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T, if t = s then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [integral_finsetSum (Finset.Icc 1 T) fun s _ ↦ (hind (t : ℤ) (s : ℤ)).mul_const _]
          exact Finset.sum_congr rfl fun s _ ↦ hts t s
      _ = ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ by simp [ht]
      _ = (T : ℝ) := by simp
  rw [hsum, inv_mul_cancel₀ hT_ne]

private lemma re_higherPeriodogram_one_nonneg {Ω : Type*} {T : ℕ} (X : ℤ → Ω → ℝ)
    (a : ℝ) (ω : Ω) : 0 ≤ (higherPeriodogram T 1 X (fun _ ↦ a) ω).re := by
  rw [higherPeriodogram_eq_mul_last, Fin.prod_univ_one, Fin.sum_univ_one]
  have hconj : sampleDFT T X (-a) ω = conj (sampleDFT T X a ω) := by
    rw [sampleDFT_def, sampleDFT_def, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, conj_ofReal, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_I]
  rw [mul_assoc, hconj, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Complex.normSq_nonneg _)

/-- **Counterexample to Proposition 1 when `‖g‖_∞ = ∞` (`g ∈ L¹` alone)**:
`unboundedL1Weight` is Hermitian (`IsHermitianWeight`), a.e. continuous on the 1-torus
(`IsAEContinuousOnTorus`), and integrable on `[-π, π]` (`IntegrableOn`), with
`M_g(f_1) = 0` under standard Gaussian white noise `gaussianWhiteNoise`, yet
`E[Re M̂_g(f_1)] ≥ 2π T² → ∞` as `T → ∞`. -/
theorem unboundedL1Weight_prop1_counterexample :
    IsHermitianWeight unboundedL1Weight ∧
    IsAEContinuousOnTorus unboundedL1Weight ∧
    IntegrableOn unboundedL1Weight (torusBox 1) (torusMeasure 1) ∧
    polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq unboundedL1Weight = 0 ∧
    (∀ T : ℕ, 2 ≤ T →
      2 * Real.pi * (T : ℝ) ^ 2 ≤
        ∫ ω, (polyspectralMeanEst T gaussianWhiteNoise unboundedL1Weight ω).re
          ∂gaussianWhiteNoiseSeq) ∧
    Tendsto (fun T : ℕ ↦
        ∫ ω, (polyspectralMeanEst T gaussianWhiteNoise unboundedL1Weight ω).re
          ∂gaussianWhiteNoiseSeq)
      atTop atTop := by
  have : IsProbabilityMeasure gaussianWhiteNoiseSeq := isProbabilityMeasure_gaussianWhiteNoiseSeq'
  have hmean0 :
      polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq unboundedL1Weight = 0 := by
    rw [polyspectralMean_def]
    have hae : unboundedL1Weight =ᵐ[(torusMeasure 1).restrict (torusBox 1)] 0 := by
      have hzero : ((torusMeasure 1).restrict (torusBox 1)) unboundedL1BadSet = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans
          torusMeasure_unboundedL1BadSet_eq_zero.le) bot_le
      refine ae_iff.mpr (measure_mono_null (fun θ hne ↦ ?_) hzero)
      by_contra hθ
      apply hne
      rw [unboundedL1Weight]; refine dite_eq_right ?_
      rintro ⟨n, _, heq⟩; exact hθ (Or.inr (Set.mem_iUnion.mpr ⟨n, heq⟩))
    have hmul0 : (fun θ ↦ polyspectralDensity gaussianWhiteNoise gaussianWhiteNoiseSeq θ *
          unboundedL1Weight θ) =ᵐ[(torusMeasure 1).restrict (torusBox 1)] fun _ ↦ 0 := by
      filter_upwards [hae] with θ hθ; simp [hθ]
    rw [integral_congr_ae hmul0, integral_zero]
  have hlb : ∀ T : ℕ, 2 ≤ T →
      2 * Real.pi * (T : ℝ) ^ 2 ≤
        ∫ ω, (polyspectralMeanEst T gaussianWhiteNoise unboundedL1Weight ω).re
          ∂gaussianWhiteNoiseSeq := fun T hT2 ↦ by
    have hT : 1 ≤ T := by omega
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hre_est (ω : ℤ → ℝ) :
        (polyspectralMeanEst T gaussianWhiteNoise unboundedL1Weight ω).re =
          (2 * Real.pi / (T : ℝ)) *
            ∑ θ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ angularFourierGrid T),
              (higherPeriodogram T 1 gaussianWhiteNoise θ ω).re *
                (unboundedL1Weight θ).re * nonResonantIndicator θ := by
      rw [polyspectralMeanEst_def, pow_one]
      have hpre : ((2 * Real.pi : ℂ) / ((T : ℝ) : ℂ)) =
          (((2 * Real.pi / (T : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hpre, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        unboundedL1Weight_im_eq_zero]
      ring
    have hint_hp (θ : Fin 1 → ℝ) :
        Integrable (fun ω ↦ (higherPeriodogram T 1 gaussianWhiteNoise θ ω).re)
          gaussianWhiteNoiseSeq := by
      have hm := memLp_higherPeriodogram (r := 1) le_rfl (k := 1) (X := coordInnov)
        (fun t ↦ memLp_eval_gaussianWhiteNoiseSeq 2 t) T θ
      have h1 : Integrable (fun ω ↦ higherPeriodogram T 1 coordInnov θ ω)
          gaussianWhiteNoiseSeq :=
        (by simpa using hm.mono_exponent le_rfl : MemLp _ 1 _).integrable le_rfl
      have h1' : Integrable (fun ω ↦ higherPeriodogram T 1 gaussianWhiteNoise θ ω)
          gaussianWhiteNoiseSeq := by
        rw [funext gaussianWhiteNoise_eq_coordInnov]; exact h1
      exact Complex.reCLM.integrable_comp h1'
    simp_rw [hre_est]
    rw [integral_const_mul, integral_finsetSum _ fun θ _ ↦
      ((hint_hp θ).mul_const _).mul_const _]
    let θ₁ : Fin 1 → ℝ := fun _ ↦ 2 * Real.pi / (T : ℝ)
    have hθ₁_grid : 2 * Real.pi / (T : ℝ) ∈ angularFourierGrid T := by
      rw [mem_angularFourierGrid_iff hT]
      have hpos : (0 : ℝ) < 2 * Real.pi / (T : ℝ) := by positivity
      refine ⟨⟨by linarith [Real.pi_pos, hpos], ?_⟩, 1, by simp [angularFourierFreq_def]⟩
      rw [div_le_iff₀ hT_pos]
      have h2T : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      nlinarith [Real.pi_pos]
    have hθ₁_mem : θ₁ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ angularFourierGrid T) :=
      Fintype.mem_piFinset.mpr fun _ ↦ hθ₁_grid
    have hnr₁ : nonResonantIndicator θ₁ = 1 := by
      refine nonResonantIndicator_of_pos ?_
      rw [isNonResonantFreq_def]
      intro J hJ ⟨m, hm⟩
      obtain rfl : J = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        rcases hJ with ⟨y, hy⟩; rwa [Fin.eq_zero x, ← Fin.eq_zero y]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, θ₁] at hm
      have hgt : (0 : ℝ) < 2 * Real.pi / (T : ℝ) := by positivity
      have hle : 2 * Real.pi / (T : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hT_pos]
        have h2T : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        nlinarith [Real.pi_pos]
      have hm1 : (0 : ℤ) < 2 * m := by
        exact_mod_cast (by nlinarith [Real.pi_pos, hgt, hm] : (0 : ℝ) < 2 * (m : ℝ))
      have hm2 : 2 * m ≤ (1 : ℤ) := by
        exact_mod_cast (by nlinarith [Real.pi_pos, hle, hm] : 2 * (m : ℝ) ≤ 1)
      omega
    have hterm_nn (θ : Fin 1 → ℝ) :
        0 ≤ ∫ ω, (higherPeriodogram T 1 gaussianWhiteNoise θ ω).re *
          (unboundedL1Weight θ).re * nonResonantIndicator θ ∂gaussianWhiteNoiseSeq := by
      refine integral_nonneg fun ω ↦ ?_
      have hnr_nn : 0 ≤ nonResonantIndicator θ := by
        rw [nonResonantIndicator_def]; split_ifs <;> norm_num
      have hhp_nn : 0 ≤ (higherPeriodogram T 1 gaussianWhiteNoise θ ω).re := by
        have hEq : θ = fun _ ↦ θ 0 := funext fun j ↦ Fin.eq_zero j ▸ rfl
        rw [hEq]; exact re_higherPeriodogram_one_nonneg gaussianWhiteNoise (θ 0) ω
      exact mul_nonneg (mul_nonneg hhp_nn (unboundedL1Weight_re_nonneg θ)) hnr_nn
    have hsingle := Finset.single_le_sum (fun θ _ ↦ hterm_nn θ) hθ₁_mem
    have hval : ∫ ω, (higherPeriodogram T 1 gaussianWhiteNoise θ₁ ω).re *
          (unboundedL1Weight θ₁).re * nonResonantIndicator θ₁ ∂gaussianWhiteNoiseSeq =
        (T : ℝ) ^ 3 := by
      have hθ₁_abs : |θ₁ 0| = 2 * Real.pi / (T : ℝ) := by
        simp [θ₁, abs_of_pos (by positivity : 0 < 2 * Real.pi / (T : ℝ))]
      simp_rw [hnr₁, mul_one]
      rw [unboundedL1Weight_eq_of_abs hT2 hθ₁_abs, Complex.ofReal_re,
        integral_mul_const, integral_re_higherPeriodogram_one_gaussian hT (2 * Real.pi / (T : ℝ)),
        one_mul]
    rw [hval] at hsingle
    calc 2 * Real.pi * (T : ℝ) ^ 2
        = (2 * Real.pi / (T : ℝ)) * (T : ℝ) ^ 3 := by field_simp [hT_pos.ne']
      _ ≤ (2 * Real.pi / (T : ℝ)) *
            ∑ θ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ angularFourierGrid T),
              ∫ ω, (higherPeriodogram T 1 gaussianWhiteNoise θ ω).re *
                (unboundedL1Weight θ).re * nonResonantIndicator θ ∂gaussianWhiteNoiseSeq :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
  refine ⟨isHermitianWeight_unboundedL1Weight, isAEContinuousOnTorus_unboundedL1Weight,
    integrableOn_unboundedL1Weight, hmean0, hlb, ?_⟩
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono hlb) ?_
  have hsq : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact hsq.const_mul_atTop (by positivity : 0 < 2 * Real.pi)

end UnboundedL1Counterexample

/-! ### 2. Second-Order-Only Stationarity Counterexample to Theorem 1 -/
section SecondOrderStationarityCounterexample

/-- Product measure on `ℤ → ℝ` with a Rademacher marginal at `t = 0` and standard Gaussian
marginals at all `t ≠ 0`. -/
noncomputable def perturbedWhiteNoiseSeq : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun t : ℤ ↦ if t = 0 then rademacherMeasure else gaussianReal 0 1

/-- Coordinate process `X_t(ω) = ω_t` on `ℤ → ℝ`. -/
def perturbedWhiteNoise : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ ω t

private lemma isProbabilityMeasure_perturbedWhiteNoiseSeq :
    IsProbabilityMeasure perturbedWhiteNoiseSeq := by
  have hprob : ∀ t : ℤ, IsProbabilityMeasure
      (if t = 0 then rademacherMeasure else gaussianReal 0 1) := fun t ↦ by
    split_ifs <;> infer_instance
  rw [perturbedWhiteNoiseSeq]
  infer_instance

scoped instance instIsProbabilityMeasurePerturbedWhiteNoiseSeq :
    IsProbabilityMeasure perturbedWhiteNoiseSeq :=
  isProbabilityMeasure_perturbedWhiteNoiseSeq

private lemma map_eval_perturbedWhiteNoise (t : ℤ) :
    perturbedWhiteNoiseSeq.map (perturbedWhiteNoise t) =
      if t = 0 then rademacherMeasure else gaussianReal 0 1 := by
  have hprob : ∀ s : ℤ, IsProbabilityMeasure
      (if s = 0 then rademacherMeasure else gaussianReal 0 1) := fun s ↦ by
    split_ifs <;> infer_instance
  change (Measure.infinitePi fun s : ℤ ↦
      if s = 0 then rademacherMeasure else gaussianReal 0 1).map (fun ω : ℤ → ℝ ↦ ω t) =
    if t = 0 then rademacherMeasure else gaussianReal 0 1
  exact Measure.infinitePi_map_eval _ t

private lemma iIndepFun_perturbedWhiteNoise :
    iIndepFun perturbedWhiteNoise perturbedWhiteNoiseSeq := by
  have hprob : ∀ s : ℤ, IsProbabilityMeasure
      (if s = 0 then rademacherMeasure else gaussianReal 0 1) := fun s ↦ by
    split_ifs <;> infer_instance
  change iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) ↦ ω t)
    (Measure.infinitePi fun s : ℤ ↦ if s = 0 then rademacherMeasure else gaussianReal 0 1)
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

private lemma memLp_perturbedWhiteNoise (p : ℕ) (t : ℤ) :
    MemLp (perturbedWhiteNoise t) (p : ℝ≥0∞) perturbedWhiteNoiseSeq := by
  have := isProbabilityMeasure_perturbedWhiteNoiseSeq
  have hmp : MeasurePreserving (perturbedWhiteNoise t) perturbedWhiteNoiseSeq
      (if t = 0 then rademacherMeasure else gaussianReal 0 1) :=
    ⟨measurable_pi_apply t, map_eval_perturbedWhiteNoise t⟩
  have hid : MemLp (id : ℝ → ℝ) (p : ℝ≥0∞)
      (if t = 0 then rademacherMeasure else gaussianReal 0 1) := by
    split_ifs
    · exact MemLp.of_bound aemeasurable_id.aestronglyMeasurable 1
        ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono
          fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
    · exact memLp_id_gaussianReal p
  simpa using hid.comp_measurePreserving hmp

private lemma integral_perturbedWhiteNoise (t : ℤ) :
    ∫ ω, perturbedWhiteNoise t ω ∂perturbedWhiteNoiseSeq = 0 := by
  have := isProbabilityMeasure_perturbedWhiteNoiseSeq
  have h := integral_map (μ := perturbedWhiteNoiseSeq)
    (measurable_pi_apply t).aemeasurable measurable_id.aestronglyMeasurable
  rw [show Measure.map (fun f : ℤ → ℝ ↦ f t) perturbedWhiteNoiseSeq =
      perturbedWhiteNoiseSeq.map (perturbedWhiteNoise t) from rfl,
    map_eval_perturbedWhiteNoise t] at h
  change ∫ x : ℤ → ℝ, id (x t) ∂perturbedWhiteNoiseSeq = 0
  rw [← h]
  split_ifs
  · exact integral_id_rademacherMeasure
  · simp [integral_id_gaussianReal]

private lemma integral_sq_perturbedWhiteNoise (t : ℤ) :
    ∫ ω, (perturbedWhiteNoise t ω) ^ 2 ∂perturbedWhiteNoiseSeq = 1 := by
  have := isProbabilityMeasure_perturbedWhiteNoiseSeq
  have h := integral_map (μ := perturbedWhiteNoiseSeq)
    (measurable_pi_apply t).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
  rw [show Measure.map (fun f : ℤ → ℝ ↦ f t) perturbedWhiteNoiseSeq =
      perturbedWhiteNoiseSeq.map (perturbedWhiteNoise t) from rfl,
    map_eval_perturbedWhiteNoise t] at h
  change ∫ x : ℤ → ℝ, id (x t) ^ 2 ∂perturbedWhiteNoiseSeq = 1
  rw [← h]
  split_ifs
  · simp [integral_pow_rademacherMeasure 2]
  · simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma isMomentStationaryUpTo_two_perturbedWhiteNoise :
    IsMomentStationaryUpTo 2 perturbedWhiteNoise perturbedWhiteNoiseSeq := by
  have := isProbabilityMeasure_perturbedWhiteNoiseSeq
  rw [isMomentStationaryUpTo_iff]
  refine ⟨fun t ↦ memLp_perturbedWhiteNoise 2 t, fun m hm1 hm2 h t ↦ ?_⟩
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl
  · simp only [Fin.prod_univ_one]
    rw [integral_perturbedWhiteNoise, integral_perturbedWhiteNoise]
  · simp only [Fin.prod_univ_two]
    by_cases heq : h 0 = h 1
    · rw [heq]; simp_rw [← sq]
      rw [integral_sq_perturbedWhiteNoise, integral_sq_perturbedWhiteNoise]
    · have hind1 := iIndepFun_perturbedWhiteNoise.indepFun (show t + h 0 ≠ t + h 1 by omega)
      have hind2 := iIndepFun_perturbedWhiteNoise.indepFun heq
      rw [hind1.integral_fun_mul_eq_mul_integral
            (measurable_pi_apply _).aestronglyMeasurable
            (measurable_pi_apply _).aestronglyMeasurable,
        hind2.integral_fun_mul_eq_mul_integral
            (measurable_pi_apply _).aestronglyMeasurable
            (measurable_pi_apply _).aestronglyMeasurable]
      simp only [integral_perturbedWhiteNoise, mul_zero]

private lemma autocumulant_perturbedWhiteNoise {k : ℕ} (h : Fin k → ℤ) :
    autocumulant perturbedWhiteNoise perturbedWhiteNoiseSeq h =
      if h = 0 then diagCumulant (k + 1) id rademacherMeasure else 0 := by
  have := isProbabilityMeasure_perturbedWhiteNoiseSeq
  by_cases hh : h = 0
  · subst hh; simp only [↓reduceIte]
    have hconst : (fun j : Fin (k + 1) ↦
          perturbedWhiteNoise ((Fin.cons 0 (0 : Fin k → ℤ) : Fin (k + 1) → ℤ) j)) =
        fun _ ↦ perturbedWhiteNoise 0 := by
      ext j ω; cases j using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rw [autocumulant_def, hconst, jointCumulant_const_eq_diagCumulant,
      Finset.card_univ, Fintype.card_fin]
    have hid : IdentDistrib (perturbedWhiteNoise 0) id perturbedWhiteNoiseSeq rademacherMeasure :=
      ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable, by
        simpa [Measure.map_id] using map_eval_perturbedWhiteNoise 0⟩
    exact diagCumulant_eq_of_identDistrib hid (k + 1)
  · simp only [hh, ↓reduceIte]
    have hne : ∃ j : Fin k, h j ≠ 0 := by
      by_contra hall; push Not at hall; exact hh (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne
    rw [autocumulant_def]
    let u : Fin (k + 1) → ℤ := Fin.cons 0 h
    have hc : complexJointCumulant Finset.univ
        (fun i ω ↦ (perturbedWhiteNoise (u i) ω : ℂ)) perturbedWhiteNoiseSeq = 0 :=
      complexJointCumulant_eq_zero_of_iIndepFun iIndepFun_perturbedWhiteNoise
        (fun g ↦ (measurable_pi_apply g).aemeasurable) u
        (fun _ _ ↦ Complex.measurable_ofReal)
        ⟨0, Finset.mem_univ _, j₀.succ, Finset.mem_univ _, hj₀.symm⟩
    rw [complexJointCumulant_ofReal_eq_jointCumulant, Complex.ofReal_eq_zero] at hc
    exact hc

private lemma hasAssumptionA_perturbedWhiteNoise (r : ℕ) (_hr : 2 ≤ r) :
    HasAssumptionA r perturbedWhiteNoise perturbedWhiteNoiseSeq := by
  rw [hasAssumptionA_def, hasCumulantFirstMoment_iff]
  intro j
  refine summable_of_ne_finset_zero (s := {0}) fun h hh ↦ ?_
  rw [Finset.mem_singleton] at hh
  rw [autocumulant_perturbedWhiteNoise h, ite_eq_right hh, mul_zero, abs_zero]

private lemma polyspectralDensity_perturbedWhiteNoise {k : ℕ} (θ : Fin k → ℝ) :
    polyspectralDensity perturbedWhiteNoise perturbedWhiteNoiseSeq θ =
      (diagCumulant (k + 1) id rademacherMeasure : ℂ) := by
  rw [polyspectralDensity_def, tsum_eq_single (0 : Fin k → ℤ)]
  · simp [autocumulant_perturbedWhiteNoise]
  · intro h hh; simp [autocumulant_perturbedWhiteNoise h, hh]

private lemma asympVar_perturbedWhiteNoise_eq_zero :
    asympVar perturbedWhiteNoise perturbedWhiteNoiseSeq (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) = 0 := by
  have hcard_pair {m : ℕ} {A B : Matrix (Fin m) (Fin 2) ℕ} (j : Fin m) :
      (pairRowBlock A B j).card = (rowSupport A j).card + (rowSupport B j).card := by
    let e : rowSupport A j ⊕ rowSupport B j ≃ pairRowBlock A B j :=
      { toFun := Sum.elim (fun c ↦ ⟨Sum.inl c.1, inl_mem_pairRowBlock.mpr (mem_rowSupport.mp c.2)⟩)
          (fun d ↦ ⟨Sum.inr d.1, inr_mem_pairRowBlock.mpr (mem_rowSupport.mp d.2)⟩)
        invFun := fun x ↦ match x with
          | ⟨Sum.inl c, hx⟩ => Sum.inl ⟨c, mem_rowSupport.mpr (inl_mem_pairRowBlock.mp hx)⟩
          | ⟨Sum.inr d, hx⟩ => Sum.inr ⟨d, mem_rowSupport.mpr (inr_mem_pairRowBlock.mp hx)⟩
        left_inv := by rintro (⟨c, hc⟩ | ⟨d, hd⟩) <;> rfl
        right_inv := by rintro ⟨(c | d), hx⟩ <;> rfl }
    simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e.symm
  have hrad2 : diagCumulant 2 id rademacherMeasure = 1 := diagCumulant_two_id_rademacherMeasure
  have hrad4 : diagCumulant 4 id rademacherMeasure = -2 := diagCumulant_four_id_rademacherMeasure
  have hcard1 : (validPartitionMatrices 1 2).card = 1 := by
    let A0 : Matrix (Fin 1) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
    have hmem : A0 ∈ validPartitionMatrices 1 2 := by
      rw [mem_validPartitionMatrices]
      exact ⟨fun _ _ ↦ Or.inr rfl, fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [A0]⟩
    have heq : validPartitionMatrices 1 2 = {A0} := by
      ext A; simp only [Finset.mem_singleton]
      refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ hmem⟩
      have hAb := mem_validPartitionMatrices.mp hA
      ext i j; fin_cases i
      simpa [A0] using hAb.2.2 j
    rw [heq, Finset.card_singleton]
  have hlayer1 : asympCovLayer perturbedWhiteNoise perturbedWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) 1 le_rfl =
      ((-8 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [asympCovLayer_def]
    have hterm : ∀ A ∈ validPartitionMatrices 1 2, ∀ B ∈ validPartitionMatrices 1 2,
        (if hA : IsBinaryPartitionMatrix A then
          ∫ z in torusBox (1 + 1 - 1 + 1),
            (1 : ℂ) * conj (1 : ℂ) *
              blockPolyspectrumProd perturbedWhiteNoise perturbedWhiteNoiseSeq A B
                (constrainedTheta le_rfl hA B z) (constrainedOmega (m := 1) (k₁ := 1) (k₂ := 1) z)
          ∂(torusMeasure (1 + 1 - 1 + 1)) else 0) = ((-8 * Real.pi ^ 2 : ℝ) : ℂ) := by
      intro A hA B hB
      have hAb := mem_validPartitionMatrices.mp hA
      have hBb := mem_validPartitionMatrices.mp hB
      simp only [hAb, ↓reduceDIte]
      have hcA : rowSupport A 0 = Finset.univ := by
        ext j; simp only [mem_rowSupport, Finset.mem_univ, iff_true]; simpa using hAb.2.2 j
      have hcB : rowSupport B 0 = Finset.univ := by
        ext j; simp only [mem_rowSupport, Finset.mem_univ, iff_true]; simpa using hBb.2.2 j
      have hblk (z : Fin 2 → ℝ) :
          blockPolyspectrumProd perturbedWhiteNoise perturbedWhiteNoiseSeq A B
            (constrainedTheta le_rfl hAb B z)
            (constrainedOmega (m := 1) (k₁ := 1) (k₂ := 1) z) = (-2 : ℂ) := by
        rw [blockPolyspectrumProd_def, Fin.prod_univ_one, polyspectralDensity_perturbedWhiteNoise]
        have h4 : (pairRowBlock A B 0).card - 1 + 1 = 4 := by
          rw [hcard_pair, hcA, hcB, card_univ, Fintype.card_fin]
        rw [h4, hrad4]; norm_num
      simp_rw [map_one, mul_one, one_mul, hblk]
      rw [show (1 + 1 - 1 + 1 : ℕ) = 2 by decide, setIntegral_const, Complex.real_smul,
        show (torusMeasure 2).real (torusBox 2) = (2 * Real.pi) ^ 2 by
          rw [measureReal_def, torusBox_def, torusMeasure_def, Measure.pi_pi]
          simp [Real.volume_Icc, ← two_mul, Real.pi_pos.le]]
      push_cast; ring
    rw [Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ hterm A hA B hB]
    simp [hcard1]
  have hcard2 : (validPartitionMatrices 2 2).card = 2 := by
    let pm (σ : Equiv.Perm (Fin 2)) : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if σ i = j then 1 else 0
    have hpm_mem (σ : Equiv.Perm (Fin 2)) : pm σ ∈ validPartitionMatrices 2 2 := by
      rw [mem_validPartitionMatrices]
      refine ⟨fun i j ↦ by dsimp [pm]; split_ifs <;> simp,
        fun i ↦ ⟨σ i, by simp [pm]⟩, fun j ↦ ?_⟩
      simp only [pm, Matrix.of_apply, show ∀ i, (σ i = j ↔ i = σ.symm j) from fun i ↦
        (Equiv.eq_symm_apply σ).symm, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpm_inj : Function.Injective pm := fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ by
      have h1 := congrFun (congrFun h i) (σ₁ i)
      simp only [pm, Matrix.of_apply, ↓reduceIte] at h1
      exact (by_contra fun hne ↦ by simp [hne] at h1 : σ₂ i = σ₁ i).symm
    have hpm_surj : ∀ A ∈ validPartitionMatrices 2 2, ∃ σ, pm σ = A := fun A hA ↦ by
      have hAb := mem_validPartitionMatrices.mp hA
      let e := Equiv.ofBijective (colOwner hAb)
        ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨colOwner_surjective hAb, rfl⟩)
      refine ⟨e.symm, Matrix.ext fun i j ↦ ?_⟩
      have hij : e.symm i = j ↔ A i j = 1 := by
        rw [Equiv.symm_apply_eq]; exact eq_colOwner_iff hAb
      rcases hAb.1 i j with h0 | h1 <;> [simp [pm, hij, h0]; simp [pm, hij, h1]]
    have heq : validPartitionMatrices 2 2 = Finset.univ.image pm := by
      ext A; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hA ↦ hpm_surj A hA, fun ⟨σ, hσ⟩ ↦ hσ ▸ hpm_mem σ⟩
    rw [heq, Finset.card_image_of_injective _ hpm_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hlayer2 : asympCovLayer perturbedWhiteNoise perturbedWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) 2 (by omega) =
      ((8 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [asympCovLayer_def]
    have hrow1 {A : Matrix (Fin 2) (Fin 2) ℕ} (hA : IsBinaryPartitionMatrix A) (j : Fin 2) :
        (rowSupport A j).card = 1 := by
      have hs := sum_row_sum_eq hA
      simp_rw [← card_rowSupport hA] at hs
      rw [Fin.sum_univ_two] at hs
      have h0 := one_le_card.mpr (rowSupport_nonempty hA 0)
      have h1 := one_le_card.mpr (rowSupport_nonempty hA 1)
      fin_cases j
      · change (rowSupport A 0).card = 1; omega
      · change (rowSupport A 1).card = 1; omega
    have hterm : ∀ A ∈ validPartitionMatrices 2 2, ∀ B ∈ validPartitionMatrices 2 2,
        (if hA : IsBinaryPartitionMatrix A then
          ∫ z in torusBox (1 + 1 - 2 + 1),
            (1 : ℂ) * conj (1 : ℂ) *
              blockPolyspectrumProd perturbedWhiteNoise perturbedWhiteNoiseSeq A B
                (constrainedTheta (by omega : 1 ≤ 2) hA B z)
                (constrainedOmega (m := 2) (k₁ := 1) (k₂ := 1) z)
          ∂(torusMeasure (1 + 1 - 2 + 1)) else 0) = ((2 * Real.pi : ℝ) : ℂ) := by
      intro A hA B hB
      have hAb := mem_validPartitionMatrices.mp hA
      have hBb := mem_validPartitionMatrices.mp hB
      simp only [hAb, ↓reduceDIte]
      have hblk (z : Fin 1 → ℝ) :
          blockPolyspectrumProd perturbedWhiteNoise perturbedWhiteNoiseSeq A B
            (constrainedTheta (by omega : 1 ≤ 2) hAb B z)
            (constrainedOmega (m := 2) (k₁ := 1) (k₂ := 1) z) = 1 := by
        rw [blockPolyspectrumProd_def]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        rw [polyspectralDensity_perturbedWhiteNoise]
        have h2 : (pairRowBlock A B j).card - 1 + 1 = 2 := by
          rw [hcard_pair, hrow1 hAb j, hrow1 hBb j]
        rw [h2, hrad2, Complex.ofReal_one]
      simp_rw [map_one, mul_one, one_mul, hblk]
      rw [show (1 + 1 - 2 + 1 : ℕ) = 1 by decide, setIntegral_const, Complex.real_smul,
        show (torusMeasure 1).real (torusBox 1) = 2 * Real.pi by
          rw [measureReal_def, torusBox_def, torusMeasure_def, Measure.pi_pi]
          simp [Real.volume_Icc, ← two_mul, Real.pi_pos.le]]
      push_cast; ring
    rw [Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ hterm A hA B hB]
    simp only [Finset.sum_const, hcard2, nsmul_eq_mul, Nat.factorial_two, Nat.cast_ofNat]
    push_cast; ring
  rw [asympVar_def, asympCov_def,
    show min (1 + 1) (1 + 1) = 2 by decide,
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [le_rfl, ↓reduceDIte, show (1 : ℕ) ≤ 2 by omega, hlayer1, hlayer2]
  simp

private lemma map_polyspectralMeanEst_perturbed_eq_gaussian (T : ℕ) :
    perturbedWhiteNoiseSeq.map (fun ω ↦
        √(T : ℝ) * ((polyspectralMeanEst T perturbedWhiteNoise (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ω).re -
          (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq
            (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re)) =
      gaussianWhiteNoiseSeq.map (fun ω ↦
        √(T : ℝ) * ((polyspectralMeanEst T gaussianWhiteNoise (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ω).re -
          (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq
            (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re)) := by
  have hprob : ∀ s : ℤ, IsProbabilityMeasure
      (if s = 0 then rademacherMeasure else gaussianReal 0 1) := fun s ↦ by
    split_ifs <;> infer_instance
  -- Both `polyspectralMean`s equal `2π`.
  have hmean_eq :
      (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq
          (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re =
        (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq
          (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re := by
    have hrad2 : diagCumulant 2 id rademacherMeasure = 1 := diagCumulant_two_id_rademacherMeasure
    have hgau2 : diagCumulant 2 id (gaussianReal 0 1) = 1 := by
      rw [diagCumulant_two]
      simp only [id_eq, TauCeti.Probability.integral_sq_gaussianReal, integral_id_gaussianReal]
      norm_num
    have hp1 : polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq
        (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) =
        ∫ _ in torusBox 1, (1 : ℂ) ∂torusMeasure 1 := by
      rw [polyspectralMean_def]
      refine setIntegral_congr_fun (measurableSet_torusBox 1) fun θ _ ↦ ?_
      rw [polyspectralDensity_perturbedWhiteNoise, hrad2]; simp
    have hp2 : polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq
        (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) =
        ∫ _ in torusBox 1, (1 : ℂ) ∂torusMeasure 1 := by
      rw [polyspectralMean_def]
      refine setIntegral_congr_fun (measurableSet_torusBox 1) fun θ _ ↦ ?_
      have : IsProbabilityMeasure (iidSeqMeasure (gaussianReal 0 1)) :=
        isProbabilityMeasure_iidSeqMeasure
      have hpd := polyspectralDensity_twoSidedLinearProcess (k := 1)
        isTwoSidedIID_coordInnov
        ((identDistrib_coordInnov_zero (μ := gaussianReal 0 1)).symm.memLp_snd
          (memLp_id_gaussianReal 2)) summable_abs_rademacherFilter θ
      rw [gaussianWhiteNoise_def, gaussianWhiteNoiseSeq_def, hpd,
        diagCumulant_eq_of_identDistrib (identDistrib_coordInnov_zero (μ := gaussianReal 0 1)) 2,
        hgau2]
      simp [filterTransferFun_rademacherFilter]
    rw [hp1, hp2]
  rw [hmean_eq]
  -- Factor `polyspectralMeanEst T` through the finite projection onto `S = Finset.Icc 1 T`.
  let S : Finset ℤ := (Finset.Icc 1 T).image (fun t : ℕ ↦ (t : ℤ))
  let proj : (ℤ → ℝ) → (S → ℝ) := S.restrict
  have hproj_meas : Measurable proj := Measurable.of_eval fun i : S ↦ measurable_pi_apply i.1
  let extVal : (S → ℝ) → (ℤ → ℝ) := fun x t ↦ if ht : t ∈ S then x ⟨t, ht⟩ else 0
  let Φ (x : S → ℝ) : ℝ :=
    √(T : ℝ) * ((polyspectralMeanEst T perturbedWhiteNoise (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))
      (extVal x)).re -
      (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq
        (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re)
  have hΦ_meas : Measurable Φ := by
    have hext_meas : ∀ t : ℤ, Measurable fun x : S → ℝ ↦ extVal x t := fun t ↦ by
      dsimp only [extVal]; split_ifs with ht
      · exact measurable_pi_apply (⟨t, ht⟩ : S)
      · exact measurable_const
    have hdft (a : ℝ) :
        Measurable fun x : S → ℝ ↦ sampleDFT T perturbedWhiteNoise a (extVal x) := by
      simp only [sampleDFT_def, perturbedWhiteNoise]
      exact Finset.measurable_sum _ fun t _ ↦
        (Complex.measurable_ofReal.comp (hext_meas (t : ℤ))).mul measurable_const
    have hhp (θ : Fin 1 → ℝ) :
        Measurable fun x : S → ℝ ↦ higherPeriodogram T 1 perturbedWhiteNoise θ (extVal x) := by
      simp only [higherPeriodogram_eq_mul_last, Fin.prod_univ_one, Fin.sum_univ_one]
      exact (measurable_const.mul (hdft (θ 0))).mul (hdft (-θ 0))
    have hest : Measurable fun x : S → ℝ ↦
        polyspectralMeanEst T perturbedWhiteNoise (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (extVal x) := by
      simp only [polyspectralMeanEst_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun θ _ ↦
        ((hhp θ).mul measurable_const).mul measurable_const)
    exact measurable_const.mul ((Complex.measurable_re.comp hest).sub measurable_const)
  have hfac1 : (fun ω : ℤ → ℝ ↦ √(T : ℝ) *
      ((polyspectralMeanEst T perturbedWhiteNoise (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ω).re -
        (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq
          (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re)) = Φ ∘ proj := by
    ext ω; dsimp only [Function.comp_apply, Φ]
    congr 2; congr 1
    simp only [polyspectralMeanEst_def]
    congr 1; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    congr 2
    simp only [higherPeriodogram_eq_mul_last, Fin.prod_univ_one, Fin.sum_univ_one, sampleDFT_def]
    congr 1 <;> [congr 1; skip] <;> (
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htS : (t : ℤ) ∈ S := Finset.mem_image_of_mem _ ht
      simp [perturbedWhiteNoise, extVal, htS, proj])
  have hfac2 : (fun ω : ℤ → ℝ ↦ √(T : ℝ) *
      ((polyspectralMeanEst T gaussianWhiteNoise (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ω).re -
        (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq
          (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re)) = Φ ∘ proj := by
    ext ω; dsimp only [Function.comp_apply, Φ]
    congr 2; congr 1
    simp only [polyspectralMeanEst_def]
    congr 1; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    congr 2
    simp only [higherPeriodogram_eq_mul_last, Fin.prod_univ_one, Fin.sum_univ_one, sampleDFT_def]
    congr 1 <;> [congr 1; skip] <;> (
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htS : (t : ℤ) ∈ S := Finset.mem_image_of_mem _ ht
      simp [gaussianWhiteNoise_apply, perturbedWhiteNoise, extVal, htS, proj])
  rw [hfac1, hfac2, ← Measure.map_map hΦ_meas hproj_meas, ← Measure.map_map hΦ_meas hproj_meas]
  congr 1
  -- Both measures push forward under `proj` to `Measure.pi (fun _ : S ↦ gaussianReal 0 1)`.
  have hmap1 : perturbedWhiteNoiseSeq.map proj = Measure.pi fun _ : S ↦ gaussianReal 0 1 := by
    rw [perturbedWhiteNoiseSeq]
    have h1 := Measure.infinitePi_map_restrict
      (fun t : ℤ ↦ if t = 0 then rademacherMeasure else gaussianReal 0 1) (I := S)
    have hsub : Measure.pi (fun i : S ↦ if i.1 = 0 then rademacherMeasure else gaussianReal 0 1) =
        Measure.pi (fun _ : S ↦ gaussianReal 0 1) := by
      congr 1; funext i
      have hne : i.1 ≠ 0 := by
        rcases Finset.mem_image.mp i.2 with ⟨t, ht, hti⟩
        rw [Finset.mem_Icc] at ht; omega
      simp [hne]
    exact h1.trans hsub
  have hmap2 : gaussianWhiteNoiseSeq.map proj = Measure.pi fun _ : S ↦ gaussianReal 0 1 := by
    rw [gaussianWhiteNoiseSeq_def, iidSeqMeasure_def]
    exact Measure.infinitePi_map_restrict (fun _ : ℤ ↦ gaussianReal 0 1) (I := S)
  rw [hmap1, hmap2]

/-- **Counterexample to Theorem 1 under second-order-only stationarity (`arXiv:2410.15187v1`)**:
`perturbedWhiteNoise` is zero-mean, second-order stationary (`IsMomentStationaryUpTo 2`), has
finite moments of all orders, and satisfies `Assumption A[r]` for all `r ≥ 2`, yet
`asympVar perturbedWhiteNoise perturbedWhiteNoiseSeq 1 = 0` while
`√T (Re M̂_1(f_1) - Re M_1(f_1))` converges in distribution to `N(0, 8π²)` rather than
`N(0, 0)`. -/
theorem secondOrderStationary_theo1_counterexample :
    IsZeroMean perturbedWhiteNoise perturbedWhiteNoiseSeq ∧
    IsMomentStationaryUpTo 2 perturbedWhiteNoise perturbedWhiteNoiseSeq ∧
    (∀ p : ℕ, ∀ t : ℤ, MemLp (perturbedWhiteNoise t) (p : ℝ≥0∞) perturbedWhiteNoiseSeq) ∧
    (∀ r : ℕ, 2 ≤ r → HasAssumptionA r perturbedWhiteNoise perturbedWhiteNoiseSeq) ∧
    asympVar perturbedWhiteNoise perturbedWhiteNoiseSeq (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) = 0 ∧
    (∃ v : ℝ≥0, (v : ℝ) = 8 * Real.pi ^ 2 ∧ (v : ℝ) ≠ 0 ∧
      TendstoInDistribution (fun (T : ℕ) ω ↦
          √(T : ℝ) * ((polyspectralMeanEst T perturbedWhiteNoise
              (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ω).re -
            (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq
              (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re))
        atTop id (fun _ ↦ perturbedWhiteNoiseSeq) (gaussianReal 0 v)) ∧
    ¬ TendstoInDistribution (fun (T : ℕ) ω ↦
        √(T : ℝ) * ((polyspectralMeanEst T perturbedWhiteNoise
            (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ω).re -
          (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq
            (fun _ : Fin 1 → ℝ ↦ (1 : ℂ))).re))
      atTop id (fun _ ↦ perturbedWhiteNoiseSeq) (gaussianReal 0 0) := by
  have := isProbabilityMeasure_perturbedWhiteNoiseSeq
  have : IsProbabilityMeasure gaussianWhiteNoiseSeq := isProbabilityMeasure_gaussianWhiteNoiseSeq'
  -- Establish Gaussian CLT on `gaussianWhiteNoise` via `theo1_re_clt`.
  let g1 : (Fin 1 → ℝ) → ℂ := fun _ ↦ 1
  have hg1_h : IsHermitianWeight g1 := (isHermitianWeight_def _).mpr fun _ ↦ by simp [g1]
  have hg1_b : IsBoundedOnTorus g1 := (isBoundedOnTorus_def _).mpr ⟨1, fun _ _ ↦ by simp [g1]⟩
  have hg1_c : IsAEContinuousOnTorus g1 := IsAEContinuousOnTorus.of_continuous continuous_const
  have hg1_r : HasDiscretizationRate g1 :=
    (hasDiscretizationRate_of_lipschitz (g := g1) (B := 1) (L := 0) le_rfl
      (fun _ _ ↦ by simp [g1]) (fun _ _ _ _ ↦ by simp [g1])).2.2
  have hX_stat : ∀ r : ℕ, 1 ≤ r →
      IsMomentStationaryUpTo r gaussianWhiteNoise gaussianWhiteNoiseSeq :=
    prop2_missing_factor_counterexample.2.2.1
  have hX_mean : IsZeroMean gaussianWhiteNoise gaussianWhiteNoiseSeq :=
    prop2_missing_factor_counterexample.2.1
  have hX_A : ∀ r : ℕ, 2 ≤ r → HasAssumptionA r gaussianWhiteNoise gaussianWhiteNoiseSeq :=
    prop2_missing_factor_counterexample.2.2.2.1
  have hvar_eq : asympVar gaussianWhiteNoise gaussianWhiteNoiseSeq g1 = 8 * Real.pi ^ 2 :=
    prop2_missing_factor_counterexample.2.2.2.2.2.2.2.2.1
  let v : ℝ≥0 := ⟨asympVar gaussianWhiteNoise gaussianWhiteNoiseSeq g1,
    asympVar_nonneg le_rfl hX_mean (hX_stat 4 (by omega)) (fun r hr _ ↦ hX_A r hr) hg1_b hg1_c⟩
  have hv_val : (v : ℝ) = 8 * Real.pi ^ 2 := hvar_eq
  have hv_ne : (v : ℝ) ≠ 0 := by rw [hv_val]; positivity
  have hclt_gau : TendstoInDistribution (fun (T : ℕ) ω ↦
      √(T : ℝ) * ((polyspectralMeanEst T gaussianWhiteNoise g1 ω).re -
        (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq g1).re))
      atTop id (fun _ ↦ gaussianWhiteNoiseSeq) (gaussianReal 0 v) :=
    theo1_re_clt le_rfl hX_mean hX_stat hX_A hg1_h hg1_b hg1_c hg1_r
      ⟨measurable_id.aemeasurable, by rw [Measure.map_id]⟩
  have hae_pert (T : ℕ) : AEMeasurable (fun ω ↦ √(T : ℝ) *
      ((polyspectralMeanEst T perturbedWhiteNoise g1 ω).re -
        (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq g1).re))
      perturbedWhiteNoiseSeq :=
    ((memLp_re_polyspectralMeanEst (r := 1) le_rfl
      (fun t ↦ memLp_perturbedWhiteNoise 2 t) T g1 |>.sub
        (memLp_const _)).const_mul _).aestronglyMeasurable.aemeasurable
  have hclt_pert : TendstoInDistribution (fun (T : ℕ) ω ↦
      √(T : ℝ) * ((polyspectralMeanEst T perturbedWhiteNoise g1 ω).re -
        (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq g1).re))
      atTop id (fun _ ↦ perturbedWhiteNoiseSeq) (gaussianReal 0 v) := by
    refine ⟨hae_pert, measurable_id.aemeasurable, ?_⟩
    have hfun : (fun n : ℕ ↦ (⟨Measure.map (fun ω ↦ √(n : ℝ) *
          ((polyspectralMeanEst n perturbedWhiteNoise g1 ω).re -
            (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq g1).re))
          perturbedWhiteNoiseSeq,
          (Measure.isProbabilityMeasure_map_iff (hae_pert n)).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ)) =
        fun n : ℕ ↦ ⟨Measure.map (fun ω ↦ √(n : ℝ) *
          ((polyspectralMeanEst n gaussianWhiteNoise g1 ω).re -
            (polyspectralMean gaussianWhiteNoise gaussianWhiteNoiseSeq g1).re))
          gaussianWhiteNoiseSeq,
          (Measure.isProbabilityMeasure_map_iff
            (hclt_gau.forall_aemeasurable n)).mpr inferInstance⟩ :=
      funext fun n ↦ Subtype.ext (map_polyspectralMeanEst_perturbed_eq_gaussian n)
    rw [hfun]
    exact hclt_gau.tendsto
  have hnot_zero : ¬ TendstoInDistribution (fun (T : ℕ) ω ↦
      √(T : ℝ) * ((polyspectralMeanEst T perturbedWhiteNoise g1 ω).re -
        (polyspectralMean perturbedWhiteNoise perturbedWhiteNoiseSeq g1).re))
      atTop id (fun _ ↦ perturbedWhiteNoiseSeq) (gaussianReal 0 0) := by
    intro h0
    have huniq := tendsto_nhds_unique hclt_pert.tendsto h0.tendsto
    have hmeas : gaussianReal 0 v = gaussianReal 0 0 := by
      simpa [Measure.map_id] using congrArg Subtype.val huniq
    have hv0 : (v : ℝ) = 0 := by
      have hv1 := congrArg (fun μ : Measure ℝ ↦ variance id μ) hmeas
      simpa [variance_id_gaussianReal] using hv1
    exact hv_ne hv0
  exact ⟨integral_perturbedWhiteNoise, isMomentStationaryUpTo_two_perturbedWhiteNoise,
    memLp_perturbedWhiteNoise, hasAssumptionA_perturbedWhiteNoise,
    asympVar_perturbedWhiteNoise_eq_zero, ⟨v, hv_val, hv_ne, hclt_pert⟩, hnot_zero⟩

end SecondOrderStationarityCounterexample

/-! ### 3. Section 2 Examples 1 & 2 Counterexamples -/
section Example1And2Counterexamples

/-- **Counterexample to the non-circular `k = 1` identity in Section 2 Example 1
(`bj-template.tex:600–618`)**: under stationary zero-mean standard Gaussian white noise
`gaussianWhiteNoise` on `gaussianWhiteNoiseSeq` (satisfying all standing and Proposition 1–2
assumptions, together with `lagWeight (k := 1) ![1]`), at `T = 2` and lag `h₁ = 1` the estimator
`M̂_g(f_1)` subtracts the `θ = 0` squared sample mean and wraps modulo `2`, giving
`E[Re M̂_g(f_1)] = -1/2 ≠ 0 = E[T⁻¹ X_1 X_2]` (the non-circular sample covariance
`\hat{\gamma}(1)` at `bj-template.tex:601`), so `Re M̂_g(f_1)` is not a.e. equal to the
non-circular formula; on the concrete outcome `ω₀(1) = 1`, `ω₀(t) = -1` (`t ≠ 1`),
`Re M̂_g(f_1)(ω₀) = -1 ≠ -1/2 = T⁻¹ X_1(ω₀) X_2(ω₀)`. -/
theorem example1_noncircular_counterexample :
    let X := gaussianWhiteNoise
    let P := gaussianWhiteNoiseSeq
    let g := lagWeight (k := 1) ![1]
    let ω₀ : ℤ → ℝ := fun t ↦ if t = 1 then 1 else -1
    IsProbabilityMeasure P ∧
    IsZeroMean X P ∧
    (∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r X P) ∧
    (∀ r : ℕ, 2 ≤ r → HasAssumptionA r X P) ∧
    IsHermitianWeight g ∧
    IsBoundedOnTorus g ∧
    IsAEContinuousOnTorus g ∧
    HasDiscretizationRate g ∧
    (∫ ω, (polyspectralMeanEst 2 X g ω).re ∂P) = -(1 / 2 : ℝ) ∧
    (∫ ω, (2 : ℝ)⁻¹ * (X 1 ω * X 2 ω) ∂P) = 0 ∧
    (∫ ω, (polyspectralMeanEst 2 X g ω).re ∂P) ≠
      (∫ ω, (2 : ℝ)⁻¹ * (X 1 ω * X 2 ω) ∂P) ∧
    ¬ (∀ᵐ ω ∂P, (polyspectralMeanEst 2 X g ω).re = (2 : ℝ)⁻¹ * (X 1 ω * X 2 ω)) ∧
    (polyspectralMeanEst 2 X g ω₀).re = -1 ∧
    (2 : ℝ)⁻¹ * (X 1 ω₀ * X 2 ω₀) = -(1 / 2 : ℝ) ∧
    (polyspectralMeanEst 2 X g ω₀).re ≠ (2 : ℝ)⁻¹ * (X 1 ω₀ * X 2 ω₀) := by
  intro X P g ω₀
  have hstand := prop2_missing_factor_counterexample
  have hpt (ω : ℤ → ℝ) : (polyspectralMeanEst 2 X g ω).re =
      (1 / 2 : ℝ) * (ω 1 * ω 2) - (1 / 4 : ℝ) * (ω 1 * ω 1) - (1 / 4 : ℝ) * (ω 2 * ω 2) := by
    rw [polyspectralMeanEst_lagWeight_one (by omega : 1 ≤ 2) X 1 ω, Complex.ofReal_re,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [X, gaussianWhiteNoise_apply, Nat.cast_ofNat]
    norm_num; ring
  have hind (t s : ℤ) : Integrable (fun ω : ℤ → ℝ ↦ ω t * ω s) P :=
    (by simpa using memLp_eval_gaussianWhiteNoiseSeq 2 t :
      MemLp (fun ω : ℤ → ℝ ↦ ω t) 2 P).integrable_mul
      (by simpa using memLp_eval_gaussianWhiteNoiseSeq 2 s)
  have hint_est : (∫ ω, (polyspectralMeanEst 2 X g ω).re ∂P) = -(1 / 2 : ℝ) := by
    simp_rw [hpt]
    rw [integral_sub
        (f := fun ω : ℤ → ℝ ↦ (1 / 2 : ℝ) * (ω 1 * ω 2) - (1 / 4 : ℝ) * (ω 1 * ω 1))
        (g := fun ω : ℤ → ℝ ↦ (1 / 4 : ℝ) * (ω 2 * ω 2))
        ((hind 1 2 |>.const_mul _).sub (hind 1 1 |>.const_mul _))
        (hind 2 2 |>.const_mul _),
      integral_sub
        (f := fun ω : ℤ → ℝ ↦ (1 / 2 : ℝ) * (ω 1 * ω 2))
        (g := fun ω : ℤ → ℝ ↦ (1 / 4 : ℝ) * (ω 1 * ω 1))
        (hind 1 2 |>.const_mul _) (hind 1 1 |>.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [P, integral_mul_eval_gaussianWhiteNoiseSeq]
    norm_num
  have hint_nc : (∫ ω, (2 : ℝ)⁻¹ * (X 1 ω * X 2 ω) ∂P) = 0 := by
    simp_rw [X, gaussianWhiteNoise_apply]
    rw [integral_const_mul, integral_mul_eval_gaussianWhiteNoiseSeq 1 2]
    norm_num
  have hne_int : (∫ ω, (polyspectralMeanEst 2 X g ω).re ∂P) ≠
      (∫ ω, (2 : ℝ)⁻¹ * (X 1 ω * X 2 ω) ∂P) := by
    rw [hint_est, hint_nc]; norm_num
  have hnot_ae : ¬ (∀ᵐ ω ∂P, (polyspectralMeanEst 2 X g ω).re = (2 : ℝ)⁻¹ * (X 1 ω * X 2 ω)) :=
    fun hae ↦ hne_int (integral_congr_ae hae)
  have hω₀_est : (polyspectralMeanEst 2 X g ω₀).re = -1 := by
    rw [hpt ω₀]; norm_num [ω₀]
  have hω₀_nc : (2 : ℝ)⁻¹ * (X 1 ω₀ * X 2 ω₀) = -(1 / 2 : ℝ) := by
    norm_num [X, gaussianWhiteNoise_apply, ω₀]
  have hω₀_ne : (polyspectralMeanEst 2 X g ω₀).re ≠ (2 : ℝ)⁻¹ * (X 1 ω₀ * X 2 ω₀) := by
    rw [hω₀_est, hω₀_nc]; norm_num
  exact ⟨hstand.1, hstand.2.1, hstand.2.2.1, hstand.2.2.2.1,
    isHermitianWeight_lagWeight ![1], isBoundedOnTorus_lagWeight ![1],
    isAEContinuousOnTorus_lagWeight ![1], hasDiscretizationRate_lagWeight ![1],
    hint_est, hint_nc, hne_int, hnot_ae, hω₀_est, hω₀_nc, hω₀_ne⟩

/-- **Counterexample to the omitted sub-manifold in Section 2 Example 1 (`k = 2`,
`bj-template.tex:644–647, 662`)**: the discrete Fourier-grid point
`θ = (π/2, -π/2) ∈ F_4^2 ⊆ (-π, π]²` satisfies `θ 0 ≠ 0` and `θ 1 ≠ 0`, yet `θ 0 + θ 1 = 0`,
so `¬ isNonResonantFreq θ` and `nonResonantIndicator θ = 0`. -/
theorem example1_k2_submanifold_counterexample :
    let θ : Fin 2 → ℝ := ![Real.pi / 2, -(Real.pi / 2)]
    θ ∈ torusIocBox 2 ∧ (∀ i : Fin 2, θ i ∈ angularFourierGrid 4) ∧
      θ 0 ≠ 0 ∧ θ 1 ≠ 0 ∧ ¬ isNonResonantFreq θ ∧ nonResonantIndicator θ = 0 := by
  intro θ
  have hmem : θ ∈ torusIocBox 2 := fun j _ ↦ by
    fin_cases j <;> simp [θ] <;> constructor <;> linarith [Real.pi_pos]
  have hgrid : ∀ i : Fin 2, θ i ∈ angularFourierGrid 4 := fun i ↦ by
    rw [mem_angularFourierGrid_iff (by omega : 1 ≤ 4)]
    fin_cases i
    · refine ⟨⟨by simp [θ]; linarith [Real.pi_pos],
        by simp [θ]; linarith [Real.pi_pos]⟩, 1, ?_⟩
      simp [θ, angularFourierFreq_def]; ring
    · refine ⟨⟨by simp [θ]; linarith [Real.pi_pos],
        by simp [θ]; linarith [Real.pi_pos]⟩, -1, ?_⟩
      simp [θ, angularFourierFreq_def]; ring
  have hnot : ¬ isNonResonantFreq θ := by
    rw [isNonResonantFreq_def]; push Not
    refine ⟨Finset.univ, Finset.univ_nonempty, 0, ?_⟩
    simp [θ, Fin.sum_univ_two]
  exact ⟨hmem, hgrid, by simp [θ, Real.pi_ne_zero], by simp [θ, Real.pi_ne_zero], hnot,
    nonResonantIndicator_of_neg hnot⟩

/-- **Counterexample to the omitted triple-sum sub-manifold in Section 2 Example 2 (`k = 3`,
`bj-template.tex:776–778`)**: the discrete Fourier-grid point
`θ = (2π/3, 2π/3, 2π/3) ∈ F_3^3 ⊆ (-π, π]³` satisfies `θ i ≠ 0` and `θ i + θ j ≠ 0` for all
`i, j`, yet `θ 0 + θ 1 + θ 2 = 2π`, so `¬ isNonResonantFreq θ` and `nonResonantIndicator θ = 0`. -/
theorem example2_k3_submanifold_counterexample :
    let θ : Fin 3 → ℝ := ![2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3]
    θ ∈ torusIocBox 3 ∧ (∀ i : Fin 3, θ i ∈ angularFourierGrid 3) ∧
      (∀ i : Fin 3, θ i ≠ 0) ∧ (∀ i j : Fin 3, θ i + θ j ≠ 0) ∧
      ¬ isNonResonantFreq θ ∧ nonResonantIndicator θ = 0 := by
  intro θ
  have hmem : θ ∈ torusIocBox 3 := fun j _ ↦ by
    fin_cases j <;> simp [θ] <;> constructor <;> linarith [Real.pi_pos]
  have hgrid : ∀ i : Fin 3, θ i ∈ angularFourierGrid 3 := fun i ↦ by
    rw [mem_angularFourierGrid_iff (by omega : 1 ≤ 3)]
    fin_cases i <;>
      exact ⟨⟨by simp [θ]; linarith [Real.pi_pos],
        by simp [θ]; linarith [Real.pi_pos]⟩, 1, by
        simp [θ, angularFourierFreq_def]⟩
  have hne : ∀ i : Fin 3, θ i ≠ 0 := fun i ↦ by
    fin_cases i; all_goals simp [θ]
  have hpair : ∀ i j : Fin 3, θ i + θ j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ]
  have hnot : ¬ isNonResonantFreq θ := by
    rw [isNonResonantFreq_def]; push Not
    refine ⟨Finset.univ, Finset.univ_nonempty, 1, ?_⟩
    simp [Fin.sum_univ_three, θ]; ring
  exact ⟨hmem, hgrid, hne, hpair, hnot, nonResonantIndicator_of_neg hnot⟩

end Example1And2Counterexamples

end Papers.arxiv_2410_15187
