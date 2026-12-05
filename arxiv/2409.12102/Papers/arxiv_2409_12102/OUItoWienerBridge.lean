module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Papers.arxiv_2409_12102.OUMatrixTheory
public import Papers.arxiv_2409_12102.SDEExistenceUniqueness

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ornstein–Uhlenbeck Propagator Semigroup, Deterministic Itô Integration by Parts, and Wiener Bridge

This module develops the propagator calculus and deterministic Brownian stochastic-integral
identities underlying Chapter 3, Theorems 3.2–3.3 of Vivek Kaushik, *Cyclicity Analysis of the
Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`):

1. **OU propagator semigroup and $C^1$ regularity**: `ouGreen_add`, `ouGreen_sub`,
   `continuous_ouGreen`, `hasDerivAt_ouGreen`, `hasDerivAt_ouGreen_apply`, `deriv_ouGreen_apply`,
   and `contDiff_one_ouGreen_apply`.
2. **Deterministic $C^1$ integration by parts for Brownian Itô integrals**:
   `brownianIntegrable_of_memLp_det`, `brownianIntegrable_of_continuous_det`,
   `itoIntegral_finset_sum_indist`, and `itoIntegral_det_mul_ae_eq`.
3. **Isometric bridge to the Paley–Wiener–Zygmund $L^2$ Wiener integral**:
   `itoIntegral_det_ae_eq_wienerIntegralL2`, identifying the adapted Brownian Itô integral of any
   strongly measurable deterministic $L^2$ integrand with `IsPreBrownianReal.wienerIntegralL2`.

## Main declarations

- `ouGreen_add`, `ouGreen_sub`, `continuous_ouGreen`, `hasDerivAt_ouGreen`,
  `hasDerivAt_ouGreen_apply`, `deriv_ouGreen_apply`, `contDiff_one_ouGreen_apply`.
- `brownianIntegrable_of_memLp_det`, `brownianIntegrable_of_continuous_det`,
  `itoIntegral_finset_sum_indist`, `itoIntegral_det_mul_ae_eq`,
  `itoIntegral_det_ae_eq_wienerIntegralL2`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.1, Theorem 3.2 `\label{thm: OU Process Explicit Representation Theorem}` and Theorem 3.3
`\label{thm: OU Process is Gaussian}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Matrix TauCeti TauCeti.Probability
open TauCeti.Finance
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### 1. Propagator Semigroup and Regularity Helpers -/

section OUPropagatorHelpers

/-- Semigroup identity `G(s + t) = G(s) * G(t)` for the OU propagator `ouGreen`. -/
theorem ouGreen_add {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    ouGreen B (s + t) = ouGreen B s * ouGreen B t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  rw [ouGreen_def, ouGreen_def, ouGreen_def, neg_add, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left (-s)).smul_right (-t))

/-- Difference propagator identity `G(t - s) = G(t) * G(-s)`. -/
theorem ouGreen_sub {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t s : ℝ) :
    ouGreen B (t - s) = ouGreen B t * ouGreen B (-s) := by
  rw [sub_eq_add_neg, ouGreen_add]

/-- Continuity of `t ↦ ouGreen B t`. -/
theorem continuous_ouGreen {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (ouGreen B) := by
  have heq : ouGreen B = fun t : ℝ ↦ NormedSpace.exp (t • (-B)) := by
    ext t i j
    rw [ouGreen_def, neg_smul, smul_neg]
  rw [heq]
  exact (differentiable_exp_smul_real (-B)).continuous

/-- Derivative of `t ↦ ouGreen B t` at `t`: `deriv = -(B * ouGreen B t)`. -/
theorem hasDerivAt_ouGreen {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    HasDerivAt (ouGreen B) (-(B * ouGreen B t)) t := by
  have heq : ouGreen B = fun s : ℝ ↦ NormedSpace.exp (s • (-B)) := by
    ext s i j
    rw [ouGreen_def, neg_smul, smul_neg]
  have hd := (hasDerivAt_exp_smul_real (-B) t).1
  rw [Matrix.neg_mul] at hd
  exact heq ▸ hd

/-- Coordinatewise derivative of `t ↦ ouGreen B t i j`. -/
theorem hasDerivAt_ouGreen_apply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s : ℝ ↦ ouGreen B s i j) (-(B * ouGreen B t) i j) t := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℝ) i)
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ouGreen B t)

/-- Coordinatewise `deriv` of `t ↦ ouGreen B t i j`. -/
theorem deriv_ouGreen_apply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i j : Fin N) :
    deriv (fun s : ℝ ↦ ouGreen B s i j) t = -(B * ouGreen B t) i j :=
  (hasDerivAt_ouGreen_apply B t i j).deriv

/-- Coordinatewise `C¹` smoothness of `t ↦ ouGreen B t i j`. -/
theorem contDiff_one_ouGreen_apply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    ContDiff ℝ 1 (fun s : ℝ ↦ ouGreen B s i j) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_ouGreen_apply B t i j).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ ouGreen B s i j) = fun t : ℝ ↦ -(B * ouGreen B t) i j :=
    funext fun t ↦ deriv_ouGreen_apply B t i j
  rw [hderiv]
  have hcont_mat : Continuous (fun t : ℝ ↦ -(B * ouGreen B t)) :=
    (continuous_const.mul (continuous_ouGreen B)).neg
  exact ((continuous_apply j).comp ((continuous_apply i).comp hcont_mat))

end OUPropagatorHelpers

/-! ### 2. Deterministic Brownian Integrability, Integration by Parts, and Wiener Bridge -/

section DeterministicItoCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Any strongly measurable deterministic function `g : ℝ≥0 → ℝ` lifts to a strongly predictable
process `(s, ω) ↦ g s`. -/
theorem isStronglyPredictable_det {g : ℝ≥0 → ℝ} (hg : StronglyMeasurable g) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ g s) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact hg.comp_measurable ℱ.measurable_fst_predictable

/-- Any deterministic `g : ℝ≥0 → ℝ` in `L²(timeMeasure T)` for every `T` that is strongly
measurable lifts to a `BrownianIntegrable` integrand `(s, ω) ↦ g s`. -/
theorem brownianIntegrable_of_memLp_det [IsProbabilityMeasure P]
    {g : ℝ≥0 → ℝ} (hg_meas : StronglyMeasurable g) (hg_lp : ∀ T : ℝ≥0, MemLp g 2 (timeMeasure T)) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ g s) := by
  refine ⟨isStronglyPredictable_det hg_meas, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact (hg_lp T).comp_fst P

/-- A continuous deterministic function `g : ℝ → ℝ` defines a `BrownianIntegrable` integrand
`(s, ω) ↦ g (s : ℝ)`. -/
theorem brownianIntegrable_of_continuous_det [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg : Continuous g) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ g (s : ℝ)) := by
  have hg_nn : Continuous (fun s : ℝ≥0 ↦ g (s : ℝ)) := hg.comp NNReal.continuous_coe
  refine brownianIntegrable_of_uniform_L2 (isStronglyPredictable_det hg_nn.stronglyMeasurable)
    fun T ↦ ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hg_nn.continuousOn
  refine ⟨C ^ 2, fun s hs ↦ ⟨memLp_const (g (s : ℝ)), ?_⟩⟩
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have habs : |g (s : ℝ)| ≤ C := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hC s ⟨zero_le, hs⟩
  nlinarith [abs_nonneg (g (s : ℝ)), sq_abs (g (s : ℝ))]

/-- Converting a `timeMeasure t` integral of a deterministic function into an ordinary interval
integral on `0..(t : ℝ)`. -/
private lemma integral_timeMeasure_det_eq_intervalIntegral (g : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s : ℝ≥0, g (s : ℝ) ∂(timeMeasure t) = ∫ x in (0 : ℝ)..(t : ℝ), g x := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

/-- Finite-sum preservation for `BrownianIntegrable`. -/
theorem brownianIntegrable_finset_sum [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩
  | insert a s ha ih =>
    have ha_bi : BrownianIntegrable ℱ P (H a) := hH a (Finset.mem_insert_self a s)
    have hs_bi : BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) :=
      ih (fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using ha_bi.add hs_bi

/-- Finite-sum linearity of `itoIntegral` up to indistinguishability. -/
theorem itoIntegral_finset_sum_indist {ι : Type*} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    hW.itoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hW.itoIntegral_zero_indist hc
    rwa [show (fun (_ : ℝ≥0) (_ : Ω) ↦ ∑ _i ∈ (∅ : Finset ι), H _i _ _) = 0 by ext; simp,
      show (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ _i ∈ (∅ : Finset ι), hW.itoIntegral (H _i) t ω) = 0 by
        ext; simp]
  | insert a s ha ih =>
    have ha_bi : BrownianIntegrable ℱ P (H a) := hH a (Finset.mem_insert_self a s)
    have hs_bi : BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) :=
      brownianIntegrable_finset_sum s (fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
    have hadd := hW.itoIntegral_add_indist hc ha_bi hs_bi
    have hih := ih (fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) = H a + fun t ω ↦ ∑ i ∈ s, H i t ω := by
      ext t ω
      simp [Finset.sum_insert ha]
    rw [heq]
    filter_upwards [hadd, hih] with ω h1 h2 t
    simp only [Finset.sum_insert ha]
    exact (h1 t).trans (congrArg (hW.itoIntegral (H a) t ω + ·) (h2 t))

/-- Covariance between two deterministic continuous-integrand Brownian Itô integrals evaluated at
times `u` and `t`. -/
theorem integral_itoIntegral_det_eval_mul [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (u t : ℝ≥0) :
    ∫ ω, hW.itoIntegral (fun s _ ↦ g₁ (s : ℝ)) u ω *
        hW.itoIntegral (fun s _ ↦ g₂ (s : ℝ)) t ω ∂P =
      ∫ x in (0 : ℝ)..(min (u : ℝ) (t : ℝ)), g₁ x * g₂ x := by
  let H₁ : ℝ≥0 → Ω → ℝ := fun s _ ↦ g₁ (s : ℝ)
  let H₂ : ℝ≥0 → Ω → ℝ := fun s _ ↦ g₂ (s : ℝ)
  have hH₁ : BrownianIntegrable ℱ P H₁ := brownianIntegrable_of_continuous_det hg₁
  have hH₂ : BrownianIntegrable ℱ P H₂ := brownianIntegrable_of_continuous_det hg₂
  let M : ℝ≥0 := max u t
  have huM : min M u = u := min_eq_right (le_max_left u t)
  have htM : min M t = t := min_eq_right (le_max_right u t)
  have hHu := hW.itoIntegral_indicator_Iic_indist hc hH₁ u
  have hKt := hW.itoIntegral_indicator_Iic_indist hc hH₂ t
  have hae : (fun ω ↦ hW.itoIntegral H₁ u ω * hW.itoIntegral H₂ t ω) =ᵐ[P]
      fun ω ↦
        hW.itoIntegral (fun s ω' ↦ if s ≤ u then H₁ s ω' else 0) M ω *
          hW.itoIntegral (fun s ω' ↦ if s ≤ t then H₂ s ω' else 0) M ω := by
    filter_upwards [hHu.ae_eq_eval M, hKt.ae_eq_eval M] with ω h1 h2
    have h1' : hW.itoIntegral (fun s ω' ↦ if s ≤ u then H₁ s ω' else 0) M ω =
        hW.itoIntegral H₁ (min M u) ω := h1
    have h2' : hW.itoIntegral (fun s ω' ↦ if s ≤ t then H₂ s ω' else 0) M ω =
        hW.itoIntegral H₂ (min M t) ω := h2
    rw [h1', h2', huM, htM]
  rw [integral_congr_ae hae,
    hW.integral_mul_itoIntegral hc (hH₁.ite_le_const u) (hH₂.ite_le_const t) M]
  have hprod :
      ∫ p, (if p.1 ≤ u then H₁ p.1 p.2 else 0) * (if p.1 ≤ t then H₂ p.1 p.2 else 0)
        ∂((timeMeasure M).prod P) =
      ∫ s : ℝ≥0, (if s ≤ min u t then g₁ (s : ℝ) * g₂ (s : ℝ) else 0) ∂(timeMeasure M) := by
    have hint_prod :
        Integrable (fun p : ℝ≥0 × Ω ↦
          (if p.1 ≤ u then H₁ p.1 p.2 else 0) * (if p.1 ≤ t then H₂ p.1 p.2 else 0))
          ((timeMeasure M).prod P) :=
      ((hH₁.ite_le_const u).memLp_timeMeasure M).integrable_mul
        ((hH₂.ite_le_const t).memLp_timeMeasure M)
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hc_int :
        (∫ _ : Ω, (if s ≤ u then g₁ (s : ℝ) else 0) * (if s ≤ t then g₂ (s : ℝ) else 0) ∂P) =
          (if s ≤ u then g₁ (s : ℝ) else 0) * (if s ≤ t then g₂ (s : ℝ) else 0) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [H₁, H₂]
    rw [hc_int]
    by_cases hsu : s ≤ u <;> by_cases hst : s ≤ t <;> simp [hsu, hst]
  rw [hprod]
  have hrest :
      ∫ s : ℝ≥0, (if s ≤ min u t then g₁ (s : ℝ) * g₂ (s : ℝ) else 0) ∂(timeMeasure M) =
        ∫ s : ℝ≥0, g₁ (s : ℝ) * g₂ (s : ℝ) ∂(timeMeasure (min u t)) := by
    have heq_ind :
        (fun s : ℝ≥0 ↦ if s ≤ min u t then g₁ (s : ℝ) * g₂ (s : ℝ) else 0) =
          (Set.Iic (min u t)).indicator (fun s : ℝ≥0 ↦ g₁ (s : ℝ) * g₂ (s : ℝ)) := by
      ext s
      by_cases hs : s ≤ min u t <;> simp [hs]
    rw [heq_ind, integral_indicator measurableSet_Iic, timeMeasure_eq_nnvolume_restrict,
      timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic (min u t) ∩ Set.Ioc 0 M = Set.Ioc 0 (min u t) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      refine ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, ?_⟩⟩
      exact h1.trans ((min_le_left u t).trans (le_max_left u t))
    rw [hinter]
  rw [hrest, integral_timeMeasure_det_eq_intervalIntegral (fun x ↦ g₁ x * g₂ x) (min u t)]
  simp only [NNReal.coe_min]

/-- Simplex Fubini swap `∫ u in 0..t, ∫ x in 0..u, F u x = ∫ x in 0..t, ∫ u in x..t, F u x` for a
continuous kernel `F`. -/
private lemma intervalIntegral_triangle_swap {F : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : Continuous (Function.uncurry F)) :
    ∫ u in (0 : ℝ)..t, ∫ x in (0 : ℝ)..u, F u x =
      ∫ x in (0 : ℝ)..t, ∫ u in x..t, F u x := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hF.continuousOn.mono (Set.subset_univ _) : ContinuousOn (Function.uncurry F)
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t))
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, ht⟩, ⟨le_rfl, ht⟩⟩)
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
  have hμt_fin : IsFiniteMeasure μt :=
    ⟨by dsimp only [μt]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hF_int : Integrable (Function.uncurry fun s r ↦ S.indicator (Function.uncurry F) (s, r))
      (μt.prod μt) := by
    refine Integrable.of_bound (hF.measurable.indicator hS_meas).aestronglyMeasurable M ?_
    have hae : ∀ᵐ p ∂(μt.prod μt), p ∈ Set.Ioc (0 : ℝ) t ×ˢ Set.Ioc (0 : ℝ) t := by
      dsimp only [μt]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    by_cases hpS : p ∈ S
    · rw [Function.uncurry_apply_pair, Set.indicator_of_mem hpS]
      exact hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    · rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hpS, norm_zero]
      exact hMnn
  have hswap := integral_integral_swap hF_int
  have hlhs :
      ∫ s in Set.Ioc (0 : ℝ) t, ∫ r in Set.Ioc (0 : ℝ) t,
          S.indicator (Function.uncurry F) (s, r) =
        ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, F s r := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hslice : (fun r : ℝ ↦ S.indicator (Function.uncurry F) (s, r)) =
        (Set.Iic s).indicator (F s) := funext fun r ↦ by
      by_cases hr : r ≤ s
      · rw [Set.indicator_of_mem (show (s, r) ∈ S from hr),
          Set.indicator_of_mem (show r ∈ Set.Iic s from hr), Function.uncurry_apply_pair]
      · rw [Set.indicator_of_notMem (show (s, r) ∉ S from hr),
          Set.indicator_of_notMem (show r ∉ Set.Iic s from hr)]
    rw [hslice, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hs.2,
      intervalIntegral.integral_of_le hs.1.le]
  have hrhs :
      ∫ r in Set.Ioc (0 : ℝ) t, ∫ s in Set.Ioc (0 : ℝ) t,
          S.indicator (Function.uncurry F) (s, r) =
        ∫ r in (0 : ℝ)..t, ∫ s in r..t, F s r := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hslice : (fun s : ℝ ↦ S.indicator (Function.uncurry F) (s, r)) =
        (Set.Ici r).indicator (fun s ↦ F s r) := funext fun s ↦ by
      by_cases hs : r ≤ s
      · rw [Set.indicator_of_mem (show (s, r) ∈ S from hs),
          Set.indicator_of_mem (show s ∈ Set.Ici r from hs), Function.uncurry_apply_pair]
      · rw [Set.indicator_of_notMem (show (s, r) ∉ S from hs),
          Set.indicator_of_notMem (show s ∉ Set.Ici r from hs)]
    have hinter : Set.Ioc (0 : ℝ) t ∩ Set.Ici r = Set.Icc r t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, hst⟩, hrs⟩ ↦ ⟨hrs, hst⟩, fun ⟨hrs, hst⟩ ↦ ⟨⟨hr.1.trans_le hrs, hst⟩, hrs⟩⟩
    rw [hslice, setIntegral_indicator measurableSet_Ici, hinter,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hr.2]
  rw [← hlhs, ← hrhs]
  exact hswap

/-- **Deterministic $C^1$ Integration by Parts for Brownian Itô Integrals**: for
$f \in C^1(\mathbb{R})$ and $g \in C(\mathbb{R})$,
$$f(t) \int_0^t g(s)\,dW_s = \int_0^t f'(u) \left(\int_0^u g(s)\,dW_s\right) du
  + \int_0^t f(s) g(s)\,dW_s$$
almost surely under `P`. -/
theorem itoIntegral_det_mul_ae_eq [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g) (t : ℝ≥0) :
    (fun ω ↦ f (t : ℝ) * hW.itoIntegral (fun s _ ↦ g (s : ℝ)) t ω) =ᵐ[P]
      fun ω ↦
        (∫ u in Set.Ioc 0 t,
          deriv f (u : ℝ) * hW.itoIntegral (fun s _ ↦ g (s : ℝ)) u ω ∂nnvolume) +
        hW.itoIntegral (fun s _ ↦ f (s : ℝ) * g (s : ℝ)) t ω := by
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ g (s : ℝ)
  let FH : ℝ≥0 → Ω → ℝ := fun s _ ↦ f (s : ℝ) * g (s : ℝ)
  have hH : BrownianIntegrable ℱ P H := brownianIntegrable_of_continuous_det hg
  have hFH : BrownianIntegrable ℱ P FH :=
    brownianIntegrable_of_continuous_det (hf.continuous.mul hg)
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ deriv f (u : ℝ) * hW.itoIntegral H u ω
  have hZ_bi : BrownianIntegrable ℱ P Z := by
    have hZ_pred : IsStronglyPredictable ℱ Z := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have h1 : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ deriv f (p.1 : ℝ)) :=
        (hf'_cont.comp NNReal.continuous_coe).stronglyMeasurable.comp_measurable
          ℱ.measurable_fst_predictable
      exact h1.mul (hW.isStronglyPredictable_itoIntegral hc hH)
    refine brownianIntegrable_of_uniform_L2 hZ_pred fun T ↦ ?_
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hf'_cont.comp NNReal.continuous_coe).continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hg.comp NNReal.continuous_coe).continuousOn
    refine ⟨C₁ ^ 2 * ((T : ℝ) * C₂ ^ 2), fun u hu ↦ ?_⟩
    have hmem : MemLp (Z u) 2 P := (hW.memLp_itoIntegral hc hH u).const_mul (deriv f (u : ℝ))
    refine ⟨hmem, ?_⟩
    have hsq_eq : ∫ ω, (Z u ω) ^ 2 ∂P =
        (deriv f (u : ℝ)) ^ 2 * ∫ ω, (hW.itoIntegral H u ω) ^ 2 ∂P := by
      have heq : (fun ω ↦ (Z u ω) ^ 2) =
          fun ω ↦ (deriv f (u : ℝ)) ^ 2 * (hW.itoIntegral H u ω) ^ 2 := by
        ext ω; dsimp [Z]; ring
      rw [heq, integral_const_mul]
    rw [hsq_eq, hW.integral_sq_itoIntegral hc hH u]
    have hprod_eq : ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) =
        ∫ x in (0 : ℝ)..(u : ℝ), (g x) ^ 2 := by
      have hint_H : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure u).prod P) :=
        (hH.memLp_timeMeasure u).integrable_sq
      rw [integral_prod _ hint_H]
      have hconst_int (s : ℝ≥0) : (∫ _ : Ω, (g (s : ℝ)) ^ 2 ∂P) = (g (s : ℝ)) ^ 2 := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp only [H]
      simp_rw [hconst_int]
      exact integral_timeMeasure_det_eq_intervalIntegral (fun x ↦ (g x) ^ 2) u
    rw [hprod_eq]
    have h1_le : (deriv f (u : ℝ)) ^ 2 ≤ C₁ ^ 2 := by
      have habs : |deriv f (u : ℝ)| ≤ C₁ := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hC₁ u ⟨zero_le, hu⟩
      nlinarith [abs_nonneg (deriv f (u : ℝ)), sq_abs (deriv f (u : ℝ))]
    have h2_le : ∫ x in (0 : ℝ)..(u : ℝ), (g x) ^ 2 ≤ (T : ℝ) * C₂ ^ 2 := by
      calc ∫ x in (0 : ℝ)..(u : ℝ), (g x) ^ 2
          ≤ ∫ _ in (0 : ℝ)..(u : ℝ), C₂ ^ 2 := by
            refine intervalIntegral.integral_mono_on u.coe_nonneg
              ((hg.pow 2).intervalIntegrable 0 (u : ℝ)) intervalIntegrable_const fun x hx ↦ ?_
            have hx_nn : x.toNNReal ∈ Set.Icc (0 : ℝ≥0) T := by
              refine ⟨zero_le, ?_⟩
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx.1]
              exact hx.2.trans (NNReal.coe_le_coe.mpr hu)
            have habs : |g x| ≤ C₂ := by
              have h := hC₂ x.toNNReal hx_nn
              simpa only [Real.norm_eq_abs, Function.comp_apply, Real.coe_toNNReal x hx.1] using h
            nlinarith [abs_nonneg (g x), sq_abs (g x)]
        _ = (u : ℝ) * C₂ ^ 2 := by simp
        _ ≤ (T : ℝ) * C₂ ^ 2 := by gcongr
    have h2_nn : 0 ≤ ∫ x in (0 : ℝ)..(u : ℝ), (g x) ^ 2 :=
      intervalIntegral.integral_nonneg u.coe_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg C₁]
  let A : Ω → ℝ := fun ω ↦ f (t : ℝ) * hW.itoIntegral H t ω - hW.itoIntegral FH t ω
  let B_int : Ω → ℝ := fun ω ↦ ∫ u in Set.Ioc 0 t, Z u ω ∂nnvolume
  have hA_lp : MemLp A 2 P :=
    ((hW.memLp_itoIntegral hc hH t).const_mul (f (t : ℝ))).sub (hW.memLp_itoIntegral hc hFH t)
  have hB_lp : MemLp B_int 2 P := (memLp_and_integral_sq_Ioc_le hZ_bi t).1
  have hdiff_lp : MemLp (fun ω ↦ A ω - B_int ω) 2 P := hA_lp.sub hB_lp
  have hEA2 : ∫ ω, (A ω) ^ 2 ∂P =
      ∫ x in (0 : ℝ)..(t : ℝ), (f (t : ℝ) - f x) ^ 2 * (g x) ^ 2 := by
    let SubH : ℝ≥0 → Ω → ℝ := fun s _ ↦ (f (t : ℝ) - f (s : ℝ)) * g (s : ℝ)
    have hA_eq : A =ᵐ[P] hW.itoIntegral SubH t := by
      have h1 := (hW.itoIntegral_const_mul_indist hc hH (f (t : ℝ))).ae_eq_eval t
      have h2 := (hW.itoIntegral_sub_indist hc (hH.const_mul (f (t : ℝ))) hFH).ae_eq_eval t
      have heq_int : SubH = (fun s ω ↦ f (t : ℝ) * H s ω) - FH := by
        ext s ω; dsimp [SubH, H, FH]; ring
      rw [heq_int]
      filter_upwards [h1, h2] with ω hω1 hω2
      have hω1' : hW.itoIntegral (fun s ω' ↦ f (t : ℝ) * H s ω') t ω =
          f (t : ℝ) * hW.itoIntegral H t ω := hω1
      have hω2' : hW.itoIntegral ((fun s ω' ↦ f (t : ℝ) * H s ω') - FH) t ω =
          hW.itoIntegral (fun s ω' ↦ f (t : ℝ) * H s ω') t ω - hW.itoIntegral FH t ω := hω2
      dsimp [A]
      linarith
    have hbi_sub : BrownianIntegrable ℱ P SubH :=
      brownianIntegrable_of_continuous_det (g := fun x ↦ (f (t : ℝ) - f x) * g x)
        ((continuous_const.sub hf.continuous).mul hg)
    have hcongr_sq : (∫ ω, (A ω) ^ 2 ∂P) = ∫ ω, (hW.itoIntegral SubH t ω) ^ 2 ∂P :=
      integral_congr_ae (hA_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hint_sub : Integrable (fun p : ℝ≥0 × Ω ↦ (SubH p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
      (hbi_sub.memLp_timeMeasure t).integrable_sq
    rw [hcongr_sq, hW.integral_sq_itoIntegral hc hbi_sub t, integral_prod _ hint_sub]
    have hc_int (s : ℝ≥0) :
        (∫ _ : Ω, ((f (t : ℝ) - f (s : ℝ)) * g (s : ℝ)) ^ 2 ∂P) =
          ((f (t : ℝ) - f (s : ℝ)) * g (s : ℝ)) ^ 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [SubH]
    simp_rw [hc_int]
    rw [integral_timeMeasure_det_eq_intervalIntegral
      (fun x ↦ ((f (t : ℝ) - f x) * g x) ^ 2) t]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hftc_inner {u : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ (t : ℝ)) :
      (∫ v in (0 : ℝ)..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) =
        ∫ x in (0 : ℝ)..u, (f (t : ℝ) - f x) * (g x) ^ 2 := by
    have hcont_int : Continuous (fun v : ℝ ↦ deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) := by
      have hprim : Continuous (fun w : ℝ ↦ ∫ x in (0 : ℝ)..w, (g x) ^ 2) :=
        intervalIntegral.continuous_primitive (fun a b ↦ (hg.pow 2).intervalIntegrable a b) 0
      exact hf'_cont.mul (hprim.comp (continuous_const.min continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 u) (hcont_int.intervalIntegrable u (t : ℝ))]
    have hleft :
        (∫ v in (0 : ℝ)..u, deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) =
          ∫ x in (0 : ℝ)..u, (f u - f x) * (g x) ^ 2 := by
      have hc1 :
          (∫ v in (0 : ℝ)..u, deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) =
            ∫ v in (0 : ℝ)..u, ∫ x in (0 : ℝ)..v, deriv f v * (g x) ^ 2 := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le hu0] at hv
        rw [min_eq_right hv.2, intervalIntegral.integral_const_mul]
      rw [hc1, intervalIntegral_triangle_swap hu0 (by fun_prop)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hu0] at hx
      have hmul :
          (∫ v in x..u, deriv f v * (g x) ^ 2) = (∫ v in x..u, deriv f v) * (g x) ^ 2 := by
        simp_rw [mul_comm (deriv f _) _, intervalIntegral.integral_const_mul, mul_comm]
      rw [hmul, intervalIntegral.integral_deriv_eq_sub
        (fun y _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
        (hf'_cont.intervalIntegrable x u)]
    have hright :
        (∫ v in u..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) =
          ∫ x in (0 : ℝ)..u, (f (t : ℝ) - f u) * (g x) ^ 2 := by
      have hc2 :
          (∫ v in u..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) =
            ∫ v in u..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..u, (g x) ^ 2 := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le hut] at hv
        rw [min_eq_left hv.1]
      rw [hc2]
      have hmul :
          (∫ v in u..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..u, (g x) ^ 2) =
            (∫ v in u..(t : ℝ), deriv f v) * ∫ x in (0 : ℝ)..u, (g x) ^ 2 := by
        simp_rw [mul_comm (deriv f _) _, intervalIntegral.integral_const_mul, mul_comm]
      rw [hmul, intervalIntegral.integral_deriv_eq_sub
        (fun y _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
        (hf'_cont.intervalIntegrable u (t : ℝ)), ← intervalIntegral.integral_const_mul]
    have hadd_int := intervalIntegral.integral_add (a := (0 : ℝ)) (b := u) (μ := volume)
      (f := fun x ↦ (f u - f x) * (g x) ^ 2) (g := fun x ↦ (f (t : ℝ) - f u) * (g x) ^ 2)
      (((continuous_const.sub hf.continuous).mul (hg.pow 2)).intervalIntegrable 0 u)
      (((hg.pow 2).const_mul (f (t : ℝ) - f u)).intervalIntegrable 0 u)
    rw [hleft, hright, ← hadd_int]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hftc_outer :
      (∫ u in (0 : ℝ)..(t : ℝ),
        deriv f u * ∫ x in (0 : ℝ)..u, (f (t : ℝ) - f x) * (g x) ^ 2) =
        ∫ x in (0 : ℝ)..(t : ℝ), (f (t : ℝ) - f x) ^ 2 * (g x) ^ 2 := by
    have hcongr_u :
        (∫ u in (0 : ℝ)..(t : ℝ),
          deriv f u * ∫ x in (0 : ℝ)..u, (f (t : ℝ) - f x) * (g x) ^ 2) =
        ∫ u in (0 : ℝ)..(t : ℝ),
          ∫ x in (0 : ℝ)..u, deriv f u * ((f (t : ℝ) - f x) * (g x) ^ 2) :=
      intervalIntegral.integral_congr fun u _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [hcongr_u, intervalIntegral_triangle_swap t.coe_nonneg (by fun_prop)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hx
    have hmul :
        (∫ u in x..(t : ℝ), deriv f u * ((f (t : ℝ) - f x) * (g x) ^ 2)) =
          (∫ u in x..(t : ℝ), deriv f u) * ((f (t : ℝ) - f x) * (g x) ^ 2) := by
      simp_rw [mul_comm (deriv f _) _, intervalIntegral.integral_const_mul, mul_comm]
    rw [hmul, intervalIntegral.integral_deriv_eq_sub
      (fun y _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
      (hf'_cont.intervalIntegrable x (t : ℝ))]
    ring
  have hEAB : ∫ ω, A ω * B_int ω ∂P =
      ∫ x in (0 : ℝ)..(t : ℝ), (f (t : ℝ) - f x) ^ 2 * (g x) ^ 2 := by
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ A p.2 * Z p.1 p.2)
        ((timeMeasure t).prod P) :=
      (hA_lp.comp_snd (timeMeasure t)).integrable_mul (hZ_bi.memLp_timeMeasure t)
    have hB_eq (ω : Ω) : A ω * B_int ω = ∫ u : ℝ≥0, A ω * Z u ω ∂(timeMeasure t) := by
      dsimp only [B_int]
      rw [← timeMeasure_eq_nnvolume_restrict, integral_const_mul]
    simp_rw [hB_eq]
    rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    have hinner (u : ℝ≥0) : ∫ ω, A ω * Z u ω ∂P =
        deriv f (u : ℝ) * ∫ x in (0 : ℝ)..(min (u : ℝ) (t : ℝ)), (f (t : ℝ) - f x) * (g x) ^ 2 := by
      have heq_mul : (fun ω ↦ A ω * Z u ω) =
          fun ω ↦ deriv f (u : ℝ) * (f (t : ℝ) * (hW.itoIntegral H t ω * hW.itoIntegral H u ω) -
            hW.itoIntegral FH t ω * hW.itoIntegral H u ω) := by
        ext ω; dsimp [A, Z]; ring
      rw [heq_mul, integral_const_mul]
      congr 1
      have hi1 : Integrable (fun ω ↦ hW.itoIntegral H t ω * hW.itoIntegral H u ω) P :=
        (hW.memLp_itoIntegral hc hH t).integrable_mul (hW.memLp_itoIntegral hc hH u)
      have hi2 : Integrable (fun ω ↦ hW.itoIntegral FH t ω * hW.itoIntegral H u ω) P :=
        (hW.memLp_itoIntegral hc hFH t).integrable_mul (hW.memLp_itoIntegral hc hH u)
      rw [integral_sub (hi1.const_mul _) hi2, integral_const_mul]
      have hc1 := integral_itoIntegral_det_eval_mul hW hc hg hg t u
      have hc2 := integral_itoIntegral_det_eval_mul hW hc
        (g₁ := fun x ↦ f x * g x) (hf.continuous.mul hg) hg t u
      dsimp only [H, FH]
      rw [hc1, hc2, min_comm (t : ℝ) (u : ℝ), ← intervalIntegral.integral_const_mul]
      have hsub_int := intervalIntegral.integral_sub
        (a := (0 : ℝ)) (b := min (u : ℝ) (t : ℝ)) (μ := volume)
        (f := fun x ↦ f (t : ℝ) * (g x * g x)) (g := fun x ↦ f x * g x * g x)
        (((hg.mul hg).const_mul (f (t : ℝ))).intervalIntegrable 0 _)
        (((hf.continuous.mul hg).mul hg).intervalIntegrable 0 _)
      rw [← hsub_int]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    simp_rw [hinner]
    rw [integral_timeMeasure_det_eq_intervalIntegral
      (fun u ↦ deriv f u * ∫ x in (0 : ℝ)..(min u (t : ℝ)), (f (t : ℝ) - f x) * (g x) ^ 2) t]
    have hmin_congr :
        (∫ u in (0 : ℝ)..(t : ℝ),
          deriv f u * ∫ x in (0 : ℝ)..(min u (t : ℝ)), (f (t : ℝ) - f x) * (g x) ^ 2) =
        ∫ u in (0 : ℝ)..(t : ℝ),
          deriv f u * ∫ x in (0 : ℝ)..u, (f (t : ℝ) - f x) * (g x) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hu
      rw [min_eq_left hu.2]
    rw [hmin_congr, hftc_outer]
  have hEB2 : ∫ ω, (B_int ω) ^ 2 ∂P =
      ∫ x in (0 : ℝ)..(t : ℝ), (f (t : ℝ) - f x) ^ 2 * (g x) ^ 2 := by
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ B_int p.2 * Z p.1 p.2)
        ((timeMeasure t).prod P) :=
      (hB_lp.comp_snd (timeMeasure t)).integrable_mul (hZ_bi.memLp_timeMeasure t)
    have hB_sq (ω : Ω) : (B_int ω) ^ 2 = ∫ u : ℝ≥0, B_int ω * Z u ω ∂(timeMeasure t) := by
      rw [sq]
      conv_lhs => arg 2; dsimp only [B_int]; rw [← timeMeasure_eq_nnvolume_restrict]
      rw [integral_const_mul]
    simp_rw [hB_sq]
    rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    have hinner_u (u : ℝ≥0) : ∫ ω, B_int ω * Z u ω ∂P =
        deriv f (u : ℝ) *
          (∫ v in (0 : ℝ)..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..(min (u : ℝ) v), (g x) ^ 2) := by
      have hZu_lp : MemLp (Z u) 2 P :=
        (hW.memLp_itoIntegral hc hH u).const_mul (deriv f (u : ℝ))
      have hp2 : Integrable (fun p : ℝ≥0 × Ω ↦ Z u p.2 * Z p.1 p.2)
          ((timeMeasure t).prod P) :=
        (hZu_lp.comp_snd (timeMeasure t)).integrable_mul (hZ_bi.memLp_timeMeasure t)
      have hZu_B (ω : Ω) : B_int ω * Z u ω = ∫ v : ℝ≥0, Z u ω * Z v ω ∂(timeMeasure t) := by
        rw [mul_comm]
        dsimp only [B_int]
        rw [← timeMeasure_eq_nnvolume_restrict, integral_const_mul]
      simp_rw [hZu_B]
      rw [← integral_prod_symm _ hp2, integral_prod _ hp2]
      have hinner_v (v : ℝ≥0) : ∫ ω, Z u ω * Z v ω ∂P =
          deriv f (u : ℝ) *
            (deriv f (v : ℝ) * ∫ x in (0 : ℝ)..(min (u : ℝ) (v : ℝ)), (g x) ^ 2) := by
        have heq_zz : (fun ω ↦ Z u ω * Z v ω) =
            fun ω ↦ (deriv f (u : ℝ) * deriv f (v : ℝ)) *
              (hW.itoIntegral H u ω * hW.itoIntegral H v ω) := by
          ext ω; dsimp [Z]; ring
        rw [heq_zz, integral_const_mul, integral_itoIntegral_det_eval_mul hW hc hg hg u v]
        have hgsq : (∫ x in (0 : ℝ)..(min (u : ℝ) (v : ℝ)), g x * g x) =
            ∫ x in (0 : ℝ)..(min (u : ℝ) (v : ℝ)), (g x) ^ 2 :=
          intervalIntegral.integral_congr fun x _ ↦ by ring
        rw [hgsq, mul_assoc]
      simp_rw [hinner_v]
      rw [integral_const_mul]
      congr 1
      exact integral_timeMeasure_det_eq_intervalIntegral
        (fun v ↦ deriv f v * ∫ x in (0 : ℝ)..(min (u : ℝ) v), (g x) ^ 2) t
    simp_rw [hinner_u]
    rw [integral_timeMeasure_det_eq_intervalIntegral
      (fun u ↦ deriv f u *
        ∫ v in (0 : ℝ)..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) t]
    have hcongr_ftc :
        (∫ u in (0 : ℝ)..(t : ℝ),
          deriv f u *
            ∫ v in (0 : ℝ)..(t : ℝ), deriv f v * ∫ x in (0 : ℝ)..(min u v), (g x) ^ 2) =
        ∫ u in (0 : ℝ)..(t : ℝ),
          deriv f u * ∫ x in (0 : ℝ)..u, (f (t : ℝ) - f x) * (g x) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hu
      rw [hftc_inner hu.1 hu.2]
    rw [hcongr_ftc, hftc_outer]
  have hzero_sq : ∫ ω, (A ω - B_int ω) ^ 2 ∂P = 0 := by
    have hiA2 : Integrable (fun ω ↦ (A ω) ^ 2) P := hA_lp.integrable_sq
    have hiAB : Integrable (fun ω ↦ A ω * B_int ω) P := hA_lp.integrable_mul hB_lp
    have hiB2 : Integrable (fun ω ↦ (B_int ω) ^ 2) P := hB_lp.integrable_sq
    calc ∫ ω, (A ω - B_int ω) ^ 2 ∂P
        = ∫ ω, (((A ω) ^ 2 - 2 * (A ω * B_int ω)) + (B_int ω) ^ 2) ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
      _ = (∫ ω, ((A ω) ^ 2 - 2 * (A ω * B_int ω)) ∂P) + ∫ ω, (B_int ω) ^ 2 ∂P :=
          integral_add (hiA2.sub (hiAB.const_mul 2)) hiB2
      _ = (∫ ω, (A ω) ^ 2 ∂P) - 2 * (∫ ω, A ω * B_int ω ∂P) + ∫ ω, (B_int ω) ^ 2 ∂P := by
          rw [integral_sub hiA2 (hiAB.const_mul 2), integral_const_mul]
      _ = 0 := by rw [hEA2, hEAB, hEB2]; ring
  have hae_zero : (fun ω ↦ (A ω - B_int ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hdiff_lp.integrable_sq).mp hzero_sq
  filter_upwards [hae_zero] with ω hω
  have h0 : A ω - B_int ω = 0 := sq_eq_zero_iff.mp hω
  dsimp only [A, B_int, Z, H, FH] at h0 ⊢
  linarith

/-- Extending a deterministic `L²(timeMeasure T)` element by `0` outside `(0, T]` gives a
`BrownianIntegrable` integrand on all horizons. -/
private lemma brownianIntegrable_extend_timeMeasure [IsProbabilityMeasure P] (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ (Set.Ioc 0 T).indicator (f : ℝ≥0 → ℝ) s) := by
  let g : ℝ≥0 → ℝ := (Set.Ioc 0 T).indicator (f : ℝ≥0 → ℝ)
  have hg_meas : StronglyMeasurable g :=
    (Lp.stronglyMeasurable f).indicator measurableSet_Ioc
  have hg_lp : ∀ S : ℝ≥0, MemLp g 2 (timeMeasure S) := fun S ↦ by
    have hf_nnvol : MemLp g 2 nnvolume := by
      have hf_rest : MemLp (f : ℝ≥0 → ℝ) 2 (nnvolume.restrict (Set.Ioc 0 T)) := by
        rw [← timeMeasure_eq_nnvolume_restrict]
        exact Lp.memLp f
      rwa [← memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet] at hf_rest
    rw [timeMeasure_eq_nnvolume_restrict]
    exact hf_nnvol.restrict (Set.Ioc 0 S)
  exact brownianIntegrable_of_memLp_det hg_meas hg_lp

/-- Pushing a `timeMeasure T`-a.e. property of `s` to a `(timeMeasure S).prod P`-a.e. property
conditioned on `s ∈ Set.Ioc 0 T`. -/
private lemma ae_prod_timeMeasure_of_ae_timeMeasure (T S : ℝ≥0) {q : ℝ≥0 → Prop}
    (hq : ∀ᵐ s ∂(timeMeasure T), q s) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), p.1 ∈ Set.Ioc 0 T → q p.1 := by
  rw [timeMeasure_eq_nnvolume_restrict, ae_restrict_iff' measurableSet_Ioc] at hq
  have hS : ∀ᵐ s ∂(timeMeasure S), s ∈ Set.Ioc 0 T → q s := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_of_ae hq
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hS

/-- **Isometric bridge between deterministic Brownian Itô integrals and `wienerIntegralL2`**:
for any strongly measurable deterministic integrand `g : ℝ≥0 → ℝ` in `L²(timeMeasure T)` for all
`T`, its Brownian Itô integral at horizon `T` coincides `P`-almost everywhere with the
Paley–Wiener–Zygmund Wiener integral `hW.toIsPreBrownianReal.wienerIntegralL2 T (toLp g)`. -/
theorem itoIntegral_det_ae_eq_wienerIntegralL2
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {g : ℝ≥0 → ℝ} (hg_meas : StronglyMeasurable g)
    (hg_lp : ∀ T : ℝ≥0, MemLp g 2 (timeMeasure T)) (T : ℝ≥0) :
    hW.itoIntegral (fun s _ ↦ g s) T =ᵐ[P]
      hW.toIsPreBrownianReal.wienerIntegralL2 T ((hg_lp T).toLp g) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let H_of (f : Lp ℝ 2 (timeMeasure T)) : ℝ≥0 → Ω → ℝ :=
    fun s _ ↦ (Set.Ioc 0 T).indicator (f : ℝ≥0 → ℝ) s
  have hbi_of (f : Lp ℝ 2 (timeMeasure T)) : BrownianIntegrable ℱ P (H_of f) :=
    brownianIntegrable_extend_timeMeasure T f
  have hmem_of (f : Lp ℝ 2 (timeMeasure T)) : MemLp (hW.itoIntegral (H_of f) T) 2 P :=
    hW.memLp_itoIntegral hc (hbi_of f) T
  have hnorm_of (f : Lp ℝ 2 (timeMeasure T)) :
      ‖(hmem_of f).toLp (hW.itoIntegral (H_of f) T)‖ = ‖f‖ := by
    have h1 := hW.integral_sq_itoIntegral hc (hbi_of f) T
    have hint_f : Integrable (fun p : ℝ≥0 × Ω ↦ (H_of f p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      ((hbi_of f).memLp_timeMeasure T).integrable_sq
    rw [integral_prod _ hint_f] at h1
    have hnull_out : (timeMeasure T) (Set.Ioc 0 T)ᶜ = 0 := by
      rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty]
    have hf_sq : ∫ s : ℝ≥0, ∫ ω : Ω, (H_of f s ω) ^ 2 ∂P ∂(timeMeasure T) =
        ∫ s : ℝ≥0, ((f : ℝ≥0 → ℝ) s) ^ 2 ∂(timeMeasure T) := by
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull_out] with s hs
      have hs' : s ∈ Set.Ioc 0 T := by simpa using hs
      dsimp only [H_of]
      rw [Set.indicator_of_mem hs', integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hf_sq] at h1
    have hn1 : ‖(hmem_of f).toLp (hW.itoIntegral (H_of f) T)‖ =
        Real.sqrt (∫ ω, (hW.itoIntegral (H_of f) T ω) ^ 2 ∂P) := by
      rw [Lp.norm_toLp, eLpNorm_two_toReal_eq_sqrt (hmem_of f)]
    have hn2 : ‖f‖ = Real.sqrt (∫ s : ℝ≥0, ((f : ℝ≥0 → ℝ) s) ^ 2 ∂(timeMeasure T)) := by
      rw [Lp.norm_def, eLpNorm_two_toReal_eq_sqrt (Lp.memLp f)]
    rw [hn1, hn2, h1]
  let L_lin : Lp ℝ 2 (timeMeasure T) →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun f := (hmem_of f).toLp (hW.itoIntegral (H_of f) T)
      map_add' f₁ f₂ := by
        rw [← MemLp.toLp_add (hmem_of f₁) (hmem_of f₂), MemLp.toLp_eq_toLp_iff]
        have hadd_ind := (hW.itoIntegral_add_indist hc (hbi_of f₁) (hbi_of f₂)).ae_eq_eval T
        have hcongr_ind : hW.itoIntegral (H_of (f₁ + f₂)) ≡ᵐ[P]
            hW.itoIntegral (H_of f₁ + H_of f₂) := by
          refine hW.itoIntegral_congr_indist hc (hbi_of (f₁ + f₂))
            ((hbi_of f₁).add (hbi_of f₂)).isStronglyPredictable fun S ↦ ?_
          filter_upwards [ae_prod_timeMeasure_of_ae_timeMeasure (P := P) T S
            (Lp.coeFn_add f₁ f₂)] with ⟨s, ω⟩ hp
          change H_of (f₁ + f₂) s ω = H_of f₁ s ω + H_of f₂ s ω
          dsimp only [H_of]
          by_cases hs : s ∈ Set.Ioc 0 T
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Set.indicator_of_mem hs]
            exact hp hs
          · simp [hs]
        exact (hcongr_ind.ae_eq_eval T).trans hadd_ind
      map_smul' c f := by
        dsimp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c (hmem_of f), MemLp.toLp_eq_toLp_iff]
        have hsmul_ind := (hW.itoIntegral_const_mul_indist hc (hbi_of f) c).ae_eq_eval T
        have hcongr_ind : hW.itoIntegral (H_of (c • f)) ≡ᵐ[P]
            hW.itoIntegral (fun s ω ↦ c * H_of f s ω) := by
          refine hW.itoIntegral_congr_indist hc (hbi_of (c • f))
            ((hbi_of f).const_mul c).isStronglyPredictable fun S ↦ ?_
          filter_upwards [ae_prod_timeMeasure_of_ae_timeMeasure (P := P) T S
            (Lp.coeFn_smul c f)] with ⟨s, ω⟩ hp
          change H_of (c • f) s ω = c * H_of f s ω
          dsimp only [H_of]
          by_cases hs : s ∈ Set.Ioc 0 T
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
            exact hp hs
          · simp [hs]
        exact (hcongr_ind.ae_eq_eval T).trans hsmul_ind }
  let L_clm : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
    L_lin.mkContinuous 1 fun f ↦ by rw [one_mul]; exact (hnorm_of f).le
  have hL_ind : ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
      L_clm (indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        hW.toIsPreBrownianReal.toL2 (min b T) - hW.toIsPreBrownianReal.toL2 (min a T) := by
    intro a b hab
    let f_ab := indicatorConstLp (μ := timeMeasure T) 2 (s := Set.Ioc a b)
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    change (hmem_of f_ab).toLp (hW.itoIntegral (H_of f_ab) T) =
      hW.toIsPreBrownianReal.toL2 (min b T) - hW.toIsPreBrownianReal.toL2 (min a T)
    let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then min a T else min b T
    have hτ0 : τ 0 = min a T := rfl
    have hτ1 : τ (0 + 1) = min b T := rfl
    have hτ : MonotoneOn τ (Set.Iic 1) := fun i _ j _ hij ↦ by
      dsimp only [τ]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact min_le_min_right T hab
      · omega
      · exact le_rfl
    have ha_meas : ∀ j < 1, StronglyMeasurable[ℱ (τ j)] (fun _ : Ω ↦ (1 : ℝ)) :=
      fun _ _ ↦ stronglyMeasurable_const
    have ha_lp : ∀ j < 1, MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := fun _ _ ↦ memLp_const 1
    have hcongr_sh : hW.itoIntegral (H_of f_ab) ≡ᵐ[P]
        hW.itoIntegral (simpleHolding τ 1 (fun _ _ ↦ 1)) := by
      refine hW.itoIntegral_congr_indist hc (hbi_of f_ab)
        (isStronglyPredictable_simpleHolding ha_meas) fun S ↦ ?_
      filter_upwards [ae_prod_timeMeasure_of_ae_timeMeasure (P := P) T S
        (indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (s := Set.Ioc a b)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with ⟨s, ω⟩ hp
      change H_of f_ab s ω = simpleHolding τ 1 (fun _ _ ↦ (1 : ℝ)) s ω
      rw [simpleHolding_def, Finset.sum_range_one, hτ0, hτ1]
      dsimp only [H_of]
      by_cases hsT : s ∈ Set.Ioc 0 T
      · rw [Set.indicator_of_mem hsT, hp hsT]
        have hmem_iff : s ∈ Set.Ioc a b ↔ s ∈ Set.Ioc (min a T) (min b T) := by
          simp only [Set.mem_Ioc]
          refine ⟨fun ⟨has, hsb⟩ ↦ ⟨lt_of_le_of_lt (min_le_left a T) has, le_min hsb hsT.2⟩,
            fun ⟨hmin_a, hmin_b⟩ ↦ ?_⟩
          refine ⟨?_, hmin_b.trans (min_le_left b T)⟩
          rcases min_cases a T with ⟨ha, _⟩ | ⟨hT, _⟩
          · rwa [ha] at hmin_a
          · rw [hT] at hmin_a
            exact absurd hsT.2 (not_le_of_gt hmin_a)
        by_cases hsab : s ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem hsab, Set.indicator_of_mem (hmem_iff.mp hsab)]
        · rw [Set.indicator_of_notMem hsab,
            Set.indicator_of_notMem (fun h ↦ hsab (hmem_iff.mpr h))]
      · rw [Set.indicator_of_notMem hsT]
        have hnot : s ∉ Set.Ioc (min a T) (min b T) := by
          intro h
          have hs0 : 0 < s := lt_of_le_of_lt zero_le h.1
          have hs_le_T : s ≤ T := h.2.trans (min_le_right b T)
          exact hsT ⟨hs0, hs_le_T⟩
        rw [Set.indicator_of_notMem hnot]
    have hsh_gains := (hW.itoIntegral_simpleHolding_indist hc hτ ha_meas ha_lp).ae_eq_eval T
    have hgains_eq (ω : Ω) :
        simpleGains τ 1 (fun _ _ ↦ (1 : ℝ)) W T ω = W (min b T) ω - W (min a T) ω := by
      rw [simpleGains_def, Finset.sum_range_one, hτ0, hτ1, one_mul,
        min_eq_left (min_le_right b T), min_eq_left (min_le_right a T)]
    apply Lp.ext
    filter_upwards [(hmem_of f_ab).coeFn_toLp, hcongr_sh.ae_eq_eval T, hsh_gains,
      Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (min b T))
        (hW.toIsPreBrownianReal.toL2 (min a T)),
      hW.toIsPreBrownianReal.coeFn_toL2 (min b T),
      hW.toIsPreBrownianReal.coeFn_toL2 (min a T)] with ω h1 h2 h3 h4 h5 h6
    have h2' : hW.itoIntegral (H_of f_ab) T ω =
        hW.itoIntegral (simpleHolding τ 1 (fun _ _ ↦ 1)) T ω := h2
    have h3' : hW.itoIntegral (simpleHolding τ 1 (fun _ _ ↦ 1)) T ω =
        simpleGains τ 1 (fun _ _ ↦ 1) W T ω := h3
    rw [h1, h2', h3', hgains_eq ω, h4, Pi.sub_apply, h5, h6]
  have hL_eq := hW.toIsPreBrownianReal.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L_clm hL_ind
  let fg : Lp ℝ 2 (timeMeasure T) := (hg_lp T).toLp g
  have happ := congrArg (fun M : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P ↦ M fg) hL_eq
  dsimp only [L_clm, L_lin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometry.coe_toContinuousLinearMap] at happ
  have hg_congr : hW.itoIntegral (fun s _ ↦ g s) T =ᵐ[P] hW.itoIntegral (H_of fg) T := by
    have hnull_out : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, zero_mul]
    have hg_bi : BrownianIntegrable ℱ P (fun s _ ↦ g s) :=
      brownianIntegrable_of_memLp_det hg_meas hg_lp
    have heq_T : Function.uncurry (fun s (_ : Ω) ↦ g s) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (H_of fg) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull_out,
        ae_prod_timeMeasure_of_ae_timeMeasure (P := P) T T (hg_lp T).coeFn_toLp] with ⟨s, ω⟩ hs hp
      have hsT : s ∈ Set.Ioc 0 T := by simpa using hs
      change g s = (Set.Ioc 0 T).indicator (fg : ℝ≥0 → ℝ) s
      rw [Set.indicator_of_mem hsT, ← hp hsT]
    have hae0 : hW.itoIntegral ((fun s _ ↦ g s) - H_of fg) T =ᵐ[P] 0 :=
      (eLpNorm_eq_zero_iff two_ne_zero).mp (by
        rw [hW.eLpNorm_itoIntegral_eq hc (hg_bi.sub (hbi_of fg)) T]
        have hae_sub : Function.uncurry ((fun s (_ : Ω) ↦ g s) - H_of fg) =ᵐ[(timeMeasure T).prod P]
            0 := by
          filter_upwards [heq_T] with ⟨s, ω⟩ hp
          have hp' : g s = H_of fg s ω := hp
          change g s - H_of fg s ω = 0
          linarith
        rw [eLpNorm_congr_ae hae_sub, eLpNorm_zero])
    filter_upwards [(hW.itoIntegral_sub_indist hc hg_bi (hbi_of fg)).ae_eq_eval T, hae0]
      with ω hsub h0
    have hsub' : hW.itoIntegral ((fun s _ ↦ g s) - H_of fg) T ω =
        hW.itoIntegral (fun s _ ↦ g s) T ω - hW.itoIntegral (H_of fg) T ω := hsub
    have h0' : hW.itoIntegral ((fun s _ ↦ g s) - H_of fg) T ω = 0 := h0
    linarith
  refine hg_congr.trans ?_
  have hcoe_eq : ((hmem_of fg).toLp (hW.itoIntegral (H_of fg) T) : Ω → ℝ) =ᵐ[P]
      hW.toIsPreBrownianReal.wienerIntegralL2 T fg := by
    rw [happ]
  exact (hmem_of fg).coeFn_toLp.symm.trans hcoe_eq

end DeterministicItoCalculus

end Papers.arxiv_2409_12102

end
end
