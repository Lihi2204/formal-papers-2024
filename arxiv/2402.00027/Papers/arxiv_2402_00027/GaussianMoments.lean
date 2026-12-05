module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00027.KernelAndMoments

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# $d$-Dimensional Standard and Rescaled Gaussian Moment Identities

Change-of-variables rescaling and zeroth-, first-, second-, and polynomial-moment identities for
the normalized $d$-dimensional Gaussian kernel on `EuclideanSpace ℝ (Fin d)` used in the
small-bandwidth ($r \searrow 0$) Laplace concentration analysis.

## Main declarations

* `Papers.arxiv_2402_00027.integral_rescaled_gaussian_euclidean`: change of variables
  $z = x + \sqrt{r}\,w$ for integrals against `normalizedGaussianKernel d r x`.
* `Papers.arxiv_2402_00027.integrable_standardGaussian`,
  `Papers.arxiv_2402_00027.integral_standardGaussian_eq_one`,
  `Papers.arxiv_2402_00027.integrable_norm_pow_mul_standardGaussian`: integrability, total mass
  $1$, and polynomial-norm integrability of `normalizedGaussianKernel d 1 0`.
* `Papers.arxiv_2402_00027.integral_standardGaussian_smul_id`,
  `Papers.arxiv_2402_00027.integral_standardGaussian_smul_inner_smulRight`: vanishing first
  moment and isotropic identity covariance $\int_{\mathbb{R}^d} \gamma(w)\,w \otimes w\,dw = I_d$.
* `Papers.arxiv_2402_00027.tendsto_sqrt_nhdsGT_zero`,
  `Papers.arxiv_2402_00027.kernel_tail_bound`,
  `Papers.arxiv_2402_00027.integrable_kernel_smul_of_poly_dom`,
  `Papers.arxiv_2402_00027.tendsto_rescaled_gaussian_laplace`: exponential tail domination and
  rescaled Laplace concentration as $r \searrow 0$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 3.3 (`sec:func_approx`, Lemma `Properties of the mean field approximation`, item 1,
  lines 496–525): auxiliary Gaussian moment and rescaling identities.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

section GaussianMoments

/-- Change of variables `z = x + Real.sqrt r • w` for Bochner integrals weighted by the
normalized `d`-dimensional Gaussian kernel `normalizedGaussianKernel d r x`. -/
lemma integral_rescaled_gaussian_euclidean (d : ℕ) {r : ℝ} (hr : 0 < r)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → G) :
    ∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r x z • g z =
      ∫ w : EuclideanSpace ℝ (Fin d),
        normalizedGaussianKernel d 1 0 w • g (x + Real.sqrt r • w) := by
  have htrans : ∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r x z • g z =
      ∫ y : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r 0 y • g (x + y) := by
    have h1 : ∀ y : EuclideanSpace ℝ (Fin d),
        normalizedGaussianKernel d r 0 y • g (x + y) =
          normalizedGaussianKernel d r x (y + x) • g (y + x) := by
      intro y
      rw [add_comm y x]
      simp only [normalizedGaussianKernel_apply, zero_sub, norm_neg, sub_add_cancel_left]
    simp_rw [h1]
    exact (integral_add_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin d) ↦ normalizedGaussianKernel d r x z • g z) x).symm
  rw [htrans]
  have hs_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hmap : Measure.map (Real.sqrt r • ·)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (|(Real.sqrt r ^ d)⁻¹|) • volume := by
    have h := Measure.map_addHaar_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hs_ne
    simpa [finrank_euclideanSpace, Fintype.card_fin] using h
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt r • w) :=
    measurable_const_smul (Real.sqrt r)
  have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt r • w) volume
      (ENNReal.ofReal (|(Real.sqrt r ^ d)⁻¹|) • volume) := ⟨hmeas, hmap⟩
  have hint_map : ∫ y : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r 0 y • g (x + y) ∂
      (ENNReal.ofReal (|(Real.sqrt r ^ d)⁻¹|) • volume) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        normalizedGaussianKernel d r 0 (Real.sqrt r • w) • g (x + Real.sqrt r • w) :=
    (hmp.integral_comp
      (Homeomorph.smulOfNeZero (Real.sqrt r) hs_ne).isClosedEmbedding.measurableEmbedding
      (fun y ↦ normalizedGaussianKernel d r 0 y • g (x + y))).symm
  have hscale : ∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • g (x + Real.sqrt r • w) =
      (Real.sqrt r ^ d) • ∫ w : EuclideanSpace ℝ (Fin d),
        normalizedGaussianKernel d r 0 (Real.sqrt r • w) • g (x + Real.sqrt r • w) := by
    rw [← integral_smul]
    congr 1
    ext w
    simp only [normalizedGaussianKernel_apply, zero_sub, norm_neg, mul_one, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr.le, smul_smul]
    congr 1
    have hdiv : -(r * ‖w‖ ^ 2) / (2 * r) = -‖w‖ ^ 2 / 2 := by
      field_simp
    rw [hdiv, ← mul_assoc]
    congr 1
    have hrpow : Real.sqrt r ^ d * (2 * Real.pi * r) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
        Real.mul_rpow (by positivity) hr.le, ← mul_assoc,
        mul_comm (r ^ (1 / 2 * (d : ℝ))), mul_assoc, ← Real.rpow_add hr]
      have hexp : 1 / 2 * (d : ℝ) + -(d : ℝ) / 2 = 0 := by ring
      rw [hexp, Real.rpow_zero, mul_one]
    exact hrpow.symm
  rw [hscale, ← hint_map, integral_smul_measure]
  simp only [abs_of_pos (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr hr) d)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg r) d)),
    smul_smul, mul_inv_cancel₀ (pow_ne_zero d hs_ne), one_smul]

private def stdGaussian1D (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * t ^ 2)

private lemma integrable_stdGaussian1D : Integrable stdGaussian1D volume := by
  unfold stdGaussian1D
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private lemma integral_stdGaussian1D : ∫ t : ℝ, stdGaussian1D t = 1 := by
  unfold stdGaussian1D
  rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  have hexp : -(1 : ℝ) / 2 + 1 / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

private lemma integrable_sq_mul_stdGaussian1D :
    Integrable (fun t : ℝ ↦ t ^ 2 * stdGaussian1D t) volume := by
  have h1 : (fun t : ℝ ↦ t ^ 2 * stdGaussian1D t) =
      fun t : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (t ^ (2 : ℝ) * Real.exp (-(1 / 2) * t ^ 2)) := by
    ext t
    unfold stdGaussian1D
    rw [Real.rpow_two]
    ring
  rw [h1]
  exact (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)).const_mul _

private lemma integral_sq_mul_stdGaussian1D :
    ∫ t : ℝ, t ^ 2 * stdGaussian1D t = 1 := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ -((2 * Real.pi) ^ (-(1 : ℝ) / 2) * s * Real.exp (-(1 / 2) * s ^ 2)))
        (t ^ 2 * stdGaussian1D t - stdGaussian1D t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) (-t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)))
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s ^ 2))
        (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (-t)) t :=
      (Real.hasDerivAt_exp _).comp t hd1
    have hd3 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-(1 / 2 : ℝ) * s ^ 2))
        (1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) + t * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (-t))) t :=
      (hasDerivAt_id t).mul hd2
    have hd4 := (hd3.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))).neg
    convert hd4 using 1
    · ext s; simp; ring
    · unfold stdGaussian1D; ring
  have h_ibp : ∫ t : ℝ, (t ^ 2 * stdGaussian1D t - stdGaussian1D t) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun s : ℝ ↦ -((2 * Real.pi) ^ (-(1 : ℝ) / 2) * s * Real.exp (-(1 / 2) * s ^ 2)))
      (f' := fun t : ℝ ↦ t ^ 2 * stdGaussian1D t - stdGaussian1D t)
      hderiv (integrable_sq_mul_stdGaussian1D.sub integrable_stdGaussian1D) ?_
    have h1 : (fun s : ℝ ↦ -((2 * Real.pi) ^ (-(1 : ℝ) / 2) * s * Real.exp (-(1 / 2) * s ^ 2))) =
        fun s : ℝ ↦ -((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (s * Real.exp (-(1 / 2) * s ^ 2)) := by
      ext s; ring
    rw [h1]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  rw [integral_sub integrable_sq_mul_stdGaussian1D integrable_stdGaussian1D,
    integral_stdGaussian1D, sub_eq_zero] at h_ibp
  exact h_ibp

private lemma normalizedGaussianKernel_toLp (d : ℕ) (y : Fin d → ℝ) :
    normalizedGaussianKernel d 1 0 (WithLp.toLp 2 y) = ∏ i : Fin d, stdGaussian1D (y i) := by
  simp only [normalizedGaussianKernel_apply, zero_sub, norm_neg, mul_one, PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs, stdGaussian1D, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, ← Real.exp_sum]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) (M := ℝ) rfl fun i _ ↦ ?_
    ring

private def toLpMeasurableEquiv (d : ℕ) : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv

private lemma toLpMeasurableEquiv_apply (d : ℕ) (y : Fin d → ℝ) :
    toLpMeasurableEquiv d y = WithLp.toLp 2 y := rfl

private lemma volume_preserving_toLpMeasurableEquiv (d : ℕ) :
    MeasurePreserving (toLpMeasurableEquiv d) volume volume :=
  PiLp.volume_preserving_toLp (Fin d)

private lemma integrable_finset_sum_volume {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The `d`-dimensional standard Gaussian kernel integrates to `1` over
`EuclideanSpace ℝ (Fin d)`. -/
lemma integral_standardGaussian_eq_one (d : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w = 1 := by
  rw [← (volume_preserving_toLpMeasurableEquiv d).integral_comp
    (toLpMeasurableEquiv d).measurableEmbedding]
  have hfn : (fun y : Fin d → ℝ ↦ normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d y)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, stdGaussian1D (y i) := by
    ext y
    exact normalizedGaussianKernel_toLp d y
  rw [hfn]
  change ∫ y : Fin d → ℝ, (∏ i : Fin d, stdGaussian1D (y i)) ∂(Measure.pi fun _ ↦ volume) = 1
  rw [integral_fintype_prod_eq_prod]
  simp [integral_stdGaussian1D]

/-- The `d`-dimensional standard Gaussian density `normalizedGaussianKernel d 1 0` is Lebesgue
integrable on `EuclideanSpace ℝ (Fin d)`. -/
lemma integrable_standardGaussian (d : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ normalizedGaussianKernel d 1 0 w) volume := by
  rw [← (volume_preserving_toLpMeasurableEquiv d).integrable_comp_emb
    (toLpMeasurableEquiv d).measurableEmbedding]
  have hfn : ((fun w : EuclideanSpace ℝ (Fin d) ↦ normalizedGaussianKernel d 1 0 w) ∘
      toLpMeasurableEquiv d) = fun y : Fin d → ℝ ↦ ∏ i : Fin d, stdGaussian1D (y i) := by
    ext y
    exact normalizedGaussianKernel_toLp d y
  rw [hfn]
  change Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, stdGaussian1D (y i))
    (Measure.pi fun _ ↦ volume)
  exact Integrable.fintype_prod fun _ ↦ integrable_stdGaussian1D

/-- All polynomial norm moments `‖w‖ ^ k * normalizedGaussianKernel d 1 0 w` are Lebesgue
integrable on `EuclideanSpace ℝ (Fin d)`. -/
lemma integrable_norm_pow_mul_standardGaussian (d k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ k * normalizedGaussianKernel d 1 0 w)
      volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst :
        (fun w : EuclideanSpace ℝ (Fin 0) ↦ ‖w‖ ^ k * normalizedGaussianKernel 0 1 0 w) =
        fun _ ↦ ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ k *
          normalizedGaussianKernel 0 1 0 (0 : EuclideanSpace ℝ (Fin 0)) := by
      ext w
      rw [Subsingleton.elim w 0]
    rw [hconst]
    have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := by
      have : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} := by
        ext w; simp [Subsingleton.elim w 0]
      constructor
      rw [this]
      exact measure_singleton_lt_top
    exact integrable_const _
  · have : NeZero d := ⟨hd.ne'⟩
    rw [← (volume_preserving_toLpMeasurableEquiv d).integrable_comp_emb
      (toLpMeasurableEquiv d).measurableEmbedding]
    have hbound_int : Integrable (fun y : Fin d → ℝ ↦
        (d : ℝ) ^ k * ∑ i : Fin d, |y i| ^ k * ∏ j : Fin d, stdGaussian1D (y j)) volume := by
      refine (integrable_finset_sum_volume Finset.univ fun i _ ↦ ?_).const_mul _
      have hprod_eq : (fun y : Fin d → ℝ ↦ |y i| ^ k * ∏ j : Fin d, stdGaussian1D (y j)) =
          fun y : Fin d → ℝ ↦ ∏ j : Fin d, (if j = i then |y j| ^ k * stdGaussian1D (y j)
            else stdGaussian1D (y j)) := by
        ext y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then |y j| ^ k * stdGaussian1D (y j)
            else stdGaussian1D (y j)) (Finset.mem_univ i)]
        simp only [↓reduceIte, ← mul_assoc]
        congr 1
        exact Finset.prod_congr (s₁ := Finset.univ.erase i) (M := ℝ) rfl fun j hj ↦
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)).symm
      rw [hprod_eq]
      change Integrable (fun y : Fin d → ℝ ↦ ∏ j : Fin d,
          (if j = i then |y j| ^ k * stdGaussian1D (y j) else stdGaussian1D (y j)))
        (Measure.pi fun _ ↦ volume)
      refine Integrable.fintype_prod
        (f := fun j (t : ℝ) ↦ if j = i then |t| ^ k * stdGaussian1D t else stdGaussian1D t)
        fun j ↦ ?_
      split_ifs with hji
      · have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have h1d : Integrable (fun t : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ‖t ^ (k : ℝ) * Real.exp (-(1 / 2) * t ^ 2)‖) volume :=
          (integrable_rpow_mul_exp_neg_mul_sq
            (by norm_num : (0 : ℝ) < 1 / 2) hk_gt).norm.const_mul _
        convert h1d using 1
        ext t
        unfold stdGaussian1D
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_pow]
        ring
      · exact integrable_stdGaussian1D
    refine Integrable.mono' hbound_int ?_ ?_
    · have hcont_k : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
          ‖w‖ ^ k * normalizedGaussianKernel d 1 0 w) := by
        simp only [normalizedGaussianKernel_apply]; fun_prop
      exact hcont_k.aestronglyMeasurable.comp_measurable (toLpMeasurableEquiv d).measurable
    · refine Eventually.of_forall fun y ↦ ?_
      simp only [Function.comp_apply, toLpMeasurableEquiv_apply]
      have hpos : 0 ≤ normalizedGaussianKernel d 1 0 (WithLp.toLp 2 y) := by
        simp only [normalizedGaussianKernel_apply]
        positivity
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) hpos),
        normalizedGaussianKernel_toLp]
      have hnorm_sum : ‖WithLp.toLp 2 y‖ ≤ ∑ i : Fin d, |y i| := by
        have hdecomp : WithLp.toLp 2 y = ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) := by
          refine PiLp.ext fun j ↦ ?_
          simp [Pi.single_apply]
        rw [hdecomp]
        calc ‖∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ)‖
            ≤ ∑ i : Fin d, ‖y i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, |y i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hunit : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
                rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
                simp
              rw [norm_smul, Real.norm_eq_abs, hunit, mul_one]
      have hpow_le : (∑ i : Fin d, |y i|) ^ k ≤ (d : ℝ) ^ k * ∑ i : Fin d, |y i| ^ k := by
        obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |y i|) Finset.univ_nonempty
        have hsum_le : ∑ i : Fin d, |y i| ≤ (d : ℝ) * |y i₀| := by
          calc ∑ i : Fin d, |y i| ≤ ∑ _ : Fin d, |y i₀| :=
                Finset.sum_le_sum fun i _ ↦ hi₀ i (by simp)
            _ = (d : ℝ) * |y i₀| := by simp
        have hsingle_le : |y i₀| ^ k ≤ ∑ i : Fin d, |y i| ^ k :=
          Finset.single_le_sum (f := fun i : Fin d ↦ |y i| ^ k)
            (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
        calc (∑ i : Fin d, |y i|) ^ k
            ≤ ((d : ℝ) * |y i₀|) ^ k :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le k
          _ = (d : ℝ) ^ k * |y i₀| ^ k := mul_pow _ _ _
          _ ≤ (d : ℝ) ^ k * ∑ i : Fin d, |y i| ^ k :=
              mul_le_mul_of_nonneg_left hsingle_le (pow_nonneg (Nat.cast_nonneg d) k)
      calc ‖WithLp.toLp 2 y‖ ^ k * ∏ j : Fin d, stdGaussian1D (y j)
          ≤ (∑ i : Fin d, |y i|) ^ k * ∏ j : Fin d, stdGaussian1D (y j) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum k)
              (Finset.prod_nonneg fun _ _ ↦ by unfold stdGaussian1D; positivity)
        _ ≤ ((d : ℝ) ^ k * ∑ i : Fin d, |y i| ^ k) * ∏ j : Fin d, stdGaussian1D (y j) :=
            mul_le_mul_of_nonneg_right hpow_le
              (Finset.prod_nonneg fun _ _ ↦ by unfold stdGaussian1D; positivity)
        _ = (d : ℝ) ^ k * ∑ i : Fin d, |y i| ^ k * ∏ j : Fin d, stdGaussian1D (y j) := by
            rw [mul_assoc, Finset.sum_mul]

/-- By reflection symmetry, the first moment of the `d`-dimensional standard Gaussian vanishes. -/
lemma integral_standardGaussian_smul_id (d : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w • w = 0 := by
  have hint_vec : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      normalizedGaussianKernel d 1 0 w • w) volume := by
    refine Integrable.mono' (integrable_norm_pow_mul_standardGaussian d 1) ?_ ?_
    · have hcont_k : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
          normalizedGaussianKernel d 1 0 w) := by
        simp only [normalizedGaussianKernel_apply]; fun_prop
      exact (hcont_k.smul continuous_id).aestronglyMeasurable
    · refine Eventually.of_forall fun w ↦ ?_
      have hk0 : 0 ≤ normalizedGaussianKernel d 1 0 w := by
        simp only [normalizedGaussianKernel_apply]; positivity
      rw [norm_smul, Real.norm_of_nonneg hk0, pow_one, mul_comm]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left, real_inner_comm]
  change (innerSL ℝ v) (∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w • w) = 0
  rw [← (innerSL ℝ v).integral_comp_comm hint_vec]
  simp only [innerSL_apply_apply, real_inner_smul_right]
  rw [← (volume_preserving_toLpMeasurableEquiv d).integral_comp
    (toLpMeasurableEquiv d).measurableEmbedding]
  have hneg_mp : MeasurePreserving (MeasurableEquiv.neg (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ)) :=
    Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))
  have hneg : ∫ y : Fin d → ℝ,
      normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d (-y)) *
        ⟪v, toLpMeasurableEquiv d (-y)⟫_ℝ =
      ∫ y : Fin d → ℝ,
      normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d y) *
        ⟪v, toLpMeasurableEquiv d y⟫_ℝ :=
    hneg_mp.integral_comp (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding
      (fun y : Fin d → ℝ ↦
        normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d y) *
          ⟪v, toLpMeasurableEquiv d y⟫_ℝ)
  have hodd : (fun y : Fin d → ℝ ↦
      normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d (-y)) *
        ⟪v, toLpMeasurableEquiv d (-y)⟫_ℝ) =
      fun y : Fin d → ℝ ↦
        -(normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d y) *
          ⟪v, toLpMeasurableEquiv d y⟫_ℝ) := by
    ext y
    have hmap_neg : toLpMeasurableEquiv d (-y) = -toLpMeasurableEquiv d y := rfl
    rw [hmap_neg]
    simp [normalizedGaussianKernel_apply, inner_neg_right]
  rw [hodd, integral_neg] at hneg
  exact eq_zero_of_neg_eq hneg

private lemma integrable_standardGaussian_smul_inner_smulRight (d : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w) volume := by
  refine Integrable.mono' (g := fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ 2 * normalizedGaussianKernel d 1 0 w) (integrable_norm_pow_mul_standardGaussian d 2)
    ?_ (Eventually.of_forall fun w ↦ ?_)
  · have hcont_k : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        normalizedGaussianKernel d 1 0 w) := by
      simp only [normalizedGaussianKernel_apply]; fun_prop
    have hcont_op : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        (innerSL ℝ w).smulRight w) := by
      rw [Metric.continuous_iff]
      intro w₀ ε hε
      let M : ℝ := 2 * ‖w₀‖ + 2
      have hM : 0 < M := by dsimp [M]; positivity
      refine ⟨min 1 (ε / (3 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun w hw ↦ ?_⟩
      rw [dist_eq_norm] at hw ⊢
      have hw_le : ‖w‖ ≤ M := by
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by abel_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖w₀‖ := by linarith [le_trans hw.le (min_le_left _ _)]
          _ ≤ M := by dsimp [M]; linarith [norm_nonneg w₀]
      have hw₀_le : ‖w₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg w₀]
      have hd_le : ‖w - w₀‖ ≤ ε / (3 * M) := le_trans hw.le (min_le_right _ _)
      have hsplit : (innerSL ℝ w).smulRight w - (innerSL ℝ w₀).smulRight w₀ =
          (innerSL ℝ (w - w₀)).smulRight w + (innerSL ℝ w₀).smulRight (w - w₀) := by
        ext v; simp [sub_smul, smul_sub]
      have hop_le : ∀ a b : EuclideanSpace ℝ (Fin d),
          ‖(innerSL ℝ a).smulRight b‖ ≤ ‖a‖ * ‖b‖ := by
        intro a b
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          fun v ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
          Real.norm_eq_abs]
        calc |⟪a, v⟫_ℝ| * ‖b‖ ≤ (‖a‖ * ‖v‖) * ‖b‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ = (‖a‖ * ‖b‖) * ‖v‖ := by ring
      have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp; ring
      rw [hsplit]
      calc ‖(innerSL ℝ (w - w₀)).smulRight w + (innerSL ℝ w₀).smulRight (w - w₀)‖
          ≤ ‖(innerSL ℝ (w - w₀)).smulRight w‖ + ‖(innerSL ℝ w₀).smulRight (w - w₀)‖ :=
            norm_add_le _ _
        _ ≤ ‖w - w₀‖ * ‖w‖ + ‖w₀‖ * ‖w - w₀‖ := add_le_add (hop_le _ _) (hop_le _ _)
        _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) :=
            add_le_add (mul_le_mul hd_le hw_le (norm_nonneg _) (by positivity))
              (mul_le_mul hw₀_le hd_le (norm_nonneg _) hM.le)
        _ = 2 * ε / 3 := hsum
        _ < ε := by linarith
    exact (hcont_k.smul hcont_op).aestronglyMeasurable
  · have hk0 : 0 ≤ normalizedGaussianKernel d 1 0 w := by
      simp only [normalizedGaussianKernel_apply]; positivity
    rw [norm_smul, Real.norm_of_nonneg hk0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hk0
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪w, v⟫_ℝ| * ‖w‖ ≤ (‖w‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖w‖ ^ 2 * ‖v‖ := by ring

private lemma integral_standardGaussian_smul_inner_smulRight_basis (d : ℕ) (i j : Fin d) :
    ⟪(∫ w : EuclideanSpace ℝ (Fin d),
        normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w)
        (EuclideanSpace.single i (1 : ℝ)),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  have hint_op := integrable_standardGaussian_smul_inner_smulRight d
  have happ : (∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w)
        (EuclideanSpace.single i (1 : ℝ)) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        (normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w)
          (EuclideanSpace.single i (1 : ℝ)) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hint_op).symm
  rw [happ]
  have hint_vec : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w)
        (EuclideanSpace.single i (1 : ℝ))) volume :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i (1 : ℝ))).integrable_comp hint_op
  rw [real_inner_comm (x := EuclideanSpace.single j (1 : ℝ))]
  change (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))
    (∫ w : EuclideanSpace ℝ (Fin d),
      (normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w)
        (EuclideanSpace.single i (1 : ℝ))) =
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ
  rw [← (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integral_comp_comm hint_vec]
  rw [← (volume_preserving_toLpMeasurableEquiv d).integral_comp
    (toLpMeasurableEquiv d).measurableEmbedding]
  have hcoord : (fun y : Fin d → ℝ ↦
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))
        ((normalizedGaussianKernel d 1 0 (toLpMeasurableEquiv d y) •
            (innerSL ℝ (toLpMeasurableEquiv d y)).smulRight (toLpMeasurableEquiv d y))
          (EuclideanSpace.single i (1 : ℝ)))) =
      fun y : Fin d → ℝ ↦ (∏ k : Fin d, stdGaussian1D (y k)) * (y i * y j) := by
    ext y
    simp only [toLpMeasurableEquiv_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, normalizedGaussianKernel_toLp, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_left, PiLp.smul_apply, smul_eq_mul, starRingEnd_apply,
      star_trivial]
    ring
  rw [hcoord]
  by_cases hij : i = j
  · subst hij
    have hprod : (fun y : Fin d → ℝ ↦ (∏ k : Fin d, stdGaussian1D (y k)) * (y i * y i)) =
        fun y : Fin d → ℝ ↦ ∏ k : Fin d, (if k = i then y k ^ 2 * stdGaussian1D (y k)
          else stdGaussian1D (y k)) := by
      ext y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ if k = i then y k ^ 2 * stdGaussian1D (y k)
          else stdGaussian1D (y k)) (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have htail : ∏ k ∈ Finset.univ.erase i,
          (if k = i then y k ^ 2 * stdGaussian1D (y k) else stdGaussian1D (y k)) =
          ∏ k ∈ Finset.univ.erase i, stdGaussian1D (y k) :=
        Finset.prod_congr (s₁ := Finset.univ.erase i) (M := ℝ) rfl fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)
      rw [htail]
      ring
    rw [hprod]
    change ∫ y : Fin d → ℝ, (∏ k : Fin d,
        (if k = i then y k ^ 2 * stdGaussian1D (y k) else stdGaussian1D (y k)))
      ∂(Measure.pi fun _ ↦ volume) =
      ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ
    rw [integral_fintype_prod_eq_prod
      (f := fun k (t : ℝ) ↦ if k = i then t ^ 2 * stdGaussian1D t else stdGaussian1D t)]
    have hprod1 :
        (∏ k : Fin d, ∫ t : ℝ, if k = i then t ^ 2 * stdGaussian1D t else stdGaussian1D t) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      split_ifs with hki
      · exact integral_sq_mul_stdGaussian1D
      · exact integral_stdGaussian1D
    rw [hprod1]
    simp
  · let eflip : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
      MeasurableEquiv.piCongrRight fun k ↦
        if k = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
    have hflip_mp : MeasurePreserving eflip
        (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ)) := by
      refine volume_preserving_pi fun k ↦ ?_
      dsimp [eflip]
      split_ifs
      · exact Measure.measurePreserving_neg (volume : Measure ℝ)
      · exact MeasurePreserving.id (volume : Measure ℝ)
    have heflip_apply : ∀ (y : Fin d → ℝ) (k : Fin d),
        eflip y k = if k = i then -y k else y k := by
      intro y k
      change (if k = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (y k) =
        if k = i then -y k else y k
      split_ifs <;> rfl
    have hodd_ij : ∀ y : Fin d → ℝ,
        (∏ k : Fin d, stdGaussian1D (eflip y k)) * (eflip y i * eflip y j) =
        -((∏ k : Fin d, stdGaussian1D (y k)) * (y i * y j)) := by
      intro y
      have hp : (∏ k : Fin d, stdGaussian1D (eflip y k)) =
          ∏ k : Fin d, stdGaussian1D (y k) := by
        refine Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin d))) (M := ℝ) rfl fun k _ ↦ ?_
        rw [heflip_apply]
        split_ifs
        · simp [stdGaussian1D]
        · rfl
      rw [hp, heflip_apply, heflip_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij))]
      simp only [↓reduceIte]
      ring
    have hsym := hflip_mp.integral_comp eflip.measurableEmbedding
      (fun y : Fin d → ℝ ↦ (∏ k : Fin d, stdGaussian1D (y k)) * (y i * y j))
    simp_rw [hodd_ij, integral_neg] at hsym
    have h0 : ∫ y : Fin d → ℝ, (∏ k : Fin d, stdGaussian1D (y k)) * (y i * y j) = 0 :=
      eq_zero_of_neg_eq hsym
    rw [h0]
    simp [EuclideanSpace.inner_single_right, Ne.symm hij]

/-- Isotropic second moment of the `d`-dimensional standard Gaussian:
`∫ w, normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w = 1`. -/
lemma integral_standardGaussian_smul_inner_smulRight (d : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w =
      (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun v ↦ ?_
  simp only [one_apply_eq_self]
  have hu : u = ∑ i : Fin d, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    refine PiLp.ext fun j ↦ ?_; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    refine PiLp.ext fun k ↦ ?_; simp [Pi.single_apply]
  rw [hu, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) (M := ℝ) rfl fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_left]
  congr 1
  rw [hv, inner_sum, inner_sum]
  refine Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) (M := ℝ) rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right]
  congr 1
  exact integral_standardGaussian_smul_inner_smulRight_basis d i j

lemma tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma quasiMeasurePreserving_affine_sqrt (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ x + Real.sqrt r • w)
      volume volume := by
  have hs_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hmap : Measure.map (Real.sqrt r • ·) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (|(Real.sqrt r ^ d)⁻¹|) • volume := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hs_ne
  have hq_smul : QuasiMeasurePreserving
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt r • w) volume volume :=
    ⟨(measurable_const_smul _).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
      rw [hmap, smul_apply, hs0, smul_zero]⟩
  exact (measurePreserving_add_left volume x).quasiMeasurePreserving.comp hq_smul

/-- Global polynomial-times-Gaussian envelope: for every fixed `r > 0` and `k : ℕ`,
`normalizedGaussianKernel d r x z * (1 + ‖x - z‖ ^ k)` is uniformly bounded in `z ∈ ℝ^d`. -/
lemma kernel_one_add_pow_le (d k : ℕ) {r : ℝ} (hr : 0 < r)
    (x z : EuclideanSpace ℝ (Fin d)) :
    normalizedGaussianKernel d r x z * (1 + ‖x - z‖ ^ k) ≤
      (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * (2 + (2 * r) ^ k * (Nat.factorial k : ℝ)) := by
  set s := ‖x - z‖
  have hs_nn : 0 ≤ s := norm_nonneg _
  have hsk_le : 1 + s ^ k ≤ 2 + s ^ (2 * k) := by
    by_cases hs1 : s ≤ 1
    · have h1 : s ^ k ≤ 1 := pow_le_one₀ hs_nn hs1
      linarith [pow_nonneg hs_nn (2 * k)]
    · have hs1' : 1 ≤ s := le_of_not_ge hs1
      have h1 : s ^ k ≤ s ^ (2 * k) := pow_le_pow_right₀ hs1' (by omega)
      linarith
  have hfac := Real.pow_div_factorial_le_exp (s ^ 2 / (2 * r)) (by positivity) k
  have hs2k : s ^ (2 * k) * Real.exp (-s ^ 2 / (2 * r)) ≤ (2 * r) ^ k * (Nat.factorial k : ℝ) := by
    have hpow_eq : (s ^ 2 / (2 * r)) ^ k / (Nat.factorial k : ℝ) =
        s ^ (2 * k) / ((2 * r) ^ k * (Nat.factorial k : ℝ)) := by
      rw [div_pow, ← pow_mul, div_div]
    rw [hpow_eq, div_le_iff₀ (by positivity)] at hfac
    have hmul := mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg (-s ^ 2 / (2 * r)))
    have hexp_cancel : Real.exp (s ^ 2 / (2 * r)) * Real.exp (-s ^ 2 / (2 * r)) = 1 := by
      rw [← Real.exp_add]
      have h0 : s ^ 2 / (2 * r) + -s ^ 2 / (2 * r) = 0 := by ring
      rw [h0, Real.exp_zero]
    calc s ^ (2 * k) * Real.exp (-s ^ 2 / (2 * r))
        ≤ (Real.exp (s ^ 2 / (2 * r)) * ((2 * r) ^ k * (Nat.factorial k : ℝ))) *
            Real.exp (-s ^ 2 / (2 * r)) := hmul
      _ = (Real.exp (s ^ 2 / (2 * r)) * Real.exp (-s ^ 2 / (2 * r))) *
            ((2 * r) ^ k * (Nat.factorial k : ℝ)) := by ring
      _ = (2 * r) ^ k * (Nat.factorial k : ℝ) := by rw [hexp_cancel, one_mul]
  have hexp_le_one : Real.exp (-s ^ 2 / (2 * r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s))
      (by positivity))
  rw [normalizedGaussianKernel_apply]
  change (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-s ^ 2 / (2 * r)) * (1 + s ^ k) ≤ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc Real.exp (-s ^ 2 / (2 * r)) * (1 + s ^ k)
      ≤ Real.exp (-s ^ 2 / (2 * r)) * (2 + s ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hsk_le (Real.exp_nonneg _)
    _ = 2 * Real.exp (-s ^ 2 / (2 * r)) + s ^ (2 * k) * Real.exp (-s ^ 2 / (2 * r)) := by ring
    _ ≤ 2 * 1 + (2 * r) ^ k * (Nat.factorial k : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_le_one zero_le_two) hs2k
    _ = 2 + (2 * r) ^ k * (Nat.factorial k : ℝ) := by ring

/-- Uniform small-bandwidth tail decay outside `Metric.ball x δ` (`0 < δ ≤ 1`): for `0 < r ≤ 1`
and `‖x - z‖ ≥ δ`, `((√r)⁻¹)^m * normalizedGaussianKernel d r x z * (1 + ‖x - z‖^k) ≤ C * r`. -/
lemma kernel_tail_bound (d m k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ z : EuclideanSpace ℝ (Fin d),
      δ ≤ ‖x - z‖ →
      ((Real.sqrt r)⁻¹) ^ m * normalizedGaussianKernel d r x z * (1 + ‖x - z‖ ^ k) ≤ C * r := by
  let N : ℕ := k + m + d + 1
  let c0 : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let C1 : ℝ := (δ⁻¹ ^ k + 1) * (δ ^ k / δ ^ (2 * N)) * (2 ^ N * (Nat.factorial N : ℝ))
  refine ⟨c0 * C1, by positivity, fun {r} hr0 hr1 z hzδ ↦ ?_⟩
  set s := ‖x - z‖
  have h1_add : 1 + s ^ k ≤ (δ⁻¹ ^ k + 1) * s ^ k := by
    have hδs : 1 ≤ δ⁻¹ * s := (le_inv_mul_iff₀ hδ0).mpr (by linarith)
    have hpow : 1 ≤ (δ⁻¹ * s) ^ k := one_le_pow₀ hδs
    rw [mul_pow] at hpow; linarith
  have hsk_le : s ^ k ≤ (δ ^ k / δ ^ (2 * N)) * s ^ (2 * N) := by
    have hsδ : 1 ≤ s / δ := (one_le_div hδ0).mpr hzδ
    have hpow : (s / δ) ^ k ≤ (s / δ) ^ (2 * N) := pow_le_pow_right₀ hsδ (by omega)
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hδ0 k) (pow_pos hδ0 (2 * N))] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ0 (2 * N))]; linarith
  have hfac := Real.pow_div_factorial_le_exp (s ^ 2 / (2 * r)) (by positivity) N
  have hs2N : s ^ (2 * N) * Real.exp (-s ^ 2 / (2 * r)) ≤
      (2 ^ N * (Nat.factorial N : ℝ)) * r ^ N := by
    have hpow_eq : (s ^ 2 / (2 * r)) ^ N / (Nat.factorial N : ℝ) =
        s ^ (2 * N) / ((2 * r) ^ N * (Nat.factorial N : ℝ)) := by
      rw [div_pow, ← pow_mul, div_div]
    rw [hpow_eq, div_le_iff₀ (by positivity)] at hfac
    have hmul := mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg (-s ^ 2 / (2 * r)))
    have hexp_cancel : Real.exp (s ^ 2 / (2 * r)) * Real.exp (-s ^ 2 / (2 * r)) = 1 := by
      rw [← Real.exp_add]
      have h0 : s ^ 2 / (2 * r) + -s ^ 2 / (2 * r) = 0 := by ring
      rw [h0, Real.exp_zero]
    calc s ^ (2 * N) * Real.exp (-s ^ 2 / (2 * r))
        ≤ (Real.exp (s ^ 2 / (2 * r)) * ((2 * r) ^ N * (Nat.factorial N : ℝ))) *
            Real.exp (-s ^ 2 / (2 * r)) := hmul
      _ = (Real.exp (s ^ 2 / (2 * r)) * Real.exp (-s ^ 2 / (2 * r))) *
            ((2 * r) ^ N * (Nat.factorial N : ℝ)) := by ring
      _ = (2 ^ N * (Nat.factorial N : ℝ)) * r ^ N := by rw [hexp_cancel, one_mul, mul_pow]; ring
  have hsqrt_inv : ((Real.sqrt r)⁻¹) ^ m ≤ (r⁻¹) ^ m := by
    refine pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg r)) ?_ m
    refine inv_anti₀ hr0 ?_
    have hsq : r ^ 2 ≤ r := by nlinarith
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hsq
  have hrpow_le : (2 * Real.pi * r) ^ (-(d : ℝ) / 2) ≤ c0 * (r⁻¹) ^ d := by
    rw [Real.mul_rpow (by positivity) hr0.le]
    have h2 : r ^ (-(d : ℝ) / 2) ≤ r ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have h3 : r ^ (-(d : ℝ)) = (r⁻¹) ^ d := by
      rw [Real.rpow_neg hr0.le, Real.rpow_natCast, inv_pow]
    exact mul_le_mul_of_nonneg_left (h3 ▸ h2) (by positivity)
  have hpow_r : (r⁻¹) ^ m * (r⁻¹) ^ d * r ^ N ≤ r := by
    have heq : (r⁻¹) ^ m * (r⁻¹) ^ d * r ^ N = r ^ (k + 1) := by
      have hN : N = (m + d) + (k + 1) := by dsimp [N]; omega
      rw [← pow_add r⁻¹ m d, hN, pow_add r (m + d) (k + 1), ← mul_assoc,
        ← mul_pow r⁻¹ r (m + d), inv_mul_cancel₀ hr0.ne', one_pow, one_mul]
    rw [heq]
    calc r ^ (k + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1 (by omega)
      _ = r := pow_one r
  rw [normalizedGaussianKernel_apply]
  change ((Real.sqrt r)⁻¹) ^ m *
    ((2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-s ^ 2 / (2 * r))) * (1 + s ^ k) ≤ _
  have hexp_tail : Real.exp (-s ^ 2 / (2 * r)) * (1 + s ^ k) ≤ C1 * r ^ N := by
    calc Real.exp (-s ^ 2 / (2 * r)) * (1 + s ^ k)
        ≤ Real.exp (-s ^ 2 / (2 * r)) * ((δ⁻¹ ^ k + 1) * s ^ k) :=
          mul_le_mul_of_nonneg_left h1_add (Real.exp_nonneg _)
      _ ≤ Real.exp (-s ^ 2 / (2 * r)) *
            ((δ⁻¹ ^ k + 1) * ((δ ^ k / δ ^ (2 * N)) * s ^ (2 * N))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsk_le (by positivity)) (Real.exp_nonneg _)
      _ = (δ⁻¹ ^ k + 1) * (δ ^ k / δ ^ (2 * N)) * (s ^ (2 * N) * Real.exp (-s ^ 2 / (2 * r))) := by
          ring
      _ ≤ (δ⁻¹ ^ k + 1) * (δ ^ k / δ ^ (2 * N)) *
            ((2 ^ N * (Nat.factorial N : ℝ)) * r ^ N) :=
          mul_le_mul_of_nonneg_left hs2N (by positivity)
      _ = C1 * r ^ N := by dsimp [C1]; ring
  calc ((Real.sqrt r)⁻¹) ^ m *
        ((2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-s ^ 2 / (2 * r))) * (1 + s ^ k)
      = (((Real.sqrt r)⁻¹) ^ m * (2 * Real.pi * r) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-s ^ 2 / (2 * r)) * (1 + s ^ k)) := by ring
    _ ≤ ((r⁻¹) ^ m * (c0 * (r⁻¹) ^ d)) * (C1 * r ^ N) :=
        mul_le_mul (mul_le_mul hsqrt_inv hrpow_le (by positivity) (by positivity))
          hexp_tail (by positivity) (by positivity)
    _ = (c0 * C1) * ((r⁻¹) ^ m * (r⁻¹) ^ d * r ^ N) := by ring
    _ ≤ (c0 * C1) * r := mul_le_mul_of_nonneg_left hpow_r (by positivity)

/-- Global Bochner integrability of `z ↦ normalizedGaussianKernel d r x z • g z` for every `r > 0`
whenever `‖g z‖ ≤ (1 + ‖x - z‖^k) * Φ z` with `Φ ∈ L^1(volume)`. -/
lemma integrable_kernel_smul_of_poly_dom {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → G} (hg_meas : AEStronglyMeasurable g volume)
    {k : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_int : Integrable Φ volume)
    (hΦ_nn : ∀ z, 0 ≤ Φ z) (hg_dom : ∀ z, ‖g z‖ ≤ (1 + ‖x - z‖ ^ k) * Φ z) :
    Integrable (fun z ↦ normalizedGaussianKernel d r x z • g z) volume := by
  let M : ℝ := (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * (2 + (2 * r) ^ k * (Nat.factorial k : ℝ))
  have hc_k : Continuous (fun z ↦ normalizedGaussianKernel d r x z) := by
    simp only [normalizedGaussianKernel_apply]; fun_prop
  refine (hΦ_int.const_mul M).mono' (hc_k.aestronglyMeasurable.smul hg_meas)
    (Eventually.of_forall fun z ↦ ?_)
  have hk0 : 0 ≤ normalizedGaussianKernel d r x z := by
    simp only [normalizedGaussianKernel_apply]; positivity
  rw [norm_smul, Real.norm_of_nonneg hk0]
  calc normalizedGaussianKernel d r x z * ‖g z‖
      ≤ normalizedGaussianKernel d r x z * ((1 + ‖x - z‖ ^ k) * Φ z) :=
        mul_le_mul_of_nonneg_left (hg_dom z) hk0
    _ = (normalizedGaussianKernel d r x z * (1 + ‖x - z‖ ^ k)) * Φ z := by ring
    _ ≤ M * Φ z := mul_le_mul_of_nonneg_right (kernel_one_add_pow_le d k hr x z) (hΦ_nn z)

/-- Master Laplace concentration lemma for rescaled Gaussian integrals as `r ↘ 0`, decomposing into
a local ball `Metric.ball x δ` (`0 < δ ≤ 1`) controlled by `‖g z‖ ≤ C_loc * ‖z - x‖^m` and a
complement `(Metric.ball x δ)ᶜ` controlled by exponential tail decay against `Φ ∈ L^1(volume)`. -/
lemma tendsto_rescaled_gaussian_laplace {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {x : EuclideanSpace ℝ (Fin d)} (m : ℕ)
    {g g₀ : EuclideanSpace ℝ (Fin d) → G} (hg_meas : AEStronglyMeasurable g volume)
    {k : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ_int : Integrable Φ volume)
    (hΦ_nn : ∀ z, 0 ≤ Φ z) (hg_dom : ∀ z, ‖g z‖ ≤ (1 + ‖x - z‖ ^ k) * Φ z)
    {δ C_loc : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC_loc : 0 ≤ C_loc)
    (hg_loc : ∀ z ∈ Metric.ball x δ, ‖g z‖ ≤ C_loc * ‖z - x‖ ^ m)
    (hg_lim : ∀ w, Tendsto (fun r : ℝ ↦ ((Real.sqrt r)⁻¹) ^ m • g (x + Real.sqrt r • w))
      (𝓝[>] 0) (𝓝 (g₀ w))) :
    Tendsto (fun r : ℝ ↦ ((Real.sqrt r)⁻¹) ^ m •
        ∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r x z • g z)
      (𝓝[>] 0) (𝓝 (∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w • g₀ w)) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x δ
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hnear : Tendsto (fun r : ℝ ↦
      ∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w •
        (((Real.sqrt r)⁻¹) ^ m • B.indicator g (x + Real.sqrt r • w)))
      (𝓝[>] 0) (𝓝 (∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w • g₀ w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ C_loc * (‖w‖ ^ m * normalizedGaussianKernel d 1 0 w)) ?_ ?_
      ((integrable_norm_pow_mul_standardGaussian d m).const_mul C_loc) ?_
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      have hc_k1 : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
          normalizedGaussianKernel d 1 0 w) := by
        simp only [normalizedGaussianKernel_apply]; fun_prop
      have hgm : AEStronglyMeasurable (fun w ↦ B.indicator g (x + Real.sqrt r • w)) volume :=
        (hg_meas.indicator hB_meas).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_affine_sqrt d hr x)
      exact hc_k1.aestronglyMeasurable.smul (hgm.const_smul (((Real.sqrt r)⁻¹) ^ m))
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      refine Eventually.of_forall fun w ↦ ?_
      have hk0 : 0 ≤ normalizedGaussianKernel d 1 0 w := by
        simp only [normalizedGaussianKernel_apply]; positivity
      have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      rw [norm_smul, Real.norm_of_nonneg hk0, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hsr_pos.le) m)]
      by_cases hwB : x + Real.sqrt r • w ∈ B
      · rw [Set.indicator_of_mem hwB]
        have hloc := hg_loc (x + Real.sqrt r • w) hwB
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsr_pos.le, mul_pow] at hloc
        have hbound : ((Real.sqrt r)⁻¹) ^ m * ‖g (x + Real.sqrt r • w)‖ ≤ C_loc * ‖w‖ ^ m := by
          calc ((Real.sqrt r)⁻¹) ^ m * ‖g (x + Real.sqrt r • w)‖
              ≤ ((Real.sqrt r)⁻¹) ^ m * (C_loc * (Real.sqrt r ^ m * ‖w‖ ^ m)) :=
                mul_le_mul_of_nonneg_left hloc (by positivity)
            _ = C_loc * ((((Real.sqrt r)⁻¹ * Real.sqrt r) ^ m) * ‖w‖ ^ m) := by
                rw [mul_pow]; ring
            _ = C_loc * ‖w‖ ^ m := by rw [inv_mul_cancel₀ hsr_pos.ne', one_pow, one_mul]
        calc normalizedGaussianKernel d 1 0 w * (((Real.sqrt r)⁻¹) ^ m * ‖g (x + Real.sqrt r • w)‖)
            ≤ normalizedGaussianKernel d 1 0 w * (C_loc * ‖w‖ ^ m) :=
              mul_le_mul_of_nonneg_left hbound hk0
          _ = C_loc * (‖w‖ ^ m * normalizedGaussianKernel d 1 0 w) := by ring
      · rw [Set.indicator_of_notMem hwB, norm_zero, mul_zero, mul_zero]
        exact mul_nonneg hC_loc (mul_nonneg (pow_nonneg (norm_nonneg w) m) hk0)
    · refine Eventually.of_forall fun w ↦ ?_
      have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
      have hevB : ∀ᶠ r : ℝ in 𝓝[>] 0, x + Real.sqrt r • w ∈ B :=
        harg.eventually (Metric.ball_mem_nhds x hδ0)
      refine (tendsto_const_nhds.smul (hg_lim w)).congr' ?_
      filter_upwards [hevB] with r hrB
      simp [Set.indicator_of_mem hrB]
  obtain ⟨C_tail, hC_tail_nn, htail⟩ := kernel_tail_bound d m k x hδ0 hδ1
  have hfar : Tendsto (fun r : ℝ ↦ ((Real.sqrt r)⁻¹) ^ m •
      ∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r x z • Bᶜ.indicator g z)
      (𝓝[>] 0) (𝓝 0) := by
    have hzero_lin : Tendsto (fun r : ℝ ↦ (C_tail * ∫ z, Φ z) * r) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.const_mul (C_tail * ∫ z, Φ z)
    refine squeeze_zero_norm' ?_ hzero_lin
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have hf_int := (integrable_kernel_smul_of_poly_dom hr0 hg_meas hΦ_int hΦ_nn hg_dom).indicator
      hB_meas.compl
    have hf_norm_int : Integrable
        (fun z ↦ ‖normalizedGaussianKernel d r x z • Bᶜ.indicator g z‖) volume :=
      (hf_int.congr (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ Bᶜ <;> simp [hz])).norm
    have hsr_nn : 0 ≤ ((Real.sqrt r)⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg r)) m
    rw [norm_smul, Real.norm_of_nonneg hsr_nn]
    calc ((Real.sqrt r)⁻¹) ^ m * ‖∫ z, normalizedGaussianKernel d r x z • Bᶜ.indicator g z‖
        ≤ ((Real.sqrt r)⁻¹) ^ m * ∫ z, ‖normalizedGaussianKernel d r x z • Bᶜ.indicator g z‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hsr_nn
      _ = ∫ z, ((Real.sqrt r)⁻¹) ^ m * ‖normalizedGaussianKernel d r x z • Bᶜ.indicator g z‖ := by
          rw [← integral_const_mul]
      _ ≤ ∫ z, (C_tail * r) * Φ z := by
          refine integral_mono (hf_norm_int.const_mul _) (hΦ_int.const_mul _) fun z ↦ ?_
          dsimp only
          by_cases hz : z ∈ B
          · have hnot : z ∉ Bᶜ := fun hzc ↦ hzc hz
            rw [Set.indicator_of_notMem hnot, smul_zero, norm_zero, mul_zero]
            exact mul_nonneg (mul_nonneg hC_tail_nn hr0.le) (hΦ_nn z)
          · have hzc : z ∈ Bᶜ := hz
            have hzδ : δ ≤ ‖x - z‖ := by
              have hlt : ¬ dist z x < δ := by simpa [B, Metric.mem_ball] using hz
              rw [dist_comm, dist_eq_norm] at hlt; linarith
            have hk0 : 0 ≤ normalizedGaussianKernel d r x z := by
              simp only [normalizedGaussianKernel_apply]; positivity
            rw [Set.indicator_of_mem hzc, norm_smul, Real.norm_of_nonneg hk0]
            calc ((Real.sqrt r)⁻¹) ^ m * (normalizedGaussianKernel d r x z * ‖g z‖)
                ≤ ((Real.sqrt r)⁻¹) ^ m *
                    (normalizedGaussianKernel d r x z * ((1 + ‖x - z‖ ^ k) * Φ z)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_dom z) hk0) hsr_nn
              _ = (((Real.sqrt r)⁻¹) ^ m * normalizedGaussianKernel d r x z *
                    (1 + ‖x - z‖ ^ k)) * Φ z := by ring
              _ ≤ (C_tail * r) * Φ z :=
                  mul_le_mul_of_nonneg_right (htail hr0 hr1.le z hzδ) (hΦ_nn z)
      _ = (C_tail * ∫ z, Φ z) * r := by rw [integral_const_mul]; ring
  have hcongr : (fun r : ℝ ↦ ((Real.sqrt r)⁻¹) ^ m •
      ∫ z, normalizedGaussianKernel d r x z • g z) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦
        (∫ w, normalizedGaussianKernel d 1 0 w •
          (((Real.sqrt r)⁻¹) ^ m • B.indicator g (x + Real.sqrt r • w))) +
        (((Real.sqrt r)⁻¹) ^ m •
          ∫ z, normalizedGaussianKernel d r x z • Bᶜ.indicator g z) := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hf_tot := integrable_kernel_smul_of_poly_dom hr hg_meas hΦ_int hΦ_nn hg_dom
    have hf1 : Integrable (fun z ↦ normalizedGaussianKernel d r x z • B.indicator g z) volume := by
      refine (hf_tot.indicator hB_meas).congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B <;> simp [hz]
    have hf2 : Integrable
        (fun z ↦ normalizedGaussianKernel d r x z • Bᶜ.indicator g z) volume := by
      refine (hf_tot.indicator hB_meas.compl).congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B <;> simp [hz]
    have hsplit_fn : ∀ z, normalizedGaussianKernel d r x z • g z =
        normalizedGaussianKernel d r x z • B.indicator g z +
          normalizedGaussianKernel d r x z • Bᶜ.indicator g z := fun z ↦ by
      by_cases hz : z ∈ B <;> simp [hz]
    simp_rw [hsplit_fn]
    rw [integral_add hf1 hf2, smul_add]
    congr 1
    rw [integral_rescaled_gaussian_euclidean d hr x (B.indicator g), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_comm]
  rw [tendsto_congr' hcongr]
  simpa using hnear.add hfar

end GaussianMoments

end Papers.arxiv_2402_00027
