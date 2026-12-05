module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2402_16426.ExtendedGevrey

import PaperLib.Analysis.Calculus.GevreyBump.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Extended Gevrey Cutoff Functions (Lemmas 2.3 and 3.1, Remark 3.2)

Cutoff constructions from Teofanov, Tomić, and Tutić (*Band-limited wavelets beyond Gevrey
regularity*, `arXiv:2402.16426`):

1. **Lemma 3.1 (`NasaCutoff`)**: $\phi_a \in \mathcal{D}_{(\sigma)}(\mathbb{R})$ ($\sigma > 1$,
   $a > 0$) with $\phi_a \ge 0$, even, $\mathrm{supp}\,\phi_a \subseteq [-a, a]$, $\int \phi_a = 1$
   (`exists_compactExtendedGevreyInter_cutoff`, `exists_compactExtendedGevreyRoumieuInter_cutoff`),
   repairing the $\widetilde{(M.2)'}$ index via `extendedGevreyM_moderate_growth_prime`.
2. **Remark 3.2 (`rem-sharp`)**: Gevrey stability (`convolution_gevrey_mem_gevrey`,
   `cutoff_from_gevreySeed_mem_gevrey`) and a non-Gevrey cutoff in
   $\mathcal{D}_{(\sigma)}(\mathbb{R})$ (`exists_cutoff_extendedGevrey_not_gevrey`).
3. **Lemma 2.3 (`teoremaKompaktannosac`)**: multidimensional cutoffs
   (`exists_compactExtendedGevrey_prod`) in $\mathcal{E}_{(\sigma)}(\mathbb{R}^d) \subseteq
   \mathcal{E}_{\tau,\sigma}(\mathbb{R}^d)$ with $0 \le \phi \le 1$ and $\int \phi = 1$.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter Finset
open scoped Topology ContDiff Convolution

namespace Papers.arxiv_2402_16426

/-! ### 1. Convolution Calculus, Rescaling, and Gevrey Seed -/

section ConvolutionAndRescale

private lemma hasCompactSupport_iteratedDeriv_real {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∀ n : ℕ, HasCompactSupport (iteratedDeriv n f)
  | 0 => by simpa using hf
  | n + 1 => by rw [iteratedDeriv_succ]; exact (hasCompactSupport_iteratedDeriv_real hf n).deriv

private lemma tsupport_iteratedDeriv_subset_real {f : ℝ → ℝ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private lemma contDiff_iteratedDeriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [show iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]]
  exact hf.differentiable_iteratedDeriv (m + n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

private lemma iteratedDeriv_convolution_left {f g : ℝ → ℝ} (hcf : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (hg : Integrable g) (n : ℕ) :
    iteratedDeriv n (f ⋆ g) = iteratedDeriv n f ⋆ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact ((hasCompactSupport_iteratedDeriv_real hcf n).hasDerivAt_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      ((contDiff_iteratedDeriv_real hf n).of_le (by simp)) hg.locallyIntegrable x).deriv

private lemma iteratedDeriv_succ_convolution_right {u v : ℝ → ℝ} (hcu : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (hcv : HasCompactSupport v) (hv : ContDiff ℝ ∞ v) (n : ℕ) :
    iteratedDeriv (n + 1) (u ⋆ v) = iteratedDeriv n u ⋆ deriv v := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_convolution_left hcu hu
    (hv.continuous.integrable_of_hasCompactSupport hcv) n]
  have hu_loc : LocallyIntegrable (iteratedDeriv n u) volume :=
    ((contDiff_iteratedDeriv_real hu n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv_real hcu n)).locallyIntegrable
  exact (hcv.hasDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    hu_loc (hv.of_le (by simp)) x).deriv

private lemma norm_convolution_le {u v : ℝ → ℝ} (hu : Continuous u) {M : ℝ}
    (hub : ∀ x, |u x| ≤ M) (hv : Integrable v) (x : ℝ) : |(u ⋆ v) x| ≤ M * ∫ t, |v t| := by
  rw [convolution_lsmul_swap]
  have hint : Integrable (fun t ↦ u (x - t) * v t) := (hv.norm.const_mul M).mono'
    ((hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hv.aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_right (hub (x - t)) (abs_nonneg _))
  have h1 : |∫ t, u (x - t) * v t| ≤ ∫ t, |u (x - t) * v t| :=
    by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun t ↦ u (x - t) * v t
  refine h1.trans ((integral_mono hint.abs (hv.abs.const_mul M) fun t ↦ ?_).trans_eq
    (integral_const_mul M _))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hub (x - t)) (abs_nonneg _)

private lemma norm_convolution_le_of_nonneg_integral_one {u v : ℝ → ℝ} (hu : Continuous u)
    {M : ℝ} (hub : ∀ x, |u x| ≤ M) (hv : Integrable v) (hv_nn : ∀ t, 0 ≤ v t)
    (hv_int : ∫ t, v t = 1) (x : ℝ) : |(u ⋆ v) x| ≤ M := by
  simpa only [abs_of_nonneg (hv_nn _), hv_int, mul_one] using norm_convolution_le hu hub hv x

private lemma norm_convolution_sub_le_of_norm_deriv_le {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {B b : ℝ} (hB : 0 ≤ B) (_hb : 0 < b) (hderiv : ∀ y, |deriv u y| ≤ B)
    (hv : Integrable v) (hv_nn : ∀ t, 0 ≤ v t) (hv_supp : Function.support v ⊆ Set.Icc (-b) b)
    (hv_int : ∫ t, v t = 1) (x : ℝ) : |(u ⋆ v) x - u x| ≤ B * b := by
  rw [convolution_lsmul_swap]
  have hlip : ∀ y, |u y - u x| ≤ B * |y - x| := fun y ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hu.differentiable (by simp) z) (fun z _ ↦ hderiv z) convex_univ trivial trivial
  have hpt : ∀ t, |(u (x - t) - u x) * v t| ≤ (B * b) * v t := fun t ↦ by
    by_cases ht : v t = 0
    · simp [ht]
    · have htb : |t| ≤ b := abs_le.mpr (hv_supp (Function.mem_support.mpr ht))
      have hmv : |u (x - t) - u x| ≤ B * |t| := by
        simpa [show (x - t) - x = -t by ring, abs_neg] using hlip (x - t)
      rw [abs_mul, abs_of_nonneg (hv_nn t)]
      exact mul_le_mul_of_nonneg_right (hmv.trans (mul_le_mul_of_nonneg_left htb hB)) (hv_nn t)
  have hint_diff : Integrable (fun t ↦ (u (x - t) - u x) * v t) :=
    (hv.const_mul (B * b)).mono'
      (((hu.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hB _hb.le) (hv_nn t))]
          using hpt t)
  have hint1 : Integrable (fun t ↦ u (x - t) * v t) :=
    (hint_diff.add (hv.const_mul (u x))).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
  have hsub : (∫ t, u (x - t) • v t) - u x = ∫ t, (u (x - t) - u x) * v t := by
    change (∫ t, u (x - t) * v t) - u x = _
    conv_lhs => rhs; rw [show u x = ∫ t, u x * v t by rw [integral_const_mul, hv_int, mul_one]]
    rw [← integral_sub hint1 (hv.const_mul (u x))]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  rw [hsub]
  have h1 : |∫ t, (u (x - t) - u x) * v t| ≤ ∫ t, |(u (x - t) - u x) * v t| :=
    by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm fun t ↦ (u (x - t) - u x) * v t
  exact h1.trans ((integral_mono hint_diff.abs (hv.const_mul (B * b)) hpt).trans_eq
    (by rw [integral_const_mul, hv_int, mul_one]))

private lemma convolution_assoc_compact {f g k : ℝ → ℝ}
    (hcf : HasCompactSupport f) (hf : Continuous f)
    (hcg : HasCompactSupport g) (hg : Continuous g)
    (hck : HasCompactSupport k) (hk : Continuous k) :
    (f ⋆ g) ⋆ k = f ⋆ (g ⋆ k) := by
  ext x₀
  have hig : Integrable g := hg.integrable_of_hasCompactSupport hcg
  have hik : Integrable k := hk.integrable_of_hasCompactSupport hck
  have hconv_gk : Continuous ((fun t ↦ ‖g t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t ↦ ‖k t‖)) :=
    hcg.norm.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hg.norm
      hik.norm.locallyIntegrable
  exact convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (fun x y z ↦ mul_assoc x y z)
    hf.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable
    (ae_of_all _ (hcf.convolutionExists_left _ hf hig.locallyIntegrable))
    (ae_of_all _ (hcg.norm.convolutionExists_left _ hg.norm hik.norm.locallyIntegrable))
    (hcf.norm.convolutionExists_left _ hf.norm hconv_gk.locallyIntegrable x₀)

private def rescale (b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x ↦ b⁻¹ * f (x / b)

private def IsSeed (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧ Function.support f ⊆ Set.Icc (-1) 1 ∧
    ContDiff ℝ ∞ f ∧ ∫ x : ℝ, f x = 1

private lemma IsSeed.exists_bound {f : ℝ → ℝ} (hf : IsSeed f) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ x : ℝ, |f x| ≤ F₀ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.2.2.2.1.continuous.continuousOn (s := Set.Icc (-1) 1))
  refine ⟨max B 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · simp [show f x = 0 from by_contra fun hne ↦ hx (hf.2.2.1 (Function.mem_support.mpr hne))]

private lemma rescale_nonneg {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ rescale b f x := mul_nonneg (inv_nonneg.mpr hb.le) (hf _)

private lemma rescale_even {b : ℝ} {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    rescale b f (-x) = rescale b f x := by simp only [rescale, neg_div, hf]

private lemma rescale_support_subset {a b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Function.support f ⊆ Set.Icc (-a) a) :
    Function.support (rescale b f) ⊆ Set.Icc (-(a * b)) (a * b) := fun x hx ↦ by
  have hfx : f (x / b) ≠ 0 := fun h ↦ hx (by simp [rescale, h])
  have hmem := Set.mem_Icc.mp (hf (Function.mem_support.mpr hfx))
  have h1 := mul_le_mul_of_nonneg_right hmem.1 hb.le
  have h2 := mul_le_mul_of_nonneg_right hmem.2 hb.le
  rw [div_mul_cancel₀ _ hb.ne'] at h1 h2; exact Set.mem_Icc.mpr ⟨by linarith, h2⟩

private lemma rescale_contDiff {b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rescale b f) := contDiff_const.mul (hf.comp (contDiff_id.div_const b))

private lemma IsSeed.rescale_compact_int {f : ℝ → ℝ} (hf : IsSeed f) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) : HasCompactSupport (rescale b f) ∧ Integrable (rescale b f) := by
  have hcs : HasCompactSupport (rescale b f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
      ((rescale_support_subset hb hf.2.2.1).trans
        (Set.Icc_subset_Icc (by linarith) (by linarith)))
  exact ⟨hcs, (rescale_contDiff hf.2.2.2.1).continuous.integrable_of_hasCompactSupport hcs⟩

private lemma rescale_integral {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : ∫ x, f x = 1) :
    ∫ x, rescale b f x = 1 := by
  simp only [rescale, integral_const_mul, Measure.integral_comp_div f b, smul_eq_mul,
    abs_of_pos hb, hf, mul_one, inv_mul_cancel₀ hb.ne']

private lemma rescale_deriv_l1_eq {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∫ x, |deriv (rescale b f) x| = b⁻¹ * ∫ y, |deriv f y| := by
  have hderiv : ∀ x, deriv (rescale b f) x = b⁻¹ * b⁻¹ * deriv f (x / b) := fun x ↦ by
    have hd1 : HasDerivAt (fun y ↦ y / b) b⁻¹ x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const b
    have hd2 := ((hf.differentiable (by simp) (x / b)).hasDerivAt.comp x hd1).const_mul b⁻¹
    change deriv (fun y ↦ b⁻¹ * (f ∘ fun y ↦ y / b) y) x = _
    rw [hd2.deriv]; ring
  simp_rw [hderiv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le), integral_const_mul,
    Measure.integral_comp_div (fun y ↦ |deriv f y|) b, smul_eq_mul, abs_of_pos hb]
  field_simp [hb.ne']

/-- Symmetrized, unit-integral Gevrey-$2$ bump function supported in $[-1, 1]$. -/
def gevreySeed (x : ℝ) : ℝ :=
  (2 * ∫ t, gevreyBump t)⁻¹ * gevreyBump ((x + 1) / 2)

private lemma isSeed_gevreySeed : IsSeed gevreySeed := by
  have hI : 0 < ∫ t, gevreyBump t := integral_gevreyBump_pos
  refine ⟨fun x ↦ mul_nonneg (by positivity) (gevreyBump_nonneg _),
    fun x ↦ by simp only [gevreySeed, show (-x + 1) / 2 = 1 - (x + 1) / 2 by ring,
      gevreyBump_symm],
    fun x hx ↦ ?_,
    contDiff_const.mul (contDiff_gevreyBump.comp ((contDiff_id.add contDiff_const).div_const 2)),
    ?_⟩
  · have hne : gevreyBump ((x + 1) / 2) ≠ 0 := fun h ↦ hx (by simp [gevreySeed, h])
    have hmem := Set.mem_Icc.mp (tsupport_gevreyBump_subset (subset_tsupport _ hne))
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  · simp only [gevreySeed, integral_const_mul]
    rw [show (fun x ↦ gevreyBump ((x + 1) / 2)) = (fun x ↦ (fun t ↦ gevreyBump (t + 1 / 2))
      (x / 2)) from funext fun x ↦ by ring_nf,
      Measure.integral_comp_div (fun t ↦ gevreyBump (t + 1 / 2)) 2, smul_eq_mul, abs_two,
      integral_add_right_eq_self gevreyBump (1 / 2 : ℝ)]
    field_simp [hI.ne']

private lemma gevreyClass_two_gevreySeed : GevreyClass 2 (fun1D gevreySeed) := by
  have hg : IsGevreyClass 2 gevreySeed := (show (fun x ↦ (2 * ∫ t, gevreyBump t)⁻¹ *
      gevreyBump (2⁻¹ * x + 2⁻¹)) = gevreySeed by ext x; simp only [gevreySeed]; ring_nf) ▸
      ((isGevreyClass_two_gevreyBump.comp_add_const (2⁻¹ : ℝ)).comp_mul_const (2⁻¹ : ℝ)).smul _
  obtain ⟨C, hC, hbd⟩ := hg.2
  exact gevreyClass_fun1D_iff.mpr ⟨hg.contDiff, fun _ _ ↦ ⟨C, hC, C, hC, fun p x _ ↦ by
    simpa [Real.norm_eq_abs, pow_succ'] using hbd p x⟩⟩

end ConvolutionAndRescale

/-! ### 2. Projective Extended Gevrey Cutoffs (Lemma 3.1) -/

section Lemma31

private def aParam (σ : ℝ) (m p : ℕ) : ℝ :=
  1 / (2 * ((p : ℝ) + 1)) ^ ((1 / (m : ℝ)) * (p : ℝ) ^ (σ - 1))

private lemma aParam_pos (σ : ℝ) (m p : ℕ) : 0 < aParam σ m p := by dsimp [aParam]; positivity

private lemma summable_aParam {σ : ℝ} (hσ : 1 < σ) {m : ℕ} (hm : 1 ≤ m) :
    Summable (aParam σ m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_sq : Summable (fun p : ℕ ↦ 1 / (((p : ℝ) + 1) ^ (2 : ℕ))) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr
      (by norm_num))
  obtain ⟨P, hP⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop) (2 * (m : ℝ))
  rw [← summable_nat_add_iff P]
  refine Summable.of_nonneg_of_le (fun k ↦ (aParam_pos σ m (k + P)).le) (fun k ↦ ?_)
    ((summable_nat_add_iff P).mpr hsum_sq)
  set p : ℕ := k + P
  have hexp : 2 ≤ (1 / (m : ℝ)) * (p : ℝ) ^ (σ - 1) := by
    have h1 := mul_le_mul_of_nonneg_left (hP p (by omega)) (by positivity : 0 ≤ 1 / (m : ℝ))
    have h2 : (1 / (m : ℝ)) * (2 * (m : ℝ)) = 2 := by field_simp [hm0.ne']
    dsimp only [Function.comp_apply] at h1; linarith
  have hpow : ((p : ℝ) + 1) ^ (2 : ℕ) ≤
      (2 * ((p : ℝ) + 1)) ^ ((1 / (m : ℝ)) * (p : ℝ) ^ (σ - 1)) :=
    ((Real.rpow_natCast _ 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) p]) hexp)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  exact one_div_le_one_div_of_le (by positivity) hpow

private lemma exists_tail_lt {σ : ℝ} (hσ : 1 < σ) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℕ, L ≤ K ∧ ∑' k : ℕ, aParam σ m (K + k) < ε := by
  have hs := summable_aParam hσ hm
  obtain ⟨K₀, hK₀⟩ := (hs.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds
    (show ∑' k, aParam σ m k - ε < ∑' k, aParam σ m k by linarith))).exists
  refine ⟨max K₀ L, le_max_right _ _, ?_⟩
  have hsplit : (∑ k ∈ Finset.range (max K₀ L), aParam σ m k) +
      ∑' k : ℕ, aParam σ m (max K₀ L + k) = ∑' k : ℕ, aParam σ m k := by
    simpa only [add_comm (max K₀ L)] using hs.sum_add_tsum_nat_add (max K₀ L)
  have hmono : ∑ k ∈ Finset.range K₀, aParam σ m k ≤
      ∑ k ∈ Finset.range (max K₀ L), aParam σ m k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      fun _ _ _ ↦ (aParam_pos σ m _).le
  linarith [hK₀]

private noncomputable def cutoffThreshold {σ : ℝ} (hσ : 1 < σ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (exists_tail_lt hσ (Nat.succ_pos m) (cutoffThreshold hσ m + 1)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1))).choose

private lemma cutoffThreshold_strictMono {σ : ℝ} (hσ : 1 < σ) :
    StrictMono (cutoffThreshold hσ) := strictMono_nat_of_lt_succ fun m ↦
  (exists_tail_lt hσ (Nat.succ_pos m) (cutoffThreshold hσ m + 1)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1))).choose_spec.1

private lemma cutoffThreshold_tail_lt {σ : ℝ} (hσ : 1 < σ) {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, aParam σ m (cutoffThreshold hσ m + k) < (1 / 2 : ℝ) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (exists_tail_lt hσ (Nat.succ_pos m') (cutoffThreshold hσ m' + 1)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m' + 1))).choose_spec.2

private lemma le_cutoffThreshold {σ : ℝ} (hσ : 1 < σ) : ∀ m : ℕ, m ≤ cutoffThreshold hσ m
  | 0 => Nat.zero_le _
  | m + 1 => Nat.succ_le_of_lt ((le_cutoffThreshold hσ m).trans_lt
      (cutoffThreshold_strictMono hσ (Nat.lt_succ_self m)))

private def pieceIdx (N : ℕ → ℕ) (p : ℕ) : ℕ :=
  (Finset.Icc 1 p).sup (fun m ↦ if N m ≤ p then m else 0)

private lemma pieceIdx_le_of_le {N : ℕ → ℕ} (hN : ∀ m, m ≤ N m) {m p : ℕ}
    (hm : 1 ≤ m) (hmp : N m ≤ p) : m ≤ pieceIdx N p := by
  have hle : (if N m ≤ p then m else 0) ≤ pieceIdx N p :=
    Finset.le_sup (f := fun m ↦ if N m ≤ p then m else 0)
      (Finset.mem_Icc.mpr ⟨hm, (hN m).trans hmp⟩)
  simpa [hmp] using hle

private lemma pieceIdx_spec {N : ℕ → ℕ} (hN : ∀ m, m ≤ N m) {p : ℕ} (hp : N 1 ≤ p) :
    1 ≤ pieceIdx N p ∧ N (pieceIdx N p) ≤ p ∧ p < N (pieceIdx N p + 1) := by
  have h1 : 1 ≤ pieceIdx N p := pieceIdx_le_of_le hN le_rfl hp
  obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 p)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (hN 1).trans hp⟩⟩ (fun m ↦ if N m ≤ p then m else 0)
  change (Finset.Icc 1 p).sup (fun m ↦ if N m ≤ p then m else 0) = _ at hm_eq
  rw [← pieceIdx] at hm_eq
  have hNm : N (pieceIdx N p) ≤ p := by split_ifs at hm_eq with hcond <;> [rwa [hm_eq]; omega]
  refine ⟨h1, hNm, by by_contra! hnot; have := pieceIdx_le_of_le hN (by omega) hnot; omega⟩

private def aSeq {σ : ℝ} (hσ : 1 < σ) (p : ℕ) : ℝ :=
  aParam σ (pieceIdx (cutoffThreshold hσ) p) p

private lemma aSeq_pos {σ : ℝ} (hσ : 1 < σ) (p : ℕ) : 0 < aSeq hσ p := aParam_pos _ _ _

private lemma aParam_le_aSeq {σ : ℝ} (hσ : 1 < σ) {m p : ℕ} (hm : 1 ≤ m)
    (hp : cutoffThreshold hσ m ≤ p) : aParam σ m p ≤ aSeq hσ p := by
  have hdiv : (1 : ℝ) / (pieceIdx (cutoffThreshold hσ) p : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hm)
      (by exact_mod_cast pieceIdx_le_of_le (le_cutoffThreshold hσ) hm hp)
  rw [aSeq, aParam, aParam]
  exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) p])
    (mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (Nat.cast_nonneg p) _)))

private lemma pieceIdx_eq_of_Ico {σ : ℝ} (hσ : 1 < σ) {m p : ℕ} (hm : 1 ≤ m)
    (hp1 : cutoffThreshold hσ m ≤ p) (hp2 : p < cutoffThreshold hσ (m + 1)) :
    pieceIdx (cutoffThreshold hσ) p = m := by
  have h1 := pieceIdx_le_of_le (le_cutoffThreshold hσ) hm hp1
  have hspec := pieceIdx_spec (le_cutoffThreshold hσ)
    (((cutoffThreshold_strictMono hσ).monotone hm).trans hp1)
  by_contra hne
  have hN_le := ((cutoffThreshold_strictMono hσ).monotone
    (by omega : m + 1 ≤ pieceIdx (cutoffThreshold hσ) p)).trans hspec.2.1; omega

private lemma summable_aSeq_and_tsum_le_one {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ ↦ aSeq hσ (cutoffThreshold hσ 1 + k)) ∧
      ∑' k : ℕ, aSeq hσ (cutoffThreshold hσ 1 + k) ≤ 1 := by
  let N := cutoffThreshold hσ
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, aSeq hσ (N 1 + k) ≤ 1 := fun K ↦ by
    let M : ℕ := (Finset.range K).sup (fun k ↦ pieceIdx N (N 1 + k)) + 1
    have hsub : Finset.Ico (N 1) (N 1 + K) ⊆
        (Finset.Ico 1 M).biUnion (fun m ↦ Finset.Ico (N m) (N (m + 1))) := fun p hp ↦ by
      rw [Finset.mem_Ico] at hp
      have hspec := pieceIdx_spec (le_cutoffThreshold hσ) hp.1
      have hle := Finset.le_sup (f := fun k ↦ pieceIdx N (N 1 + k))
        (Finset.mem_range.mpr (by omega : p - N 1 < K))
      rw [Nat.add_sub_cancel' hp.1] at hle
      exact Finset.mem_biUnion.mpr ⟨pieceIdx N p, Finset.mem_Ico.mpr ⟨hspec.1, by omega⟩,
        Finset.mem_Ico.mpr ⟨hspec.2.1, hspec.2.2⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 M : Set ℕ)
        (fun m ↦ Finset.Ico (N m) (N (m + 1))) := fun m₁ _ m₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro a ha hb; rw [Finset.mem_Ico] at ha hb
      rcases lt_or_gt_of_ne hne with hlt | hlt <;>
        [have := (cutoffThreshold_strictMono hσ).monotone (by omega : m₁ + 1 ≤ m₂);
         have := (cutoffThreshold_strictMono hσ).monotone (by omega : m₂ + 1 ≤ m₁)] <;>
        (dsimp only [N] at ha hb; omega)
    have h3 : ∀ m ∈ Finset.Ico 1 M,
        ∑ p ∈ Finset.Ico (N m) (N (m + 1)), aSeq hσ p ≤ (1 / 2 : ℝ) ^ m := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      rw [Finset.sum_congr rfl (g := fun p ↦ aParam σ m p) (fun p hp ↦ by
        rw [Finset.mem_Ico] at hp; simp only [aSeq, pieceIdx_eq_of_Ico hσ hm.1 hp.1 hp.2]),
        Finset.sum_Ico_eq_sum_range]
      have hs : Summable (fun k : ℕ ↦ aParam σ m (N m + k)) := by
        simpa only [add_comm (N m)] using
          (summable_nat_add_iff (N m)).mpr (summable_aParam hσ hm.1)
      exact (hs.sum_le_tsum _ fun _ _ ↦ (aParam_pos σ m _).le).trans
        (cutoffThreshold_tail_lt hσ hm.1).le
    have h4 : ∀ K' : ℕ, ∑ m ∈ Finset.Ico 1 K', (1 / 2 : ℝ) ^ m ≤ 1 - (1 / 2 : ℝ) ^ (K' - 1) := by
      intro K'; induction K' with
      | zero => simp
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hn), Nat.add_sub_cancel]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          simp only [Nat.add_one_sub_one, pow_succ] at ih ⊢; linarith
    rw [show ∑ k ∈ Finset.range K, aSeq hσ (N 1 + k) =
        ∑ p ∈ Finset.Ico (N 1) (N 1 + K), aSeq hσ p by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]]
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (aSeq_pos hσ _).le).trans_eq
      (Finset.sum_biUnion hdisj)).trans ((Finset.sum_le_sum h3).trans
      ((h4 M).trans (sub_le_self _ (by positivity))))
  exact ⟨summable_of_sum_range_le (fun _ ↦ (aSeq_pos hσ _).le) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ (aSeq_pos hσ _).le) hpart⟩

private def phiSeq (f : ℝ → ℝ) (seq : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => rescale (seq 0) f
  | k + 1 => phiSeq f seq k ⋆ rescale (seq (k + 1)) f

private lemma phiSeq_nonneg {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ} (hseq : ∀ k, 0 < seq k)
    (k : ℕ) (x : ℝ) : 0 ≤ phiSeq f seq k x := by
  induction k generalizing x with
  | zero => exact rescale_nonneg (hseq 0) hf.1 x
  | succ k ih =>
    change 0 ≤ ∫ t, phiSeq f seq k t * rescale (seq (k + 1)) f (x - t)
    exact integral_nonneg fun t ↦ mul_nonneg (ih t) (rescale_nonneg (hseq (k + 1)) hf.1 _)

private lemma phiSeq_even {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ} (k : ℕ) (x : ℝ) :
    phiSeq f seq k (-x) = phiSeq f seq k x := by
  induction k generalizing x with
  | zero => exact rescale_even hf.2.1 x
  | succ k ih =>
    exact convolution_neg_of_neg_eq (ContinuousLinearMap.lsmul ℝ ℝ)
      (Eventually.of_forall ih) (Eventually.of_forall (rescale_even hf.2.1))

private lemma phiSeq_support_subset_sum {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (k : ℕ) : Function.support (phiSeq f seq k) ⊆
      Set.Icc (-(∑ i ∈ Finset.range (k + 1), seq i)) (∑ i ∈ Finset.range (k + 1), seq i) := by
  induction k with
  | zero => simpa only [phiSeq, Nat.zero_add, Finset.sum_range_one, one_mul] using
      rescale_support_subset (hseq 0) hf.2.2.1
  | succ k ih =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Set.mem_add.mp (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
    have hy' := Set.mem_Icc.mp (ih hy)
    have hz' := Set.mem_Icc.mp (rescale_support_subset (hseq (k + 1)) hf.2.2.1 hz)
    simp only [one_mul] at hz'
    rw [Finset.sum_range_succ]; exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩

private lemma phiSeq_support_subset {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (hsum : Summable seq) (hle : ∑' k, seq k ≤ 1) (k : ℕ) :
    Function.support (phiSeq f seq k) ⊆ Set.Icc (-1) 1 :=
  (phiSeq_support_subset_sum hf hseq k).trans (Set.Icc_subset_Icc
    (by linarith [(hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ (hseq j).le).trans hle])
    ((hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ (hseq j).le).trans hle))

private lemma phiSeq_hasCompactSupport {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (hsum : Summable seq) (hle : ∑' k, seq k ≤ 1) (k : ℕ) :
    HasCompactSupport (phiSeq f seq k) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (phiSeq_support_subset hf hseq hsum hle k)

private lemma phiSeq_contDiff {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (hsum : Summable seq) (hle : ∑' k, seq k ≤ 1) (k : ℕ) :
    ContDiff ℝ ∞ (phiSeq f seq k) := by
  induction k with
  | zero => exact rescale_contDiff hf.2.2.2.1
  | succ k ih =>
    obtain ⟨hcv, _⟩ := hf.rescale_compact_int (hseq (k + 1))
      ((hsum.le_tsum (k + 1) fun j _ ↦ (hseq j).le).trans hle)
    exact hcv.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (ih.continuous.integrable_of_hasCompactSupport
        (phiSeq_hasCompactSupport hf hseq hsum hle k)).locallyIntegrable
      (rescale_contDiff hf.2.2.2.1)

private lemma phiSeq_integral {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (hsum : Summable seq) (hle : ∑' k, seq k ≤ 1) (k : ℕ) :
    ∫ x, phiSeq f seq k x = 1 := by
  induction k with
  | zero => exact rescale_integral (hseq 0) hf.2.2.2.2
  | succ k ih =>
    have hik := (phiSeq_contDiff hf hseq hsum hle k).continuous.integrable_of_hasCompactSupport
      (μ := volume) (phiSeq_hasCompactSupport hf hseq hsum hle k)
    obtain ⟨_, hir⟩ := hf.rescale_compact_int (hseq (k + 1))
      ((hsum.le_tsum (k + 1) fun j _ ↦ (hseq j).le).trans hle)
    rw [phiSeq, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hik hir, ih,
      rescale_integral (hseq (k + 1)) hf.2.2.2.2]; simp

private lemma phiSeq_abs_le {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (hsum : Summable seq) (hle : ∑' k, seq k ≤ 1)
    {F₀ : ℝ} (_hF₀ : 0 < F₀) (hf_bd : ∀ x, |f x| ≤ F₀) (k : ℕ) (x : ℝ) :
    |phiSeq f seq k x| ≤ (seq 0)⁻¹ * F₀ := by
  induction k generalizing x with
  | zero => simpa only [phiSeq, rescale, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hseq 0).le)]
      using mul_le_mul_of_nonneg_left (hf_bd _) (inv_nonneg.mpr (hseq 0).le)
  | succ k ih =>
    obtain ⟨_, hir⟩ := hf.rescale_compact_int (hseq (k + 1))
      ((hsum.le_tsum (k + 1) fun j _ ↦ (hseq j).le).trans hle)
    exact norm_convolution_le_of_nonneg_integral_one
      (phiSeq_contDiff hf hseq hsum hle k).continuous ih hir
      (rescale_nonneg (hseq (k + 1)) hf.1) (rescale_integral (hseq (k + 1)) hf.2.2.2.2) x

private lemma phiSeq_iteratedDeriv_le {f : ℝ → ℝ} (hf : IsSeed f) {seq : ℕ → ℝ}
    (hseq : ∀ k, 0 < seq k) (hsum : Summable seq) (hle : ∑' k, seq k ≤ 1)
    {F₀ : ℝ} (hF₀ : 0 < F₀) (hf_bd : ∀ x, |f x| ≤ F₀) (q n : ℕ) :
    ∀ k, q + n ≤ k → ∀ x : ℝ, |iteratedDeriv n (phiSeq f seq k) x| ≤
      ((seq 0)⁻¹ * F₀) * ∏ j ∈ Finset.range n, ((∫ y, |deriv f y|) / seq (q + j + 1)) := by
  have hbase : ∀ m : ℕ, ∀ x : ℝ, |iteratedDeriv m (phiSeq f seq (q + m)) x| ≤
      ((seq 0)⁻¹ * F₀) * ∏ j ∈ Finset.range m, ((∫ y, |deriv f y|) / seq (q + j + 1)) := by
    intro m; induction m with
    | zero => intro x; simpa using phiSeq_abs_le hf hseq hsum hle hF₀ hf_bd (q + 0) x
    | succ m ih =>
      intro x
      have hcu := phiSeq_hasCompactSupport hf hseq hsum hle (q + m)
      have hu := phiSeq_contDiff hf hseq hsum hle (q + m)
      obtain ⟨hcv, _⟩ := hf.rescale_compact_int (hseq (q + m + 1))
        ((hsum.le_tsum (q + m + 1) fun j _ ↦ (hseq j).le).trans hle)
      have hv := rescale_contDiff (b := seq (q + m + 1)) hf.2.2.2.1
      change |iteratedDeriv (m + 1) (phiSeq f seq (q + m) ⋆ rescale (seq (q + m + 1)) f) x| ≤ _
      rw [iteratedDeriv_succ_convolution_right hcu hu hcv hv m]
      have hconv := norm_convolution_le (contDiff_iteratedDeriv_real hu m).continuous ih
        ((hv.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcv.deriv) x
      rw [rescale_deriv_l1_eq (hseq (q + m + 1)) hf.2.2.2.1] at hconv
      exact hconv.trans_eq (by rw [Finset.prod_range_succ, mul_assoc]; congr 2; ring)
  intro k hk x; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction r generalizing x with
  | zero => simpa using hbase n x
  | succ r ih =>
    have hcu := phiSeq_hasCompactSupport hf hseq hsum hle (q + n + r)
    have hu := phiSeq_contDiff hf hseq hsum hle (q + n + r)
    obtain ⟨_, hiv⟩ := hf.rescale_compact_int (hseq (q + n + r + 1))
      ((hsum.le_tsum (q + n + r + 1) fun j _ ↦ (hseq j).le).trans hle)
    change |iteratedDeriv n (phiSeq f seq (q + n + r) ⋆ rescale (seq (q + n + r + 1)) f) x| ≤ _
    rw [iteratedDeriv_convolution_left hcu hu hiv n]
    exact norm_convolution_le_of_nonneg_integral_one
      (contDiff_iteratedDeriv_real hu n).continuous ih hiv
      (rescale_nonneg (hseq (q + n + r + 1)) hf.1)
      (rescale_integral (hseq (q + n + r + 1)) hf.2.2.2.2) x

private lemma tendstoUniformly_of_summable_step {F : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (k₀ : ℕ)
    (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : Summable u)
    (hstep : ∀ k, k₀ ≤ k → ∀ x, |F (k + 1) x - F k x| ≤ u k) :
    TendstoUniformly F (fun x ↦ limUnder atTop (fun k ↦ F k x)) atTop ∧
      ∀ x, Tendsto (fun k ↦ F k x) atTop (𝓝 (limUnder atTop (fun k ↦ F k x))) := by
  have hpt : ∀ x, Tendsto (fun k ↦ F k x) atTop (𝓝 (limUnder atTop (fun k ↦ F k x))) := by
    intro x
    have hcs : CauchySeq (fun k ↦ F (k + k₀) x) := cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ by
        simpa only [Real.dist_eq, abs_sub_comm, Nat.succ_add] using hstep (k + k₀) (by omega) x)
        ((summable_nat_add_iff k₀).mpr hu_sum))
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_iff.mpr fun ε hε ↦ ?_))
    obtain ⟨N, hN⟩ := cauchySeq_iff.mp hcs ε hε
    exact ⟨N + k₀, fun m hm n hn ↦ by
      simpa only [Nat.sub_add_cancel (show k₀ ≤ m by omega),
        Nat.sub_add_cancel (show k₀ ≤ n by omega)] using
        hN (m - k₀) (by omega) (n - k₀) (by omega)⟩
  refine ⟨Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_, hpt⟩
  obtain ⟨N₀, hN₀⟩ := (hu_sum.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds
    (show ∑' i, u i - ε / 2 < ∑' i, u i by linarith))).exists
  refine Filter.eventually_atTop.mpr ⟨max N₀ k₀, fun j hj x ↦ ?_⟩
  have hdiff : ∀ m ≥ j, |F m x - F j x| ≤ ∑' i, u i - ∑ i ∈ Finset.range j, u i := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have htri : |F (j + d) x - F j x| ≤ ∑ i ∈ Finset.range d, u (j + i) := by
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 : |F (j + (d + 1)) x - F j x| ≤
            |F (j + d + 1) x - F (j + d) x| + |F (j + d) x - F j x| := by
          simpa only [add_assoc] using abs_sub_le (F (j + d + 1) x) (F (j + d) x) (F j x)
        rw [Finset.sum_range_succ]; linarith [hstep (j + d) (by omega) x, ih (by omega)]
    have hs_j : Summable (fun i ↦ u (j + i)) :=
      by simpa only [add_comm j] using (summable_nat_add_iff j).mpr hu_sum
    have hsum_d := hs_j.sum_le_tsum (Finset.range d) fun _ _ ↦ hu_nn _
    have hsplit : ∑ i ∈ Finset.range j, u i + ∑' i, u (j + i) = ∑' i, u i :=
      by simpa only [add_comm j] using hu_sum.sum_add_tsum_nat_add j
    linarith
  have hlim : dist (limUnder atTop (fun k ↦ F k x)) (F j x) ≤
      ∑' i, u i - ∑ i ∈ Finset.range j, u i := le_of_tendsto
    ((hpt x).dist tendsto_const_nhds) (Filter.eventually_atTop.mpr
      ⟨j, fun m hm ↦ by simpa only [Real.dist_eq] using hdiff m hm⟩)
  have hmono : ∑ i ∈ Finset.range N₀, u i ≤ ∑ i ∈ Finset.range j, u i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ((le_max_left N₀ k₀).trans hj))
      fun _ _ _ ↦ hu_nn _
  linarith

private lemma rpow_add_le_two_rpow_of_one_le' {σ : ℝ} (hσ : 1 ≤ σ) (a b : ℕ) :
    ((a + b : ℕ) : ℝ) ^ σ ≤ (2 : ℝ) ^ (σ - 1) * ((a : ℝ) ^ σ + (b : ℝ) ^ σ) := by
  have hc := (convexOn_rpow hσ).2 (by positivity : (0 : ℝ) ≤ a) (by positivity : (0 : ℝ) ≤ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (2 : ℝ)⁻¹ * ((a + b : ℕ) : ℝ) by push_cast; ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two] at hc
  have hmul := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg zero_le_two σ)
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  have hr : (2 : ℝ) ^ σ * ((1 / 2 : ℝ) * (a : ℝ) ^ σ + (1 / 2 : ℝ) * (b : ℝ) ^ σ) =
      (2 : ℝ) ^ (σ - 1) * ((a : ℝ) ^ σ + (b : ℝ) ^ σ) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  linarith

private lemma extendedGevreyM_shift_le' {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p s : ℕ, extendedGevreyM τ σ (p + s) ≤
      (B ^ s) ^ (((p + s : ℕ) : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  obtain ⟨B₀, _, hB₀⟩ := extendedGevreyM_moderate_growth_prime hτ hσ
  refine ⟨max B₀ 1, le_max_right _ _, fun p s ↦ ?_⟩
  induction s with
  | zero => simp
  | succ s ih =>
    have hB1 : 1 ≤ max B₀ 1 := le_max_right _ _
    have hexp : (((p + s : ℕ) : ℝ) ^ σ) ≤ (((p + (s + 1) : ℕ) : ℝ) ^ σ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (p + s)) (by linarith)
    have hstep := (by simpa only [add_assoc] using hB₀ (p + s) :
      extendedGevreyM τ σ (p + (s + 1)) ≤
        B₀ ^ (((p + s : ℕ) : ℝ) ^ σ) * extendedGevreyM τ σ (p + s)).trans
      (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) (le_max_left _ _)
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hB1 hexp))
        (extendedGevreyM_pos _ _ _).le)
    have ih' := ih.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (n := s) hB1) hexp)
      (extendedGevreyM_pos τ σ p).le)
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih' (by positivity)).trans_eq
      (by rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), pow_succ']))

private lemma nat_le_rpow_self {σ : ℝ} (hσ : 1 ≤ σ) : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ σ
  | 0 => by simp [Real.zero_rpow (zero_lt_one.trans_le hσ).ne']
  | n + 1 => by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.succ_pos) hσ

private lemma aSeq_prod_bound {σ : ℝ} (hσ : 1 < σ) {m : ℕ} (hm : 1 ≤ m) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    ∃ C₀ H₀ : ℝ, 0 < C₀ ∧ 1 ≤ H₀ ∧ ∀ n : ℕ,
      ∏ j ∈ Finset.range n, (c₀ / aSeq hσ (cutoffThreshold hσ m + j + 1)) ≤
        C₀ * H₀ ^ ((n : ℝ) ^ σ) * extendedGevreyM (1 / (m : ℝ)) σ n := by
  have hτm : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  let N : ℕ := cutoffThreshold hσ m
  let s : ℕ := N + 1
  obtain ⟨B, hB1, hshift⟩ := extendedGevreyM_shift_le' hτm hσ.le
  let C₁ : ℝ := max c₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  let E : ℝ := (2 : ℝ) ^ (1 / (m : ℝ)) * B ^ s
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow one_le_two hτm.le) (one_le_pow₀ hB1)
  let C₀ : ℝ := E ^ ((2 : ℝ) ^ (σ - 1) * (s : ℝ) ^ σ)
  let H₀ : ℝ := C₁ * E ^ ((2 : ℝ) ^ (σ - 1))
  refine ⟨C₀, H₀, by positivity,
    one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_rpow hE1 (by positivity)), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.prod_empty, CharP.cast_eq_zero,
      Real.zero_rpow (zero_lt_one.trans hσ).ne', Real.rpow_zero, extendedGevreyM_zero, mul_one]
    exact Real.one_le_rpow hE1 (by positivity)
  · let A : ℝ := (2 * ((n + s : ℕ) : ℝ)) ^ (1 / (m : ℝ) * ((N + n : ℕ) : ℝ) ^ (σ - 1))
    have hterm : ∀ j ∈ Finset.range n, c₀ / aSeq hσ (N + j + 1) ≤ C₁ * A := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      set p : ℕ := N + j + 1
      have hdiv := div_le_div₀ (hc₀.trans (le_max_left c₀ 1)) (le_max_left c₀ 1)
        (aParam_pos _ _ _) (aParam_le_aSeq hσ hm (by omega : N ≤ p))
      have hp_le : 2 * ((p : ℝ) + 1) ≤ 2 * ((n + s : ℕ) : ℝ) := by norm_cast; omega
      have hrpow : (2 * ((p : ℝ) + 1)) ^ ((1 / (m : ℝ)) * (p : ℝ) ^ (σ - 1)) ≤ A :=
        (Real.rpow_le_rpow (by positivity) hp_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast (by omega : p ≤ N + n))
              (sub_pos.mpr hσ).le) hτm.le))
      refine hdiv.trans ((by simp [aParam, div_eq_mul_inv] : C₁ / aParam σ m p =
        C₁ * (2 * ((p : ℝ) + 1)) ^ ((1 / (m : ℝ)) * (p : ℝ) ^ (σ - 1))) ▸
        mul_le_mul_of_nonneg_left hrpow (by positivity))
    have hexp : 1 / (m : ℝ) * ((N + n : ℕ) : ℝ) ^ (σ - 1) * n ≤
        1 / (m : ℝ) * ((n + s : ℕ) : ℝ) ^ σ := by
      have hns_pos : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by positivity
      have h1 : ((N + n : ℕ) : ℝ) ^ (σ - 1) * (n : ℝ) ≤ ((N + n : ℕ) : ℝ) ^ σ :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left n N :
          (n : ℝ) ≤ ((N + n : ℕ) : ℝ)) (by positivity)).trans_eq
          (by rw [← Real.rpow_add_one hns_pos.ne', sub_add_cancel])
      have h2 := h1.trans (Real.rpow_le_rpow hns_pos.le (by exact_mod_cast
        (by omega : N + n ≤ n + s) : ((N + n : ℕ) : ℝ) ≤ ((n + s : ℕ) : ℝ))
        (zero_lt_one.trans hσ).le)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 hτm.le
    have hprod_le : ∏ j ∈ Finset.range n, (c₀ / aSeq hσ (N + j + 1)) ≤
        C₁ ^ n * (((2 : ℝ) ^ (1 / (m : ℝ))) ^ (((n + s : ℕ) : ℝ) ^ σ) *
          extendedGevreyM (1 / (m : ℝ)) σ (n + s)) := by
      have hAn : A ^ n ≤ (2 * ((n + s : ℕ) : ℝ)) ^ (1 / (m : ℝ) * ((n + s : ℕ) : ℝ) ^ σ) := by
        rw [← Real.rpow_natCast A n, ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hexp
      rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _), Real.rpow_mul zero_le_two,
        ← extendedGevreyM_of_ne_zero (1 / (m : ℝ)) σ (Nat.add_pos_left hn s).ne'] at hAn
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hc₀ (aSeq_pos hσ _).le) hterm).trans
        ((by rw [Finset.prod_const, Finset.card_range, mul_pow] :
          ∏ _j ∈ Finset.range n, (C₁ * A) = C₁ ^ n * A ^ n) ▸
          mul_le_mul_of_nonneg_left hAn (by positivity))
    have hE_ns : E ^ (((n + s : ℕ) : ℝ) ^ σ) ≤ C₀ * (E ^ ((2 : ℝ) ^ (σ - 1))) ^ ((n : ℝ) ^ σ) :=
      (Real.rpow_le_rpow_of_exponent_le hE1 (rpow_add_le_two_rpow_of_one_le' hσ.le n s)).trans_eq
        (by rw [mul_add, Real.rpow_add (zero_lt_one.trans_le hE1),
          Real.rpow_mul (zero_lt_one.trans_le hE1).le, mul_comm])
    have hC₁_pow : C₁ ^ n ≤ C₁ ^ ((n : ℝ) ^ σ) := (Real.rpow_natCast C₁ n).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hC₁ (nat_le_rpow_self hσ.le n))
    have hH₀_pow : C₁ ^ ((n : ℝ) ^ σ) * (E ^ ((2 : ℝ) ^ (σ - 1))) ^ ((n : ℝ) ^ σ) =
        H₀ ^ ((n : ℝ) ^ σ) :=
      (Real.mul_rpow (zero_le_one.trans hC₁) (Real.rpow_nonneg (zero_le_one.trans hE1) _)).symm
    have hstep1 : ∏ j ∈ Finset.range n, (c₀ / aSeq hσ (N + j + 1)) ≤
        C₁ ^ n * (E ^ (((n + s : ℕ) : ℝ) ^ σ) * extendedGevreyM (1 / (m : ℝ)) σ n) :=
      hprod_le.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hshift n s)
        (by positivity)) (by positivity)).trans_eq (by
          rw [← mul_assoc (a := ((2 : ℝ) ^ (1 / (m : ℝ))) ^ _),
            ← Real.mul_rpow (by positivity) (by positivity)]))
    have hstep2 : C₁ ^ n * (E ^ (((n + s : ℕ) : ℝ) ^ σ) * extendedGevreyM (1 / (m : ℝ)) σ n) ≤
        C₁ ^ ((n : ℝ) ^ σ) * ((C₀ * (E ^ ((2 : ℝ) ^ (σ - 1))) ^ ((n : ℝ) ^ σ)) *
          extendedGevreyM (1 / (m : ℝ)) σ n) :=
      mul_le_mul hC₁_pow (mul_le_mul_of_nonneg_right hE_ns (extendedGevreyM_pos _ _ _).le)
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hE1) _) (extendedGevreyM_pos _ _ _).le)
        (Real.rpow_nonneg (zero_le_one.trans hC₁) _)
    exact (hstep1.trans hstep2).trans_eq (by rw [← hH₀_pow]; ring)

/-- Infinite-convolution cutoff function
$\phi = \lim_{k \to \infty} f_{a_{N_1}} * \cdots * f_{a_k}$ constructed from a seed $f$ and
parameter $\sigma > 1$ (Lemma 3.1). -/
def cutoffLimit (f : ℝ → ℝ) {σ : ℝ} (hσ : 1 < σ) (x : ℝ) : ℝ :=
  limUnder atTop (fun k ↦ phiSeq f (fun i ↦ aSeq hσ (cutoffThreshold hσ 1 + i)) k x)

private lemma cutoffLimit_contDiff_and_tendsto {f : ℝ → ℝ} (hf : IsSeed f) {σ : ℝ} (hσ : 1 < σ) :
    ContDiff ℝ ∞ (cutoffLimit f hσ) ∧ ∀ n x,
      Tendsto (fun k ↦ iteratedDeriv n
        (phiSeq f (fun i ↦ aSeq hσ (cutoffThreshold hσ 1 + i)) k) x)
        atTop (𝓝 (iteratedDeriv n (cutoffLimit f hσ) x)) := by
  let seq : ℕ → ℝ := fun i ↦ aSeq hσ (cutoffThreshold hσ 1 + i)
  have hseq : ∀ i, 0 < seq i := fun i ↦ aSeq_pos hσ _
  obtain ⟨hsum, hle⟩ := summable_aSeq_and_tsum_le_one hσ
  obtain ⟨F₀, hF₀, hf_bd⟩ := hf.exists_bound
  let c₀ : ℝ := ∫ y, |deriv f y|
  have hc₀ : 0 ≤ c₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hconv_n : ∀ n : ℕ,
      TendstoUniformly (fun k ↦ iteratedDeriv n (phiSeq f seq k))
        (fun x ↦ limUnder atTop (fun k ↦ iteratedDeriv n (phiSeq f seq k) x)) atTop ∧
        ∀ x, Tendsto (fun k ↦ iteratedDeriv n (phiSeq f seq k) x) atTop
          (𝓝 (limUnder atTop (fun k ↦ iteratedDeriv n (phiSeq f seq k) x))) := fun n ↦ by
    let B : ℝ := ((seq 0)⁻¹ * F₀) * ∏ j ∈ Finset.range (n + 1), (c₀ / seq (j + 1))
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (inv_nonneg.mpr (hseq 0).le) hF₀.le)
      (Finset.prod_nonneg fun j _ ↦ div_nonneg hc₀ (hseq _).le)
    refine tendstoUniformly_of_summable_step (n + 1)
      (fun k ↦ mul_nonneg hB (hseq (k + 1)).le)
      (((summable_nat_add_iff 1).mpr hsum).mul_left B) fun k hk x ↦ ?_
    obtain ⟨_, hiv⟩ := hf.rescale_compact_int (hseq (k + 1))
      ((hsum.le_tsum (k + 1) fun j _ ↦ (hseq j).le).trans hle)
    have hderiv_bd : ∀ y, |deriv (iteratedDeriv n (phiSeq f seq k)) y| ≤ B := fun y ↦ by
      rw [← iteratedDeriv_succ]
      simpa only [c₀, zero_add] using phiSeq_iteratedDeriv_le hf hseq hsum hle hF₀ hf_bd 0
        (n + 1) k (by simpa only [zero_add] using hk) y
    change |iteratedDeriv n (phiSeq f seq k ⋆ rescale (seq (k + 1)) f) x -
      iteratedDeriv n (phiSeq f seq k) x| ≤ B * seq (k + 1)
    rw [iteratedDeriv_convolution_left (phiSeq_hasCompactSupport hf hseq hsum hle k)
      (phiSeq_contDiff hf hseq hsum hle k) hiv n]
    exact norm_convolution_sub_le_of_norm_deriv_le
      (contDiff_iteratedDeriv_real (phiSeq_contDiff hf hseq hsum hle k) n) hB (hseq (k + 1))
      hderiv_bd hiv (rescale_nonneg (hseq (k + 1)) hf.1)
      (by simpa only [one_mul] using rescale_support_subset (hseq (k + 1)) hf.2.2.1)
      (rescale_integral (hseq (k + 1)) hf.2.2.2.2) x
  let psi : ℕ → ℝ → ℝ := fun n x ↦ limUnder atTop (fun k ↦ iteratedDeriv n (phiSeq f seq k) x)
  have hpsi_deriv : ∀ n x, HasDerivAt (psi n) (psi (n + 1) x) x := fun n x ↦
    hasDerivAt_of_tendstoUniformly (hconv_n (n + 1)).1 (Eventually.of_forall fun k y ↦ by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_real
        (phiSeq_contDiff hf hseq hsum hle k) n).differentiable (by simp) y).hasDerivAt)
      (hconv_n n).2 x
  have hpsi_eq : ∀ n : ℕ, iteratedDeriv n (cutoffLimit f hσ) = psi n := fun n ↦ by
    induction n with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ n ih => ext x; rw [iteratedDeriv_succ, ih, (hpsi_deriv n x).deriv]
  exact ⟨contDiff_of_differentiable_iteratedDeriv fun n _ ↦
      by rw [hpsi_eq n]; exact fun x ↦ (hpsi_deriv n x).differentiableAt,
    fun n x ↦ by rw [hpsi_eq n]; exact (hconv_n n).2 x⟩

private lemma cutoffLimit_properties {f : ℝ → ℝ} (hf : IsSeed f) {σ : ℝ} (hσ : 1 < σ) :
    (∀ x, 0 ≤ cutoffLimit f hσ x) ∧ (∀ x, cutoffLimit f hσ (-x) = cutoffLimit f hσ x) ∧
      Function.support (cutoffLimit f hσ) ⊆ Set.Icc (-1) 1 ∧
      (∫ x : ℝ, cutoffLimit f hσ x = 1) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D (cutoffLimit f hσ)) := by
  let seq : ℕ → ℝ := fun i ↦ aSeq hσ (cutoffThreshold hσ 1 + i)
  have hseq : ∀ i, 0 < seq i := fun i ↦ aSeq_pos hσ _
  obtain ⟨hsum, hle⟩ := summable_aSeq_and_tsum_le_one hσ
  obtain ⟨F₀, hF₀, hf_bd⟩ := hf.exists_bound
  let c₀ : ℝ := ∫ y, |deriv f y|
  have hc₀ : 0 ≤ c₀ := integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨hcd, hconv_n⟩ := cutoffLimit_contDiff_and_tendsto hf hσ
  have hconv0 : ∀ x, Tendsto (fun k ↦ phiSeq f seq k x) atTop (𝓝 (cutoffLimit f hσ x)) :=
    fun x ↦ by simpa only [iteratedDeriv_zero] using hconv_n 0 x
  have hsupp : Function.support (cutoffLimit f hσ) ⊆ Set.Icc (-1) 1 := fun x hx ↦
    by_contra fun hx_not ↦ hx (tendsto_nhds_unique (by
      simpa only [show ∀ k, phiSeq f seq k x = 0 from fun k ↦ by_contra fun hne ↦
        hx_not (phiSeq_support_subset hf hseq hsum hle k (Function.mem_support.mpr hne))]
        using hconv0 x) tendsto_const_nhds)
  have hint : ∫ x : ℝ, cutoffLimit f hσ x = 1 := by
    let bound : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (seq 0)⁻¹ * F₀)
    have hbound_int : Integrable bound := (integrableOn_const (C := (seq 0)⁻¹ * F₀)
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have htend_int := tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (phiSeq_contDiff hf hseq hsum hle k).continuous.aestronglyMeasurable) hbound_int
      (fun k ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · simpa only [bound, indicator_of_mem hx, Real.norm_eq_abs] using
            phiSeq_abs_le hf hseq hsum hle hF₀ hf_bd k x
        · have h0 : phiSeq f seq k x = 0 := by_contra fun hne ↦
            hx (phiSeq_support_subset hf hseq hsum hle k (Function.mem_support.mpr hne))
          simp [bound, indicator_of_notMem hx, h0]) (Eventually.of_forall hconv0)
    exact tendsto_nhds_unique (by simpa only [phiSeq_integral hf hseq hsum hle] using htend_int)
      tendsto_const_nhds
  refine ⟨fun x ↦ ge_of_tendsto (hconv0 x)
      (Eventually.of_forall fun k ↦ phiSeq_nonneg hf hseq k x),
    fun x ↦ tendsto_nhds_unique (by simpa only [phiSeq_even hf] using hconv0 (-x)) (hconv0 x),
    hsupp, hint, compactExtendedGevreyBeurlingInter_fun1D_iff.mpr
      ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp, hcd, ?_⟩⟩
  intro τ hτ K _ h hh
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hτ
  let m : ℕ := m₀ + 1
  have hm : 1 ≤ m := Nat.succ_pos m₀
  have hm_lt : 1 / (m : ℝ) < τ := by simpa [m, Nat.cast_add, Nat.cast_one] using hm₀
  obtain ⟨C₀, H₀, hC₀, hH₀, ha_bd⟩ := aSeq_prod_bound hσ hm c₀ hc₀
  obtain ⟨K₁, hK₁, hM_bd⟩ := exists_const_mul_extendedGevreyM_le hm_lt (zero_lt_one.trans hσ)
    (div_nonneg (zero_le_one.trans hH₀) hh.le)
  let q : ℕ := cutoffThreshold hσ m - cutoffThreshold hσ 1
  have h1m : cutoffThreshold hσ 1 ≤ cutoffThreshold hσ m :=
    (cutoffThreshold_strictMono hσ).monotone hm
  have hs0 : 0 < (seq 0)⁻¹ := inv_pos.mpr (hseq 0)
  refine ⟨((seq 0)⁻¹ * F₀) * C₀ * K₁, by positivity, fun n x _ ↦ ?_⟩
  have hlim_le : |iteratedDeriv n (cutoffLimit f hσ) x| ≤
      ((seq 0)⁻¹ * F₀) * (C₀ * H₀ ^ ((n : ℝ) ^ σ) * extendedGevreyM (1 / (m : ℝ)) σ n) := by
    refine le_of_tendsto (hconv_n n x).abs (eventually_atTop.mpr ⟨q + n, fun k hk ↦ ?_⟩)
    have h1 := phiSeq_iteratedDeriv_le hf hseq hsum hle hF₀ hf_bd q n k hk x
    have hprod_eq : ∏ j ∈ Finset.range n, (c₀ / seq (q + j + 1)) =
        ∏ j ∈ Finset.range n, (c₀ / aSeq hσ (cutoffThreshold hσ m + j + 1)) :=
      Finset.prod_congr rfl fun j _ ↦ by simp only [seq]; congr 2; omega
    rw [hprod_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (ha_bd n) (mul_nonneg hs0.le hF₀.le))
  have hH₀_split : H₀ ^ ((n : ℝ) ^ σ) = h ^ ((n : ℝ) ^ σ) * (H₀ / h) ^ ((n : ℝ) ^ σ) := by
    rw [← Real.mul_rpow hh.le (div_nonneg (zero_le_one.trans hH₀) hh.le),
      mul_div_cancel₀ _ hh.ne']
  have hlim_le2 : |iteratedDeriv n (cutoffLimit f hσ) x| ≤ ((seq 0)⁻¹ * F₀) * C₀ *
      h ^ ((n : ℝ) ^ σ) * ((H₀ / h) ^ ((n : ℝ) ^ σ) * extendedGevreyM (1 / (m : ℝ)) σ n) :=
    hlim_le.trans_eq (by rw [hH₀_split]; ring)
  rw [Real.norm_eq_abs]
  exact (hlim_le2.trans (mul_le_mul_of_nonneg_left (hM_bd n) (by positivity))).trans_eq (by ring)

private lemma compactExtendedGevreyBeurlingInter_rescale {σ a : ℝ} (hσ : 1 ≤ σ) (ha : a ≠ 0)
    {φ : ℝ → ℝ} (hφ : CompactExtendedGevreyBeurlingInter σ (fun1D φ)) :
    CompactExtendedGevreyBeurlingInter σ (fun1D (rescale a φ)) := by
  have hfun : fun1D (rescale a φ) = a⁻¹ • (fun x : Fin 1 → ℝ ↦ fun1D φ (a⁻¹ • x)) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, fun1D_apply, rescale, div_eq_inv_mul]
  rw [hfun]; exact (hφ.comp_smul hσ (inv_ne_zero ha)).smul a⁻¹

/-- Lemma 3.1 (`NasaCutoff`): for every $\sigma > 1$ and $a > 0$, there exists a cutoff function
$\phi_a \in \mathcal{D}_{(\sigma)}(\mathbb{R}) =
\bigcap_{\tau > 0} \mathcal{D}_{(\tau,\sigma)}(\mathbb{R})$ with $\phi_a \ge 0$, evenness,
$\mathrm{supp}\,\phi_a \subseteq [-a, a]$, and $\int \phi_a = 1$. -/
theorem exists_compactExtendedGevreyInter_cutoff {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
      Function.support φ ⊆ Set.Icc (-a) a ∧ (∫ x : ℝ, φ x = 1) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D φ) := by
  obtain ⟨hnn, heven, hsupp, hint, hmeg⟩ := cutoffLimit_properties isSeed_gevreySeed hσ
  refine ⟨rescale a (cutoffLimit gevreySeed hσ), fun x ↦ rescale_nonneg ha hnn x,
    fun x ↦ rescale_even heven x, ?_, rescale_integral ha hint,
    compactExtendedGevreyBeurlingInter_rescale hσ.le ha.ne' hmeg⟩
  simpa only [one_mul] using rescale_support_subset ha hsupp

/-- Lemma 3.1 (`NasaCutoff`, Roumieu intersection form): for every $\sigma > 1$ and $a > 0$, there
exists $\phi_a \in \mathcal{D}_{\{\sigma\}}(\mathbb{R})$ with $\phi_a \ge 0$, evenness,
$\mathrm{supp}\,\phi_a \subseteq [-a, a]$, and $\int \phi_a = 1$. -/
theorem exists_compactExtendedGevreyRoumieuInter_cutoff {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
      Function.support φ ⊆ Set.Icc (-a) a ∧ (∫ x : ℝ, φ x = 1) ∧
      CompactExtendedGevreyRoumieuInter σ (fun1D φ) :=
  let ⟨φ, h1, h2, h3, h4, h5⟩ := exists_compactExtendedGevreyInter_cutoff hσ ha
  ⟨φ, h1, h2, h3, h4, h5.toRoumieuInter⟩

/-- If $\varphi \in \mathcal{D}_{(\sigma)}(\mathbb{R})$ ($\sigma \ge 1$), then its cumulative
integral $x \mapsto \int_{-\infty}^x \varphi(t)\,\mathrm{d}t$ belongs to
$\mathcal{E}_{(\sigma)}(\mathbb{R})$. -/
theorem integral_Iic_extendedGevreyBeurlingInter {σ : ℝ} (hσ : 1 ≤ σ) {φ : ℝ → ℝ}
    (hφ : CompactExtendedGevreyBeurlingInter σ (fun1D φ)) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun x ↦ ∫ t in Set.Iic x, φ t)) := by
  obtain ⟨hcs, hcd, hbd⟩ := compactExtendedGevreyBeurlingInter_fun1D_iff.mp hφ
  have hcont : Continuous φ := hcd.continuous
  have hint : Integrable φ := hcont.integrable_of_hasCompactSupport hcs
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let a₀ : ℝ := -(max R 1) - 1
  have hzero_le : ∀ t ≤ a₀, φ t = 0 := fun t ht ↦ by_contra fun hne ↦ by
    have hm := Metric.mem_closedBall.mp (hR (subset_tsupport φ hne))
    rw [Real.dist_eq] at hm; linarith [neg_le_of_abs_le hm, le_max_left R 1]
  have hF_eq : ∀ x : ℝ, (∫ t in Set.Iic x, φ t) = ∫ t in a₀..x, φ t := fun x ↦ by
    by_cases hax : a₀ ≤ x
    · rw [intervalIntegral.integral_of_le hax, ← Set.Iic_union_Ioc_eq_Iic hax,
        MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic a₀) hzero_le, zero_add]
    · push Not at hax
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hax.le,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic x)
          (fun t ht ↦ hzero_le t (ht.trans hax.le)),
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioc x a₀)
          (fun t ht ↦ hzero_le t ht.2), neg_zero]
  have hhasDeriv : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in Set.Iic y, φ t) (φ x) x := fun x ↦ by
    rw [show (fun y ↦ ∫ t in Set.Iic y, φ t) = (fun y ↦ ∫ t in a₀..y, φ t) from funext hF_eq]
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a₀ x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  have hderiv : deriv (fun y ↦ ∫ t in Set.Iic y, φ t) = φ :=
    funext fun x ↦ (hhasDeriv x).deriv
  refine extendedGevreyBeurlingInter_fun1D_iff.mpr
    ⟨contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hhasDeriv x).differentiableAt, hderiv.symm ▸ hcd⟩,
      fun τ hτ K hK h hh ↦ ?_⟩
  obtain ⟨Cφ, hCφ, hφ_bd⟩ := hbd (τ / 2) (half_pos hτ) K hK 1 zero_lt_one
  obtain ⟨A, hA, hM_bd⟩ := exists_const_mul_extendedGevreyM_le (half_lt_self hτ)
    (zero_lt_one.trans_le hσ) (inv_nonneg.mpr hh.le)
  let I : ℝ := ∫ t, |φ t|
  refine ⟨max (Cφ * A) (max I 1), by positivity, fun p x hx ↦ ?_⟩
  rw [Real.norm_eq_abs]
  cases p with
  | zero =>
    simp only [iteratedDeriv_zero, CharP.cast_eq_zero,
      Real.zero_rpow (zero_lt_one.trans_le hσ).ne', Real.rpow_zero, extendedGevreyM_zero, mul_one]
    have h1 : |∫ t in Set.Iic x, φ t| ≤ ∫ t in Set.Iic x, |φ t| := Real.norm_eq_abs _ ▸
      MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Iic x)) φ
    exact (h1.trans (MeasureTheory.setIntegral_le_integral hint.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _))).trans
      ((le_max_left I 1).trans (le_max_right _ _))
  | succ q =>
    rw [iteratedDeriv_succ', hderiv]
    have hq_le : |iteratedDeriv q φ x| ≤ Cφ * extendedGevreyM (τ / 2) σ q := by
      simpa only [Real.norm_eq_abs, Real.one_rpow, mul_one] using hφ_bd q x hx
    have hM_mono : extendedGevreyM (τ / 2) σ q ≤ extendedGevreyM (τ / 2) σ (q + 1) := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp [extendedGevreyM_one]
      · rw [extendedGevreyM_of_ne_zero _ _ hqp.ne', extendedGevreyM_of_ne_zero _ _ (by omega)]
        exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hqp) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ q) (by linarith))
          (half_pos hτ).le)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.le_succ q) (by positivity))
    have hsplit : (1 : ℝ) = h ^ (((q + 1 : ℕ) : ℝ) ^ σ) * (h⁻¹) ^ (((q + 1 : ℕ) : ℝ) ^ σ) := by
      rw [← Real.mul_rpow hh.le (inv_nonneg.mpr hh.le), mul_inv_cancel₀ hh.ne', Real.one_rpow]
    have h1 : |iteratedDeriv q φ x| ≤ Cφ * h ^ (((q + 1 : ℕ) : ℝ) ^ σ) *
        ((h⁻¹) ^ (((q + 1 : ℕ) : ℝ) ^ σ) * extendedGevreyM (τ / 2) σ (q + 1)) := by
      have h2 := hq_le.trans (mul_le_mul_of_nonneg_left hM_mono hCφ.le)
      calc |iteratedDeriv q φ x|
        _ ≤ Cφ * (1 * extendedGevreyM (τ / 2) σ (q + 1)) := by linarith
        _ = _ := by rw [hsplit]; ring
    exact ((h1.trans (mul_le_mul_of_nonneg_left (hM_bd (q + 1)) (by positivity))).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left (Cφ * A) (max I 1)) (Real.rpow_nonneg hh.le _))
        (extendedGevreyM_pos τ σ (q + 1)).le)

end Lemma31

/-! ### 3. Sharpness of Lemma 3.1 (Remark 3.2) -/

section Remark32

/-- Remark 3.2 (a), general convolution stability: convolving a compactly supported function in
$\mathcal{G}_t(\mathbb{R})$ with an integrable function stays in $\mathcal{G}_t(\mathbb{R})$. -/
theorem convolution_gevrey_mem_gevrey {t : ℝ} {f g : ℝ → ℝ}
    (hcf : HasCompactSupport f) (hf : GevreyClass t (fun1D f)) (hg : Integrable g) :
    GevreyClass t (fun1D (f ⋆ g)) := by
  obtain ⟨hf_cd, hf_bd⟩ := gevreyClass_fun1D_iff.mp hf
  obtain ⟨C, hC, h, hh, hbd⟩ := hf_bd (tsupport f) hcf.isCompact
  have hglob : ∀ (p : ℕ) (y : ℝ),
      |iteratedDeriv p f y| ≤ C * h ^ p * ((p.factorial : ℝ) ^ t) := fun p y ↦ by
    by_cases hy : y ∈ tsupport f
    · simpa only [Real.norm_eq_abs] using hbd p y hy
    · have h0 : iteratedDeriv p f y = 0 := by_contra fun hne ↦
        hy (tsupport_iteratedDeriv_subset_real p (subset_tsupport _ hne))
      rw [h0, abs_zero]; positivity
  refine gevreyClass_fun1D_iff.mpr
    ⟨hcf.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf_cd hg.locallyIntegrable,
      fun _ _ ↦ ⟨C * ((∫ y, |g y|) + 1), by positivity, h, hh, fun p x _ ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, iteratedDeriv_convolution_left hcf hf_cd hg p]
  refine ((norm_convolution_le (contDiff_iteratedDeriv_real hf_cd p).continuous (hglob p)
    hg x).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity))).trans_eq (by ring)

private lemma iteratedDeriv_rescale {b : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (rescale b f) x = b⁻¹ * (b⁻¹) ^ n * iteratedDeriv n f (x / b) := by
  have h1 : rescale b f = fun y ↦ b⁻¹ * f (b⁻¹ * y) :=
    funext fun y ↦ by simp [rescale, div_eq_inv_mul]
  rw [h1, iteratedDeriv_const_mul_field (f := fun y ↦ f (b⁻¹ * y)),
    iteratedDeriv_comp_const_mul (hf.of_le (WithTop.coe_le_coe.mpr le_top)) b⁻¹]
  simp only [div_eq_inv_mul, mul_assoc]

/-- Remark 3.2 (a), Gevrey-seed instantiation: applying Lemma 3.1 to the Gevrey-$2$ seed
`gevreySeed` yields a cutoff function still belonging to $\mathcal{G}_2(\mathbb{R})$. -/
theorem cutoff_from_gevreySeed_mem_gevrey {σ : ℝ} (hσ : 1 < σ) :
    GevreyClass 2 (fun1D (cutoffLimit gevreySeed hσ)) := by
  let seq : ℕ → ℝ := fun i ↦ aSeq hσ (cutoffThreshold hσ 1 + i)
  let seq' : ℕ → ℝ := fun i ↦ seq (i + 1)
  have hseq : ∀ i, 0 < seq i := fun i ↦ aSeq_pos hσ _
  have hseq' : ∀ i, 0 < seq' i := fun i ↦ hseq (i + 1)
  obtain ⟨hsum, hle⟩ := summable_aSeq_and_tsum_le_one hσ
  have hsum' : Summable seq' := (summable_nat_add_iff 1).mpr hsum
  have hle' : ∑' i, seq' i ≤ 1 := by
    have hs := hsum.sum_add_tsum_nat_add 1; simp only [Finset.sum_range_one] at hs
    change seq 0 + ∑' i, seq' i = ∑' i, seq i at hs; linarith [hseq 0]
  have h0_le : seq 0 ≤ 1 := (hsum.le_tsum 0 fun _ _ ↦ (hseq _).le).trans hle
  obtain ⟨hcr0, _⟩ := isSeed_gevreySeed.rescale_compact_int (hseq 0) h0_le
  have hphi_split : ∀ k : ℕ, phiSeq gevreySeed seq (k + 1) =
      rescale (seq 0) gevreySeed ⋆ phiSeq gevreySeed seq' k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : seq' (k + 1) ≤ 1 := (hsum'.le_tsum (k + 1) fun _ _ ↦ (hseq' _).le).trans hle'
      obtain ⟨hcr', _⟩ := isSeed_gevreySeed.rescale_compact_int (hseq' (k + 1)) hk1
      change phiSeq gevreySeed seq (k + 1) ⋆ rescale (seq' (k + 1)) gevreySeed =
        rescale (seq 0) gevreySeed ⋆
          (phiSeq gevreySeed seq' k ⋆ rescale (seq' (k + 1)) gevreySeed)
      rw [ih]
      exact convolution_assoc_compact hcr0 (rescale_contDiff isSeed_gevreySeed.2.2.2.1).continuous
        (phiSeq_hasCompactSupport isSeed_gevreySeed hseq' hsum' hle' k)
        (phiSeq_contDiff isSeed_gevreySeed hseq' hsum' hle' k).continuous
        hcr' (rescale_contDiff isSeed_gevreySeed.2.2.2.1).continuous
  obtain ⟨hcd_seed, hbd_seed⟩ := gevreyClass_fun1D_iff.mp gevreyClass_two_gevreySeed
  obtain ⟨C, hC, h, hh, hseed_bd⟩ := hbd_seed (Set.Icc (-1) 1) isCompact_Icc
  have hglob : ∀ (p : ℕ) (y : ℝ),
      |iteratedDeriv p gevreySeed y| ≤ C * h ^ p * ((p.factorial : ℝ) ^ (2 : ℝ)) := fun p y ↦ by
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · simpa only [Real.norm_eq_abs] using hseed_bd p y hy
    · have h0 : iteratedDeriv p gevreySeed y = 0 := by_contra fun hne ↦
        hy (closure_minimal isSeed_gevreySeed.2.2.1 isClosed_Icc
          (tsupport_iteratedDeriv_subset_real p (subset_tsupport _ hne)))
      rw [h0, abs_zero]; positivity
  have hs0 : 0 < (seq 0)⁻¹ := inv_pos.mpr (hseq 0)
  have hr_bd : ∀ (p : ℕ) (y : ℝ), |iteratedDeriv p (rescale (seq 0) gevreySeed) y| ≤
      ((seq 0)⁻¹ * C) * ((seq 0)⁻¹ * h) ^ p * ((p.factorial : ℝ) ^ (2 : ℝ)) := fun p y ↦ by
    rw [iteratedDeriv_rescale gevreySeed hcd_seed p y, abs_mul, abs_mul,
      abs_of_pos hs0, abs_pow, abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left (hglob p _) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  obtain ⟨hcd, hconv⟩ := cutoffLimit_contDiff_and_tendsto isSeed_gevreySeed hσ
  refine gevreyClass_fun1D_iff.mpr ⟨hcd, fun _ _ ↦
    ⟨(seq 0)⁻¹ * C, by positivity, (seq 0)⁻¹ * h, by positivity, fun p x _ ↦ ?_⟩⟩
  have hlim_le : ∀ k : ℕ, |iteratedDeriv p (phiSeq gevreySeed seq (k + 1)) x| ≤
      ((seq 0)⁻¹ * C) * ((seq 0)⁻¹ * h) ^ p * ((p.factorial : ℝ) ^ (2 : ℝ)) := fun k ↦ by
    have hvk_cd := phiSeq_contDiff isSeed_gevreySeed hseq' hsum' hle' k
    have hvk_int := hvk_cd.continuous.integrable_of_hasCompactSupport (μ := volume)
      (phiSeq_hasCompactSupport isSeed_gevreySeed hseq' hsum' hle' k)
    rw [hphi_split k,
      iteratedDeriv_convolution_left hcr0 (rescale_contDiff hcd_seed) hvk_int p]
    exact norm_convolution_le_of_nonneg_integral_one
      (contDiff_iteratedDeriv_real (rescale_contDiff hcd_seed) p).continuous (hr_bd p) hvk_int
      (phiSeq_nonneg isSeed_gevreySeed hseq' k)
      (phiSeq_integral isSeed_gevreySeed hseq' hsum' hle' k) x
  simpa only [Real.norm_eq_abs] using le_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).mpr (hconv p x)).abs (Eventually.of_forall hlim_le)

private lemma exists_flatTop_cutoff {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ η : ℝ → ℝ, (∀ x, 0 ≤ η x) ∧ (∀ x, η (-x) = η x) ∧
      Function.support η ⊆ Set.Icc (-a) a ∧ (∀ x ∈ Set.Icc (-a / 2) (a / 2), η x = 1) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D η) := by
  obtain ⟨φ₁, hφ₁_nn, hφ₁_even, hφ₁_supp, hφ₁_int, hφ₁_eg⟩ :=
    exists_compactExtendedGevreyInter_cutoff hσ (by positivity : 0 < a / 4)
  have hφ₁_int' : Integrable φ₁ := ((contDiff_fun1D_iff φ₁).mp
    hφ₁_eg.contDiff).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ₁_supp)
  let F : ℝ → ℝ := fun x ↦ ∫ t in Set.Iic x, φ₁ t
  let η : ℝ → ℝ := fun x ↦ F (x + 3 * a / 4) - F (x - 3 * a / 4)
  have hη_eq : ∀ x, η x = ∫ t in (x - 3 * a / 4)..(x + 3 * a / 4), φ₁ t := fun x ↦
    intervalIntegral.integral_Iic_sub_Iic hφ₁_int'.integrableOn hφ₁_int'.integrableOn
  have hsupp : Function.support η ⊆ Set.Icc (-a) a := fun x hx ↦ by_contra fun hx_not ↦ hx <| by
    rw [hη_eq x, intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by_contra fun hne ↦ ?_
    have hmem : -(a / 4) ≤ t ∧ t ≤ a / 4 := by
      simpa [neg_div] using hφ₁_supp (Function.mem_support.mpr hne)
    rw [Set.mem_Icc] at hx_not; rw [Set.mem_Ioc] at ht; exact hx_not ⟨by linarith, by linarith⟩
  have hF := integral_Iic_extendedGevreyBeurlingInter hσ.le hφ₁_eg
  have hfun : fun1D η = (fun x : Fin 1 → ℝ ↦ fun1D F (x + fun _ ↦ 3 * a / 4)) -
      (fun x : Fin 1 → ℝ ↦ fun1D F (x - fun _ ↦ 3 * a / 4)) := by ext x; simp [η, fun1D_apply]
  refine ⟨η, fun x ↦ hη_eq x ▸ intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hφ₁_nn t,
    fun x ↦ by
      rw [hη_eq (-x), hη_eq x, show -x - 3 * a / 4 = -(x + 3 * a / 4) by ring,
        show -x + 3 * a / 4 = -(x - 3 * a / 4) by ring, ← intervalIntegral.integral_comp_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ hφ₁_even t,
    hsupp, fun x hx ↦ ?_,
    ⟨(hasCompactSupport_fun1D_iff η).mpr
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp),
      hfun ▸ (hF.comp_add_right _).sub (hF.comp_sub_right _)⟩⟩
  rw [hη_eq x, intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦
      by_contra fun hne ↦ by
        have hmem : -(a / 4) ≤ t ∧ t ≤ a / 4 := by
          simpa [neg_div] using hφ₁_supp (Function.mem_support.mpr hne)
        exact ht ⟨by linarith [hx.2, hmem.1], by linarith [hx.1, hmem.2]⟩), hφ₁_int]

private lemma nonGevreySeries_props {σ : ℝ} (hσ : 1 < σ) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g (-x) = g x) ∧ 0 < g 0 ∧
      ExtendedGevreyBeurlingInter σ (fun1D g) ∧
      ∀ t > (1 : ℝ), ∀ (c C h : ℝ), 0 < c → 0 < C → 0 < h → ∃ n : ℕ,
        C * h ^ (2 * n) * (((2 * n).factorial : ℝ) ^ t) < c * |iteratedDeriv (2 * n) g 0| := by
  let σ₀ : ℝ := (1 + σ) / 2
  have hσ₀_gt1 : 1 < σ₀ := by dsimp [σ₀]; linarith
  let β : ℝ := σ₀ / (σ₀ - 1)
  have hβ1 : 1 < β := (one_lt_div (sub_pos.mpr hσ₀_gt1)).mpr (by linarith)
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hpq : β.HolderConjugate σ₀ :=
    ((Real.holderConjugate_iff_eq_conjExponent hσ₀_gt1).mpr rfl).symm
  let cβ : ℝ := (β / 2 : ℝ) ^ (1 / β)
  have hcβ : 0 < cβ := Real.rpow_pos_of_pos (half_pos hβ0) _
  let C₀ : ℝ := cβ⁻¹ ^ σ₀ / σ₀
  let w : ℕ → ℝ := fun m ↦ Real.exp (-(1 / 2 : ℝ) * (m + 1 : ℝ) ^ β)
  have hw_sum : Summable w := by
    have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-1 / 2 : ℝ)) ^ (m + 1)) := by
      simpa only [pow_succ'] using (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (Real.exp (-1 / 2 : ℝ))
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_) hgeom
    have hpow := (Real.rpow_one (m + 1 : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hβ1.le)
    rw [← Real.rpow_natCast (Real.exp _), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hyoung : ∀ (p m : ℕ), Real.exp (-((m + 1 : ℝ) ^ β)) * (Real.exp (m + 1 : ℝ)) ^ p ≤
      (Real.exp C₀) ^ ((p : ℝ) ^ σ₀) * w m := fun p m ↦ by
    have hy := Real.young_inequality_of_nonneg (a := cβ * (m + 1 : ℝ)) (b := (p : ℝ) / cβ)
      (by positivity) (by positivity) hpq
    have hcββ : cβ ^ β = β / 2 := by dsimp [cβ]; rw [← Real.rpow_mul (half_pos hβ0).le,
      one_div_mul_cancel hβ0.ne', Real.rpow_one]
    rw [show (cβ * (m + 1 : ℝ)) * ((p : ℝ) / cβ) = (p : ℝ) * (m + 1 : ℝ) by field_simp [hcβ.ne'],
      show (cβ * (m + 1 : ℝ)) ^ β / β = (1 / 2 : ℝ) * (m + 1 : ℝ) ^ β by
        rw [Real.mul_rpow hcβ.le (by positivity), hcββ]; field_simp [hβ0.ne'],
      show ((p : ℝ) / cβ) ^ σ₀ / σ₀ = C₀ * (p : ℝ) ^ σ₀ by
        rw [div_eq_mul_inv (p : ℝ) cβ, Real.mul_rpow (Nat.cast_nonneg _) (inv_nonneg.mpr hcβ.le)]
        dsimp [C₀]; ring] at hy
    rw [← Real.rpow_natCast (Real.exp (m + 1 : ℝ)), ← Real.exp_mul, ← Real.exp_add,
      show w m = Real.exp (-(1 / 2 : ℝ) * (m + 1 : ℝ) ^ β) from rfl, ← Real.exp_mul,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let u : ℕ → ℝ → ℝ := fun m x ↦
    Real.exp (-((m + 1 : ℝ) ^ β)) * (1 + Real.cos (Real.exp (m + 1) * x))
  let v : ℕ → ℕ → ℝ := fun k m ↦ 2 * (Real.exp C₀) ^ ((k : ℝ) ^ σ₀) * w m
  have hv_sum : ∀ k : ℕ, Summable (v k) := fun k ↦
    hw_sum.mul_left (2 * (Real.exp C₀) ^ ((k : ℝ) ^ σ₀))
  have hu_cd : ∀ m : ℕ, ContDiff ℝ ∞ (u m) := fun m ↦ contDiff_const.mul
    (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hu_deriv : ∀ (k : ℕ), 0 < k → ∀ (m : ℕ) (x : ℝ), iteratedDeriv k (u m) x =
      Real.exp (-((m + 1 : ℝ) ^ β)) *
        ((Real.exp (m + 1)) ^ k * iteratedDeriv k Real.cos (Real.exp (m + 1) * x)) :=
    fun k hk m x ↦ by
      change iteratedDeriv k (fun y ↦ Real.exp (-((m + 1 : ℝ) ^ β)) *
        (1 + Real.cos (Real.exp (m + 1) * y))) x = _
      rw [iteratedDeriv_const_mul_field (f := fun y ↦ 1 + Real.cos (Real.exp (m + 1) * y)),
        iteratedDeriv_const_add hk (1 : ℝ),
        iteratedDeriv_comp_const_mul (Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top))
          (Real.exp (m + 1))]
  have hu_bd : ∀ (k m : ℕ) (x : ℝ), ‖iteratedFDeriv ℝ k (u m) x‖ ≤ v k m := fun k m x ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, CharP.cast_eq_zero,
        Real.zero_rpow (zero_lt_one.trans hσ₀_gt1).ne', Real.rpow_zero, mul_one, u, v]
      have hcos : |1 + Real.cos (Real.exp (m + 1) * x)| ≤ 2 := (abs_add_le _ _).trans
        (by linarith [Real.abs_cos_le_one (Real.exp (m + 1) * x), (abs_one : |(1 : ℝ)| = 1)])
      have hwm : Real.exp (-((m + 1 : ℝ) ^ β)) ≤ w m := Real.exp_le_exp.mpr (by
        simpa using mul_le_mul_of_nonneg_right (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
          (by positivity : 0 ≤ (m + 1 : ℝ) ^ β))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hwm zero_le_two)
    | succ k' =>
      rw [hu_deriv (k' + 1) (Nat.succ_pos k') m x, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_pow, abs_of_pos (Real.exp_pos _)]
      have h1 := (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (Real.abs_iteratedDeriv_cos_le_one (k' + 1) (Real.exp (m + 1) * x)))
        (Real.exp_pos _).le).trans (hyoung (k' + 1) m)
      exact h1.trans (by dsimp [v]; linarith [mul_pos (Real.rpow_pos_of_pos (Real.exp_pos C₀)
        (((k' + 1 : ℕ) : ℝ) ^ σ₀)) (Real.exp_pos (-(1 / 2 : ℝ) * (m + 1 : ℝ) ^ β))])
  let g : ℝ → ℝ := fun x ↦ ∑' m : ℕ, u m x
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_tsum hu_cd (fun k _ ↦ hv_sum k) (fun k m x _ ↦ hu_bd k m x)
  have hg_roum : ExtendedGevreyRoumieu 1 σ₀ (fun1D g) := by
    refine extendedGevreyRoumieu_fun1D_iff.mpr ⟨hg_cd, fun _ _ ↦
      ⟨2 * (∑' m, w m) + 1, by positivity, Real.exp C₀, Real.exp_pos C₀, fun p x _ ↦ ?_⟩⟩
    have hts := iteratedFDeriv_tsum_apply hu_cd (fun k _ ↦ hv_sum k)
      (fun k m y _ ↦ hu_bd k m y) (le_top : (p : ℕ∞) ≤ ⊤) x
    have hns : Summable (fun m ↦ ‖iteratedFDeriv ℝ p (u m) x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hu_bd p m x) (hv_sum p)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hts]
    have h1 : ‖∑' m, iteratedFDeriv ℝ p (u m) x‖ ≤
        (2 * ∑' m, w m) * (Real.exp C₀) ^ ((p : ℝ) ^ σ₀) :=
      (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum (fun m ↦ hu_bd p m x)
        (hv_sum p)).trans_eq (by dsimp [v]; rw [tsum_mul_left]; ring))
    exact (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_extendedGevreyM zero_le_one p))
  refine ⟨g, fun x ↦ tsum_nonneg fun m ↦ mul_nonneg (Real.exp_pos _).le
      (by linarith [Real.neg_one_le_cos (Real.exp (m + 1) * x)]),
    fun x ↦ tsum_congr fun m ↦ by simp [u, mul_neg, Real.cos_neg],
    (show 0 < u 0 0 by simp only [u, mul_zero, Real.cos_zero]; positivity).trans_le
      ((Summable.of_norm_bounded (hv_sum 0) fun m ↦ by
        simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero] using
          hu_bd 0 m 0).le_tsum 0 fun m _ ↦ mul_nonneg (Real.exp_pos _).le
        (by linarith [Real.neg_one_le_cos (Real.exp (m + 1) * 0)])),
    fun τ hτ ↦ hg_roum.toBeurling_of_lt_sigma hτ (zero_lt_one.trans hσ₀_gt1)
      (by dsimp [σ₀]; linarith),
    fun t ht c C h hc hC hh ↦ ?_⟩
  have hsum_term : ∀ k : ℕ, Summable (fun m : ℕ ↦
      Real.exp (-((m + 1 : ℝ) ^ β)) * (Real.exp (m + 1 : ℝ)) ^ (2 * k)) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ hyoung (2 * k) m)
      (hw_sum.mul_left _)
  have hderiv_even : ∀ n : ℕ, 1 ≤ n →
      ∑' m : ℕ, Real.exp (-((m + 1 : ℝ) ^ β)) * (Real.exp (m + 1 : ℝ)) ^ (2 * n) ≤
        |iteratedDeriv (2 * n) g 0| := fun n hn ↦ by
    have hts_deriv : iteratedDeriv (2 * n) g 0 = ∑' m : ℕ, iteratedDeriv (2 * n) (u m) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply hu_cd (fun k _ ↦ hv_sum k)
        (fun k m y _ ↦ hu_bd k m y) le_top 0]
      change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * n) ↦ ℝ) ℝ (fun _ ↦ 1))
        (∑' m, iteratedFDeriv ℝ (2 * n) (u m) 0) = _
      rw [(ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * n) ↦ ℝ) ℝ (fun _ ↦ 1)).map_tsum
        (Summable.of_norm_bounded (hv_sum (2 * n)) fun m ↦ hu_bd (2 * n) m 0)]
      exact tsum_congr fun m ↦ (iteratedDeriv_eq_iteratedFDeriv).symm
    rw [hts_deriv]
    simp_rw [show ∀ m, iteratedDeriv (2 * n) (u m) 0 = (-1 : ℝ) ^ n *
        (Real.exp (-((m + 1 : ℝ) ^ β)) * (Real.exp (m + 1 : ℝ)) ^ (2 * n)) from fun m ↦ by
      rw [hu_deriv (2 * n) (by omega) m 0, mul_zero, Real.iteratedDeriv_even_cos]
      simp [Real.cos_zero]; ring, (hsum_term n).tsum_mul_left, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact le_abs_self _
  let c₀ : ℝ := (3 / 2 : ℝ) ^ (1 / β)
  have hc₀_gt1 : 1 < c₀ := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hβ0)
  let δ : ℝ := (σ₀ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let A₀ : ℝ := max (Real.log C - Real.log c) 0
  let A₁ : ℝ := 2 * max (Real.log h) 0
  let A₂ : ℝ := 2 * max t 0 * (2 ^ δ / δ)
  let K_rhs : ℝ := A₀ + A₁ + A₂ + 1
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hσ₀_gt1)).comp tendsto_natCast_atTop_atTop)
    (max 2 ((c₀ - 1)⁻¹))
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop) (2 * K_rhs + 1)
  let n : ℕ := max (max N₁ N₂) 1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _ : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  let y : ℝ := (n : ℝ) ^ (σ₀ - 1)
  have hy_ge : max 2 ((c₀ - 1)⁻¹) ≤ y := hN₁ n ((le_max_left _ _).trans (le_max_left _ _))
  have hδ_big : 2 * K_rhs + 1 ≤ (n : ℝ) ^ δ := hN₂ n ((le_max_right _ _).trans (le_max_left _ _))
  let m : ℕ := Nat.floor y
  have hm_gt : y < (m + 1 : ℝ) := Nat.lt_floor_add_one y
  have hm_le : (m + 1 : ℝ) ≤ c₀ * y := by
    have hfl : (m : ℝ) ≤ y := Nat.floor_le (by linarith [le_max_left (2 : ℝ) ((c₀ - 1)⁻¹)])
    have h1 : 1 ≤ (c₀ - 1) * y := (mul_inv_cancel₀ (sub_pos.mpr hc₀_gt1).ne').symm.trans_le
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hy_ge) (sub_pos.mpr hc₀_gt1).le)
    linarith
  have hyβ : y ^ β = (n : ℝ) ^ σ₀ := by
    dsimp [y]; rw [← Real.rpow_mul hn_pos.le,
      show (σ₀ - 1) * β = σ₀ by dsimp [β]; field_simp [(sub_pos.mpr hσ₀_gt1).ne']]
  have hny : (n : ℝ) * y = (n : ℝ) ^ σ₀ := by
    dsimp [y]; rw [mul_comm, ← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
  have hm_exp_le : (m + 1 : ℝ) ^ β ≤ (3 / 2 : ℝ) * (n : ℝ) ^ σ₀ := by
    have hc₀β : c₀ ^ β = 3 / 2 := by
      dsimp [c₀]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    have h1 := Real.rpow_le_rpow (by positivity) hm_le hβ0.le
    rwa [Real.mul_rpow (by positivity) (by positivity), hc₀β, hyβ] at h1
  have hm_lin : 2 * (n : ℝ) * (m + 1 : ℝ) - (m + 1 : ℝ) ^ β ≥ (1 / 2 : ℝ) * (n : ℝ) ^ σ₀ := by
    linarith [show 2 * (n : ℝ) ^ σ₀ < 2 * (n : ℝ) * (m + 1 : ℝ) by
      rw [← hny, ← mul_assoc]; exact mul_lt_mul_of_pos_left hm_gt (by positivity)]
  have hterm_ge : Real.exp ((1 / 2 : ℝ) * (n : ℝ) ^ σ₀) ≤ |iteratedDeriv (2 * n) g 0| := by
    have hterm_eq : Real.exp (-((m + 1 : ℝ) ^ β)) * (Real.exp (m + 1 : ℝ)) ^ (2 * n) =
        Real.exp (2 * (n : ℝ) * (m + 1 : ℝ) - (m + 1 : ℝ) ^ β) := by
      rw [← Real.rpow_natCast (Real.exp _), ← Real.exp_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    exact (Real.exp_le_exp.mpr hm_lin).trans (hterm_eq ▸
      (((hsum_term n).le_tsum m fun _ _ ↦ by positivity).trans (hderiv_even n (le_max_right _ _))))
  refine ⟨n, ?_⟩; by_contra! hbad
  have hlog := (Real.log_le_log_iff (mul_pos hc (Real.exp_pos _))
    (by positivity : 0 < C * h ^ (2 * n) * (((2 * n).factorial : ℝ) ^ t))).mpr
    ((mul_le_mul_of_nonneg_left hterm_ge hc.le).trans hbad)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (mul_pos hC (pow_pos hh _)).ne' (by positivity),
    Real.log_mul hC.ne' (pow_pos hh _).ne', Real.log_pow,
    Real.log_rpow (by exact_mod_cast Nat.factorial_pos (2 * n))] at hlog
  have hlog_fac : Real.log ((2 * n).factorial : ℝ) ≤ 2 * (n : ℝ) * ((2 * (n : ℝ)) ^ δ / δ) := by
    have hfac : ((2 * n).factorial : ℝ) ≤ (2 * (n : ℝ)) ^ (2 * n) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow (2 * n))
    have h1 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos (2 * n)) hfac
    rw [Real.log_pow] at h1; push_cast at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hδ)
      (by positivity))
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + δ) := Real.one_le_rpow hn_ge1 (by linarith)
  have hrpow_n : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := (Real.rpow_one (n : ℝ)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 1 ≤ 1 + δ))
  have hterm1 : Real.log C - Real.log c ≤ A₀ * (n : ℝ) ^ (1 + δ) :=
    (le_max_left _ 0).trans (le_mul_of_one_le_right (le_max_right _ _) hrpow1)
  have hterm2 : ((2 * n : ℕ) : ℝ) * Real.log h ≤ A₁ * (n : ℝ) ^ (1 + δ) := by
    push_cast; exact ((mul_le_mul_of_nonneg_left (le_max_left _ 0) (by positivity)).trans_eq
      (by dsimp [A₁]; ring)).trans (mul_le_mul_of_nonneg_left hrpow_n (by dsimp [A₁]; positivity))
  have hterm3 : t * Real.log ((2 * n).factorial : ℝ) ≤ A₂ * (n : ℝ) ^ (1 + δ) :=
    ((mul_le_mul_of_nonneg_right (le_max_left t 0)
      (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (2 * n)))).trans
      (mul_le_mul_of_nonneg_left hlog_fac (le_max_right t 0))).trans_eq (by
        rw [Real.mul_rpow zero_le_two hn_pos.le,
          show (n : ℝ) ^ (1 + δ) = (n : ℝ) * (n : ℝ) ^ δ by rw [Real.rpow_add hn_pos,
            Real.rpow_one]]
        dsimp [A₂]; ring)
  have hupper : (1 / 2 : ℝ) * (n : ℝ) ^ σ₀ ≤ K_rhs * (n : ℝ) ^ (1 + δ) :=
    (show (1 / 2 : ℝ) * (n : ℝ) ^ σ₀ ≤ (A₀ + A₁ + A₂) * (n : ℝ) ^ (1 + δ) by linarith).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K_rhs]; linarith) (by positivity))
  rw [show (n : ℝ) ^ σ₀ = (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring] at hupper
  linarith [(mul_le_mul_iff_of_pos_right (zero_lt_one.trans_le hrpow1)).mp (by linarith :
    (1 / 2 : ℝ) * (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) ≤ K_rhs * (n : ℝ) ^ (1 + δ))]

/-- Strengthened Remark 3.2 (b): constructs $\phi \in \mathcal{D}_{(\sigma)}(\mathbb{R})$
whose Gevrey-$t$ derivative bounds fail already at the origin $x = 0$ for every $t > 1$. -/
theorem exists_cutoff_extendedGevrey_not_gevrey_at_zero {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
      Function.support φ ⊆ Set.Icc (-a) a ∧ (∫ x : ℝ, φ x = 1) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D φ) ∧
      ∀ t : ℝ, 1 < t → ∀ C h : ℝ, 0 < C → 0 < h → ∃ p : ℕ,
        C * h ^ p * (p.factorial : ℝ) ^ t < |iteratedDeriv p φ 0| := by
  obtain ⟨η, hη_nn, hη_even, hη_supp, hη_flat, hη_eg⟩ := exists_flatTop_cutoff hσ ha
  obtain ⟨g, hg_nn, hg_even, hg_pos0, hg_eg, hg_not⟩ := nonGevreySeries_props hσ
  let raw : ℝ → ℝ := η * g
  have hraw_nn : ∀ x, 0 ≤ raw x := fun x ↦ mul_nonneg (hη_nn x) (hg_nn x)
  have hraw_supp : Function.support raw ⊆ Set.Icc (-a) a := fun x hx ↦
    hη_supp (Function.mem_support.mpr fun h0 ↦ hx (by simp [raw, h0]))
  have hraw_cd : ContDiff ℝ ∞ raw :=
    ((contDiff_fun1D_iff η).mp hη_eg.contDiff).mul ((contDiff_fun1D_iff g).mp hg_eg.contDiff)
  have hraw_int : Integrable raw := hraw_cd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hraw_supp)
  have hraw0 : 0 < raw 0 := by
    simpa only [raw, Pi.mul_apply, hη_flat 0 ⟨by linarith, by linarith⟩, one_mul] using hg_pos0
  have hI_pos : 0 < ∫ x, raw x := (MeasureTheory.integral_pos_iff_support_of_nonneg hraw_nn
      hraw_int).mpr <| by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hraw_cd.continuous.continuousAt (raw 0 / 2) (half_pos hraw0)
    refine (by simp [Real.volume_Ioo]; linarith : 0 < volume (Set.Ioo (-δ) δ)).trans_le
      (measure_mono fun x hx ↦ ne_of_gt ?_)
    have hdist : dist (raw x) (raw 0) < raw 0 / 2 :=
      hball (by simpa [Real.dist_eq, abs_lt] using hx)
    linarith [(abs_sub_lt_iff.mp (Real.dist_eq _ _ ▸ hdist)).2]
  let I : ℝ := ∫ x, raw x
  let φ : ℝ → ℝ := I⁻¹ • raw
  have hφ_supp : Function.support φ ⊆ Set.Icc (-a) a := fun x hx ↦
    hraw_supp (Function.mem_support.mpr fun h0 ↦ hx (by simp [φ, h0]))
  refine ⟨φ, fun x ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (hraw_nn x),
    fun x ↦ by simp [φ, raw, hη_even x, hg_even x], hφ_supp,
    by simp [φ, integral_const_mul, I, inv_mul_cancel₀ hI_pos.ne'],
    ⟨(hasCompactSupport_fun1D_iff φ).mpr
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp),
      by simpa only [φ, raw, fun1D_smul, fun1D_mul] using (hη_eg.2.mul hσ.le hg_eg).smul I⁻¹⟩,
    fun t ht C h hC hh ↦ ?_⟩
  have hev : φ =ᶠ[𝓝 0] (fun x ↦ I⁻¹ * g x) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
      (0 : ℝ) ∈ Set.Ioo (-a / 2) (a / 2))] with x hx
    simp only [φ, raw, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      hη_flat x (Set.Ioo_subset_Icc_self hx), one_mul]
  obtain ⟨n, hn⟩ := hg_not t ht I⁻¹ C h (inv_pos.mpr hI_pos) hC hh
  refine ⟨2 * n, ?_⟩
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, abs_mul,
    abs_of_pos (inv_pos.mpr hI_pos)]
  exact hn

/-- Remark 3.2 (b): for every $\sigma > 1$ and $a > 0$, there exists a cutoff function
$\phi \in \mathcal{D}_{(\sigma)}(\mathbb{R})$ satisfying all conclusions of Lemma 3.1 that does
not belong to any Gevrey class $\mathcal{G}_t(\mathbb{R})$ for $t > 1$. -/
theorem exists_cutoff_extendedGevrey_not_gevrey {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
      Function.support φ ⊆ Set.Icc (-a) a ∧ (∫ x : ℝ, φ x = 1) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D φ) ∧
      ∀ t : ℝ, 1 < t → ¬ GevreyClass t (fun1D φ) := by
  obtain ⟨φ, hnn, heven, hsupp, hint, heg, hzero⟩ :=
    exists_cutoff_extendedGevrey_not_gevrey_at_zero hσ ha
  refine ⟨φ, hnn, heven, hsupp, hint, heg, fun t ht hgev ↦ ?_⟩
  obtain ⟨C, hC, h, hh, hC_bd⟩ := (gevreyClass_fun1D_iff.mp hgev).2 {0} isCompact_singleton
  obtain ⟨p, hp⟩ := hzero t ht C h hC hh
  have hle := hC_bd p 0 rfl
  rw [Real.norm_eq_abs] at hle
  linarith

end Remark32

/-! ### 4. Multidimensional Compactly Supported Cutoffs (Lemma 2.3) -/

section Lemma23

/-- Lemma 2.3 (`teoremaKompaktannosac`): for every dimension $d \in \mathbb{N}$, $\tau > 0$, and
$\sigma > 1$, there exists a compactly supported $\phi \in \mathcal{E}_{(\sigma)}(\mathbb{R}^d)
\subseteq \mathcal{E}_{\tau,\sigma}(\mathbb{R}^d)$ with $0 \le \phi \le 1$ and
$\int_{\mathbb{R}^d} \phi = 1$. -/
theorem exists_compactExtendedGevrey_prod (d : ℕ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ φ : (Fin d → ℝ) → ℝ, HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∫ x : Fin d → ℝ, φ x = 1) ∧ ExtendedGevreyBeurlingInter σ φ ∧
      ExtendedGevreyBeurling τ σ φ ∧ ExtendedGevreyRoumieu τ σ φ := by
  obtain ⟨φ₀, hφ₀_nn, _, hφ₀_supp, hφ₀_int, hφ₀_eg⟩ :=
    exists_compactExtendedGevreyInter_cutoff hσ zero_lt_one
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := (compactExtendedGevreyBeurlingInter_fun1D_iff.mp hφ₀_eg).2.1
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ₀_cd.continuous.continuousOn (s := Set.Icc (-1) 1))
  let R : ℝ := max B₀ 1
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let φ₁ : ℝ → ℝ := rescale R φ₀
  have hφ₁_bd : ∀ t, 0 ≤ φ₁ t ∧ φ₁ t ≤ 1 := fun t ↦ ⟨rescale_nonneg hR0 hφ₀_nn t, by
    by_cases ht : φ₀ (t / R) = 0
    · simp [φ₁, rescale, ht]
    · have hle_B : φ₀ (t / R) ≤ B₀ :=
        (le_abs_self _).trans (hB₀ _ (hφ₀_supp (Function.mem_support.mpr ht)))
      exact (mul_le_mul_of_nonneg_left (hle_B.trans (le_max_left B₀ 1))
        (inv_nonneg.mpr hR0.le)).trans_eq (inv_mul_cancel₀ hR0.ne')⟩
  have hφ₁_supp : Function.support φ₁ ⊆ Set.Icc (-R) R := by
    simpa only [one_mul] using rescale_support_subset hR0 hφ₀_supp
  have hφ₁_eg := compactExtendedGevreyBeurlingInter_rescale hσ.le hR0.ne' hφ₀_eg
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ∏ i : Fin d, φ₁ (x i)
  have hcoord : ∀ i : Fin d, ExtendedGevreyBeurlingInter σ (fun x : Fin d → ℝ ↦ φ₁ (x i)) := by
    intro i τ₀ hτ₀
    let L : (Fin d → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj i
    have hL_norm : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]; exact fun _ ↦ norm_le_pi_norm x i
    rw [show (fun x : Fin d → ℝ ↦ φ₁ (x i)) = fun1D φ₁ ∘ L by ext x; simp [L, fun1D_apply]]
    refine ⟨hφ₁_eg.contDiff.comp L.contDiff, fun K hK h hh ↦ ?_⟩
    obtain ⟨C, hC, hφ_bd⟩ := (hφ₁_eg.2 τ₀ hτ₀).2 (L '' K) (hK.image L.continuous) h hh
    refine ⟨C, hC, fun α x hx ↦ ?_⟩
    have hle1 : ‖partialDerivVec ℝ α (fun1D φ₁ ∘ L) x‖ ≤
        ‖iteratedFDeriv ℝ α.degree (fun1D φ₁) (L x)‖ :=
      (norm_partialDerivVec_le_norm_iteratedFDeriv α _ x).trans <| by
        rw [L.iteratedFDeriv_comp_right hφ₁_eg.contDiff x (WithTop.coe_le_coe.mpr le_top)]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _)
            (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hL_norm))
    have h1d := norm_iteratedFDeriv_le_of_partialDerivVec (d := 1)
      (hφ₁_eg.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (B := C * h ^ ((α.degree : ℝ) ^ σ) * extendedGevreyM τ₀ σ α.degree)
      fun γ hγ ↦ hγ ▸ hφ_bd γ (L x) ⟨x, hx, rfl⟩
    exact hle1.trans (by simpa only [Nat.cast_one, one_pow, one_mul] using h1d)
  have hinter : ExtendedGevreyBeurlingInter σ φ := by
    rw [show φ = ∏ i ∈ Finset.univ, (fun x : Fin d → ℝ ↦ φ₁ (x i)) by ext x; simp [φ]]
    exact Finset.prod_induction (fun i ↦ (fun x : Fin d → ℝ ↦ φ₁ (x i)))
      (fun f ↦ ExtendedGevreyBeurlingInter σ f) (fun _ _ hf hg ↦ hf.mul hσ.le hg)
      (ExtendedGevreyBeurlingInter.const σ (1 : ℝ)) fun i _ ↦ hcoord i
  refine ⟨φ, HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) fun x hx i _ ↦ hφ₁_supp
        (Function.mem_support.mpr fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)),
    fun x ↦ ⟨Finset.prod_nonneg fun i _ ↦ (hφ₁_bd (x i)).1,
      Finset.prod_le_one₀ (fun i _ ↦ (hφ₁_bd (x i)).1) fun i _ ↦ (hφ₁_bd (x i)).2⟩,
    ?_, hinter, hinter τ hτ, (hinter τ hτ).toRoumieu⟩
  rw [show φ = fun x : Fin d → ℝ ↦ ∏ i : Fin d, φ₁ (x i) from rfl,
    MeasureTheory.integral_fintype_prod_volume_eq_pow φ₁, rescale_integral hR0 hφ₀_int, one_pow]

end Lemma23

end Papers.arxiv_2402_16426
