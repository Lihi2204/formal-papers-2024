module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12205.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Time Mollification and Quintic Hermite Cutoffs for 1D Carleman Estimates

Constructs the `C¹` compactly supported polynomial time mollifier `ρ(u) = (15/16) (1 - u²)²`,
proves differentiation, mixed-derivative commutation `∂_t ∂_x w_δ = ∂_x ∂_t w_δ`, PDE
preservation, and uniform approximation of the time mollification `w_δ` of a `C^{1,2}` solution,
and constructs the `C²` quintic Hermite cutoffs in time and space.

## Main declarations

* `Papers.«arxiv-2407.12205».mollifierKernel`, `mollifierScaled`: `C¹` polynomial mollifier
  and its `δ`-rescaling on `[-δ, δ]`.
* `Papers.«arxiv-2407.12205».timeMollify`, `timeMollifyDt`, `timeMollifyDx`, `timeMollifyDxx`,
  `timeMollifyDtx`: time-mollified function and its space-time partial derivatives up to
  `∂_t ∂_x = ∂_x ∂_t`.
* `Papers.«arxiv-2407.12205».hermite5`, `timeCutoff`, `spaceCutoff`: `C²` quintic Hermite
  bump and cutoff functions in `t` and `x`.

## Source correspondence

* `main.tex` (Section 1, lines 393–396; Section 2, lines
  957–962; Section 3, lines 1303–1305): mollification and cutoff machinery supporting 1D
  parabolic/Schrödinger unique continuation.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology

/-! ### 1. Parametric Interval Integral and Piecewise Calculus Helpers -/

section ParametricHelpers

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {c a : ℝ}
    (h1 : HasDerivWithinAt f c (Iic a) a) (h2 : HasDerivWithinAt f c (Ici a) a) :
    HasDerivAt f c a := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact h1.union h2

private lemma piecewise_hasDerivAt_Icc {a b va vb : ℝ} (hab : a < b) {f f' p p' : ℝ → ℝ}
    (hp : ∀ u : ℝ, HasDerivAt p (p' u) u) (hpa : p' a = 0) (hpb : p' b = 0)
    (hlf : ∀ u ≤ a, f u = va) (hmf : ∀ u ∈ Icc a b, f u = p u) (hrf : ∀ u, b ≤ u → f u = vb)
    (hlf' : ∀ u ≤ a, f' u = 0) (hmf' : ∀ u ∈ Icc a b, f' u = p' u)
    (hrf' : ∀ u, b ≤ u → f' u = 0) (u : ℝ) :
    HasDerivAt f (f' u) u := by
  rcases lt_trichotomy u a with hlt | heq | hgt
  · have hev : f =ᶠ[𝓝 u] fun _ ↦ va :=
      eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun v hv ↦ hlf v (mem_Iio.mp hv).le
    rw [hlf' u hlt.le]
    exact (hasDerivAt_const u va).congr_of_eventuallyEq hev
  · rw [heq, hlf' a le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · exact (hasDerivWithinAt_const a (Iic a) va).congr (fun v hv ↦ hlf v hv) (hlf a le_rfl)
    · have hp' : HasDerivWithinAt p 0 (Icc a b) a := by
        simpa [hpa] using (hp a).hasDerivWithinAt
      exact (hp'.congr hmf (hmf a ⟨le_rfl, hab.le⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
  · rcases lt_trichotomy u b with hltb | heqb | hgtb
    · have hev : f =ᶠ[𝓝 u] p :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, hltb⟩)
          fun v hv ↦ hmf v (Ioo_subset_Icc_self hv)
      rw [hmf' u ⟨hgt.le, hltb.le⟩]
      exact (hp u).congr_of_eventuallyEq hev
    · rw [heqb, hrf' b le_rfl]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hp' : HasDerivWithinAt p 0 (Icc a b) b := by
          simpa [hpb] using (hp b).hasDerivWithinAt
        exact (hp'.congr hmf (hmf b ⟨hab.le, le_rfl⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
      · exact (hasDerivWithinAt_const b (Ici b) vb).congr (fun v hv ↦ hrf v hv) (hrf b le_rfl)
    · have hev : f =ᶠ[𝓝 u] fun _ ↦ vb :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hgtb) fun v hv ↦ hrf v (mem_Ioi.mp hv).le
      rw [hrf' u hgtb.le]
      exact (hasDerivAt_const u vb).congr_of_eventuallyEq hev

private lemma continuousOn_intervalIntegral {α E : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set α} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b) {G : α → ℝ → E}
    (hG : ContinuousOn (Function.uncurry G) (K ×ˢ Icc a b)) :
    ContinuousOn (fun x ↦ ∫ τ in a..b, G x τ) K := by
  intro x₀ hx₀
  rcases (hK.prod isCompact_Icc).bddAbove_image hG.norm with ⟨M, hM⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [uIoc_of_le hab]
    exact (hG.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      (fun τ hτ ↦ ⟨hx, Ioc_subset_Icc_self hτ⟩)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards with τ hτ
    rw [uIoc_of_le hab] at hτ
    exact hM ⟨(x, τ), ⟨hx, Ioc_subset_Icc_self hτ⟩, rfl⟩
  · filter_upwards with τ hτ
    rw [uIoc_of_le hab] at hτ
    exact (hG.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
      (fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hτ⟩)) x₀ hx₀

private lemma hasDerivAt_intervalIntegral_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) {F F' : ℝ → ℝ → E}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ Icc a b))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc c d ×ˢ Icc a b))
    (hdiff : ∀ τ ∈ Icc a b, ∀ x ∈ Ioo c d, HasDerivAt (fun y ↦ F y τ) (F' x τ) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo c d) :
    HasDerivAt (fun x ↦ ∫ τ in a..b, F x τ) (∫ τ in a..b, F' x₀ τ) x₀ := by
  rcases (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm with ⟨M, hM⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hx₀) (bound := fun _ ↦ M) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
    rw [uIoc_of_le hab]
    exact (hF_cont.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      (fun τ hτ ↦ ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self hτ⟩)).aestronglyMeasurable
      measurableSet_Ioc
  · exact (hF_cont.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      (fun τ hτ ↦ ⟨Ioo_subset_Icc_self hx₀, hτ⟩)).intervalIntegrable_of_Icc hab
  · rw [uIoc_of_le hab]
    exact (hF'_cont.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      (fun τ hτ ↦ ⟨Ioo_subset_Icc_self hx₀, Ioc_subset_Icc_self hτ⟩)).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards with τ hτ x hx
    rw [uIoc_of_le hab] at hτ
    exact hM ⟨(x, τ), ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self hτ⟩, rfl⟩
  · filter_upwards with τ hτ x hx
    rw [uIoc_of_le hab] at hτ
    exact hdiff τ (Ioc_subset_Icc_self hτ) x hx

private lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c d : ℝ} {f f' : ℝ → E}
    (hf : ContinuousOn f (Icc c d)) (hf' : ContinuousOn f' (Icc c d))
    (hdiff : ∀ x ∈ Ioo c d, HasDerivAt f (f' x) x)
    {x : ℝ} (hx : x ∈ Icc c d) :
    HasDerivWithinAt f (f' x) (Icc c d) x := by
  have heq : ∀ y ∈ Icc c d, f y = f c + ∫ z in c..y, f' z := by
    intro y hy
    have hf_sub : ContinuousOn f (uIcc c y) := by
      simpa only [uIcc_of_le hy.1] using hf.mono (Icc_subset_Icc_right hy.2)
    have hd_sub : ∀ z ∈ uIoo c y, HasDerivAt f (f' z) z := by
      intro z hz
      rw [uIoo_of_le hy.1] at hz
      exact hdiff z ⟨hz.1, hz.2.trans_le hy.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      (by simpa only [uIcc_of_le hy.1] using hf_sub)
      (fun z hz ↦ hd_sub z (by simpa only [uIoo_of_le hy.1] using hz))
      ((hf'.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
    exact (eq_add_of_sub_eq' hftc.symm)
  have : Fact (x ∈ Icc c d) := ⟨hx⟩
  have hint : IntervalIntegrable f' volume c x :=
    (hf'.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hsm : StronglyMeasurableAtFilter f' (𝓝[Icc c d] x) :=
    hf'.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
  have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc c d) (t := Icc c d)
    hint hsm (hf' x hx)).const_add (f c)
  exact hd.congr (fun y hy ↦ heq y hy) (heq x hx)

private lemma intervalIntegral_extend_of_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) {f : ℝ → E}
    (hf_int : IntervalIntegrable f volume c d)
    (hleft : ∀ x ∈ Icc c a, f x = 0) (hright : ∀ x ∈ Icc b d, f x = 0) :
    ∫ x in a..b, f x = ∫ x in c..d, f x := by
  have h1 : IntervalIntegrable f volume c a := by
    refine hf_int.mono_set ?_
    simp only [uIcc_of_le hca, uIcc_of_le (hca.trans (hab.trans hbd))]
    exact Icc_subset_Icc_right (hab.trans hbd)
  have h2 : IntervalIntegrable f volume a b := by
    refine hf_int.mono_set ?_
    simp only [uIcc_of_le hab, uIcc_of_le (hca.trans (hab.trans hbd))]
    exact Icc_subset_Icc hca hbd
  have h3 : IntervalIntegrable f volume b d := by
    refine hf_int.mono_set ?_
    simp only [uIcc_of_le hbd, uIcc_of_le (hca.trans (hab.trans hbd))]
    exact Icc_subset_Icc_left (hca.trans hab)
  have hz1 : ∫ x in c..a, f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := c) (b := a) (E := E) (μ := volume)]
    exact intervalIntegral.integral_congr fun x hx ↦ hleft x (by simpa [uIcc_of_le hca] using hx)
  have hz3 : ∫ x in b..d, f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := b) (b := d) (E := E) (μ := volume)]
    exact intervalIntegral.integral_congr fun x hx ↦ hright x (by simpa [uIcc_of_le hbd] using hx)
  have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsum2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  rw [hz1, zero_add] at hsum
  rw [← hsum, hz3, add_zero] at hsum2
  exact hsum2

end ParametricHelpers

/-! ### 2. Polynomial `C¹` Time Mollifier Kernel -/

section MollifierKernel

/-- Polynomial `C¹` bump kernel `ρ(u) = (15 / 16) * (1 - u²)²` supported on `[-1, 1]`. -/
def mollifierKernel (u : ℝ) : ℝ :=
  (15 / 16 : ℝ) * (1 - (max (-1) (min 1 u)) ^ 2) ^ 2

/-- Derivative `ρ'(u) = -(15 / 4) * u * (1 - u²)` on `[-1, 1]`, `0` outside. -/
def mollifierKernelDeriv (u : ℝ) : ℝ :=
  -(15 / 4 : ℝ) * (max (-1) (min 1 u)) * (1 - (max (-1) (min 1 u)) ^ 2)

/-- Rescaled mollifier `ρ_δ(τ) = δ⁻¹ * ρ(τ / δ)`. -/
def mollifierScaled (δ τ : ℝ) : ℝ :=
  δ⁻¹ * mollifierKernel (τ / δ)

/-- Derivative `ρ_δ'(τ) = δ⁻² * ρ'(τ / δ)` of `mollifierScaled δ`. -/
def mollifierScaledDeriv (δ τ : ℝ) : ℝ :=
  δ⁻¹ * δ⁻¹ * mollifierKernelDeriv (τ / δ)

private lemma clamp_eq_of_mem {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : max (-1) (min 1 u) = u := by
  rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma clamp_eq_neg_one {u : ℝ} (hu : u ≤ -1) : max (-1) (min 1 u) = -1 := by
  rw [min_eq_right (by linarith), max_eq_left hu]

private lemma clamp_eq_one {u : ℝ} (hu : 1 ≤ u) : max (-1) (min 1 u) = 1 := by
  rw [min_eq_left hu, max_eq_right (by norm_num)]

theorem mollifierKernel_nonneg (u : ℝ) : 0 ≤ mollifierKernel u := by
  unfold mollifierKernel; positivity

theorem mollifierKernel_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : mollifierKernel u = 0 := by
  unfold mollifierKernel
  rcases le_abs.mp hu with h | h
  · rw [clamp_eq_one h]; norm_num
  · rw [clamp_eq_neg_one (by linarith)]; norm_num

theorem mollifierKernelDeriv_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) :
    mollifierKernelDeriv u = 0 := by
  unfold mollifierKernelDeriv
  rcases le_abs.mp hu with h | h
  · rw [clamp_eq_one h]; norm_num
  · rw [clamp_eq_neg_one (by linarith)]; norm_num

private lemma mollifierPoly_hasDerivAt (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2)
      (-(15 / 4 : ℝ) * u * (1 - u ^ 2)) u := by
  have h1 := ((hasDerivAt_id' u).fun_pow 2).const_sub (1 : ℝ)
  convert (h1.fun_pow 2).const_mul (15 / 16 : ℝ) using 1
  ring

theorem mollifierKernel_hasDerivAt (u : ℝ) :
    HasDerivAt mollifierKernel (mollifierKernelDeriv u) u := by
  refine piecewise_hasDerivAt_Icc (a := -1) (b := 1) (va := 0) (vb := 0) (by norm_num)
    mollifierPoly_hasDerivAt (by ring) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro v hv; unfold mollifierKernel; rw [clamp_eq_neg_one hv]; norm_num
  · intro v hv; unfold mollifierKernel; rw [clamp_eq_of_mem hv]
  · intro v hv; unfold mollifierKernel; rw [clamp_eq_one hv]; norm_num
  · intro v hv; unfold mollifierKernelDeriv; rw [clamp_eq_neg_one hv]; norm_num
  · intro v hv; unfold mollifierKernelDeriv; rw [clamp_eq_of_mem hv]
  · intro v hv; unfold mollifierKernelDeriv; rw [clamp_eq_one hv]; norm_num

theorem mollifierKernel_continuous : Continuous mollifierKernel := by
  unfold mollifierKernel; fun_prop

theorem mollifierKernelDeriv_continuous : Continuous mollifierKernelDeriv := by
  unfold mollifierKernelDeriv; fun_prop

theorem mollifierKernel_integral : ∫ u in (-1 : ℝ)..1, mollifierKernel u = 1 := by
  let M : ℝ → ℝ := fun u ↦ (15 / 16 : ℝ) * (u - (2 / 3 : ℝ) * u ^ 3 + (1 / 5 : ℝ) * u ^ 5)
  have hM : ∀ u : ℝ, HasDerivAt M ((15 / 16 : ℝ) * (1 - u ^ 2) ^ 2) u := fun u ↦ by
    have hd1 := ((hasDerivAt_id' u).fun_sub (((hasDerivAt_id' u).fun_pow 3).const_mul
      (2 / 3 : ℝ))).fun_add (((hasDerivAt_id' u).fun_pow 5).const_mul (1 / 5 : ℝ))
    convert hd1.const_mul (15 / 16 : ℝ) using 1
    ring
  have hcongr : ∫ u in (-1 : ℝ)..1, mollifierKernel u =
      ∫ u in (-1 : ℝ)..1, (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu' : u ∈ Icc (-1 : ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hu
    unfold mollifierKernel; rw [clamp_eq_of_mem hu']
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hM u)
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  simp only [M]; norm_num

theorem mollifierScaled_nonneg {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) : 0 ≤ mollifierScaled δ τ :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (mollifierKernel_nonneg _)

theorem mollifierScaled_eq_zero {δ τ : ℝ} (hδ : 0 < δ) (hτ : δ ≤ |τ|) :
    mollifierScaled δ τ = 0 := by
  unfold mollifierScaled
  rw [mollifierKernel_eq_zero_of_one_le (by rwa [abs_div, abs_of_pos hδ, one_le_div hδ]), mul_zero]

theorem mollifierScaledDeriv_eq_zero {δ τ : ℝ} (hδ : 0 < δ) (hτ : δ ≤ |τ|) :
    mollifierScaledDeriv δ τ = 0 := by
  unfold mollifierScaledDeriv
  rw [mollifierKernelDeriv_eq_zero_of_one_le (by rwa [abs_div, abs_of_pos hδ, one_le_div hδ]),
    mul_zero]

theorem mollifierScaled_hasDerivAt (δ τ : ℝ) :
    HasDerivAt (mollifierScaled δ) (mollifierScaledDeriv δ τ) τ := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / δ) δ⁻¹ τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' τ).mul_const δ⁻¹
  have hm := ((mollifierKernel_hasDerivAt (τ / δ)).comp τ hdiv).const_mul δ⁻¹
  change HasDerivAt (fun t ↦ δ⁻¹ * mollifierKernel (t / δ)) (mollifierScaledDeriv δ τ) τ
  convert hm using 1
  · rfl
  · unfold mollifierScaledDeriv; ring

theorem mollifierScaled_continuous (δ : ℝ) : Continuous (mollifierScaled δ) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (mollifierScaled_hasDerivAt δ τ).continuousAt

theorem mollifierScaledDeriv_continuous (δ : ℝ) : Continuous (mollifierScaledDeriv δ) := by
  unfold mollifierScaledDeriv
  exact continuous_const.mul (mollifierKernelDeriv_continuous.comp (continuous_id.div_const δ))

theorem mollifierScaled_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ τ in (-δ)..δ, mollifierScaled δ τ = 1 := by
  simp only [mollifierScaled, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div (f := mollifierKernel) hδ.ne']
  have h1 : -δ / δ = -1 := by field_simp [hδ.ne']
  have h2 : δ / δ = 1 := div_self hδ.ne'
  rw [h1, h2, mollifierKernel_integral, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']

end MollifierKernel

/-! ### 3. Time Mollification of `C^{1,2}` Solutions -/

section TimeMollification

/-- Time mollification `w_δ(t, x) = ∫_{-δ}^{δ} ρ_δ(τ) w(t - τ, x) dτ`. -/
def timeMollify {N : ℕ} (w : ℝ → ℝ → (Fin N → ℂ)) (δ t x : ℝ) : Fin N → ℂ :=
  ∫ τ in (-δ)..δ, mollifierScaled δ τ • w (t - τ) x

/-- Time derivative of `timeMollify`: `∫_{-δ}^{δ} ρ_δ'(τ) w(t - τ, x) dτ`. -/
def timeMollifyDt {N : ℕ} (w : ℝ → ℝ → (Fin N → ℂ)) (δ t x : ℝ) : Fin N → ℂ :=
  ∫ τ in (-δ)..δ, mollifierScaledDeriv δ τ • w (t - τ) x

/-- Spatial first derivative of `timeMollify`: `∫_{-δ}^{δ} ρ_δ(τ) ∂_x w(t - τ, x) dτ`. -/
def timeMollifyDx {N : ℕ} (ℓ : ℝ) (w : ℝ → ℝ → (Fin N → ℂ)) (δ t x : ℝ) : Fin N → ℂ :=
  ∫ τ in (-δ)..δ, mollifierScaled δ τ • dx ℓ w (t - τ) x

/-- Spatial second derivative of `timeMollify`: `∫_{-δ}^{δ} ρ_δ(τ) ∂_x^2 w(t - τ, x) dτ`. -/
def timeMollifyDxx {N : ℕ} (ℓ : ℝ) (w : ℝ → ℝ → (Fin N → ℂ)) (δ t x : ℝ) : Fin N → ℂ :=
  ∫ τ in (-δ)..δ, mollifierScaled δ τ • dxx ℓ w (t - τ) x

/-- Mixed partial derivative `∂_t ∂_x w_δ = ∂_x ∂_t w_δ`:
`∫_{-δ}^{δ} ρ_δ'(τ) ∂_x w(t - τ, x) dτ`. -/
def timeMollifyDtx {N : ℕ} (ℓ : ℝ) (w : ℝ → ℝ → (Fin N → ℂ)) (δ t x : ℝ) : Fin N → ℂ :=
  ∫ τ in (-δ)..δ, mollifierScaledDeriv δ τ • dx ℓ w (t - τ) x

private lemma timeConv_continuousOn {N : ℕ} {T ℓ t₀ d δ : ℝ}
    (hδ0 : 0 < δ) (hδd : δ < d) (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    {g : ℝ → ℝ → (Fin N → ℂ)} (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 ℓ))
    {k : ℝ → ℝ} (hk : Continuous k) :
    ContinuousOn (Function.uncurry fun t x ↦ ∫ τ in (-δ)..δ, k τ • g (t - τ) x)
      (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) := by
  refine continuousOn_intervalIntegral (isCompact_Icc.prod isCompact_Icc) (by linarith) ?_
  have hmaps : MapsTo (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 - p.2, p.1.2))
      ((Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) ×ˢ Icc (-δ) δ) (Icc 0 T ×ˢ Icc 0 ℓ) := by
    rintro ⟨⟨t, x⟩, τ⟩ ⟨⟨ht, hx⟩, hτ⟩
    exact ⟨⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩, hx⟩
  have hgcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g (p.1.1 - p.2) p.1.2)
      ((Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) ×ˢ Icc (-δ) δ) :=
    hg.comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_fst.snd).continuousOn hmaps
  exact (hk.comp continuous_snd).continuousOn.smul hgcomp

private lemma timeConv_extend_eq {N : ℕ} {T t₀ d δ : ℝ}
    (hδ0 : 0 < δ) (hδd : δ < d) (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    {g : ℝ → (Fin N → ℂ)} (hg : ContinuousOn g (Icc 0 T))
    {k : ℝ → ℝ} (hk : Continuous k) (hk_zero : ∀ u, δ ≤ |u| → k u = 0)
    {τ : ℝ} (hτ : τ ∈ Icc (t₀ - (2 * d - δ)) (t₀ + (2 * d - δ))) :
    ∫ r in (t₀ - 2 * d)..(t₀ + 2 * d), k (τ - r) • g r =
      ∫ s in (-δ)..δ, k s • g (τ - s) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ k (τ - r) • g r) τ (a := -δ) (b := δ)
  simp only [sub_sub_cancel, sub_neg_eq_add] at hsub
  rw [hsub]
  have hint : IntervalIntegrable (fun r ↦ k (τ - r) • g r) volume (t₀ - 2 * d) (t₀ + 2 * d) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    exact (hk.comp (continuous_const.sub continuous_id)).continuousOn.smul
      (hg.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  refine (intervalIntegral_extend_of_zero
    (by linarith [hτ.1]) (by linarith) (by linarith [hτ.2]) hint ?_ ?_).symm
  · intro r hr
    rw [hk_zero (τ - r) (le_trans (by linarith [hr.2]) (le_abs_self _)), zero_smul]
  · intro r hr
    rw [hk_zero (τ - r) (le_trans (by linarith [hr.1]) (neg_le_abs _)), zero_smul]

private lemma timeConv_hasDerivAt_t {N : ℕ} {T t₀ d δ : ℝ}
    (hδ0 : 0 < δ) (hδd : δ < d) (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    {g : ℝ → (Fin N → ℂ)} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) :
    HasDerivAt (fun τ ↦ ∫ s in (-δ)..δ, mollifierScaled δ s • g (τ - s))
      (∫ s in (-δ)..δ, mollifierScaledDeriv δ s • g (t - s)) t := by
  let A := t₀ - 2 * d; let B := t₀ + 2 * d
  let C := t₀ - (2 * d - δ); let D := t₀ + (2 * d - δ)
  have htCD : t ∈ Ioo C D := ⟨by dsimp [C]; linarith [ht.1], by dsimp [D]; linarith [ht.2]⟩
  have hsubAB : Icc A B ⊆ Icc 0 T := fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hF : ContinuousOn (Function.uncurry fun τ r ↦ mollifierScaled δ (τ - r) • g r)
      (Icc C D ×ˢ Icc A B) :=
    ((mollifierScaled_continuous δ).comp (continuous_fst.sub continuous_snd)).continuousOn.smul
      (hg.comp continuous_snd.continuousOn (fun _ hp ↦ hsubAB hp.2))
  have hF' : ContinuousOn (Function.uncurry fun τ r ↦ mollifierScaledDeriv δ (τ - r) • g r)
      (Icc C D ×ˢ Icc A B) :=
    ((mollifierScaledDeriv_continuous δ).comp (continuous_fst.sub continuous_snd)).continuousOn.smul
      (hg.comp continuous_snd.continuousOn (fun _ hp ↦ hsubAB hp.2))
  have hdiff : ∀ r ∈ Icc A B, ∀ τ ∈ Ioo C D,
      HasDerivAt (fun y ↦ mollifierScaled δ (y - r) • g r)
        (mollifierScaledDeriv δ (τ - r) • g r) τ := fun r _ τ _ ↦ by
    have hc := ((mollifierScaled_hasDerivAt δ (τ - r)).comp τ
      ((hasDerivAt_id' τ).sub_const r)).smul_const (g r)
    simpa [mul_one] using hc
  have hder := hasDerivAt_intervalIntegral_of_continuousOn (by dsimp [A, B]; linarith)
    hF hF' hdiff htCD
  have hev : (fun τ ↦ ∫ r in A..B, mollifierScaled δ (τ - r) • g r) =ᶠ[𝓝 t]
      fun τ ↦ ∫ s in (-δ)..δ, mollifierScaled δ s • g (τ - s) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds htCD) fun τ hτ ↦
      timeConv_extend_eq hδ0 hδd ht_lo ht_hi hg (mollifierScaled_continuous δ)
        (fun _ ↦ mollifierScaled_eq_zero hδ0) (Ioo_subset_Icc_self hτ)
  have hval := timeConv_extend_eq hδ0 hδd ht_lo ht_hi hg (mollifierScaledDeriv_continuous δ)
    (fun _ ↦ mollifierScaledDeriv_eq_zero hδ0) (Ioo_subset_Icc_self htCD)
  rw [hval] at hder
  exact hder.congr_of_eventuallyEq hev.symm

private lemma timeConv_hasDerivWithinAt_x {N : ℕ} {T ℓ t₀ d δ : ℝ}
    (hδ0 : 0 < δ) (hδd : δ < d) (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    {g gx : ℝ → ℝ → (Fin N → ℂ)}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hgx : ContinuousOn (Function.uncurry gx) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hdiff : ∀ τ ∈ Icc 0 T, ∀ x ∈ Ioo 0 ℓ, HasDerivAt (fun y ↦ g τ y) (gx τ x) x)
    {k : ℝ → ℝ} (hk : Continuous k)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun y ↦ ∫ s in (-δ)..δ, k s • g (t - s) y)
      (∫ s in (-δ)..δ, k s • gx (t - s) x) (Icc 0 ℓ) x := by
  have hmaps : ∀ y ∈ Icc 0 ℓ, ∀ s ∈ Icc (-δ) δ, (t - s, y) ∈ Icc 0 T ×ˢ Icc 0 ℓ :=
    fun y hy s hs ↦ ⟨⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩, hy⟩
  have hF : ContinuousOn (Function.uncurry fun y s ↦ k s • g (t - s) y)
      (Icc 0 ℓ ×ˢ Icc (-δ) δ) :=
    (hk.comp continuous_snd).continuousOn.smul
      (hg.comp (Continuous.prodMk (continuous_const.sub continuous_snd) continuous_fst).continuousOn
        fun ⟨y, s⟩ ⟨hy, hs⟩ ↦ hmaps y hy s hs)
  have hF' : ContinuousOn (Function.uncurry fun y s ↦ k s • gx (t - s) y)
      (Icc 0 ℓ ×ˢ Icc (-δ) δ) :=
    (hk.comp continuous_snd).continuousOn.smul
      (hgx.comp (Continuous.prodMk (continuous_const.sub continuous_snd)
        continuous_fst).continuousOn fun ⟨y, s⟩ ⟨hy, hs⟩ ↦ hmaps y hy s hs)
  refine hasDerivWithinAt_Icc_of_hasDerivAt_Ioo
    (continuousOn_intervalIntegral isCompact_Icc (by linarith) hF)
    (continuousOn_intervalIntegral isCompact_Icc (by linarith) hF') (fun y hy ↦ ?_) hx
  exact hasDerivAt_intervalIntegral_of_continuousOn (by linarith) hF hF'
    (fun s hs y' hy' ↦ (hdiff (t - s) (hmaps y' (Ioo_subset_Icc_self hy') s hs).1 y' hy').const_smul
      (k s)) hy

section MollifyProperties

variable {N : ℕ} {T ℓ t₀ d δ : ℝ} {w : ℝ → ℝ → (Fin N → ℂ)}

theorem timeMollify_continuousOn (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w) :
    ContinuousOn (Function.uncurry fun t x ↦ timeMollify w δ t x)
      (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) :=
  timeConv_continuousOn hδ0 hδd ht_lo ht_hi hw.continuousOn (mollifierScaled_continuous δ)

theorem timeMollifyDt_continuousOn (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w) :
    ContinuousOn (Function.uncurry fun t x ↦ timeMollifyDt w δ t x)
      (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) :=
  timeConv_continuousOn hδ0 hδd ht_lo ht_hi hw.continuousOn (mollifierScaledDeriv_continuous δ)

theorem timeMollifyDx_continuousOn (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w) :
    ContinuousOn (Function.uncurry fun t x ↦ timeMollifyDx ℓ w δ t x)
      (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) :=
  timeConv_continuousOn hδ0 hδd ht_lo ht_hi hw.continuousOn_dx (mollifierScaled_continuous δ)

theorem timeMollifyDxx_continuousOn (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w) :
    ContinuousOn (Function.uncurry fun t x ↦ timeMollifyDxx ℓ w δ t x)
      (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) :=
  timeConv_continuousOn hδ0 hδd ht_lo ht_hi hw.continuousOn_dxx
    (mollifierScaled_continuous δ)

theorem timeMollifyDtx_continuousOn (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w) :
    ContinuousOn (Function.uncurry fun t x ↦ timeMollifyDtx ℓ w δ t x)
      (Icc (t₀ - d) (t₀ + d) ×ˢ Icc 0 ℓ) :=
  timeConv_continuousOn hδ0 hδd ht_lo ht_hi hw.continuousOn_dx
    (mollifierScaledDeriv_continuous δ)

theorem timeMollify_hasDerivWithinAt_t (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun τ ↦ timeMollify w δ τ x) (timeMollifyDt w δ t x)
      (Icc (t₀ - d) (t₀ + d)) t :=
  (timeConv_hasDerivAt_t hδ0 hδd ht_lo ht_hi
    (hw.continuousOn.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
      (fun _ hτ ↦ ⟨hτ, hx⟩)) ht).hasDerivWithinAt

theorem timeMollifyDx_hasDerivWithinAt_t (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun τ ↦ timeMollifyDx ℓ w δ τ x) (timeMollifyDtx ℓ w δ t x)
      (Icc (t₀ - d) (t₀ + d)) t :=
  (timeConv_hasDerivAt_t hδ0 hδd ht_lo ht_hi
    (hw.continuousOn_dx.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
      (fun _ hτ ↦ ⟨hτ, hx⟩)) ht).hasDerivWithinAt

theorem timeMollify_hasDerivWithinAt_x (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun y ↦ timeMollify w δ t y) (timeMollifyDx ℓ w δ t x) (Icc 0 ℓ) x :=
  timeConv_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw.continuousOn hw.continuousOn_dx
    (fun _ hτ _ hy ↦ hw.hasDerivAt_x hτ hy) (mollifierScaled_continuous δ) ht hx

theorem timeMollifyDx_hasDerivWithinAt_x (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun y ↦ timeMollifyDx ℓ w δ t y) (timeMollifyDxx ℓ w δ t x) (Icc 0 ℓ) x :=
  timeConv_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw.continuousOn_dx hw.continuousOn_dxx
    (fun _ hτ _ hy ↦ hw.hasDerivAt_dx hτ hy) (mollifierScaled_continuous δ) ht hx

theorem timeMollifyDt_hasDerivWithinAt_x (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun y ↦ timeMollifyDt w δ t y) (timeMollifyDtx ℓ w δ t x) (Icc 0 ℓ) x :=
  timeConv_hasDerivWithinAt_x hδ0 hδd ht_lo ht_hi hw.continuousOn hw.continuousOn_dx
    (fun _ hτ _ hy ↦ hw.hasDerivAt_x hτ hy) (mollifierScaledDeriv_continuous δ) ht hx

theorem timeMollifyDt_eq_integral_dt (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hw : IsC12On T ℓ w)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    timeMollifyDt w δ t x = ∫ τ in (-δ)..δ, mollifierScaled δ τ • dt T w (t - τ) x := by
  have hmem : ∀ τ ∈ Icc (-δ) δ, t - τ ∈ Ioo 0 T := fun τ hτ ↦
    ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩
  have hv : ∀ τ ∈ uIcc (-δ) δ, HasDerivAt (fun s ↦ w (t - s) x) (-dt T w (t - τ) x) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (-δ) δ := by simpa [uIcc_of_le (by linarith : -δ ≤ δ)] using hτ
    have hcomp := (hw.hasDerivAt_t (hmem τ hτ') hx).scomp τ ((hasDerivAt_id' τ).const_sub t)
    simpa only [Function.comp_def, neg_one_smul] using hcomp
  have hv' : IntervalIntegrable (fun τ ↦ -dt T w (t - τ) x) volume (-δ) δ :=
    (hw.continuousOn_dt.comp ((continuous_const.sub continuous_id).prodMk
      continuous_const).continuousOn
      (fun τ hτ ↦ ⟨Ioo_subset_Icc_self (hmem τ hτ), hx⟩)).neg.intervalIntegrable_of_Icc
      (by linarith)
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (fun τ _ ↦ mollifierScaled_hasDerivAt δ τ) hv
    ((mollifierScaledDeriv_continuous δ).intervalIntegrable _ _) hv'
  rw [mollifierScaled_eq_zero hδ0 (by rw [abs_of_pos hδ0]),
    mollifierScaled_eq_zero hδ0 (by rw [abs_neg, abs_of_pos hδ0]),
    zero_smul, zero_smul, sub_zero, zero_sub] at hibp
  have hneg : ∫ τ in (-δ)..δ, mollifierScaled δ τ • (-dt T w (t - τ) x) =
      -(∫ τ in (-δ)..δ, mollifierScaled δ τ • dt T w (t - τ) x) := by
    simp_rw [smul_neg, intervalIntegral.integral_neg]
  rw [hneg] at hibp
  exact (neg_inj.mp hibp).symm

theorem timeMollify_pde {σ : ℂ} (hT : 0 < T) (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hQ : IsC0MatrixOn ℓ Q)
    (hw : IsC12On T ℓ w)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q w t x = 0)
    {t x : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) (hx : x ∈ Icc 0 ℓ) :
    σ • timeMollifyDt w δ t x - timeMollifyDxx ℓ w δ t x + Q x *ᵥ timeMollify w δ t x = 0 := by
  have hsol_icc := evolutionOp_eqOn_Icc_of_Ioo hT hℓ hQ hw hsol
  have hmem : ∀ τ ∈ Icc (-δ) δ, t - τ ∈ Icc 0 T := fun τ hτ ↦
    ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩
  have hint_fn : ∀ g : ℝ → ℝ → (Fin N → ℂ),
      ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 ℓ) →
      IntervalIntegrable (fun τ ↦ mollifierScaled δ τ • g (t - τ) x) volume (-δ) δ :=
    fun _ hg ↦ ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      ((mollifierScaled_continuous δ).continuousOn.smul
        (hg.comp ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
          (fun τ hτ ↦ ⟨hmem τ hτ, hx⟩)))
  have hint_dt := hint_fn (dt T w) hw.continuousOn_dt
  have hint_dxx := hint_fn (dxx ℓ w) hw.continuousOn_dxx
  have hint_w := hint_fn w hw.continuousOn
  have hint_mul : IntervalIntegrable (fun τ ↦ mollifierScaled δ τ • (Q x *ᵥ w (t - τ) x))
      volume (-δ) δ := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      ((mollifierScaled_continuous δ).continuousOn.smul (continuousOn_pi.mpr fun k ↦ ?_))
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (continuousOn_const.mul ((continuousOn_pi.mp hw.continuousOn a).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
      (fun τ hτ ↦ ⟨hmem τ hτ, hx⟩))).add ih
  have hmul_int : ∫ τ in (-δ)..δ, mollifierScaled δ τ • (Q x *ᵥ w (t - τ) x) =
      Q x *ᵥ timeMollify w δ t x := by
    ext i
    let L : (Fin N → ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i
    change L (∫ τ in (-δ)..δ, mollifierScaled δ τ • (Q x *ᵥ w (t - τ) x)) =
      (Q x *ᵥ timeMollify w δ t x) i
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm L hint_mul]
    simp only [L, ContinuousLinearMap.proj_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Complex.real_smul, Finset.mul_sum]
    have hsum_int : ∀ s : Finset (Fin N),
        (∫ τ in (-δ)..δ, ∑ j ∈ s, (mollifierScaled δ τ : ℂ) * (Q x i j * w (t - τ) x j)) =
          ∑ j ∈ s, Q x i j * timeMollify w δ t x j := by
      intro s
      refine Finset.induction_on s (by simp) fun j s' hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      have hj_int : IntervalIntegrable
          (fun τ ↦ (mollifierScaled δ τ : ℂ) * (Q x i j * w (t - τ) x j)) volume (-δ) δ :=
        ContinuousOn.intervalIntegrable_of_Icc (by linarith)
          ((Complex.continuous_ofReal.comp (mollifierScaled_continuous δ)).continuousOn.mul
            (continuousOn_const.mul ((continuousOn_pi.mp hw.continuousOn j).comp
              ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
              (fun τ hτ ↦ ⟨hmem τ hτ, hx⟩))))
      have hs_int : IntervalIntegrable
          (fun τ ↦ ∑ k ∈ s', (mollifierScaled δ τ : ℂ) * (Q x i k * w (t - τ) x k))
          volume (-δ) δ := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
        refine Finset.induction_on s' (by simpa using continuousOn_const) fun a s'' ha ihs ↦ ?_
        simp only [Finset.sum_insert ha]
        exact ((Complex.continuous_ofReal.comp (mollifierScaled_continuous δ)).continuousOn.mul
          (continuousOn_const.mul ((continuousOn_pi.mp hw.continuousOn a).comp
            ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
            (fun τ hτ ↦ ⟨hmem τ hτ, hx⟩)))).add ihs
      rw [intervalIntegral.integral_add hj_int hs_int, ih]
      congr 1
      have hcomm : ∀ τ : ℝ, (mollifierScaled δ τ : ℂ) * (Q x i j * w (t - τ) x j) =
          Q x i j * ((mollifierScaled δ τ : ℂ) * w (t - τ) x j) := fun τ ↦ by ring
      simp_rw [hcomm, intervalIntegral.integral_const_mul]
      congr 1
      let Lj : (Fin N → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) j
      change _ = Lj (timeMollify w δ t x)
      rw [timeMollify, ← ContinuousLinearMap.intervalIntegral_comp_comm Lj hint_w]
      simp [Lj, Complex.real_smul]
    exact hsum_int Finset.univ
  rw [timeMollifyDt_eq_integral_dt hδ0 hδd ht_lo ht_hi hw ht hx]
  have hsmul : σ • ∫ τ in (-δ)..δ, mollifierScaled δ τ • dt T w (t - τ) x =
      ∫ τ in (-δ)..δ, σ • (mollifierScaled δ τ • dt T w (t - τ) x) :=
    (((σ • ContinuousLinearMap.id ℂ (Fin N → ℂ)).restrictScalars ℝ).intervalIntegral_comp_comm
      hint_dt).symm
  unfold timeMollifyDxx
  rw [hsmul, ← hmul_int, ← intervalIntegral.integral_sub
    (f := fun τ ↦ σ • (mollifierScaled δ τ • dt T w (t - τ) x)) (hint_dt.smul σ) hint_dxx]
  have hadd := intervalIntegral.integral_add
    (f := fun τ ↦ σ • (mollifierScaled δ τ • dt T w (t - τ) x) -
      mollifierScaled δ τ • dxx ℓ w (t - τ) x)
    (g := fun τ ↦ mollifierScaled δ τ • (Q x *ᵥ w (t - τ) x))
    ((hint_dt.smul σ).sub hint_dxx) hint_mul
  rw [← hadd]
  rw [← intervalIntegral.integral_zero (a := -δ) (b := δ) (E := Fin N → ℂ) (μ := volume)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc (-δ) δ := by simpa [uIcc_of_le (by linarith : -δ ≤ δ)] using hτ
  have hev := hsol_icc (t - τ) (hmem τ hτ') x hx
  rw [evolutionOp_def] at hev
  rw [smul_comm σ (mollifierScaled δ τ), ← smul_sub, ← smul_add, hev, smul_zero]

theorem timeMollify_zero_left (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    (hdir : ∀ t ∈ Ioo 0 T, w t 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) :
    timeMollify w δ t 0 = 0 := by
  unfold timeMollify
  rw [← intervalIntegral.integral_zero (a := -δ) (b := δ) (E := Fin N → ℂ) (μ := volume)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc (-δ) δ := by simpa [uIcc_of_le (by linarith : -δ ≤ δ)] using hτ
  rw [hdir (t - τ) ⟨by linarith [ht.1, hτ'.2], by linarith [ht.2, hτ'.1]⟩, smul_zero]

theorem timeMollifyDx_zero_left (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T)
    (hneu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (t₀ - d) (t₀ + d)) :
    timeMollifyDx ℓ w δ t 0 = 0 := by
  unfold timeMollifyDx
  rw [← intervalIntegral.integral_zero (a := -δ) (b := δ) (E := Fin N → ℂ) (μ := volume)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc (-δ) δ := by simpa [uIcc_of_le (by linarith : -δ ≤ δ)] using hτ
  rw [hneu (t - τ) ⟨by linarith [ht.1, hτ'.2], by linarith [ht.2, hτ'.1]⟩, smul_zero]

theorem norm_sub_timeMollify_le {x ε : ℝ} (hδ0 : 0 < δ) (hδd : δ < d)
    (ht_lo : 0 < t₀ - 2 * d) (ht_hi : t₀ + 2 * d < T) (hx : x ∈ Icc 0 ℓ)
    (hw : IsC12On T ℓ w)
    (hclose : ∀ τ ∈ Icc (-δ) δ, ‖w (t₀ - τ) x - w t₀ x‖ ≤ ε) :
    ‖timeMollify w δ t₀ x - w t₀ x‖ ≤ ε := by
  have h1 : w t₀ x = ∫ τ in (-δ)..δ, mollifierScaled δ τ • w t₀ x := by
    rw [intervalIntegral.integral_smul_const, mollifierScaled_integral hδ0, one_smul]
  have hint1 : IntervalIntegrable (fun τ ↦ mollifierScaled δ τ • w (t₀ - τ) x) volume (-δ) δ :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      ((mollifierScaled_continuous δ).continuousOn.smul
        (hw.continuousOn.comp (Continuous.prodMk (continuous_const.sub continuous_id)
          continuous_const).continuousOn
          fun τ hτ ↦ ⟨⟨by dsimp; linarith [hτ.2], by dsimp; linarith [hτ.1]⟩, hx⟩))
  have hint2 : IntervalIntegrable (fun τ ↦ mollifierScaled δ τ • w t₀ x) volume (-δ) δ :=
    ((mollifierScaled_continuous δ).smul continuous_const).intervalIntegrable _ _
  rw [timeMollify, h1, ← intervalIntegral.integral_sub hint1 hint2]
  simp_rw [← smul_sub]
  calc ‖∫ τ in (-δ)..δ, mollifierScaled δ τ • (w (t₀ - τ) x - w t₀ x)‖
      ≤ ∫ τ in (-δ)..δ, ‖mollifierScaled δ τ • (w (t₀ - τ) x - w t₀ x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ τ in (-δ)..δ, mollifierScaled δ τ * ε := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun τ hτ ↦ ?_
        · exact ((hint1.sub hint2).congr (fun τ _ ↦ by simp [smul_sub])).norm
        · exact ((mollifierScaled_continuous δ).mul continuous_const).intervalIntegrable _ _
        · rw [norm_smul, Real.norm_of_nonneg (mollifierScaled_nonneg hδ0 τ)]
          exact mul_le_mul_of_nonneg_left (hclose τ hτ) (mollifierScaled_nonneg hδ0 τ)
    _ = ε := by
        rw [intervalIntegral.integral_mul_const, mollifierScaled_integral hδ0, one_mul]

end MollifyProperties

end TimeMollification

/-! ### 4. Quintic Hermite Cutoffs in Time and Space -/

section QuinticHermite

/-- Quintic Hermite transition polynomial `1 - 10 u³ + 15 u⁴ - 6 u⁵` on `[0, 1]`,
equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
def hermite5 (u : ℝ) : ℝ :=
  1 - 10 * (max 0 (min 1 u)) ^ 3 + 15 * (max 0 (min 1 u)) ^ 4 - 6 * (max 0 (min 1 u)) ^ 5

/-- First derivative `-30 u² (1 - u)²` on `[0, 1]`, `0` outside. -/
def hermite5Deriv (u : ℝ) : ℝ :=
  -30 * (max 0 (min 1 u)) ^ 2 * (1 - max 0 (min 1 u)) ^ 2

/-- Second derivative `-60 u + 180 u² - 120 u³` on `[0, 1]`, `0` outside. -/
def hermite5Deriv2 (u : ℝ) : ℝ :=
  -60 * max 0 (min 1 u) + 180 * (max 0 (min 1 u)) ^ 2 - 120 * (max 0 (min 1 u)) ^ 3

private lemma clamp01_eq_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : max 0 (min 1 u) = u := by
  rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma clamp01_eq_zero {u : ℝ} (hu : u ≤ 0) : max 0 (min 1 u) = 0 := by
  rw [min_eq_right (by linarith), max_eq_left hu]

private lemma clamp01_eq_one {u : ℝ} (hu : 1 ≤ u) : max 0 (min 1 u) = 1 := by
  rw [min_eq_left hu, max_eq_right (by norm_num)]

theorem hermite5_eq_one {u : ℝ} (hu : u ≤ 0) : hermite5 u = 1 := by
  unfold hermite5; rw [clamp01_eq_zero hu]; norm_num

theorem hermite5_eq_zero {u : ℝ} (hu : 1 ≤ u) : hermite5 u = 0 := by
  unfold hermite5; rw [clamp01_eq_one hu]; norm_num

theorem hermite5Deriv_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : hermite5Deriv u = 0 := by
  unfold hermite5Deriv; rw [clamp01_eq_zero hu]; norm_num

theorem hermite5Deriv_eq_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : hermite5Deriv u = 0 := by
  unfold hermite5Deriv; rw [clamp01_eq_one hu]; norm_num

theorem hermite5Deriv2_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : hermite5Deriv2 u = 0 := by
  unfold hermite5Deriv2; rw [clamp01_eq_zero hu]; norm_num

theorem hermite5Deriv2_eq_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : hermite5Deriv2 u = 0 := by
  unfold hermite5Deriv2; rw [clamp01_eq_one hu]; norm_num

theorem hermite5_continuous : Continuous hermite5 := by unfold hermite5; fun_prop

theorem hermite5Deriv_continuous : Continuous hermite5Deriv := by unfold hermite5Deriv; fun_prop

theorem hermite5Deriv2_continuous : Continuous hermite5Deriv2 := by unfold hermite5Deriv2; fun_prop

private lemma hermite5Poly_hasDerivAt (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5)
      (-30 * u ^ 2 * (1 - u) ^ 2) u := by
  have h1 := (((hasDerivAt_id' u).fun_pow 3).const_mul 10).const_sub (1 : ℝ)
  have h2 := (h1.fun_add (((hasDerivAt_id' u).fun_pow 4).const_mul 15)).fun_sub
    (((hasDerivAt_id' u).fun_pow 5).const_mul 6)
  convert h2 using 1
  ring

private lemma hermite5PolyDeriv_hasDerivAt (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -30 * x ^ 2 * (1 - x) ^ 2)
      (-60 * u + 180 * u ^ 2 - 120 * u ^ 3) u := by
  have h1 := (((hasDerivAt_id' u).fun_pow 2).const_mul (-30 : ℝ)).fun_mul
    (((hasDerivAt_id' u).const_sub (1 : ℝ)).fun_pow 2)
  convert h1 using 1
  ring

theorem hermite5_hasDerivAt (u : ℝ) : HasDerivAt hermite5 (hermite5Deriv u) u := by
  refine piecewise_hasDerivAt_Icc (a := 0) (b := 1) (va := 1) (vb := 0) zero_lt_one
    hermite5Poly_hasDerivAt (by ring) (by ring)
    (fun _ h ↦ hermite5_eq_one h)
    (fun v hv ↦ by unfold hermite5; rw [clamp01_eq_of_mem hv])
    (fun _ h ↦ hermite5_eq_zero h)
    (fun _ h ↦ hermite5Deriv_eq_zero_of_le h)
    (fun v hv ↦ by unfold hermite5Deriv; rw [clamp01_eq_of_mem hv])
    (fun _ h ↦ hermite5Deriv_eq_zero_of_ge h) u

theorem hermite5Deriv_hasDerivAt (u : ℝ) : HasDerivAt hermite5Deriv (hermite5Deriv2 u) u := by
  refine piecewise_hasDerivAt_Icc (a := 0) (b := 1) (va := 0) (vb := 0) zero_lt_one
    hermite5PolyDeriv_hasDerivAt (by ring) (by ring)
    (fun _ h ↦ hermite5Deriv_eq_zero_of_le h)
    (fun v hv ↦ by unfold hermite5Deriv; rw [clamp01_eq_of_mem hv])
    (fun _ h ↦ hermite5Deriv_eq_zero_of_ge h)
    (fun _ h ↦ hermite5Deriv2_eq_zero_of_le h)
    (fun v hv ↦ by unfold hermite5Deriv2; rw [clamp01_eq_of_mem hv])
    (fun _ h ↦ hermite5Deriv2_eq_zero_of_ge h) u

/-- Smooth temporal cutoff equal to `1` on `[t₀ - d / 2, t₀ + d / 2]` and `0` outside
`(t₀ - d, t₀ + d)`. -/
def timeCutoff (t₀ d t : ℝ) : ℝ :=
  hermite5 (((t - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4))

/-- First derivative of `timeCutoff t₀ d`. -/
def timeCutoffDeriv (t₀ d t : ℝ) : ℝ :=
  (2 * (t - t₀) / (3 * d ^ 2 / 4)) *
    hermite5Deriv (((t - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4))

theorem timeCutoff_hasDerivAt (t₀ d t : ℝ) :
    HasDerivAt (timeCutoff t₀ d) (timeCutoffDeriv t₀ d t) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ ((τ - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4))
      (2 * (t - t₀) / (3 * d ^ 2 / 4)) t := by
    have hsq := ((((hasDerivAt_id' t).sub_const t₀).fun_pow 2).sub_const ((d / 2) ^ 2)).div_const
      (3 * d ^ 2 / 4)
    convert hsq using 1
    ring
  change HasDerivAt (fun τ ↦ hermite5 (((τ - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4)))
    (timeCutoffDeriv t₀ d t) t
  convert (hermite5_hasDerivAt (((t - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4))).comp t harg
    using 1
  · rfl
  · unfold timeCutoffDeriv; ring

theorem timeCutoff_continuous (t₀ d : ℝ) : Continuous (timeCutoff t₀ d) :=
  continuous_iff_continuousAt.mpr fun t ↦ (timeCutoff_hasDerivAt t₀ d t).continuousAt

theorem timeCutoffDeriv_continuous (t₀ d : ℝ) : Continuous (timeCutoffDeriv t₀ d) := by
  unfold timeCutoffDeriv
  exact ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).mul
    (hermite5Deriv_continuous.comp
      ((((continuous_id.sub continuous_const).pow 2).sub continuous_const).div_const _))

theorem timeCutoff_eq_one {t₀ d t : ℝ} (hd : 0 < d) (ht : |t - t₀| ≤ d / 2) :
    timeCutoff t₀ d t = 1 := by
  refine hermite5_eq_one (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have hsq : (t - t₀) ^ 2 ≤ (d / 2) ^ 2 :=
    sq_le_sq.mpr (ht.trans_eq (abs_of_pos (by positivity)).symm)
  linarith

theorem timeCutoffDeriv_eq_zero_of_le {t₀ d t : ℝ} (hd : 0 < d) (ht : |t - t₀| ≤ d / 2) :
    timeCutoffDeriv t₀ d t = 0 := by
  unfold timeCutoffDeriv
  have hle : ((t - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hsq : (t - t₀) ^ 2 ≤ (d / 2) ^ 2 :=
      sq_le_sq.mpr (ht.trans_eq (abs_of_pos (by positivity)).symm)
    linarith
  rw [hermite5Deriv_eq_zero_of_le hle, mul_zero]

theorem timeCutoff_eq_zero {t₀ d t : ℝ} (hd : 0 < d) (ht : d ≤ |t - t₀|) :
    timeCutoff t₀ d t = 0 := by
  refine hermite5_eq_zero ((one_le_div (by positivity)).mpr ?_)
  have hsq : d ^ 2 ≤ (t - t₀) ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact ht)
  linarith

theorem timeCutoffDeriv_eq_zero_of_ge {t₀ d t : ℝ} (hd : 0 < d) (ht : d ≤ |t - t₀|) :
    timeCutoffDeriv t₀ d t = 0 := by
  unfold timeCutoffDeriv
  have hge : 1 ≤ ((t - t₀) ^ 2 - (d / 2) ^ 2) / (3 * d ^ 2 / 4) := by
    refine (one_le_div (by positivity)).mpr ?_
    have hsq : d ^ 2 ≤ (t - t₀) ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact ht)
    linarith
  rw [hermite5Deriv_eq_zero_of_ge hge, mul_zero]

/-- Smooth spatial cutoff equal to `1` on `(-∞, ℓ₁]` and `0` on `[ℓ₂, ∞)`. -/
def spaceCutoff (ℓ₁ ℓ₂ x : ℝ) : ℝ :=
  hermite5 ((x - ℓ₁) / (ℓ₂ - ℓ₁))

/-- First derivative of `spaceCutoff ℓ₁ ℓ₂`. -/
def spaceCutoffDeriv (ℓ₁ ℓ₂ x : ℝ) : ℝ :=
  (ℓ₂ - ℓ₁)⁻¹ * hermite5Deriv ((x - ℓ₁) / (ℓ₂ - ℓ₁))

/-- Second derivative of `spaceCutoff ℓ₁ ℓ₂`. -/
def spaceCutoffDeriv2 (ℓ₁ ℓ₂ x : ℝ) : ℝ :=
  (ℓ₂ - ℓ₁)⁻¹ ^ 2 * hermite5Deriv2 ((x - ℓ₁) / (ℓ₂ - ℓ₁))

theorem spaceCutoff_hasDerivAt (ℓ₁ ℓ₂ x : ℝ) :
    HasDerivAt (spaceCutoff ℓ₁ ℓ₂) (spaceCutoffDeriv ℓ₁ ℓ₂ x) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ (y - ℓ₁) / (ℓ₂ - ℓ₁)) (ℓ₂ - ℓ₁)⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' x).sub_const ℓ₁).mul_const (ℓ₂ - ℓ₁)⁻¹
  change HasDerivAt (fun y ↦ hermite5 ((y - ℓ₁) / (ℓ₂ - ℓ₁))) (spaceCutoffDeriv ℓ₁ ℓ₂ x) x
  convert (hermite5_hasDerivAt ((x - ℓ₁) / (ℓ₂ - ℓ₁))).comp x harg using 1
  · rfl
  · unfold spaceCutoffDeriv; ring

theorem spaceCutoffDeriv_hasDerivAt (ℓ₁ ℓ₂ x : ℝ) :
    HasDerivAt (spaceCutoffDeriv ℓ₁ ℓ₂) (spaceCutoffDeriv2 ℓ₁ ℓ₂ x) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ (y - ℓ₁) / (ℓ₂ - ℓ₁)) (ℓ₂ - ℓ₁)⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' x).sub_const ℓ₁).mul_const (ℓ₂ - ℓ₁)⁻¹
  have hc := ((hermite5Deriv_hasDerivAt ((x - ℓ₁) / (ℓ₂ - ℓ₁))).comp x harg).const_mul (ℓ₂ - ℓ₁)⁻¹
  change HasDerivAt (fun y ↦ (ℓ₂ - ℓ₁)⁻¹ * hermite5Deriv ((y - ℓ₁) / (ℓ₂ - ℓ₁)))
    (spaceCutoffDeriv2 ℓ₁ ℓ₂ x) x
  convert hc using 1
  · rfl
  · unfold spaceCutoffDeriv2; ring

theorem spaceCutoff_continuous (ℓ₁ ℓ₂ : ℝ) : Continuous (spaceCutoff ℓ₁ ℓ₂) :=
  continuous_iff_continuousAt.mpr fun x ↦ (spaceCutoff_hasDerivAt ℓ₁ ℓ₂ x).continuousAt

theorem spaceCutoffDeriv_continuous (ℓ₁ ℓ₂ : ℝ) : Continuous (spaceCutoffDeriv ℓ₁ ℓ₂) :=
  continuous_iff_continuousAt.mpr fun x ↦ (spaceCutoffDeriv_hasDerivAt ℓ₁ ℓ₂ x).continuousAt

theorem spaceCutoffDeriv2_continuous (ℓ₁ ℓ₂ : ℝ) : Continuous (spaceCutoffDeriv2 ℓ₁ ℓ₂) := by
  unfold spaceCutoffDeriv2
  exact continuous_const.mul
    (hermite5Deriv2_continuous.comp ((continuous_id.sub continuous_const).div_const _))

theorem spaceCutoff_eq_one {ℓ₁ ℓ₂ x : ℝ} (hℓ : ℓ₁ < ℓ₂) (hx : x ≤ ℓ₁) :
    spaceCutoff ℓ₁ ℓ₂ x = 1 :=
  hermite5_eq_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hℓ).le)

theorem spaceCutoffDeriv_eq_zero_of_le {ℓ₁ ℓ₂ x : ℝ} (hℓ : ℓ₁ < ℓ₂) (hx : x ≤ ℓ₁) :
    spaceCutoffDeriv ℓ₁ ℓ₂ x = 0 := by
  unfold spaceCutoffDeriv
  rw [hermite5Deriv_eq_zero_of_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hℓ).le), mul_zero]

theorem spaceCutoffDeriv2_eq_zero_of_le {ℓ₁ ℓ₂ x : ℝ} (hℓ : ℓ₁ < ℓ₂) (hx : x ≤ ℓ₁) :
    spaceCutoffDeriv2 ℓ₁ ℓ₂ x = 0 := by
  unfold spaceCutoffDeriv2
  rw [hermite5Deriv2_eq_zero_of_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hℓ).le), mul_zero]

theorem spaceCutoff_eq_zero {ℓ₁ ℓ₂ x : ℝ} (hℓ : ℓ₁ < ℓ₂) (hx : ℓ₂ ≤ x) :
    spaceCutoff ℓ₁ ℓ₂ x = 0 :=
  hermite5_eq_zero ((one_le_div (sub_pos.mpr hℓ)).mpr (by linarith))

theorem spaceCutoffDeriv_eq_zero_of_ge {ℓ₁ ℓ₂ x : ℝ} (hℓ : ℓ₁ < ℓ₂) (hx : ℓ₂ ≤ x) :
    spaceCutoffDeriv ℓ₁ ℓ₂ x = 0 := by
  unfold spaceCutoffDeriv
  rw [hermite5Deriv_eq_zero_of_ge ((one_le_div (sub_pos.mpr hℓ)).mpr (by linarith)), mul_zero]

theorem spaceCutoffDeriv2_eq_zero_of_ge {ℓ₁ ℓ₂ x : ℝ} (hℓ : ℓ₁ < ℓ₂) (hx : ℓ₂ ≤ x) :
    spaceCutoffDeriv2 ℓ₁ ℓ₂ x = 0 := by
  unfold spaceCutoffDeriv2
  rw [hermite5Deriv2_eq_zero_of_ge ((one_le_div (sub_pos.mpr hℓ)).mpr (by linarith)), mul_zero]

end QuinticHermite

end Papers.arxiv_2407_12205
