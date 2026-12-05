module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_11902.FourierDirichletKernel
public import Papers.arxiv_2404_11902.HilbertPolyaSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2404_11902.ZetaInvFourier
import Papers.arxiv_2404_11902.ZetaInvL1
import Papers.arxiv_2404_11902.ZetaInvMellin

/-!
# Pointwise Fourier–Dirichlet Inversion Limit on $\mathcal{H}_-$ (`thm1.1`)

This module formalizes Theorem 1.1 of Xian-Jin Li, *"On the spectrum of a
differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`):

* `fourier_dirichlet_error_decomp`: exact decomposition of
  $$\frac{1}{x} \sum_{m=1}^l \mathfrak{F} Z^{-1}F\left(\frac{m}{x}\right)
    - \delta_{l, F}(x) - F(x)$$
  into the three oscillatory error integrals (`eq3.5` in the paper).
* `thm1_1`: for every $F \in \mathcal{H}_-$ and $x > 0$,
  $$\lim_{l \to \infty} \left(\frac{1}{x} \sum_{m=1}^l \mathfrak{F} Z^{-1}F\left(\frac{m}{x}\right)
    - \delta_{l, F}(x)\right) = F(x).$$
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology

namespace Papers.arxiv_2404_11902

private lemma integrableOn_sinc_mul {f : ℝ → ℂ} {x : ℝ}
    (hfx_int : Integrable (fun t : ℝ ↦ f (x * t))) (l : ℕ) :
    IntegrableOn (fun t : ℝ ↦ f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hcont_sinc : Continuous (fun t : ℝ ↦
      ((((2 * (l : ℝ) + 1) / Real.pi) * sincPi ((2 * (l : ℝ) + 1) * t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (contDiff_sincPi.continuous.comp
        (continuous_const.mul continuous_id)))
  have hbdd := hfx_int.mul_bdd hcont_sinc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * (l : ℝ) + 1) / Real.pi), sincPi_def,
        abs_mul, abs_of_pos Real.pi_pos]
      have hint_le : |∫ u in (0 : ℝ)..1, Real.cos (Real.pi * ((2 * (l : ℝ) + 1) * t) * u)| ≤ 1 := by
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          ((by fun_prop : Continuous fun u : ℝ ↦
            |Real.cos (Real.pi * ((2 * (l : ℝ) + 1) * t) * u)|).intervalIntegrable 0 1)
          intervalIntegrable_const (fun u _ ↦ Real.abs_cos_le_one _)
        simpa using hmono
      calc ((2 * (l : ℝ) + 1) / Real.pi) *
            (Real.pi * |∫ u in (0 : ℝ)..1, Real.cos (Real.pi * ((2 * (l : ℝ) + 1) * t) * u)|)
          ≤ ((2 * (l : ℝ) + 1) / Real.pi) * (Real.pi * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hint_le Real.pi_pos.le) (by positivity)
        _ = 2 * (l : ℝ) + 1 := by field_simp [Real.pi_ne_zero])
  refine hbdd.integrableOn.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  congr 2
  have hne : (2 * (l : ℝ) + 1) * t ≠ 0 := by positivity
  have hc_ne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  rw [sincPi_eq_div hne]
  have hsin_eq : Real.sin (Real.pi * ((2 * (l : ℝ) + 1) * t)) =
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) := by congr 1; ring
  rw [hsin_eq]
  field_simp [ht.ne', Real.pi_ne_zero, hc_ne]

/-- Equation `(3.5)`: exact decomposition of the Fourier–Dirichlet inversion
discrepancy for any $F \in \mathcal{H}_-$ and $x > 0$. -/
theorem fourier_dirichlet_error_decomp {F : ℝ → ℂ} (hF : IsHMinus F) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l, fourier2Pi (zetaInv F) ((m : ℝ) / x)) -
      deltaF l F x - F x =
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (zetaInv F (x * t) * ((-cotPiDefect t : ℝ) : ℂ)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) -
    (∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv F (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
    dirichletRemainder (zetaInv F) l x := by
  let f : ℝ → ℂ := zetaInv F
  have hf_int : Integrable f volume := integrable_zetaInv_of_isHMinus hF
  have hf_even : ∀ t : ℝ, f (-t) = f t := zetaInv_neg F
  have hf_zero : (∫ t : ℝ, f t) = 0 := integral_zetaInv_eq_zero hF
  have hf_cont : ContinuousOn f (Set.Ioi 0) := continuousOn_zetaInv_Ioi hF
  have hf_sum : Summable (fun m : ℕ+ ↦ f ((m : ℝ) * x)) := summable_zetaInv_mul hF hx
  have hfx_int : Integrable (fun t : ℝ ↦ f (x * t)) volume := hf_int.comp_mul_left' hx.ne'
  have h31 := lem3_1 hf_int hf_even hf_zero hf_cont hx l hf_sum
  have hsum_fourier :
      (∑ m ∈ Finset.Icc 1 l, fourier2Pi f ((m : ℝ) / x)) =
        ∑ m ∈ Finset.Icc 1 l,
          ∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / x : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fourier2Pi_def, Complex.ofReal_div]
  change (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l, fourier2Pi f ((m : ℝ) / x)) - deltaF l F x - F x = _
  rw [hsum_fourier, h31, tsum_zetaInv_mul_eq hF hx]
  have hsinc_int := integrableOn_sinc_mul hfx_int l
  have hdelta_split : deltaF l F x =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
      ∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) := by
    rw [deltaF_apply_pos l F hx]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioi (1 / 2) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; rcases le_or_gt t (1 / 2) with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi (1 / 2)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
    change (∫ t in Set.Ioi (0 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) = _
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hsinc_int.mono_set (by rw [hunion]; exact Set.subset_union_left))
      (hsinc_int.mono_set (by rw [hunion]; exact Set.subset_union_right)),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hdelta_split]
  have hdir_int : IntervalIntegrable (fun t : ℝ ↦ f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))
      volume 0 (1 / 2) := by
    have hF_dir : Integrable (fun t : ℝ ↦ f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)) :=
      hfx_int.mul_bdd ((Complex.continuous_ofReal.comp
        (continuous_dirichletKernelSum l)).aestronglyMeasurable) (ae_of_all _ fun t ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs] using abs_dirichletKernelSum_le l t)
    refine hF_dir.intervalIntegrable.congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
      have habs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hge := two_le_abs_sin_pi_div ht.1.ne' habs_le
      intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
    change f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ) = _
    rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
  have hsinc_ivl : IntervalIntegrable (fun t : ℝ ↦ f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))
      volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (hsinc_int.mono_set Set.Ioc_subset_Ioi_self)
  have hmid_eq :
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) -
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (f (x * t) * ((-cotPiDefect t : ℝ) : ℂ)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub hdir_int hsinc_ivl]
    refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    have ht_le : |t| ≤ 1 / 2 := by rw [abs_of_pos ht.1]; exact ht.2
    rw [cotPiDefect_eq_sub ht_ne ht_le]
    push_cast
    ring
  calc (F x + (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
        dirichletRemainder f l x) -
        ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
        ∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) - F x
      = ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) -
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))) -
        (∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
        dirichletRemainder f l x := by ring
    _ = _ := by rw [hmid_eq]

private lemma tendsto_integral_sin_odd_multiple {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (fun l : ℕ ↦ ∫ t : ℝ,
      g t * ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
  let w : ℕ → ℝ := fun l ↦ (l : ℝ) + 1 / 2
  have hw_atTop : Tendsto w atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hw_neg_atBot : Tendsto (fun l : ℕ ↦ -w l) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hw_atTop
  have hpos_exp : Tendsto (fun l : ℕ ↦ ∫ t : ℝ, 𝐞 (-(t * (-w l))) • g t) atTop (𝓝 0) :=
    (Real.tendsto_integral_exp_smul_cocompact g).comp
      (hw_neg_atBot.mono_right atBot_le_cocompact)
  have hneg_exp : Tendsto (fun l : ℕ ↦ ∫ t : ℝ, 𝐞 (-(t * w l)) • g t) atTop (𝓝 0) :=
    (Real.tendsto_integral_exp_smul_cocompact g).comp
      (hw_atTop.mono_right atTop_le_cocompact)
  have hdiff := (hpos_exp.sub hneg_exp).div_const (2 * Complex.I)
  simp only [sub_zero, zero_div] at hdiff
  refine hdiff.congr fun l ↦ ?_
  have hint1 : Integrable (fun t : ℝ ↦ 𝐞 (-(t * (-w l))) • g t) volume :=
    (Real.fourierIntegral_convergent_iff (-w l)).mpr hg |>.congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [Real.inner_apply, mul_comm])
  have hint2 : Integrable (fun t : ℝ ↦ 𝐞 (-(t * w l)) • g t) volume :=
    (Real.fourierIntegral_convergent_iff (w l)).mpr hg |>.congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [Real.inner_apply, mul_comm])
  rw [← integral_sub hint1 hint2, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Circle.smul_def, Real.fourierChar_apply, Real.fourierChar_apply,
    smul_eq_mul, smul_eq_mul]
  have hθ : (2 * (l : ℝ) + 1) * Real.pi * t = 2 * Real.pi * (w l * t) := by
    dsimp [w]; ring
  rw [hθ, Complex.ofReal_sin, Complex.sin]
  have ha1 : ((2 * Real.pi * -(t * -w l) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (w l * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have ha2 : ((2 * Real.pi * -(t * w l) : ℝ) : ℂ) * Complex.I =
      -((2 * Real.pi * (w l * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ha1, ha2]
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- **Theorem 1.1**: for every $F \in \mathcal{H}_-$ and $x > 0$,
$$\lim_{l \to \infty} \left(\frac{1}{x} \sum_{m=1}^l \mathfrak{F} Z^{-1}F\left(\frac{m}{x}\right)
  - \delta_{l, F}(x)\right) = F(x).$$ -/
theorem thm1_1 {F : ℝ → ℂ} (hF : IsHMinus F) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun l : ℕ ↦
      (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l, fourier2Pi (zetaInv F) ((m : ℝ) / x)) -
        deltaF l F x)
      atTop (𝓝 (F x)) := by
  let f : ℝ → ℂ := zetaInv F
  have hf_int : Integrable f volume := integrable_zetaInv_of_isHMinus hF
  have hf_cont : ContinuousOn f (Set.Ioi 0) := continuousOn_zetaInv_Ioi hF
  have hfx_int : Integrable (fun t : ℝ ↦ f (x * t)) volume := hf_int.comp_mul_left' hx.ne'
  let E_mid : ℕ → ℂ := fun l ↦
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (f (x * t) * ((-cotPiDefect t : ℝ) : ℂ)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)
  let E_tail : ℕ → ℂ := fun l ↦
    ∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)
  let E_rem : ℕ → ℂ := fun l ↦ dirichletRemainder f l x
  have hdecomp : ∀ l : ℕ,
      (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l, fourier2Pi (zetaInv F) ((m : ℝ) / x)) - deltaF l F x =
        F x + E_mid l - E_tail l + E_rem l := by
    intro l
    have h : (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l, fourier2Pi (zetaInv F) ((m : ℝ) / x)) -
        deltaF l F x - F x = E_mid l - E_tail l + E_rem l :=
      fourier_dirichlet_error_decomp hF l hx
    linear_combination h
  simp_rw [hdecomp]
  have hE_mid : Tendsto E_mid atTop (𝓝 0) := by
    let g_mid : ℝ → ℂ :=
      (Set.Ioc (0 : ℝ) (1 / 2)).indicator fun t ↦ f (x * t) * ((-cotPiDefect t : ℝ) : ℂ)
    have hg_mid_int : Integrable g_mid volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      have hcont_cot : ContinuousOn (fun t : ℝ ↦ ((-cotPiDefect t : ℝ) : ℂ))
          (Set.Icc (0 : ℝ) (1 / 2)) := by
        refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.neg fun t ht ↦ ?_)
        exact (contDiffAt_cotPiDefect (by rw [abs_of_nonneg ht.1]; linarith [ht.2])).continuousAt
          |>.continuousWithinAt
      obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_cot
      exact hfx_int.integrableOn.mul_bdd
        (hcont_cot.mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          hMc t (Set.Ioc_subset_Icc_self ht))
    refine (tendsto_integral_sin_odd_multiple hg_mid_int).congr fun l ↦ ?_
    dsimp [E_mid, g_mid]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
  have hE_tail : Tendsto E_tail atTop (𝓝 0) := by
    let g_tail : ℝ → ℂ :=
      (Set.Ioi (1 / 2 : ℝ)).indicator fun t ↦ f (x * t) * (((Real.pi * t)⁻¹ : ℝ) : ℂ)
    have hg_tail_int : Integrable g_tail volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      have hcont_inv : ContinuousOn (fun t : ℝ ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ)) (Set.Ioi (1 / 2)) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).inv₀ fun t (ht : 1 / 2 < t) ↦
            mul_ne_zero Real.pi_ne_zero (by dsimp; linarith))
      exact hfx_int.integrableOn.mul_bdd
        (hcont_inv.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact inv_anti₀ (mul_pos Real.pi_pos (by positivity))
            (mul_le_mul_of_nonneg_left ht.le Real.pi_pos.le))
    refine (tendsto_integral_sin_odd_multiple hg_tail_int).congr fun l ↦ ?_
    dsimp [E_tail, g_tail]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ Set.Ioi (1 / 2 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, div_eq_mul_inv, Complex.ofReal_mul]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
  have hE_rem : Tendsto E_rem atTop (𝓝 0) := by
    obtain ⟨D₁, hD₁, hderiv_bd⟩ := hF.norm_iteratedDeriv_mul_rpow_le 3 1
    have hderiv_F_le : ∀ u : ℝ, 0 < u → ‖deriv F u‖ ≤ D₁ * u ^ (-3 : ℝ) := by
      intro u hu
      have h1 := hderiv_bd u hu
      rw [iteratedDeriv_one] at h1
      rwa [Real.rpow_neg hu.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hu _)]
    have hlip_m : ∀ (m : ℕ+) (t : ℝ), |t| ≤ 1 / 2 →
        ‖f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)‖ ≤
          (8 * D₁ * x ^ (-2 : ℝ) * ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ)) *
            (m : ℝ) ^ (-3 : ℝ) * |t| := by
      intro m t ht
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
      have ht_ge : -(1 / 2 : ℝ) ≤ t := (abs_le.mp ht).1
      have htm_ge : (m : ℝ) / 2 ≤ t + (m : ℝ) := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have htm_pos : 0 < (t + (m : ℝ)) * x := mul_pos (by linarith) hx
      have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx
      have harg_eq : t * x + (m : ℝ) * x = (t + (m : ℝ)) * x := by ring
      dsimp [f]
      rw [harg_eq, zetaInv_apply_pos htm_pos, zetaInv_apply_pos hmx_pos]
      obtain ⟨C₂, _, hF2⟩ := hF.norm_mul_rpow_le 2
      have hsum_at : ∀ y : ℝ, 0 < y →
          Summable (fun n : ℕ+ ↦ (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * y)) := by
        intro y hy
        refine (summable_pnat_rpow_neg_two.mul_left (C₂ * y ^ (-2 : ℝ))).of_norm_bounded fun n ↦ ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
        have hpos_u : 0 < (n : ℝ) * y := mul_pos hn_pos hy
        have hmoeb : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
        rw [norm_mul]
        have hbd_u : ‖F ((n : ℝ) * y)‖ ≤ C₂ * ((n : ℝ) * y) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hpos_u.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hpos_u _)]
          exact hF2 _ hpos_u
        calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖F ((n : ℝ) * y)‖
            ≤ 1 * (C₂ * ((n : ℝ) * y) ^ (-2 : ℝ)) :=
              mul_le_mul hmoeb hbd_u (norm_nonneg _) zero_le_one
          _ = C₂ * y ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
              rw [Real.mul_rpow hn_pos.le hy.le]; ring
      rw [← (hsum_at _ htm_pos).tsum_sub (hsum_at _ hmx_pos)]
      let c_m : ℝ := 8 * D₁ * x ^ (-2 : ℝ) * (m : ℝ) ^ (-3 : ℝ) * |t|
      have hterm_diff : ∀ n : ℕ+,
          ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((t + (m : ℝ)) * x)) -
            (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((m : ℝ) * x))‖ ≤
          c_m * (n : ℝ) ^ (-2 : ℝ) := by
        intro n
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
        let a₀ : ℝ := (n : ℝ) * ((m : ℝ) / 2 * x)
        have ha₀_pos : 0 < a₀ := by positivity
        have hdiff_Ici : ∀ u ∈ Set.Ici a₀, DifferentiableAt ℝ F u :=
          fun u (hu : a₀ ≤ u) ↦ hF.differentiableAt_pos (ha₀_pos.trans_le hu)
        have hderiv_Ici : ∀ u ∈ Set.Ici a₀, ‖deriv F u‖ ≤ D₁ * a₀ ^ (-3 : ℝ) := by
          intro u (hu : a₀ ≤ u)
          refine (hderiv_F_le u (ha₀_pos.trans_le hu)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ha₀_pos hu (by norm_num)) hD₁.le
        have hmem1 : (n : ℝ) * ((t + (m : ℝ)) * x) ∈ Set.Ici a₀ := by
          change a₀ ≤ _; dsimp [a₀]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right htm_ge hx.le) hn_pos.le
        have hmem2 : (n : ℝ) * ((m : ℝ) * x) ∈ Set.Ici a₀ := by
          change a₀ ≤ _; dsimp [a₀]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) / 2 ≤ (m : ℝ)) hx.le) hn_pos.le
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_Ici hderiv_Ici
          (convex_Ici a₀) hmem2 hmem1
        have hmoeb : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
        rw [← mul_sub, norm_mul]
        have hdist_eq : ‖(n : ℝ) * ((t + (m : ℝ)) * x) - (n : ℝ) * ((m : ℝ) * x)‖ =
            (n : ℝ) * x * |t| := by
          rw [show (n : ℝ) * ((t + (m : ℝ)) * x) - (n : ℝ) * ((m : ℝ) * x) =
              ((n : ℝ) * x) * t by ring,
            Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hn_pos hx)]
        have ha₀_rpow : a₀ ^ (-3 : ℝ) =
            8 * (n : ℝ) ^ (-3 : ℝ) * (m : ℝ) ^ (-3 : ℝ) * x ^ (-3 : ℝ) := by
          dsimp [a₀]
          rw [Real.mul_rpow hn_pos.le (by positivity),
            Real.mul_rpow (by positivity) hx.le,
            show (m : ℝ) / 2 = (m : ℝ) * (1 / 2) by ring,
            Real.mul_rpow hm_pos.le (by positivity),
            show ((1 / 2 : ℝ) ^ (-3 : ℝ)) = 8 by
              rw [Real.rpow_neg (by positivity)]; norm_num]
          ring
        calc ‖(ArithmeticFunction.moebius n : ℂ)‖ *
              ‖F ((n : ℝ) * ((t + (m : ℝ)) * x)) - F ((n : ℝ) * ((m : ℝ) * x))‖
            ≤ 1 * (D₁ * a₀ ^ (-3 : ℝ) * ((n : ℝ) * x * |t|)) := by
              rw [← hdist_eq]
              exact mul_le_mul hmoeb hmvt (norm_nonneg _) zero_le_one
          _ = 8 * D₁ * (m : ℝ) ^ (-3 : ℝ) * |t| *
                ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (1 : ℝ)) *
                (x ^ (-3 : ℝ) * x ^ (1 : ℝ)) := by
              rw [ha₀_rpow, Real.rpow_one, Real.rpow_one]; ring
          _ = c_m * (n : ℝ) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hx]
              have h1 : (-3 : ℝ) + 1 = -2 := by norm_num
              rw [h1]
              dsimp [c_m]
              ring
      have hsum_diff_norm : Summable (fun n : ℕ+ ↦
          ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((t + (m : ℝ)) * x)) -
            (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((m : ℝ) * x))‖) :=
        (summable_pnat_rpow_neg_two.mul_left c_m).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_diff
      calc ‖∑' n : ℕ+, ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((t + (m : ℝ)) * x)) -
              (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((m : ℝ) * x)))‖
          ≤ ∑' n : ℕ+, ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((t + (m : ℝ)) * x)) -
              (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * ((m : ℝ) * x))‖ :=
            norm_tsum_le_tsum_norm hsum_diff_norm
        _ ≤ ∑' n : ℕ+, c_m * (n : ℝ) ^ (-2 : ℝ) :=
            hsum_diff_norm.tsum_mono (summable_pnat_rpow_neg_two.mul_left c_m) hterm_diff
        _ = (8 * D₁ * x ^ (-2 : ℝ) * ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ)) *
              (m : ℝ) ^ (-3 : ℝ) * |t| := by
            rw [tsum_mul_left]; dsimp [c_m]; ring
    let K_const : ℝ := 4 * D₁ * x ^ (-2 : ℝ) * ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ)
    have hK_nonneg : 0 ≤ K_const := by
      dsimp [K_const]
      have htsum_nn : 0 ≤ ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ) :=
        tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    have hpt_bd : ∀ (l : ℕ) (m : ℕ+) (t : ℝ), t ≠ 0 → |t| ≤ 1 / 2 →
        ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ≤
        K_const * (m : ℝ) ^ (-3 : ℝ) := by
      intro l m t ht0 ht
      have hsin_ge := two_le_abs_sin_pi_div ht0 ht
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hsin_abs : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
        rwa [abs_div, le_div_iff₀ ht_pos] at hsin_ge
      have hker_le : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
          1 / (2 * |t|) := by
        rw [abs_div]
        exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) hsin_abs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)‖ *
            |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)|
          ≤ ((8 * D₁ * x ^ (-2 : ℝ) * ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ)) *
              (m : ℝ) ^ (-3 : ℝ) * |t|) * (1 / (2 * |t|)) :=
            mul_le_mul (hlip_m m t ht) hker_le (abs_nonneg _) (by positivity)
        _ = K_const * (m : ℝ) ^ (-3 : ℝ) := by
            dsimp [K_const]; field_simp [ht_pos.ne']; ring
    have hsum_rpow3 : Summable (fun m : ℕ+ ↦ K_const * (m : ℝ) ^ (-3 : ℝ)) := by
      refine (summable_pnat_rpow_neg_two.mul_left K_const).of_nonneg_of_le
        (fun m ↦ mul_nonneg hK_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun m ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr m.pos) (by norm_num)) hK_nonneg
    have h_ivl_bd : ∀ (l : ℕ) (m : ℕ+),
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ≤
          K_const * (m : ℝ) ^ (-3 : ℝ) := by
      intro l m
      have hcont_f : ContinuousOn (fun t : ℝ ↦
          (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((dirichletKernelSum l t : ℝ) : ℂ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
        refine ContinuousOn.mul ?_
          (Complex.continuous_ofReal.comp (continuous_dirichletKernelSum l)).continuousOn
        refine ContinuousOn.sub ?_ continuousOn_const
        refine hf_cont.comp (by fun_prop) fun t ht ↦ ?_
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
        change 0 < t * x + (m : ℝ) * x
        nlinarith [ht.1]
      have hint_ivl : IntervalIntegrable (fun t : ℝ ↦
          ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖)
          volume (-1 / 2) (1 / 2) := by
        refine (hcont_f.norm.intervalIntegrable_of_Icc (by norm_num)).congr_ae ?_
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))),
          ae_restrict_mem measurableSet_uIoc] with t ht0 ht_mem
        rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at ht_mem
        have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
          have habs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
          have hge := two_le_abs_sin_pi_div ht0 habs_le
          intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
        change ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((dirichletKernelSum l t : ℝ) : ℂ)‖ = _
        rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
      have hae_le : ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
          ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ≤
          K_const * (m : ℝ) ^ (-3 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with t ht_mem ht0
        exact hpt_bd l m t ht0 (abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩)
      have hmono := intervalIntegral.integral_mono_ae_restrict (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        hint_ivl intervalIntegrable_const hae_le
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have hrem_sym : ∀ l : ℕ, E_rem l =
        ∑' m : ℕ+, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
      intro l
      dsimp [E_rem]
      rw [dirichletRemainder_eq_symmetric_of_norm_summable hx hf_cont
        (hsum_rpow3.of_nonneg_of_le
          (fun m ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _)
          (h_ivl_bd l)),
        dirichletRemainderSymmetric_def]
    have hterm_tend : ∀ m : ℕ+, Tendsto (fun l : ℕ ↦ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      intro m
      let g_m : ℝ → ℂ := (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator fun t ↦
        (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) * (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ)
      have hg_m_int : Integrable g_m volume := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        have hcont_sub : ContinuousOn (fun t : ℝ ↦ f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x))
            (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
          refine ContinuousOn.sub ?_ continuousOn_const
          refine hf_cont.comp (by fun_prop) fun t ht ↦ ?_
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
          change 0 < t * x + (m : ℝ) * x
          nlinarith [ht.1]
        have hmeas_inv : AEStronglyMeasurable
            (fun t : ℝ ↦ (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ))
            (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
          refine (Measurable.inv ?_).complex_ofReal.aestronglyMeasurable
          exact Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)
        have hmeas_prod : AEStronglyMeasurable
            (fun t : ℝ ↦ (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
              (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ))
            (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
          (hcont_sub.mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc).mul
            hmeas_inv
        refine (integrableOn_const (C := K_const * (m : ℝ) ^ (-3 : ℝ)) (hs := by simp)).mono'
          hmeas_prod ?_
        have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
            t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ t ≠ 0 := by
          refine Filter.Eventually.and (ae_restrict_mem measurableSet_Ioc) ?_
          exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
        refine hae0.mono fun t ⟨ht_mem, ht0⟩ ↦ ?_
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
        have hsin_ge := two_le_abs_sin_pi_div ht0 ht_abs
        have ht_pos : 0 < |t| := abs_pos.mpr ht0
        have hsin_abs : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
          rwa [abs_div, le_div_iff₀ ht_pos] at hsin_ge
        have hinv_le : |(Real.sin (Real.pi * t))⁻¹| ≤ 1 / (2 * |t|) := by
          rw [abs_inv, one_div]
          exact inv_anti₀ (by positivity) hsin_abs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)‖ * |(Real.sin (Real.pi * t))⁻¹|
            ≤ ((8 * D₁ * x ^ (-2 : ℝ) * ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ)) *
                (m : ℝ) ^ (-3 : ℝ) * |t|) * (1 / (2 * |t|)) :=
              mul_le_mul (hlip_m m t ht_abs) hinv_le (abs_nonneg _) (by positivity)
          _ = K_const * (m : ℝ) ^ (-3 : ℝ) := by
              dsimp [K_const]; field_simp [ht_pos.ne']; ring
      refine (tendsto_integral_sin_odd_multiple hg_m_int).congr fun l ↦ ?_
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [g_m]
      by_cases ht : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, div_eq_mul_inv, Complex.ofReal_mul]
        ring
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
    have htannery : Tendsto (fun l : ℕ ↦ ∑' m : ℕ+, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum_rpow3 hterm_tend
        (Filter.Eventually.of_forall fun l m ↦
          (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans (h_ivl_bd l m))
    exact htannery.congr fun l ↦ (hrem_sym l).symm
  have hcomb := ((tendsto_const_nhds (x := F x)).add hE_mid).sub hE_tail |>.add hE_rem
  simpa using hcomb

end Papers.arxiv_2404_11902
