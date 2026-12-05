module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.LyapunovDefs
public import Papers.arxiv_2401_07862.KernelRegularity

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Perturbed Target System and Exact Backstepping Transport Derivation (Appendix B)

Formalizes the Appendix B derivation of the perturbed adaptive backstepping target system
`lyapunov_perturbed_target_system`, the factored target-system derivatives
`lyapunovTransformedWx` and `lyapunovTransformedWt` with `backstepping_transformed_pde`, the
exact-kernel specialization `lyapunov_exact_target_system`, and the homogeneous transport PDE
`exact_backstepping_transport` of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`).

## Main declarations

- `Papers.arxiv_2401_07862.exists_nonneg_bound_on_rect`,
  `Papers.arxiv_2401_07862.abs_halfLineConv_le_mul`,
  `Papers.arxiv_2401_07862.hasDerivWithinAt_setIntegral_Icc_Ici`
- `Papers.arxiv_2401_07862.lyapunovTransformedWx`,
  `Papers.arxiv_2401_07862.lyapunovTransformedWt`,
  `Papers.arxiv_2401_07862.aestronglyMeasurable_lyapunovTransformedWt`,
  `Papers.arxiv_2401_07862.exists_bound_lyapunovTransformedWt`
- `Papers.arxiv_2401_07862.backstepping_transformed_pde`
- `Papers.arxiv_2401_07862.lyapunov_perturbed_target_system`
- `Papers.arxiv_2401_07862.lyapunov_exact_target_system`
- `Papers.arxiv_2401_07862.exact_backstepping_transport`

## Source correspondence

- Appendix B (`\label{section:appendix_beta_computations}`, lines 553–571, 1396–1439) and
  `\label{eq:wt_def}` (lines 173–190): `backstepping_transformed_pde`,
  `lyapunov_perturbed_target_system`, `lyapunov_exact_target_system`.
- Section 5 (`\label{eq:alpha_def_lyap}`, lines 739–749):
  `exact_backstepping_transport`.

## Formalization Notes

- Appendix B (`\label{eq:wx_appendix}`, line 1406) differentiates $\hat{k}$ in $x$, whereas neural
  operator approximations $\hat{k} \in C^0$ need not be spatially $C^1$; we rewrite the Volterra
  convolution as $\int_0^x \hat{k}(y, t) u(x - y, t)\,dy$ and differentiate in $x$ with zero
  spatial differentiability of $\hat{k}$.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 3. Appendix B: Perturbed Target System Derivation -/

section TargetSystemDerivation

private noncomputable def clamp01 (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one z)

private lemma continuous_clamp01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Continuous (clamp01 f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun z ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one z).2

private lemma clamp01_eqOn {f : ℝ → ℝ} : EqOn (clamp01 f) f (Icc (0 : ℝ) 1) := fun z hz ↦ by
  simp [clamp01, Set.projIcc_of_mem zero_le_one hz]

private noncomputable def c1Extend01 (f fx : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z < 0 then f 0 + fx 0 * z else if 1 < z then f 1 + fx 1 * (z - 1) else f z

private lemma c1Extend01_eqOn {f fx : ℝ → ℝ} : EqOn (c1Extend01 f fx) f (Icc (0 : ℝ) 1) :=
  fun z hz ↦ by simp [c1Extend01, not_lt.mpr hz.1, not_lt.mpr hz.2]

private lemma hasDerivAt_c1Extend01 {f fx : ℝ → ℝ}
    (hdf : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (fx z) (Icc (0 : ℝ) 1) z) (z : ℝ) :
    HasDerivAt (c1Extend01 f fx) (clamp01 fx z) z := by
  rcases lt_trichotomy z 0 with hz0 | rfl | hz0
  · have hp := congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hz0.le)
    simpa [clamp01, hp] using
      (((hasDerivAt_id z).const_mul (fx 0)).const_add (f 0)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hz0) fun y hy ↦ by simp [c1Extend01, mem_Iio.mp hy])
  · rw [clamp01_eqOn ⟨le_rfl, zero_le_one⟩, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hlin : HasDerivWithinAt (fun y ↦ f 0 + fx 0 * y) (fx 0) (Iic (0 : ℝ)) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).const_mul (fx 0)).const_add (f 0)
    refine (hlin.congr (fun y hy ↦ by
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | h <;> simp [c1Extend01, *])
      (by simp [c1Extend01])).union ?_
    exact ((hdf 0 ⟨le_rfl, zero_le_one⟩).congr (fun _ hy ↦ c1Extend01_eqOn hy)
      (c1Extend01_eqOn ⟨le_rfl, zero_le_one⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  · rcases lt_trichotomy z 1 with hz1 | rfl | hz1
    · rw [clamp01_eqOn ⟨hz0.le, hz1.le⟩]
      exact ((hdf z ⟨hz0.le, hz1.le⟩).congr (fun _ hy ↦ c1Extend01_eqOn hy)
        (c1Extend01_eqOn ⟨hz0.le, hz1.le⟩)).hasDerivAt (Icc_mem_nhds hz0 hz1)
    · rw [clamp01_eqOn ⟨zero_le_one, le_rfl⟩, ← hasDerivWithinAt_univ,
        ← Iic_union_Ici (a := (1 : ℝ))]
      have hlin : HasDerivWithinAt (fun y ↦ f 1 + fx 1 * (y - 1)) (fx 1) (Ici (1 : ℝ)) 1 := by
        simpa using (((hasDerivWithinAt_id (1 : ℝ) (Ici 1)).sub_const 1).const_mul
          (fx 1)).const_add (f 1)
      refine (((hdf 1 ⟨zero_le_one, le_rfl⟩).congr (fun _ hy ↦ c1Extend01_eqOn hy)
        (c1Extend01_eqOn ⟨zero_le_one, le_rfl⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE zero_lt_one)).union (hlin.congr (fun y hy ↦ by
          rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
          · simp [c1Extend01]
          · simp [c1Extend01, not_lt.mpr (zero_le_one.trans hy), h]) (by simp [c1Extend01]))
    · have hp := congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hz1.le)
      simpa [clamp01, hp] using
        ((((hasDerivAt_id z).sub_const 1).const_mul (fx 1)).const_add (f 1)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hz1) fun y hy ↦ by
            simp [c1Extend01, not_lt.mpr (zero_le_one.trans (mem_Ioi.mp hy).le), mem_Ioi.mp hy])

private lemma hasDerivWithinAt_halfLineConv_right {k f fx : ℝ → ℝ}
    (hk : ContinuousOn k (Icc (0 : ℝ) 1)) (hfx : ContinuousOn fx (Icc (0 : ℝ) 1))
    (hdf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (fx x) (Icc (0 : ℝ) 1) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (halfLineConv k f) (k x₀ * f 0 + halfLineConv k fx x₀) (Icc (0 : ℝ) 1) x₀ := by
  let fe := c1Extend01 f fx; let fxe := clamp01 fx
  have hfe : Continuous fe :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_c1Extend01 hdf z).continuousAt
  let F : ℝ → ℝ → ℝ := fun y x ↦ k y * fe (x - y)
  let Fx : ℝ → ℝ → ℝ := fun y x ↦ k y * fxe (x - y)
  have hk1 : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hk.comp continuousOn_fst fun _ hp ↦ hp.1
  have hF_c : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hk1.mul (hfe.comp (continuous_snd.sub continuous_fst)).continuousOn
  have hFx_c : ContinuousOn (Function.uncurry Fx) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hk1.mul ((continuous_clamp01 hfx).comp (continuous_snd.sub continuous_fst)).continuousOn
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF_c hFx_c
    (fun y _ x _ ↦ by
      have hd_c : HasDerivAt (fun τ ↦ fe (τ - y)) (fxe (x - y) * 1) x := by
        simpa [Function.comp_def] using
          (hasDerivAt_c1Extend01 hdf (x - y)).comp x ((hasDerivAt_id x).sub_const y)
      exact ((hd_c.const_mul (k y)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr_deriv
        (by dsimp [Fx, fxe]; ring))
    ⟨le_rfl, zero_le_one⟩ hx₀ eventually_mem_nhdsWithin (hasDerivWithinAt_id x₀ (Icc (0 : ℝ) 1))
  have hcongr : EqOn (fun x ↦ ∫ y in (0 : ℝ)..x, F y x) (halfLineConv k f) (Icc (0 : ℝ) 1) :=
    fun x hx ↦ by
      rw [halfLineConv_eq_intervalIntegral k f hx.1]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hx.1] at hy
      exact congrArg (k y * ·) (c1Extend01_eqOn ⟨sub_nonneg.mpr hy.2,
        (sub_le_self x hy.1).trans hx.2⟩)
  have hval : F x₀ x₀ * 1 + (∫ y in (0 : ℝ)..x₀, Fx y x₀) = k x₀ * f 0 + halfLineConv k fx x₀ := by
    dsimp [F, Fx, fe, fxe]; rw [sub_self, mul_one, c1Extend01_eqOn ⟨le_rfl, zero_le_one⟩,
      halfLineConv_eq_intervalIntegral k fx hx₀.1]
    refine congrArg (k x₀ * f 0 + ·) (intervalIntegral.integral_congr fun y hy ↦ ?_)
    rw [uIcc_of_le hx₀.1] at hy
    exact congrArg (k y * ·) (clamp01_eqOn ⟨sub_nonneg.mpr hy.2, (sub_le_self x₀ hy.1).trans hx₀.2⟩)
  exact (hleib.congr (fun x hx ↦ (hcongr hx).symm) (hcongr hx₀).symm).congr_deriv hval

private lemma continuousOn_halfLineConv_prod_Ici {a b : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hb : ContinuousOn (Function.uncurry b) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ halfLineConv (fun y ↦ a y p.2) (fun y ↦ b y p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  intro p₀ hp₀; set T : ℝ := p₀.2 + 1
  have hp2 : (0 : ℝ) ≤ p₀.2 := hp₀.2; have h0T : (0 : ℝ) ≤ T := by dsimp [T]; linarith
  let px : ℝ → ℝ := fun z ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one z : ℝ)
  let pt : ℝ → ℝ := fun s ↦ (Set.projIcc (0 : ℝ) T h0T s : ℝ)
  have hp_c : Continuous (fun q : ℝ × ℝ ↦ (px q.1, pt q.2)) :=
    (continuous_subtype_val.comp continuous_projIcc).comp continuous_fst |>.prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hmem_p : ∀ q : ℝ × ℝ, (px q.1, pt q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := fun q ↦
    ⟨(Set.projIcc 0 1 zero_le_one q.1).2, (Set.projIcc 0 T h0T q.2).2⟩
  let ac : ℝ → ℝ → ℝ := fun x t ↦ a (px x) (pt t)
  let bc : ℝ → ℝ → ℝ := fun x t ↦ b (px x) (pt t)
  have hac : Continuous (Function.uncurry ac) :=
    (ha.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp_continuous hp_c hmem_p
  have hbc : Continuous (Function.uncurry bc) :=
    (hb.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp_continuous hp_c hmem_p
  let H : (ℝ × ℝ) → ℝ → ℝ := fun p y ↦ ac y p.2 * bc (p.1 - y) p.2
  have hH : Continuous H.uncurry :=
    (hac.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
      (hbc.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))
  have hc_rect : ContinuousOn
      (fun p : ℝ × ℝ ↦ halfLineConv (fun y ↦ a y p.2) (fun y ↦ b y p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hH continuous_fst).continuousOn.congr fun p hp ↦ ?_
    rw [halfLineConv_eq_intervalIntegral _ _ hp.1.1]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hp.1.1] at hy
    simp [H, ac, bc, px, pt, Set.projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans hp.1.2⟩,
      Set.projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr hy.2, (sub_le_self p.1 hy.1).trans hp.1.2⟩,
      Set.projIcc_of_mem h0T hp.2]
  exact (hc_rect p₀ ⟨hp₀.1, hp2, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.univ ×ˢ Iio T, isOpen_univ.prod isOpen_Iio,
      ⟨trivial, by change p₀.2 < T; dsimp [T]; linarith⟩,
      fun q hq ↦ ⟨hq.2.1, hq.2.2, le_of_lt hq.1.2⟩⟩)

/-- Uniform nonnegative bound for a continuous space-time function on `[0, 1] × [0, T]`. -/
theorem exists_nonneg_bound_on_rect {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |f x t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
  exact ⟨max C 0, le_max_right _ _, fun x hx t ht ↦
    (Real.norm_eq_abs _).symm.trans_le ((hC (x, t) ⟨hx, ht⟩).trans (le_max_left _ _))⟩

/-- Pointwise bound on `|halfLineConv f g x|` for `x ∈ [0, 1]` from sup bounds on `f` and `g`. -/
theorem abs_halfLineConv_le_mul {f g : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ A) (hg : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |halfLineConv f g x| ≤ A * B := by
  rw [halfLineConv_eq_intervalIntegral _ _ hx.1, ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := A * B)
    fun y hy ↦ by
      rw [uIoc_of_le hx.1] at hy; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf y ⟨hy.1.le, hy.2.trans hx.2⟩)
        (hg (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩) (abs_nonneg _) hA
  rw [sub_zero, abs_of_nonneg hx.1] at hb
  exact hb.trans (mul_le_of_le_one_right (mul_nonneg hA hB) hx.2)

/-- Dominated-convergence differentiation under the set integral on `Icc a b` for `t ∈ [0, ∞)`. -/
theorem hasDerivWithinAt_setIntegral_Icc_Ici {F Ft : ℝ → ℝ → ℝ} {a b t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hF_int : ∀ t ≥ 0, IntegrableOn (F t) (Icc a b))
    (hderiv : ∀ y ∈ Icc a b, ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ F τ y) (Ft t y) (Ici (0 : ℝ)) t)
    (hbound : ∀ T > 0, ∃ M : ℝ, ∀ y ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) T, |Ft t y| ≤ M) :
    HasDerivWithinAt (fun t ↦ ∫ y in Icc a b, F t y)
      (∫ y in Icc a b, Ft t₀ y) (Ici (0 : ℝ)) t₀ := by
  set T : ℝ := t₀ + 1; have ht₀_mem : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀, by dsimp [T]; linarith⟩
  obtain ⟨M, hM⟩ := hbound T (by dsimp [T]; linarith)
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hd_rect : HasDerivWithinAt (fun t ↦ ∫ y in Icc a b, F t y)
      (∫ y in Icc a b, Ft t₀ y) (Icc (0 : ℝ) T) t₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope_eq : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T \ {t₀}] t₀,
        slope (fun s ↦ ∫ y in Icc a b, F s y) t₀ t = ∫ y, slope (fun s ↦ F s y) t₀ t ∂μ := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      simp only [slope, vsub_eq_sub, smul_eq_mul]
      rw [← integral_sub (hF_int t ht.1.1) (hF_int t₀ ht₀), ← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (fun _ ↦ max M 0) ?_ ?_ ?_ ?_).congr' (hslope_eq.mono fun _ h ↦ h.symm)
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact (((hF_int t ht.1.1).sub (hF_int t₀ ht₀)).aestronglyMeasurable).const_smul (t - t₀)⁻¹
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ F τ y) (f' := fun τ ↦ Ft τ y) (s := Icc 0 T) (C := max M 0)
        (fun τ hτ ↦ (hderiv y hy τ hτ.1).mono Icc_subset_Ici_self)
        (fun τ hτ ↦ (Real.norm_eq_abs _).trans_le ((hM y hy τ hτ).trans (le_max_left _ _)))
        (convex_Icc 0 T) ht₀_mem ht.1
      simp only [slope, vsub_eq_sub, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by
        rw [mul_left_comm, inv_mul_cancel₀ (abs_pos.mpr (sub_ne_zero.mpr ht.2)).ne', mul_one])
    · exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    · exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
        hasDerivWithinAt_iff_tendsto_slope.mp ((hderiv y hy t₀ ht₀).mono Icc_subset_Ici_self)
  exact hd_rect.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio,
    by change t₀ < T; dsimp [T]; linarith, fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩⟩)

/-- Spatial derivative expression $w_x(x, t)$ for the approximate adaptive backstepping
transformation $w(x, t) = \mathcal{B}(u(\cdot, t), \hat{k}(\cdot, t))(x)$. -/
noncomputable def lyapunovTransformedWx (u ux khat : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ux x t - khat x t * backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 0 -
    halfLineConv (fun y ↦ khat y t) (fun y ↦ ux y t) x

/-- Function-level definitional equation for `lyapunovTransformedWx`. -/
theorem lyapunovTransformedWx_def (u ux khat : ℝ → ℝ → ℝ) :
    lyapunovTransformedWx u ux khat = fun x t ↦
      ux x t - khat x t * backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 0 -
        halfLineConv (fun y ↦ khat y t) (fun y ↦ ux y t) x := by rfl

/-- Pointwise evaluation equation for `lyapunovTransformedWx`. -/
@[simp] theorem lyapunovTransformedWx_apply (u ux khat : ℝ → ℝ → ℝ) (x t : ℝ) :
    lyapunovTransformedWx u ux khat x t =
      ux x t - khat x t * backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 0 -
        halfLineConv (fun y ↦ khat y t) (fun y ↦ ux y t) x := by rfl

/-- Time derivative expression $w_t(x, t)$ for the approximate adaptive backstepping
transformation $w(x, t) = \mathcal{B}(u(\cdot, t), \hat{k}(\cdot, t))(x)$. -/
noncomputable def lyapunovTransformedWt (u ut khat khat_t : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ut x t - halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x -
    halfLineConv (fun y ↦ khat y t) (fun y ↦ ut y t) x

/-- Function-level definitional equation for `lyapunovTransformedWt`. -/
theorem lyapunovTransformedWt_def (u ut khat khat_t : ℝ → ℝ → ℝ) :
    lyapunovTransformedWt u ut khat khat_t = fun x t ↦
      ut x t - halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x -
        halfLineConv (fun y ↦ khat y t) (fun y ↦ ut y t) x := by rfl

/-- Pointwise evaluation equation for `lyapunovTransformedWt`. -/
@[simp] theorem lyapunovTransformedWt_apply (u ut khat khat_t : ℝ → ℝ → ℝ) (x t : ℝ) :
    lyapunovTransformedWt u ut khat khat_t x t =
      ut x t - halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x -
        halfLineConv (fun y ↦ khat y t) (fun y ↦ ut y t) x := by rfl

/-- Spatial `AEStronglyMeasurable` slice regularity for `lyapunovTransformedWt`. -/
theorem aestronglyMeasurable_lyapunovTransformedWt {u ut khat khat_t : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ t ≥ 0, AEStronglyMeasurable (fun x ↦ lyapunovTransformedWt u ut khat khat_t x t)
      (volume.restrict (Icc (0 : ℝ) 1)) := fun t ht ↦ by
  have hu_m := (intervalIntegral.continuousOn_slice_left hu ht).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  have hut_m := (intervalIntegral.continuousOn_slice_left hut ht).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  have hk_m := (intervalIntegral.continuousOn_slice_left hkhat ht).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  rw [lyapunovTransformedWt_def]
  exact (hut_m.sub (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable
    (hkhat_t_meas t ht) hu_m)).sub
    (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hk_m hut_m)

/-- Local space-time uniform bound on `[0, 1] × [0, T]` for `lyapunovTransformedWt`. -/
theorem exists_bound_lyapunovTransformedWt {u ut khat khat_t : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt) :
    ∀ T > 0, ∃ Wt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      |lyapunovTransformedWt u ut khat khat_t x t| ≤ Wt := fun T hT ↦ by
  obtain ⟨Kt, hKt⟩ := hkhat_t_bdd T hT; obtain ⟨Bu, hBu0, hBu⟩ := exists_nonneg_bound_on_rect hu T
  obtain ⟨But, hBut0, hBut⟩ := exists_nonneg_bound_on_rect hut T
  obtain ⟨Bk, hBk0, hBk⟩ := exists_nonneg_bound_on_rect hkhat T
  refine ⟨But + max Kt 0 * Bu + Bk * But, fun x hx t ht ↦ ?_⟩
  have hc1 := abs_halfLineConv_le_mul (le_max_right Kt 0) hBu0
    (fun y hy ↦ (hKt y hy t ht).trans (le_max_left _ _)) (fun y hy ↦ hBu y hy t ht) hx
  have hc2 := abs_halfLineConv_le_mul hBk0 hBut0
    (fun y hy ↦ hBk y hy t ht) (fun y hy ↦ hBut y hy t ht) hx
  rw [lyapunovTransformedWt_apply]; linarith [hBut x hx t ht,
    abs_sub (ut x t - halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x)
      (halfLineConv (fun y ↦ khat y t) (fun y ↦ ut y t) x),
    abs_sub (ut x t) (halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x)]

/-- **Backstepping-Transformed PDE Identity without Boundary Condition** (Appendix B,
lines 1396–1439): computes $w_x$, $w_t$, boundary traces $w(0, t)$ and $w(1, t)$, and the exact
perturbed target PDE identity for $w(x, t) = \mathcal{B}(u(\cdot, t), \hat{k}(\cdot, t))(x)$. -/
theorem backstepping_transformed_pde {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hkhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Ici (0 : ℝ)) t)
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let wx : ℝ → ℝ → ℝ := lyapunovTransformedWx u ux khat
    let wt : ℝ → ℝ → ℝ := lyapunovTransformedWt u ut khat khat_t
    ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    ContinuousOn (Function.uncurry wx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    (∀ t : ℝ, w 1 t = u 1 t - ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t) ∧
    (∀ t : ℝ, w 0 t = u 0 t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Ici (0 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      wt x t = wx x t + backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t) x * w 0 t -
        halfLineConv (fun y ↦ khat_t y t)
          (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ khat y t))) x +
        w 0 t * (-(exactKernelOp (fun y ↦ βhat y t) x - khat x t) +
          halfLineConv (fun y ↦ βhat y t)
            (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x)) := by
  intro w wx wt
  have hw0 : ∀ t : ℝ, w 0 t = u 0 t := fun t ↦ by
    dsimp [w]; rw [backsteppingOp_apply, halfLineConv_eq_intervalIntegral _ _ le_rfl,
      intervalIntegral.integral_same, sub_zero]
  have hw1 : ∀ t : ℝ, w 1 t = u 1 t - ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t := fun t ↦ by
    dsimp [w]
    rw [backsteppingOp_apply, halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ zero_le_one]
    exact congrArg (u 1 t - ·) (intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _)
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (hu.sub (continuousOn_halfLineConv_prod_Ici hkhat hu)).congr fun ⟨x, t⟩ _ ↦ by
      dsimp [w]; rw [backsteppingOp_apply]
  have hwx_cont : ContinuousOn (Function.uncurry wx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
    dsimp [wx]; rw [lyapunovTransformedWx_def]
    exact (hux.sub (hkhat.mul (hw_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk
      continuousOn_snd) fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩))).sub
      (continuousOn_halfLineConv_prod_Ici hkhat hux)
  have hw_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc (0 : ℝ) 1) x := fun x hx t ht ↦ by
    have hd := hasDerivWithinAt_halfLineConv_right
      (intervalIntegral.continuousOn_slice_left hkhat ht)
      (intervalIntegral.continuousOn_slice_left hux ht) (fun y hy ↦ hu_dx y hy t ht) hx
    have hw0' := hw0 t; dsimp [w] at hw0'
    dsimp [wx]; rw [lyapunovTransformedWx_apply, hw0']; dsimp [w]; simp_rw [backsteppingOp_apply]
    exact ((hu_dx x hx t ht).sub hd).congr_deriv (by ring)
  have hw_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Ici (0 : ℝ)) t := fun x hx t₀ ht₀ ↦ by
    let F : ℝ → ℝ → ℝ := fun s y ↦ khat y s * u (x - y) s
    let Ft : ℝ → ℝ → ℝ := fun s y ↦ khat_t y s * u (x - y) s + khat y s * ut (x - y) s
    have hdom := hasDerivWithinAt_setIntegral_Icc_Ici (F := F) (Ft := Ft) (a := 0) (b := x) ht₀
      (fun s hs ↦ integrableOn_mul_sub_of_continuousOn
        (intervalIntegral.continuousOn_slice_left hkhat hs)
        (intervalIntegral.continuousOn_slice_left hu hs) hx)
      (fun y hy s hs ↦ (hkhat_dt y ⟨hy.1, hy.2.trans hx.2⟩ s hs).mul
        (hu_dt (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩ s hs))
      (fun T hT ↦ by
        obtain ⟨Kt, hKt⟩ := hkhat_t_bdd T hT
        obtain ⟨Bu, _, hBu⟩ := exists_nonneg_bound_on_rect hu T
        obtain ⟨But, _, hBut⟩ := exists_nonneg_bound_on_rect hut T
        obtain ⟨Bk, hBk0, hBk⟩ := exists_nonneg_bound_on_rect hkhat T
        refine ⟨max Kt 0 * Bu + Bk * But, fun y hy s hs ↦ ?_⟩
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
        have hxy01 : x - y ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul ((hKt y hy01 s hs).trans (le_max_left _ _))
            (hBu _ hxy01 s hs) (abs_nonneg _) (le_max_right _ _)
        · rw [abs_mul]; exact mul_le_mul (hBk y hy01 s hs) (hBut _ hxy01 s hs) (abs_nonneg _) hBk0)
    obtain ⟨Kt0, hKt0⟩ := hkhat_t_bdd (t₀ + 1) (by linarith)
    obtain ⟨Bu0, _, hBu0⟩ := exists_nonneg_bound_on_rect hu (t₀ + 1)
    have hFt_int₁ : IntegrableOn (fun y ↦ khat_t y t₀ * u (x - y) t₀) (Icc (0 : ℝ) x) :=
      integrableOn_mul_sub_of_aestronglyMeasurable_bdd (hkhat_t_meas t₀ ht₀)
        ((intervalIntegral.continuousOn_slice_left hu ht₀).aestronglyMeasurable measurableSet_Icc)
        (fun y hy ↦ hKt0 y hy t₀ ⟨ht₀, by linarith⟩) (fun y hy ↦ hBu0 y hy t₀ ⟨ht₀, by linarith⟩) hx
    have hFt_int₂ : IntegrableOn (fun y ↦ khat y t₀ * ut (x - y) t₀) (Icc (0 : ℝ) x) :=
      integrableOn_mul_sub_of_continuousOn (intervalIntegral.continuousOn_slice_left hkhat ht₀)
        (intervalIntegral.continuousOn_slice_left hut ht₀) hx
    have hval : ∫ y in Icc (0 : ℝ) x, Ft t₀ y =
        halfLineConv (fun y ↦ khat_t y t₀) (fun y ↦ u y t₀) x +
          halfLineConv (fun y ↦ khat y t₀) (fun y ↦ ut y t₀) x := by
      dsimp only [Ft]; rw [integral_add hFt_int₁ hFt_int₂, halfLineConv_apply, halfLineConv_apply]
    have hfun : (fun s ↦ halfLineConv (fun y ↦ khat y s) (fun y ↦ u y s) x) =
        fun s ↦ ∫ y in Icc (0 : ℝ) x, F s y := funext fun s ↦ halfLineConv_apply _ _ x
    rw [← hfun, hval] at hdom; dsimp [w, wt]
    simp_rw [lyapunovTransformedWt_apply, backsteppingOp_apply]
    exact ((hu_dt x hx t₀ ht₀).sub hdom).congr_deriv (by ring)
  have hpde_all : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t := fun x hx t ht ↦ by
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact hpde x ⟨hx.1, hlt⟩ t ht
    · exact EqOn.of_subset_closure (fun y hy ↦ hpde y hy t ht)
        (intervalIntegral.continuousOn_slice_left hut ht)
        ((intervalIntegral.continuousOn_slice_left hux ht).add (hβ.mul continuousOn_const))
        Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one]) ⟨zero_le_one, le_rfl⟩
  refine ⟨hw_cont, hwx_cont, hw1, hw0, hw_dx, hw_dt, fun x hx t ht ↦ ?_⟩
  have hu_s := intervalIntegral.continuousOn_slice_left hu ht
  have hux_s := intervalIntegral.continuousOn_slice_left hux ht
  have hk_s := intervalIntegral.continuousOn_slice_left hkhat ht
  have hβhat_s := intervalIntegral.continuousOn_slice_left hβhat ht
  have hw_s := intervalIntegral.continuousOn_slice_left hw_cont ht
  have hconv_ut : halfLineConv (fun y ↦ khat y t) (fun y ↦ ut y t) x =
      halfLineConv (fun y ↦ khat y t) (fun y ↦ ux y t) x +
        halfLineConv (fun y ↦ khat y t) β x * w 0 t := by
    have hg₂ : ContinuousOn (fun y ↦ u 0 t * β y) (Icc (0 : ℝ) 1) := continuousOn_const.mul hβ
    have heq : EqOn (fun y ↦ ut y t) ((fun y ↦ ux y t) + fun y ↦ u 0 t * β y) (Icc 0 1) :=
      fun y hy ↦ by dsimp; rw [hpde_all y hy t ht]; ring
    rw [halfLineConv_congr_Icc (fun _ _ ↦ rfl) heq hx,
      halfLineConv_add_right_of_continuousOn hk_s hux_s hg₂ hx,
      halfLineConv_mul_const, mul_comm (u 0 t), ← hw0 t]
  have hconv_u : halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x =
      halfLineConv (fun y ↦ khat_t y t)
        (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ khat y t))) x :=
    halfLineConv_congr_Icc (fun _ _ ↦ rfl)
      ((approxBackstepping_iff hu_s hw_s hk_s).mp fun _ _ ↦ rfl) hx
  have hconv_β : halfLineConv (fun y ↦ khat y t) β x =
      halfLineConv (fun y ↦ khat y t) (fun y ↦ β y - βhat y t) x +
        halfLineConv (fun y ↦ βhat y t) (fun y ↦ khat y t) x := by
    have hadd := halfLineConv_add_right_of_continuousOn hk_s (hβ.sub hβhat_s) hβhat_s hx
    change halfLineConv (fun y ↦ khat y t) (fun y ↦ (β y - βhat y t) + βhat y t) x =
      halfLineConv (fun y ↦ khat y t) (fun y ↦ β y - βhat y t) x +
        halfLineConv (fun y ↦ khat y t) (fun y ↦ βhat y t) x at hadd
    rw [← halfLineConv_congr_Icc (fun _ _ ↦ rfl) (fun y _ ↦ by ring) hx,
      halfLineConv_comm (fun y ↦ khat y t) (fun y ↦ βhat y t)] at hadd
    exact hadd
  have hcoeff : β x + khat x t - halfLineConv (fun y ↦ khat y t) β x =
      backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t) x +
        (-(exactKernelOp (fun y ↦ βhat y t) x - khat x t) +
          halfLineConv (fun y ↦ βhat y t)
            (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x) := by
    rw [backsteppingOp_apply]
    have hsub := halfLineConv_sub_right_of_continuousOn hβhat_s
      (continuousOn_exactKernelOp hβhat_s) hk_s hx
    change halfLineConv (fun y ↦ βhat y t)
        (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x =
      halfLineConv (fun y ↦ βhat y t) (exactKernelOp fun z ↦ βhat z t) x -
        halfLineConv (fun y ↦ βhat y t) (fun y ↦ khat y t) x at hsub
    linarith [exactKernelOp_eq hβhat_s hx, hconv_β, hsub]
  dsimp [wt, wx]; rw [lyapunovTransformedWt_apply, lyapunovTransformedWx_apply]
  rw [hpde_all x hx t ht, ← hw0 t, hconv_ut, hconv_u]
  linear_combination w 0 t * hcoeff

/-- **Appendix B: Perturbed Target System Derivation**
(`\label{section:appendix_beta_computations}`, lines 553–571 and 1396–1439): under the approximate
adaptive backstepping transformation $w(x, t) = \mathcal{B}(u(\cdot, t), \hat{k}(\cdot, t))(x)$ with
zero spatial differentiability assumed on $\hat{k}$ and merely measurable locally bounded spatial
slices of $\hat{k}_t$, $w$ satisfies $w(1, t) = 0$, $w(0, t) = u(0, t)$, has continuous spatial
derivative $w_x$, relative time derivative $w_t$, and obeys `\label{eq:wt_lyap}`. -/
theorem lyapunov_perturbed_target_system {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hkhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Ici (0 : ℝ)) t)
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let wx : ℝ → ℝ → ℝ := fun x t ↦
      ux x t - khat x t * w 0 t - halfLineConv (fun y ↦ khat y t) (fun y ↦ ux y t) x
    let wt : ℝ → ℝ → ℝ := fun x t ↦
      ut x t - halfLineConv (fun y ↦ khat_t y t) (fun y ↦ u y t) x -
        halfLineConv (fun y ↦ khat y t) (fun y ↦ ut y t) x
    ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    ContinuousOn (Function.uncurry wx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    (∀ t ≥ 0, w 1 t = 0 ∧ w 0 t = u 0 t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Ici (0 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      wt x t = wx x t + backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t) x * w 0 t -
        halfLineConv (fun y ↦ khat_t y t)
          (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ khat y t))) x +
        w 0 t * (-(exactKernelOp (fun y ↦ βhat y t) x - khat x t) +
          halfLineConv (fun y ↦ βhat y t)
            (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x)) := by
  obtain ⟨hw_c, hwx_c, hw1, hw0, hw_dx, hw_dt, hpde_w⟩ :=
    backstepping_transformed_pde hu hux hut hkhat hβ hβhat hu_dx hu_dt hkhat_dt hkhat_t_meas
      hkhat_t_bdd hpde
  simp only [lyapunovTransformedWx_def, lyapunovTransformedWt_def] at hwx_c hw_dx hw_dt hpde_w
  exact ⟨hw_c, hwx_c, fun t ht ↦ ⟨by rw [hw1 t, hbc t ht, sub_self], hw0 t⟩, hw_dx, hw_dt, hpde_w⟩

/-- **Exact-Kernel Target System Specialization** (`\label{eq:wt_def}`, lines 173–190): when
$\hat{k}(x, t) = \mathcal{K}(\hat{\beta}(\cdot, t))(x)$ on $[0, 1] \times [0, \infty)$, the
kernel-mismatch perturbation $\delta$ vanishes identically and $\hat{l} = \hat{\beta}$. -/
theorem lyapunov_exact_target_system {u ux ut kbreve_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hk_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ exactKernelOp (fun y ↦ βhat y s) x) (kbreve_t x t) (Ici (0 : ℝ)) t)
    (hk_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ kbreve_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hk_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |kbreve_t x t| ≤ Kt)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, exactKernelOp (fun z ↦ βhat z t) (1 - y) * u y t) :
    let kbreve : ℝ → ℝ → ℝ := fun x t ↦ exactKernelOp (fun y ↦ βhat y t) x
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ kbreve y t) x
    let wx : ℝ → ℝ → ℝ := fun x t ↦
      ux x t - kbreve x t * w 0 t - halfLineConv (fun y ↦ kbreve y t) (fun y ↦ ux y t) x
    let wt : ℝ → ℝ → ℝ := fun x t ↦
      ut x t - halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ u y t) x -
        halfLineConv (fun y ↦ kbreve y t) (fun y ↦ ut y t) x
    (∀ t ≥ 0, w 1 t = 0 ∧ w 0 t = u 0 t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      wt x t = wx x t + backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ kbreve y t) x * w 0 t -
        halfLineConv (fun y ↦ kbreve_t y t)
          (backsteppingOp (fun y ↦ w y t) (fun y ↦ βhat y t)) x) := by
  intro kbreve w wx wt
  have hkbreve_c : ContinuousOn (Function.uncurry kbreve) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    continuousOn_exactKernelOp_prod_Ici hβhat
  obtain ⟨_, _, hbc_w, _, _, hpde_w⟩ := lyapunov_perturbed_target_system (khat := kbreve) hu hux hut
    hkbreve_c hβ hβhat hu_dx hu_dt hk_dt hk_t_meas hk_t_bdd hpde hbc
  refine ⟨hbc_w, fun x hx t ht ↦ ?_⟩
  have hβhat_s := intervalIntegral.continuousOn_slice_left hβhat ht
  have hl_eq : EqOn (invApproxKernelOp (fun y ↦ kbreve y t)) (fun y ↦ βhat y t) (Icc (0 : ℝ) 1) :=
    fun y hy ↦ by rw [invApproxKernelOp_apply]; exact exactKernelOp_involution hβhat_s hy
  have hconv_eq : halfLineConv (fun y ↦ kbreve_t y t)
      (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ kbreve y t))) x =
      halfLineConv (fun y ↦ kbreve_t y t) (backsteppingOp (fun y ↦ w y t) (fun y ↦ βhat y t)) x :=
    halfLineConv_congr_Icc (fun _ _ ↦ rfl)
      (fun y hy ↦ backsteppingOp_congr_Icc (fun _ _ ↦ rfl) hl_eq hy) hx
  have hzero : halfLineConv (fun y ↦ βhat y t)
      (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - kbreve y t) x = 0 := by
    simp only [kbreve, sub_self, halfLineConv_eq_intervalIntegral _ _ hx.1, mul_zero,
      intervalIntegral.integral_zero]
  have h := hpde_w x hx t ht; dsimp only [kbreve] at hconv_eq hzero ⊢; rw [hconv_eq, hzero] at h
  linarith [show exactKernelOp (fun y ↦ βhat y t) x - exactKernelOp (fun y ↦ βhat y t) x = 0
    by ring]

/-- **Time-Independent Exact Backstepping Transport System** (`\label{eq:alpha_def_lyap}` and
`\label{eq:alpha_1_def_lyap}`, lines 739–749): $\alpha(x, t) = \mathcal{B}(u(\cdot, t),
\mathcal{K}(\beta))(x)$ satisfies the homogeneous transport PDE $\alpha_t = \alpha_x$ on
$[0, 1] \times [0, \infty)$ with boundary trace
$\alpha(1, t) = \int_0^1 (\hat{k}(1 - y, t) - \mathcal{K}(\beta)(1 - y))\,u(y, t)\,dy$. -/
theorem exact_backstepping_transport {u ux ut khat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t) :
    let k0 : ℝ → ℝ := exactKernelOp β
    let α : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) k0 x
    let αx : ℝ → ℝ → ℝ := fun x t ↦ ux x t - k0 x * α 0 t - halfLineConv k0 (fun y ↦ ux y t) x
    ContinuousOn (Function.uncurry α) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    ContinuousOn (Function.uncurry αx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    (∀ t ≥ 0, α 1 t = ∫ y in (0 : ℝ)..1, (khat (1 - y) t - k0 (1 - y)) * u y t) ∧
    (∀ t : ℝ, α 0 t = u 0 t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ α y t) (αx x t) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ α x s) (αx x t) (Ici (0 : ℝ)) t) := by
  intro k0 α αx
  have hk0_c : ContinuousOn k0 (Icc (0 : ℝ) 1) := continuousOn_exactKernelOp hβ
  obtain ⟨hα_c, hαx_c, hα1, hα0, hα_dx, hα_dt, hpde_α⟩ :=
    backstepping_transformed_pde (khat := fun x _ ↦ k0 x) (khat_t := fun _ _ ↦ 0)
      (βhat := fun x _ ↦ β x) hu hux hut
      (hk0_c.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦ hp.1) hβ
      (hβ.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦ hp.1)
      hu_dx hu_dt (fun _ _ t _ ↦ hasDerivWithinAt_const t (Ici 0) _)
      (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩) hpde
  simp only [lyapunovTransformedWx_def, lyapunovTransformedWt_def] at hαx_c hα_dx hα_dt hpde_α
  refine ⟨hα_c, hαx_c, fun t ht ↦ ?_, hα0, hα_dx, fun x hx t ht ↦ ?_⟩
  · have hu_s := intervalIntegral.continuousOn_slice_left hu ht
    have hk_s := intervalIntegral.continuousOn_slice_left hkhat ht
    have hsub_m : Continuous (fun y : ℝ ↦ 1 - y) := continuous_const.sub continuous_id
    have hmaps : MapsTo (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun y hy ↦
      ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
    have hsub_i := intervalIntegral.integral_sub (μ := volume)
      (f := fun y ↦ khat (1 - y) t * u y t) (g := fun y ↦ k0 (1 - y) * u y t)
      (((hk_s.comp hsub_m.continuousOn hmaps).mul hu_s).intervalIntegrable_of_Icc zero_le_one)
      (((hk0_c.comp hsub_m.continuousOn hmaps).mul hu_s).intervalIntegrable_of_Icc zero_le_one)
    have hα1' : α 1 t = u 1 t - ∫ y in (0 : ℝ)..1, k0 (1 - y) * u y t := hα1 t
    rw [hα1', hbc t ht, ← hsub_i]
    exact intervalIntegral.integral_congr fun y _ ↦ (sub_mul _ _ _).symm
  · refine (hα_dt x hx t ht).congr_deriv ?_; have hp := hpde_α x hx t ht
    have hz1 : backsteppingOp (fun y ↦ β y - β y) (fun y ↦ k0 y) x = 0 := by
      rw [backsteppingOp_apply, sub_self, halfLineConv_eq_intervalIntegral _ _ hx.1]; simp
    have hz2 : halfLineConv (fun _ ↦ (0 : ℝ))
        (backsteppingOp (fun y ↦ α y t) (invApproxKernelOp fun y ↦ k0 y)) x = 0 := by
      rw [halfLineConv_eq_intervalIntegral _ _ hx.1]; simp
    have hz3 : halfLineConv β (fun y ↦ exactKernelOp β y - k0 y) x = 0 := by
      dsimp [k0]; simp only [sub_self, halfLineConv_eq_intervalIntegral _ _ hx.1, mul_zero,
        intervalIntegral.integral_zero]
    rw [hz1, hz2, hz3] at hp; dsimp [k0] at hp ⊢; linarith

end TargetSystemDerivation

end Papers.arxiv_2401_07862
