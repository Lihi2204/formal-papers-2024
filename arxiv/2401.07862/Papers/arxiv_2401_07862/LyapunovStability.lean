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

public import Papers.arxiv_2401_07862.LyapunovEstimate
public import PaperLib.Analysis.ODE.BarbalatSplit

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lyapunov Global Stability and Barbalat Convergence

Formalizes the Section 5 global stability and Barbalat convergence theorem
(`lyapunov_stability_of_vdot`), together with the $\varepsilon$-independent stability constants
(`lyapunovGlobalR`, `lyapunovGlobalRho`, `lyapunovEps0_le_one`) and joint continuity /
parameter-update bounds used by `LyapunovAdaptiveTheorems`, for Lamarque–Bhan–Shi–Krstic
(`arXiv:2401.07862v1`).

## Main declarations

- `Papers.arxiv_2401_07862.lyapunovGlobalR`,
  `Papers.arxiv_2401_07862.lyapunovGlobalRho`,
  `Papers.arxiv_2401_07862.lyapunovEps0_le_one`
- `Papers.arxiv_2401_07862.continuousOn_halfLineConv_prod_Ici`,
  `Papers.arxiv_2401_07862.exists_bound_lyapunovTau`,
  `Papers.arxiv_2401_07862.l2Norm01_khat_t_le_of_pointwise`
- `Papers.arxiv_2401_07862.lyapunov_stability_of_vdot`

## Source correspondence

- Lines 835–840: `lyapunovGlobalR`, `lyapunovGlobalRho`, `lyapunovEps0_le_one`.
- Section 5 (lines 728–841): `lyapunov_stability_of_vdot`.

## Formalization Notes

- Section 5 (`\label{eq:u-from-alpha_infty_bound_lyap}`, line 778) omits the $B e^B$ factor from
  the inverse Volterra kernel $\beta$ when bounding $u = \alpha - \beta * \alpha$ on
  $x + t \ge 1$; `lyapunov_stability_of_vdot` proves the sharp bound using the exact
  characteristic shift $\alpha(y, t) = \alpha(1 - x + y, t + x - 1)$ for $y \in [0, x]$.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 1. Global Stability Constants (`lyapunovGlobalR`, `lyapunovGlobalRho`) -/

section StabilityConstants

/-- $\varepsilon$-independent global stability prefactor
$R(\gamma, B) = \max(\gamma, (1 + \bar{l}_1(B))^2)$ (lines 835–840). -/
noncomputable def lyapunovGlobalR (γ B : ℝ) : ℝ := max γ ((1 + lbar1 B) ^ 2)

/-- Function-level definitional equation for `lyapunovGlobalR`. -/
theorem lyapunovGlobalR_def (γ B : ℝ) :
    lyapunovGlobalR γ B = max γ ((1 + lbar1 B) ^ 2) := by rfl

/-- Evaluation equation for `lyapunovGlobalR`. -/
@[simp] theorem lyapunovGlobalR_apply (γ B : ℝ) :
    lyapunovGlobalR γ B = max γ ((1 + lbar1 B) ^ 2) := by rfl

/-- Strict positivity of `lyapunovGlobalR γ B` for `0 < γ`. -/
theorem lyapunovGlobalR_pos {γ B : ℝ} (hγ : 0 < γ) : 0 < lyapunovGlobalR γ B :=
  lt_of_lt_of_le hγ (le_max_left _ _)

/-- $\varepsilon$-independent global stability exponent
$\rho(\gamma, c, B) = \max(1 / \gamma, e^c (1 + \bar{k}_1(B))^2)$ (lines 836–840). -/
noncomputable def lyapunovGlobalRho (γ c B : ℝ) : ℝ :=
  max (1 / γ) (Real.exp c * (1 + kbar1 B) ^ 2)

/-- Function-level definitional equation for `lyapunovGlobalRho`. -/
theorem lyapunovGlobalRho_def (γ c B : ℝ) :
    lyapunovGlobalRho γ c B = max (1 / γ) (Real.exp c * (1 + kbar1 B) ^ 2) := by rfl

/-- Evaluation equation for `lyapunovGlobalRho`. -/
@[simp] theorem lyapunovGlobalRho_apply (γ c B : ℝ) :
    lyapunovGlobalRho γ c B = max (1 / γ) (Real.exp c * (1 + kbar1 B) ^ 2) := by rfl

/-- Strict positivity of `lyapunovGlobalRho γ c B` for `0 < γ`. -/
theorem lyapunovGlobalRho_pos {γ c B : ℝ} (hγ : 0 < γ) : 0 < lyapunovGlobalRho γ c B :=
  lt_of_lt_of_le (one_div_pos.mpr hγ) (le_max_left _ _)

/-- Upper bound `lyapunovEps0 B c ≤ 1` (line 840). -/
theorem lyapunovEps0_le_one (B c : ℝ) : lyapunovEps0 B c ≤ 1 := by
  rw [lyapunovEps0_def]; exact min_le_left 1 _

end StabilityConstants

/-! ### 2. Section 5 Global Stability and Barbalat Convergence (`lyapunov_stability_of_vdot`) -/

section LyapunovStabilityProofs

private lemma antitoneOn_add_integral_of_hasDerivWithinAt_le {V V' q : ℝ → ℝ} {t₀ : ℝ}
    (hV_deriv : ∀ t ≥ t₀, HasDerivWithinAt V (V' t) (Ici t₀) t)
    (hq_cont : ContinuousOn q (Ici t₀)) (hle : ∀ t ≥ t₀, V' t + q t ≤ 0) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → V t₂ + ∫ s in t₁..t₂, q s ≤ V t₁ := by
  let Φ : ℝ → ℝ := fun t ↦ V t + ∫ s in t₀..t, q s
  have hF : ∀ T ≥ t₀, ContinuousOn (Function.uncurry fun s (_ : ℝ) ↦ q s)
      (Icc t₀ T ×ˢ Icc t₀ T) := fun T _ ↦
    (hq_cont.mono Icc_subset_Ici_self).comp continuousOn_fst fun _ hp ↦ hp.1
  have hq_int : ContinuousOn (fun s ↦ ∫ τ in t₀..s, q τ) (Ici t₀) := fun t ht ↦ by
    set T : ℝ := t + 1; have h0T : t₀ ≤ T := by dsimp [T]; linarith [mem_Ici.mp ht]
    exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn (hF T h0T) ⟨le_rfl, h0T⟩
      continuousOn_id (fun _ hs ↦ hs) t ⟨ht, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, by change t < T; dsimp [T]; linarith,
        fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)
  have hanti : AntitoneOn Φ (Ici t₀) := antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ V' t + q t) (convex_Ici t₀)
    (ContinuousOn.add (fun t ht ↦ (hV_deriv t ht).continuousWithinAt) hq_int)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; have ht_gt : t₀ < t := mem_Ioi.mp ht; set T : ℝ := t + 1
      have hd_int := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
        (F := fun τ _ ↦ q τ) (Ft := fun _ _ ↦ 0) (hF T (by dsimp [T]; linarith))
        continuousOn_const (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _)
        ⟨le_rfl, by dsimp [T]; linarith⟩ ⟨ht_gt.le, by dsimp [T]; linarith⟩
        eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Icc t₀ T))
      exact (((hV_deriv t ht_gt.le).hasDerivAt (Ici_mem_nhds ht_gt)).add ((hd_int.congr_deriv
        (by simp)).hasDerivAt (Icc_mem_nhds ht_gt (by dsimp [T]; linarith)))).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact hle t (mem_Ioi.mp ht).le)
  intro t₁ t₂ ht₁ ht₁₂
  have hsub : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b → uIcc a b ⊆ Ici t₀ :=
    fun ha hab _ hx ↦ (le_min ha (ha.trans hab)).trans hx.1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hq_cont.mono (hsub le_rfl ht₁)).intervalIntegrable (μ := volume))
    ((hq_cont.mono (hsub ht₁ ht₁₂)).intervalIntegrable (μ := volume))
  have hle_Φ := hanti ht₁ (ht₁.trans ht₁₂) ht₁₂; dsimp [Φ] at hle_Φ; linarith

private lemma integrableOn_Ici_and_integral_le_of_intervalIntegral_le {q : ℝ → ℝ} {t₀ C : ℝ}
    (hq_cont : ContinuousOn q (Ici t₀)) (hq_nn : ∀ t ≥ t₀, 0 ≤ q t)
    (hbdd : ∀ T ≥ t₀, ∫ s in t₀..T, q s ≤ C) :
    IntegrableOn q (Ici t₀) volume ∧ ∫ s in Ici t₀, q s ≤ C := by
  have hint_Ioi : IntegrableOn q (Ioi t₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := C) (a := t₀) (b := fun T ↦ T)
      (l := atTop) (fun T ↦ ?_) tendsto_id ?_
    · by_cases hT : t₀ ≤ T
      · exact ((hq_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_lt.mpr (le_of_not_ge hT))]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop t₀] with T hT
      have hc : ∫ s in t₀..T, ‖q s‖ = ∫ s in t₀..T, q s := intervalIntegral.integral_congr
        fun s hs ↦ Real.norm_of_nonneg (hq_nn s (uIcc_of_le hT ▸ hs).1)
      rw [hc]; exact hbdd T hT
  have hint_Ici : IntegrableOn q (Ici t₀) volume := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨hint_Ici, ?_⟩; rw [integral_Ici_eq_integral_Ioi]
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi t₀ hint_Ioi tendsto_id)
    ((eventually_ge_atTop t₀).mono fun T hT ↦ hbdd T hT)

/-- Joint space-time continuity of the Volterra half-line convolution `halfLineConv` on
$[0, 1] \times [0, \infty)$. -/
theorem continuousOn_halfLineConv_prod_Ici {a b : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hb : ContinuousOn (Function.uncurry b) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ halfLineConv (fun y ↦ a y p.2) (fun y ↦ b y p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  intro p₀ hp₀; set T : ℝ := p₀.2 + 1
  have h0T : (0 : ℝ) ≤ T := by dsimp [T]; linarith [mem_Ici.mp hp₀.2]
  let px : ℝ → ℝ := fun z ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one z : ℝ)
  let pt : ℝ → ℝ := fun s ↦ (Set.projIcc (0 : ℝ) T h0T s : ℝ)
  have hp_c : Continuous (fun q : ℝ × ℝ ↦ (px q.1, pt q.2)) :=
    (continuous_subtype_val.comp continuous_projIcc).comp continuous_fst |>.prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hmem : ∀ q : ℝ × ℝ, (px q.1, pt q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := fun q ↦
    ⟨(Set.projIcc 0 1 zero_le_one q.1).2, (Set.projIcc 0 T h0T q.2).2⟩
  have hac := (ha.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp_continuous hp_c hmem
  have hbc := (hb.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp_continuous hp_c hmem
  have hH : Continuous
      (fun (p : ℝ × ℝ) (y : ℝ) ↦ a (px y) (pt p.2) * b (px (p.1 - y)) (pt p.2)).uncurry :=
    (hac.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul (hbc.comp
      (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))
  have hc_rect : ContinuousOn
      (fun p : ℝ × ℝ ↦ halfLineConv (fun y ↦ a y p.2) (fun y ↦ b y p.2) p.1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hH continuous_fst).continuousOn.congr fun p hp ↦ ?_
    rw [halfLineConv_eq_intervalIntegral _ _ hp.1.1]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hp.1.1] at hy
    simp [px, pt, Set.projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans hp.1.2⟩,
      Set.projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr hy.2, (sub_le_self p.1 hy.1).trans hp.1.2⟩,
      Set.projIcc_of_mem h0T hp.2]
  exact (hc_rect p₀ ⟨hp₀.1, hp₀.2, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.univ ×ˢ Iio T, isOpen_univ.prod isOpen_Iio,
      ⟨trivial, by change p₀.2 < T; dsimp [T]; linarith⟩,
      fun q hq ↦ ⟨hq.2.1, hq.2.2, le_of_lt hq.1.2⟩⟩)

/-- Uniform bound on `lyapunovTau γ c khat w` on the compact rectangle `[0, 1] × [0, T]`. -/
theorem exists_bound_lyapunovTau {γ c : ℝ} (hγ0 : 0 < γ) (hc : 0 < c) {khat w : ℝ → ℝ → ℝ}
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hw : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) (T : ℝ) :
    ∃ Bt : ℝ, 0 ≤ Bt ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      |lyapunovTau γ c (fun y ↦ khat y t) (fun y ↦ w y t) x| ≤ Bt := by
  obtain ⟨Bw, _, hBw⟩ := exists_nonneg_bound_on_rect hw T
  obtain ⟨Bk, hBk0, hBk⟩ := exists_nonneg_bound_on_rect hkhat T
  refine ⟨γ * (Real.exp c * Bw + Bk * (Real.exp c * Bw)) * Bw, by positivity, fun x hx t ht ↦ ?_⟩
  rw [lyapunovTau_apply, abs_mul, abs_mul]
  have hWc := weightedL2Sq01_nonneg c (fun y ↦ w y t)
  have hfac : |γ / (1 + weightedL2Sq01 c (fun y ↦ w y t))| ≤ γ := by
    rw [abs_of_pos (div_pos hγ0 (by linarith))]; exact div_le_self hγ0.le (by linarith)
  have hexpw : ∀ y ∈ Icc (0 : ℝ) 1, |Real.exp (c * y) * w y t| ≤ Real.exp c * Bw := fun y hy ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.2, hc])) (hBw y hy t ht)
      (abs_nonneg _) (Real.exp_pos _).le
  have hadj : |adjConv01 (fun y ↦ khat y t) (fun y ↦ Real.exp (c * y) * w y t) x| ≤
      Bk * (Real.exp c * Bw) := by
    rw [adjConv01_apply, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1)
      (C := Bk * (Real.exp c * Bw)) fun y hy ↦ by
        rw [uIoc_of_le hx.2] at hy; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBk (y - x) ⟨sub_nonneg.mpr hy.1.le, (sub_le_self y hx.1).trans hy.2⟩
          t ht) (hexpw y ⟨hx.1.trans hy.1.le, hy.2⟩) (abs_nonneg _) hBk0
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
    exact hb.trans (mul_le_of_le_one_right (mul_nonneg hBk0 (by positivity)) (sub_le_self 1 hx.1))
  exact mul_le_mul (mul_le_mul hfac ((abs_sub _ _).trans (add_le_add (hexpw x hx) hadj))
    (abs_nonneg _) hγ0.le) (hBw 0 ⟨le_rfl, zero_le_one⟩ t ht) (abs_nonneg _) (by positivity)

/-- Spatial $L^2([0, 1])$ derivative bound for `khat_t` derived from pointwise `ε` accuracy
relative to `kernelDerivOp`. -/
theorem l2Norm01_khat_t_le_of_pointwise {γ c ε B : ℝ} (hε0 : 0 ≤ ε)
    {u khat khat_t βhat : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt)
    (hkt_pt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |kernelDerivOp (fun y ↦ βhat y t) (fun z ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
        (fun y ↦ backsteppingOp (fun q ↦ u q t) (fun q ↦ khat q t) y) z) (βhat z t)) x -
        khat_t x t| ≤ ε) :
    ∀ t ≥ 0, l2Norm01 (fun y ↦ khat_t y t) ≤ l2Norm01 (kernelDerivOp (fun y ↦ βhat y t)
      (fun x ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
        (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x) (βhat x t))) + ε := by
  intro t ht
  let kd_t : ℝ → ℝ := kernelDerivOp (fun y ↦ βhat y t) (fun x ↦ projOp B (lyapunovTau γ c
    (fun y ↦ khat y t) (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x)
    (βhat x t))
  let err_t : ℝ → ℝ := fun x ↦ khat_t x t - kd_t x
  have hk_s := intervalIntegral.continuousOn_slice_left hkhat ht
  have hw_s := continuousOn_backsteppingOp (intervalIntegral.continuousOn_slice_left hu ht) hk_s
  have hβhat_s := intervalIntegral.continuousOn_slice_left hβhat ht
  have hβt_m : AEStronglyMeasurable (fun x ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
      (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x) (βhat x t))
      (volume.restrict (Icc 0 1)) :=
    aestronglyMeasurable_projOp B ((continuousOn_lyapunovTau hk_s hw_s).aestronglyMeasurable
      measurableSet_Icc) (hβhat_s.aestronglyMeasurable measurableSet_Icc)
  have hk0_m := (continuousOn_exactKernelOp hβhat_s).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβt_m hk0_m
  have hkd_m : AEStronglyMeasurable kd_t (volume.restrict (Icc (0 : ℝ) 1)) := by
    dsimp [kd_t]; rw [kernelDerivOp_def]
    exact (hβt_m.neg.add (hc_m.const_mul 2)).sub
      (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hc_m hk0_m)
  have herr_m := (hkhat_t_meas t ht).sub hkd_m
  have herr_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |err_t x| ≤ ε := fun x hx ↦ by
    dsimp [err_t, kd_t]; rw [abs_sub_comm]; exact hkt_pt x hx t ht
  obtain ⟨Kt, hKt⟩ := hkhat_t_bdd (t + 1) (by linarith)
  have hkt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hkhat_t_meas t ht)
    fun x hx ↦ hKt x hx t ⟨ht, by linarith⟩
  have herr_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd herr_m herr_bdd
  have hkd_sq : IntervalIntegrable (fun x ↦ (kd_t x) ^ 2) volume 0 1 := by
    have hneg_sq := herr_sq.congr fun x _ ↦ (neg_sq (err_t x)).symm
    exact ((hkt_sq.add ((intervalIntegrable_mul_of_sq (hkhat_t_meas t ht) herr_m.neg hkt_sq
      hneg_sq).const_mul 2)).add hneg_sq).congr fun x _ ↦ by dsimp [err_t]; ring
  have hadd := l2Norm01_add_le_of_sq hkd_m herr_m hkd_sq herr_sq
  rw [show kd_t + ((fun x ↦ khat_t x t) - kd_t) = fun y ↦ khat_t y t from
    funext fun _ ↦ by dsimp; ring] at hadd
  exact hadd.trans (add_le_add_right (l2Norm01_le_of_bdd hε0 herr_m herr_bdd) (l2Norm01 kd_t))

private lemma aestronglyMeasurable_derivWithin_Ici {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (0 : ℝ)))
    (hdf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici (0 : ℝ)) t) :
    AEStronglyMeasurable f' (volume.restrict (Ici (0 : ℝ))) := by
  let dq : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (f (t + 1 / ((n : ℝ) + 1)) - f t)
  refine aestronglyMeasurable_of_tendsto_ae (f := dq) atTop (fun n : ℕ ↦ ?_)
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
  · have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact (continuousOn_const.mul ((hf.comp
      (continuousOn_id.add (continuousOn_const (c := 1 / ((n : ℝ) + 1))))
      fun t ht ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) hinv_nn)).sub
        hf)).aestronglyMeasurable measurableSet_Ici
  let seq : ℕ → ℝ := fun n ↦ t + 1 / ((n : ℝ) + 1)
  have hseq_lim : Tendsto seq atTop (𝓝[Ici (0 : ℝ) \ {t}] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n : ℕ ↦ ?_)
    · have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [seq] using (tendsto_const_nhds (x := t)).add hdiv
    · have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) hinv_pos.le),
        ne_of_gt (lt_add_of_pos_right t hinv_pos)⟩
  exact ((hasDerivWithinAt_iff_tendsto_slope.mp (hdf t ht)).comp hseq_lim).congr fun n ↦ by
    simp only [Function.comp_apply, dq, seq, slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left,
      one_div, inv_inv]

private lemma khat_abs_le_kbar1 {B ε : ℝ} (hB : 0 ≤ B) (hε1 : ε ≤ 1) {khat βhat : ℝ → ℝ}
    (hβhat : ∀ y ∈ Icc (0 : ℝ) 1, |βhat y| ≤ B)
    (hk_acc : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp βhat y - khat y| ≤ ε)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : |khat y| ≤ kbar1 B := by
  rw [kbar1_def]; linarith [abs_exactKernelOp_le_exp hB hβhat hy,
    abs_sub_abs_le_abs_sub (khat y) (exactKernelOp βhat y),
    (abs_sub_comm (khat y) _).trans_le (hk_acc y hy)]

private lemma invApproxKernelOp_abs_le_lbar1 {B ε : ℝ} (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {khat βhat : ℝ → ℝ} (hβhat : ∀ y ∈ Icc (0 : ℝ) 1, |βhat y| ≤ B)
    (hk_acc : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp βhat y - khat y| ≤ ε)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : |invApproxKernelOp khat y| ≤ lbar1 B := by
  have hle_k : B * Real.exp B + ε ≤ kbar1 B := by rw [kbar1_def]; linarith
  refine (invApproxKernelOp_abs_le hB hε0 hβhat
    (fun z hz ↦ by rw [abs_sub_comm]; exact hk_acc z hz) hy).trans ?_
  rw [lbar1_def]
  exact mul_le_mul hle_k (Real.exp_le_exp.mpr hle_k) (Real.exp_pos _).le (kbar1_pos hB).le

private lemma l2Norm01_u_le_w_of_acc {B ε : ℝ} (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u khat βhat : ℝ → ℝ} (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (hkhat : ContinuousOn khat (Icc (0 : ℝ) 1)) (hβhat : ∀ y ∈ Icc (0 : ℝ) 1, |βhat y| ≤ B)
    (hk_acc : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp βhat y - khat y| ≤ ε) :
    l2Norm01 u ≤ (1 + lbar1 B) * l2Norm01 (backsteppingOp u khat) := by
  have hw := continuousOn_backsteppingOp hu hkhat
  rw [l2Norm01_congr_Icc ((approxBackstepping_iff hu hw hkhat).mp fun _ _ ↦ rfl)]
  exact l2Norm01_backsteppingOp_le_of_continuousOn (lbar1_pos hB).le hw
    (continuousOn_invApproxKernelOp hkhat)
    fun y hy ↦ invApproxKernelOp_abs_le_lbar1 hB hε0 hε1 hβhat hk_acc hy

private lemma lyapunov_global_exp_bound {B c γ ε : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ0 : 0 < γ)
    {u khat βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let V : ℝ → ℝ := fun t ↦ lyapunovFunctional γ c (fun x ↦ w x t) β (fun x ↦ βhat x t)
    (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
      lyapunovGlobalR γ B * (Real.exp (2 * V t) - 1)) ∧ 2 * V 0 ≤
      lyapunovGlobalRho γ c B * lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0) := by
  intro w V; refine ⟨fun t ht ↦ ?_, ?_⟩
  · set Wc : ℝ := weightedL2Sq01 c (fun x ↦ w x t)
    have hWc_nn := weightedL2Sq01_nonneg c (fun x ↦ w x t)
    have hw_s := continuousOn_backsteppingOp (intervalIntegral.continuousOn_slice_left hu ht)
      (intervalIntegral.continuousOn_slice_left hkhat ht)
    have hu_l2 := l2Norm01_u_le_w_of_acc hB.le hε0 hε1
      (intervalIntegral.continuousOn_slice_left hu ht)
      (intervalIntegral.continuousOn_slice_left hkhat ht)
      (fun z hz ↦ hβhat_bdd z hz t ht) (fun z hz ↦ hk_acc z hz t ht)
    have hu_sq : l2Sq01 (fun x ↦ u x t) ≤ (1 + lbar1 B) ^ 2 * Wc := by
      have hsq : l2Sq01 (fun x ↦ u x t) ≤ (1 + lbar1 B) ^ 2 * l2Sq01 (fun x ↦ w x t) := by
        rw [← l2Norm01_sq (fun x ↦ u x t), ← l2Norm01_sq (fun x ↦ w x t), ← mul_pow]
        exact pow_le_pow_left₀ (l2Norm01_nonneg _) hu_l2 2
      exact hsq.trans (mul_le_mul_of_nonneg_left
        (l2Sq01_le_weightedL2Sq01_of_continuousOn hc.le hw_s) (sq_nonneg _))
    set a : ℝ := Real.log (1 + Wc); set b : ℝ := (1 / γ) * l2Sq01 (fun x ↦ β x - βhat x t)
    have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
    have hb0 : 0 ≤ b := mul_nonneg (one_div_nonneg.mpr hγ0.le) (l2Sq01_nonneg _)
    have hexp_a : Wc = Real.exp a - 1 := by rw [Real.exp_log (by linarith)]; ring
    have ha_exp : 0 ≤ Real.exp a - 1 := by linarith [Real.one_le_exp ha0]
    have hb_exp : 0 ≤ Real.exp b - 1 := by linarith [Real.one_le_exp hb0]
    have hexp_sum : (Real.exp a - 1) + (Real.exp b - 1) ≤ Real.exp (2 * V t) - 1 := by
      have hV_eq : a + b = 2 * V t := by
        dsimp [V]; rw [lyapunovFunctional_apply]; dsimp [a, b, Wc]; ring
      rw [← hV_eq, Real.exp_add]; nlinarith [mul_nonneg ha_exp hb_exp]
    have hR1 : (1 + lbar1 B) ^ 2 ≤ lyapunovGlobalR γ B := by
      rw [lyapunovGlobalR_def]; exact le_max_right _ _
    have hR2 : γ ≤ lyapunovGlobalR γ B := by rw [lyapunovGlobalR_def]; exact le_max_left _ _
    rw [lyapunovStateNormSq_apply]
    calc l2Sq01 (fun x ↦ u x t) + l2Sq01 (fun x ↦ β x - βhat x t)
        ≤ (1 + lbar1 B) ^ 2 * (Real.exp a - 1) + γ * (Real.exp b - 1) := by
          have hbq : l2Sq01 (fun x ↦ β x - βhat x t) = γ * b := by dsimp [b]; field_simp [hγ0.ne']
          exact add_le_add (by simpa [hexp_a] using hu_sq)
            (hbq ▸ mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp b]) hγ0.le)
      _ ≤ lyapunovGlobalR γ B * ((Real.exp a - 1) + (Real.exp b - 1)) := by
          linarith [mul_le_mul_of_nonneg_right hR1 ha_exp, mul_le_mul_of_nonneg_right hR2 hb_exp]
      _ ≤ lyapunovGlobalR γ B * (Real.exp (2 * V t) - 1) :=
          mul_le_mul_of_nonneg_left hexp_sum (lyapunovGlobalR_pos hγ0).le
  · set Wc0 : ℝ := weightedL2Sq01 c (fun x ↦ w x 0)
    have hWc0_nn := weightedL2Sq01_nonneg c (fun x ↦ w x 0)
    have hu0_s := intervalIntegral.continuousOn_slice_left hu le_rfl
    have hk0_s := intervalIntegral.continuousOn_slice_left hkhat le_rfl
    have hw0_l2 : l2Norm01 (fun x ↦ w x 0) ≤ (1 + kbar1 B) * l2Norm01 (fun x ↦ u x 0) :=
      l2Norm01_backsteppingOp_le_of_continuousOn (kbar1_pos hB.le).le hu0_s hk0_s fun y hy ↦
        khat_abs_le_kbar1 hB.le hε1 (fun z hz ↦ hβhat_bdd z hz 0 le_rfl)
          (fun z hz ↦ hk_acc z hz 0 le_rfl) hy
    have hw0_sq : l2Sq01 (fun x ↦ w x 0) ≤ (1 + kbar1 B) ^ 2 * l2Sq01 (fun x ↦ u x 0) := by
      rw [← l2Norm01_sq (fun x ↦ w x 0), ← l2Norm01_sq (fun x ↦ u x 0), ← mul_pow]
      exact pow_le_pow_left₀ (l2Norm01_nonneg _) hw0_l2 2
    have hWc0_le : Wc0 ≤ Real.exp c * (1 + kbar1 B) ^ 2 * l2Sq01 (fun x ↦ u x 0) :=
      (weightedL2Sq01_le_exp_mul_l2Sq01_of_continuousOn hc.le
        (continuousOn_backsteppingOp hu0_s hk0_s)).trans
        ((mul_le_mul_of_nonneg_left hw0_sq (Real.exp_pos c).le).trans_eq (by ring))
    have hρ1 : 1 / γ ≤ lyapunovGlobalRho γ c B := by
      rw [lyapunovGlobalRho_def]; exact le_max_left _ _
    have hρ2 : Real.exp c * (1 + kbar1 B) ^ 2 ≤ lyapunovGlobalRho γ c B := by
      rw [lyapunovGlobalRho_def]; exact le_max_right _ _
    have hlog : Real.log (1 + Wc0) ≤ Wc0 := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Wc0)]
    dsimp [V]; rw [lyapunovFunctional_apply, lyapunovStateNormSq_apply]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log (1 + Wc0) +
        (1 / (2 * γ)) * l2Sq01 (fun x ↦ β x - βhat x 0)) =
      Real.log (1 + Wc0) + (1 / γ) * l2Sq01 (fun x ↦ β x - βhat x 0) by ring]
    linarith [hlog.trans hWc0_le,
      mul_le_mul_of_nonneg_right hρ2 (l2Sq01_nonneg (fun x ↦ u x 0)),
      mul_le_mul_of_nonneg_right hρ1 (l2Sq01_nonneg (fun x ↦ β x - βhat x 0))]

private lemma characteristic_bounds_of_backstepping {B ε Cw : ℝ}
    (hB : 0 < B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (_hCw_nn : 0 ≤ Cw)
    {u ux ut khat βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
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
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t)
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hw_l2_bdd : ∀ t ≥ 0,
      l2Norm01 (fun x ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x) ≤ Cw) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let α : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (exactKernelOp β) x
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t →
      |α x t| ≤ (B * Real.exp B + kbar1 B) * (1 + lbar1 B) *
        l2Norm01 (fun y ↦ w y (t + x - 1))) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t →
      |u x t| ≤ ((B * Real.exp B + kbar1 B) + B * (1 + B * Real.exp B)) * (1 + lbar1 B) *
        l2Norm01 (fun y ↦ w y (t + x - 1))) ∧
    (∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |u x t| ≤ Cu) := by
  intro w α; let k0 : ℝ → ℝ := exactKernelOp β
  have hk0_c : ContinuousOn k0 (Icc (0 : ℝ) 1) := continuousOn_exactKernelOp hβ
  have hu_l2_le_w : ∀ s ≥ 0,
      l2Norm01 (fun y ↦ u y s) ≤ (1 + lbar1 B) * l2Norm01 (fun y ↦ w y s) := fun s hs ↦
    l2Norm01_u_le_w_of_acc hB.le hε0 hε1 (intervalIntegral.continuousOn_slice_left hu hs)
      (intervalIntegral.continuousOn_slice_left hkhat hs) (fun z hz ↦ hβhat_bdd z hz s hs)
      (fun z hz ↦ hk_acc z hz s hs)
  obtain ⟨hα_c, hαx_c, hα1, _, hα_dx, hα_dt⟩ := exact_backstepping_transport
    hu hux hut hkhat hβ hu_dx hu_dt hpde hbc
  obtain ⟨hchar1, hchar2⟩ := transport_characteristics_unit
    hα_c hαx_c hαx_c hα_dx hα_dt fun _ _ _ _ ↦ rfl
  have hα_char : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t →
      |α x t| ≤ (B * Real.exp B + kbar1 B) * (1 + lbar1 B) *
        l2Norm01 (fun y ↦ w y (t + x - 1)) := fun x hx t ht h1 ↦ by
    dsimp [α]; rw [hchar1 x hx t ht h1]
    set s : ℝ := t + x - 1; have hs : 0 ≤ s := by linarith
    have hu_s := intervalIntegral.continuousOn_slice_left hu hs
    have hk_s := intervalIntegral.continuousOn_slice_left hkhat hs
    have hdiff_c : ContinuousOn (fun y ↦ khat (1 - y) s - k0 (1 - y)) (Icc (0 : ℝ) 1) :=
      (hk_s.sub hk0_c).comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
        ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
    have hdiff_l2 : l2Norm01 (fun y ↦ khat (1 - y) s - k0 (1 - y)) ≤ B * Real.exp B + kbar1 B :=
      l2Norm01_le_of_bdd (by have := kbar1_pos hB.le; positivity)
        (hdiff_c.aestronglyMeasurable measurableSet_Icc) fun y hy ↦ by
          have hy1 : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
          linarith [abs_sub (khat (1 - y) s) (k0 (1 - y)), khat_abs_le_kbar1 hB.le hε1
            (fun z hz ↦ hβhat_bdd z hz s hs) (fun z hz ↦ hk_acc z hz s hs) hy1,
            abs_exactKernelOp_le_exp hB.le hβ_bdd hy1]
    have hcs := abs_integral_mul_le_l2Norm01
      ((hdiff_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((hu_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((hdiff_c.mul hu_s).intervalIntegrable_of_Icc zero_le_one)
    have hα1_s := hα1 s hs; dsimp only at hα1_s; rw [hα1_s]
    exact hcs.trans ((mul_le_mul hdiff_l2 (hu_l2_le_w s hs) (l2Norm01_nonneg _)
      (by have := kbar1_pos hB.le; positivity)).trans_eq (by ring))
  have hu_eq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      u x t = α x t - halfLineConv β (fun z ↦ α z t) x := fun x hx t ht ↦ by
    have heq := ((backsteppingOp_eq_iff (intervalIntegral.continuousOn_slice_left hu ht)
      (intervalIntegral.continuousOn_slice_left hα_c ht) hk0_c).mp fun _ _ ↦ rfl) hx
    rwa [backsteppingOp_congr_Icc (fun _ _ ↦ rfl) (exactKernelOp_involution_eqOn hβ) hx,
      backsteppingOp_apply] at heq
  have hu_char : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t →
      |u x t| ≤ ((B * Real.exp B + kbar1 B) + B * (1 + B * Real.exp B)) * (1 + lbar1 B) *
        l2Norm01 (fun y ↦ w y (t + x - 1)) := fun x hx t ht h1 ↦ by
    set s : ℝ := t + x - 1; have hs : 0 ≤ s := by linarith
    have hα_s_c := intervalIntegral.continuousOn_slice_left hα_c hs
    have hα_sh_c : ContinuousOn (fun y ↦ α (1 - x + y) s) (Icc (0 : ℝ) x) :=
      hα_s_c.comp (by fun_prop : ContinuousOn (fun y : ℝ ↦ 1 - x + y) (Icc 0 x)) fun y hy ↦
        ⟨by linarith [hx.2, hy.1], by linarith [hy.2]⟩
    have hshift : ∀ y ∈ Icc (0 : ℝ) x, α y t = α (1 - x + y) s := fun y hy ↦ by
      have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
      have h1xy : 1 - x + y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2, hy.1], by linarith [hy.2]⟩
      dsimp [α]; rcases le_total 1 (y + t) with hyt | hyt
      · rw [hchar1 y hy01 t ht hyt, hchar1 (1 - x + y) h1xy s hs (by dsimp [s]; linarith)]
        rw [show t + y - 1 = s + (1 - x + y) - 1 from by dsimp [s]; ring]
      · rw [hchar2 y hy01 t ht hyt, hchar2 (1 - x + y) h1xy s hs (by dsimp [s]; linarith)]
        congr 1; dsimp [s]; ring
    have hcongr : halfLineConv β (fun z ↦ α z t) x =
        ∫ y in (0 : ℝ)..x, α (1 - x + y) s * β (x - y) := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hx.1]
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy; rw [hshift y hy]
    have hβ_sh_c : ContinuousOn (fun y ↦ β (x - y)) (Icc (0 : ℝ) x) :=
      hβ.comp (by fun_prop) fun y hy ↦ ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
    have hint_abs : |∫ y in (0 : ℝ)..x, α (1 - x + y) s * β (x - y)| ≤
        B * ∫ y in (0 : ℝ)..x, |α (1 - x + y) s| := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
        (intervalIntegral.integral_mono_on hx.1
          ((hα_sh_c.mul hβ_sh_c).abs.intervalIntegrable_of_Icc hx.1)
          ((continuousOn_const.mul hα_sh_c.abs).intervalIntegrable_of_Icc hx.1) fun y hy ↦ ?_)
      rw [abs_mul, mul_comm |α _ _|]
      exact mul_le_mul_of_nonneg_right
        (hβ_bdd (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩) (abs_nonneg _)
    have htrans : ∫ y in (0 : ℝ)..x, |α (1 - x + y) s| = ∫ z in (1 - x)..1, |α z s| := by
      simpa [add_zero, sub_add_cancel] using
        intervalIntegral.integral_comp_add_left (fun z ↦ |α z s|) (1 - x) (a := 0) (b := x)
    have hsub_01 : ∫ z in (1 - x)..1, |α z s| ≤ ∫ z in (0 : ℝ)..1, |α z s| := by
      have hi1 : IntervalIntegrable (fun z ↦ |α z s|) volume 0 (1 - x) :=
        (hα_s_c.abs.mono (Icc_subset_Icc_right (sub_le_self 1 hx.1))).intervalIntegrable_of_Icc
          (sub_nonneg.mpr hx.2)
      have hi2 : IntervalIntegrable (fun z ↦ |α z s|) volume (1 - x) 1 :=
        (hα_s_c.abs.mono (Icc_subset_Icc_left (sub_nonneg.mpr hx.2))).intervalIntegrable_of_Icc
          (sub_le_self 1 hx.1)
      have hnn : 0 ≤ ∫ z in (0 : ℝ)..(1 - x), |α z s| :=
        intervalIntegral.integral_nonneg (μ := volume) (sub_nonneg.mpr hx.2) fun _ _ ↦ abs_nonneg _
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hl1_l2 : ∫ z in (0 : ℝ)..1, |α z s| ≤ l2Norm01 (fun z ↦ α z s) := by
      have hcs := abs_integral_mul_le_l2Norm01
        ((hα_s_c.abs.pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((continuousOn_const (c := (1 : ℝ))).pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((hα_s_c.abs.mul (continuousOn_const (c := (1 : ℝ)))).intervalIntegrable_of_Icc
          zero_le_one)
      have hnn : 0 ≤ ∫ z in (0 : ℝ)..1, |α z s| * 1 :=
        intervalIntegral.integral_nonneg (μ := volume) zero_le_one
          fun z _ ↦ mul_nonneg (abs_nonneg (α z s)) zero_le_one
      have h1_n : l2Norm01 (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by simp [l2Norm01_apply]
      have h2_n : l2Norm01 (fun z ↦ |α z s|) = l2Norm01 (fun z ↦ α z s) := by
        simp [l2Norm01_apply]
      rw [abs_of_nonneg hnn, h1_n, h2_n, mul_one] at hcs; simpa only [mul_one] using hcs
    have hα_l2 : l2Norm01 (fun z ↦ α z s) ≤
        (1 + B * Real.exp B) * (1 + lbar1 B) * l2Norm01 (fun y ↦ w y s) :=
      (l2Norm01_backsteppingOp_le_of_continuousOn (by positivity)
        (intervalIntegral.continuousOn_slice_left hu hs) hk0_c
        fun y hy ↦ abs_exactKernelOp_le_exp hB.le hβ_bdd hy).trans
        ((mul_le_mul_of_nonneg_left (hu_l2_le_w s hs) (by positivity)).trans_eq (by ring))
    have hconv_le : |halfLineConv β (fun z ↦ α z t) x| ≤
        B * (1 + B * Real.exp B) * (1 + lbar1 B) * l2Norm01 (fun y ↦ w y s) := by
      rw [hcongr]; refine hint_abs.trans ?_; rw [htrans]
      exact ((mul_le_mul_of_nonneg_left (hsub_01.trans hl1_l2) hB.le).trans
        (mul_le_mul_of_nonneg_left hα_l2 hB.le)).trans_eq (by ring)
    rw [hu_eq x hx t ht]
    linarith [abs_sub (α x t) (halfLineConv β (fun z ↦ α z t) x), hα_char x hx t ht h1]
  obtain ⟨Cα0, hCα0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (intervalIntegral.continuousOn_slice_left hα_c le_rfl)
  set Cα : ℝ := max (max Cα0 0) ((B * Real.exp B + kbar1 B) * (1 + lbar1 B) * Cw)
  have hCα_nn : 0 ≤ Cα := (le_max_right _ _).trans (le_max_left _ _)
  have hα_unif : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |α x t| ≤ Cα := fun x hx t ht ↦ by
    rcases le_total 1 (x + t) with h1 | h1
    · have := kbar1_pos hB.le; have := lbar1_pos hB.le
      exact ((hα_char x hx t ht h1).trans (mul_le_mul_of_nonneg_left
        (hw_l2_bdd (t + x - 1) (by linarith)) (by positivity))).trans (le_max_right _ _)
    · dsimp [α]; rw [hchar2 x hx t ht h1]
      exact ((Real.norm_eq_abs _).symm.trans_le (hCα0 (x + t) ⟨by linarith [hx.1], h1⟩)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨hα_char, hu_char, (1 + B) * Cα, mul_nonneg (by linarith) hCα_nn, fun x hx t ht ↦ ?_⟩
  rw [hu_eq x hx t ht]
  have hconv := abs_halfLineConv_le_mul hB.le hCα_nn hβ_bdd (fun y hy ↦ hα_unif y hy t ht) hx
  linarith [abs_sub (α x t) (halfLineConv β (fun z ↦ α z t) x), hα_unif x hx t ht]

private lemma w_l2_deriv_bound_of_vdot {B c ε γ Cw Cu Mwc : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ0 : 0 < γ)
    (hCw_nn : 0 ≤ Cw) (hCu_nn : 0 ≤ Cu) (hMwc_nn : 0 ≤ Mwc)
    {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hw_c : ContinuousOn (Function.uncurry
      (fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x))
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hwx_c : ContinuousOn (Function.uncurry (lyapunovTransformedWx u ux khat))
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hw1 : ∀ t, backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 1 =
      u 1 t - ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t)
    (hw0 : ∀ t, backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 0 = u 0 t)
    (hw_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y)
        (lyapunovTransformedWx u ux khat x t) (Icc (0 : ℝ) 1) x)
    (hpde_w : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, lyapunovTransformedWt u ut khat khat_t x t =
      lyapunovTransformedWx u ux khat x t +
        backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t) x *
          backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 0 -
        halfLineConv (fun y ↦ khat_t y t) (backsteppingOp (fun y ↦
          backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y)
          (invApproxKernelOp (fun y ↦ khat y t))) x +
        backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) 0 *
          (-(exactKernelOp (fun y ↦ βhat y t) x - khat x t) + halfLineConv (fun y ↦ βhat y t)
            (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x))
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t)
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hkt_acc : ∀ t ≥ 0, l2Norm01 (fun y ↦ khat_t y t) ≤
      l2Norm01 (kernelDerivOp (fun y ↦ βhat y t) (fun x ↦ projOp B (lyapunovTau γ c
        (fun y ↦ khat y t) (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x)
        (βhat x t))) + ε)
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt)
    (hw_l2_bdd : ∀ t ≥ 0,
      l2Norm01 (fun x ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x) ≤ Cw)
    (hWc_le_Mwc : ∀ t ≥ 0,
      1 + weightedL2Sq01 c (fun x ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x) ≤ Mwc)
    (hu_unif : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |u x t| ≤ Cu) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    ∃ MW : ℝ, ∀ t ≥ 0,
      |2 * ∫ x in (0 : ℝ)..1, w x t * lyapunovTransformedWt u ut khat khat_t x t| ≤ MW := by
  intro w; let wx := lyapunovTransformedWx u ux khat
  let wt := lyapunovTransformedWt u ut khat khat_t
  set Cτ : ℝ := (γ / 2) * Real.exp (c / 2) * (Cu ^ 2 + Mwc) * (1 + kbar1 B)
  have hCτ_nn : 0 ≤ Cτ := by dsimp [Cτ]; have := kbar1_pos hB.le; positivity
  set Ckt : ℝ := Cτ * (1 + B * Real.exp B * (2 + B * Real.exp B)) + ε
  have hCkt_nn : 0 ≤ Ckt := by dsimp [Ckt]; positivity
  refine ⟨2 * ((1 / 2 : ℝ) * Cu ^ 2 + 2 * B * (1 + kbar1 B) * Cu * Cw +
    Cw * (Ckt * ((1 + lbar1 B) * Cw)) + Cu * Cw * deltaBar B), fun t ht ↦ ?_⟩
  have hk_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |khat y t| ≤ kbar1 B := fun y hy ↦
    khat_abs_le_kbar1 hB.le hε1 (fun z hz ↦ hβhat_bdd z hz t ht) (fun z hz ↦ hk_acc z hz t ht) hy
  have hl_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |invApproxKernelOp (fun z ↦ khat z t) y| ≤ lbar1 B :=
    fun y hy ↦ invApproxKernelOp_abs_le_lbar1 hB.le hε0 hε1
      (fun z hz ↦ hβhat_bdd z hz t ht) (fun z hz ↦ hk_acc z hz t ht) hy
  have hw0_unif : |w 0 t| ≤ Cu := by
    dsimp [w]; rw [hw0 t]; exact hu_unif 0 ⟨le_rfl, zero_le_one⟩ t ht
  have hk_s := intervalIntegral.continuousOn_slice_left hkhat ht
  have hβhat_s := intervalIntegral.continuousOn_slice_left hβhat ht
  have hw_s := intervalIntegral.continuousOn_slice_left hw_c ht
  have hwx_s := intervalIntegral.continuousOn_slice_left hwx_c ht
  let Af : ℝ → ℝ := fun x ↦ backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t) x * w 0 t
  let Ωf : ℝ → ℝ := fun x ↦ halfLineConv (fun y ↦ khat_t y t)
    (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ khat y t))) x
  let δf : ℝ → ℝ := fun x ↦ -(exactKernelOp (fun y ↦ βhat y t) x - khat x t) +
    halfLineConv (fun y ↦ βhat y t) (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x
  have hA_c : ContinuousOn Af (Icc (0 : ℝ) 1) :=
    (continuousOn_backsteppingOp (hβ.sub hβhat_s) hk_s).mul continuousOn_const
  have hδ_c : ContinuousOn δf (Icc (0 : ℝ) 1) := ((continuousOn_exactKernelOp hβhat_s).sub
    hk_s).neg.add (continuousOn_halfLineConv hβhat_s
      ((continuousOn_exactKernelOp hβhat_s).sub hk_s))
  have hδ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |δf x| ≤ deltaBar B := fun x hx ↦ by
    have hc_le := abs_halfLineConv_le_mul hB.le hε0
      (fun y hy ↦ hβhat_bdd y hy t ht) (fun y hy ↦ hk_acc y hy t ht) hx
    have htri := abs_add_le (-(exactKernelOp (fun y ↦ βhat y t) x - khat x t))
      (halfLineConv (fun y ↦ βhat y t) (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x)
    rw [abs_neg] at htri; rw [deltaBar_def]; nlinarith [hk_acc x hx t ht]
  obtain ⟨Kt, hKt⟩ := hkhat_t_bdd (t + 1) (by linarith)
  have hkt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hkhat_t_meas t ht)
    fun y hy ↦ hKt y hy t ⟨ht, by linarith⟩
  have hu_back_c : ContinuousOn (backsteppingOp (fun y ↦ w y t)
      (invApproxKernelOp (fun y ↦ khat y t))) (Icc (0 : ℝ) 1) :=
    continuousOn_backsteppingOp hw_s (continuousOn_invApproxKernelOp hk_s)
  have hu_back_m := hu_back_c.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hkt_l2_le : l2Norm01 (fun y ↦ khat_t y t) ≤ Ckt := by
    let τ_t : ℝ → ℝ := lyapunovTau γ c (fun y ↦ khat y t) (fun y ↦ w y t)
    let βt_t : ℝ → ℝ := fun x ↦ projOp B (τ_t x) (βhat x t)
    have hτ_c : ContinuousOn τ_t (Icc (0 : ℝ) 1) := continuousOn_lyapunovTau hk_s hw_s
    have hβt_m : AEStronglyMeasurable βt_t (volume.restrict (Icc 0 1)) :=
      aestronglyMeasurable_projOp B (hτ_c.aestronglyMeasurable measurableSet_Icc)
        (hβhat_s.aestronglyMeasurable measurableSet_Icc)
    obtain ⟨Bτ, hBτ⟩ := isCompact_Icc.exists_bound_of_continuousOn hτ_c
    have hβt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd hβt_m fun x hx ↦
      (abs_projOp_le B _ _).trans ((Real.norm_eq_abs _).symm.trans_le (hBτ x hx))
    have hβt_l2 : l2Norm01 βt_t ≤ l2Norm01 τ_t := by
      rw [l2Norm01_apply, l2Norm01_apply]
      exact Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on zero_le_one hβt_sq
        ((hτ_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
        fun x _ ↦ projOp_sq_le B (τ_t x) (βhat x t))
    have hτ_le : l2Norm01 τ_t ≤ Cτ := by
      set Wct := weightedL2Sq01 c (fun x ↦ w x t)
      have h1 := l2Norm01_lyapunovTau_le hγ0 hc (kbar1_pos hB.le).le hk_s hw_s hk_bdd
      have hWct_nn := weightedL2Sq01_nonneg c (fun x ↦ w x t)
      have hw0_sq : (w 0 t) ^ 2 ≤ Cu ^ 2 := by
        rw [← sq_abs (w 0 t)]; exact pow_le_pow_left₀ (abs_nonneg _) hw0_unif 2
      have hfrac : ((w 0 t) ^ 2 + Wct) / (1 + Wct) ≤ Cu ^ 2 + Mwc :=
        (div_le_self (by positivity) (by linarith)).trans (by linarith [hWc_le_Mwc t ht])
      have heq : (γ / 2) * (Real.exp (c / 2) / (1 + Wct)) * ((w 0 t) ^ 2 + Wct) *
          (1 + kbar1 B) = (γ / 2) * Real.exp (c / 2) *
            (((w 0 t) ^ 2 + Wct) / (1 + Wct)) * (1 + kbar1 B) := by ring
      refine h1.trans ?_; rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity))
        (by have := kbar1_pos hB.le; positivity)
    have hkd_le := l2Norm01_kernelDerivOp_le_of_sq hB.le hβhat_s
      (fun y hy ↦ hβhat_bdd y hy t ht) hβt_m hβt_sq
    have hkt := hkt_acc t ht; dsimp [βt_t, τ_t, w] at hkt hkd_le hβt_l2 ⊢
    have hfac : 0 ≤ 1 + B * Real.exp B * (2 + B * Real.exp B) := by positivity
    nlinarith
  have hΩ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |Ωf x| ≤ Ckt * ((1 + lbar1 B) * Cw) := fun x hx ↦
    (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 (hkhat_t_meas t ht) hu_back_m hkt_sq
      ((hu_back_c.pow 2).intervalIntegrable_of_Icc zero_le_one) hx).trans
      (mul_le_mul hkt_l2_le ((l2Norm01_backsteppingOp_le_of_continuousOn (lbar1_pos hB.le).le hw_s
        (continuousOn_invApproxKernelOp hk_s) hl_bdd).trans (mul_le_mul_of_nonneg_left
          (hw_l2_bdd t ht) (by have := lbar1_pos hB.le; positivity)))
        (l2Norm01_nonneg _) hCkt_nn)
  have hΩ_m : AEStronglyMeasurable Ωf (volume.restrict (Icc (0 : ℝ) 1)) :=
    aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable (hkhat_t_meas t ht) hu_back_m
  have hi_wx : IntervalIntegrable (fun x ↦ w x t * wx x t) volume 0 1 :=
    (hw_s.mul hwx_s).intervalIntegrable_of_Icc zero_le_one
  have hi_A : IntervalIntegrable (fun x ↦ w x t * Af x) volume 0 1 :=
    (hw_s.mul hA_c).intervalIntegrable_of_Icc zero_le_one
  have hi_Ω : IntervalIntegrable (fun x ↦ w x t * Ωf x) volume 0 1 := by
    obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_s
    exact intervalIntegrable_of_aestronglyMeasurable_bdd
      ((hw_s.aestronglyMeasurable measurableSet_Icc).mul hΩ_m)
      (C := max Bw 0 * (Ckt * ((1 + lbar1 B) * Cw))) fun x hx ↦ by
        rw [abs_mul]; exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le
          ((hBw x hx).trans (le_max_left _ _))) (hΩ_bdd x hx) (abs_nonneg _) (le_max_right _ _)
  have hi_δ : IntervalIntegrable (fun x ↦ w x t * (w 0 t * δf x)) volume 0 1 :=
    (hw_s.mul (continuousOn_const.mul hδ_c)).intervalIntegrable_of_Icc zero_le_one
  have hsplit : ∫ x in (0 : ℝ)..1, w x t * wt x t =
      (∫ x in (0 : ℝ)..1, w x t * wx x t) + (∫ x in (0 : ℝ)..1, w x t * Af x) -
      (∫ x in (0 : ℝ)..1, w x t * Ωf x) + (∫ x in (0 : ℝ)..1, w x t * (w 0 t * δf x)) := by
    have hcongr : ∫ x in (0 : ℝ)..1, w x t * wt x t = ∫ x in (0 : ℝ)..1,
        ((w x t * wx x t + w x t * Af x - w x t * Ωf x) + w x t * (w 0 t * δf x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [uIcc_of_le zero_le_one] at hx
      have hp := hpde_w x hx t ht; dsimp [w, wt, wx, Af, Ωf, δf] at hp ⊢; rw [hp]; ring
    rw [hcongr, intervalIntegral.integral_add _ hi_δ, intervalIntegral.integral_sub _ hi_Ω,
      intervalIntegral.integral_add hi_wx hi_A]
    exacts [hi_wx.add hi_A, (hi_wx.add hi_A).sub hi_Ω]
  have hIwx : |∫ x in (0 : ℝ)..1, w x t * wx x t| ≤ (1 / 2 : ℝ) * Cu ^ 2 := by
    have hibp := integral_exp_mul_wx_eq 0 hw_s hwx_s (fun x hx ↦ hw_dx x hx t ht)
      (hw1 t ▸ sub_eq_zero.mpr (hbc t ht))
    simp only [zero_mul, Real.exp_zero, one_mul, zero_div, sub_zero] at hibp
    rw [hibp, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg _)]
    have hw0_sq : (w 0 t) ^ 2 ≤ Cu ^ 2 := by
      rw [← sq_abs (w 0 t)]; exact pow_le_pow_left₀ (abs_nonneg _) hw0_unif 2
    exact mul_le_mul_of_nonneg_left hw0_sq (by norm_num)
  have hIA : |∫ x in (0 : ℝ)..1, w x t * Af x| ≤ 2 * B * (1 + kbar1 B) * Cu * Cw := by
    have hcs := abs_integral_mul_le_l2Norm01 ((hw_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((hA_c.pow 2).intervalIntegrable_of_Icc zero_le_one) hi_A
    have hb2 : l2Norm01 (fun y ↦ β y - βhat y t) ≤ 2 * B :=
      l2Norm01_le_of_bdd (by positivity) ((hβ.sub hβhat_s).aestronglyMeasurable measurableSet_Icc)
        fun y hy ↦ (abs_sub _ _).trans (by linarith [hβ_bdd y hy, hβhat_bdd y hy t ht])
    have hmul_l2 : l2Norm01 Af =
        |w 0 t| * l2Norm01 (backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t)) := by
      dsimp [Af]; simp_rw [mul_comm _ (w 0 t), l2Norm01_apply, mul_pow,
        intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hA_l2 : l2Norm01 Af ≤ 2 * B * (1 + kbar1 B) * Cu := by
      rw [hmul_l2]
      exact (mul_le_mul hw0_unif ((l2Norm01_backsteppingOp_le_of_continuousOn
        (kbar1_pos hB.le).le (hβ.sub hβhat_s) hk_s hk_bdd).trans (mul_le_mul_of_nonneg_left hb2
          (by have := kbar1_pos hB.le; positivity))) (l2Norm01_nonneg _) hCu_nn).trans_eq
        (by ring)
    exact hcs.trans ((mul_le_mul (hw_l2_bdd t ht) hA_l2 (l2Norm01_nonneg _) hCw_nn).trans_eq
      (by ring))
  have hIΩ : |∫ x in (0 : ℝ)..1, w x t * Ωf x| ≤ Cw * (Ckt * ((1 + lbar1 B) * Cw)) :=
    (abs_integral_mul_le_l2Norm01 ((hw_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hΩ_m hΩ_bdd) hi_Ω).trans
      (mul_le_mul (hw_l2_bdd t ht) (l2Norm01_le_of_bdd (by have := lbar1_pos hB.le; positivity)
        hΩ_m hΩ_bdd) (l2Norm01_nonneg _) hCw_nn)
  have hIδ : |∫ x in (0 : ℝ)..1, w x t * (w 0 t * δf x)| ≤ Cu * Cw * deltaBar B := by
    have hδ_l2 : l2Norm01 (fun x ↦ w 0 t * δf x) ≤ Cu * deltaBar B :=
      l2Norm01_le_of_bdd (by rw [deltaBar_def]; positivity)
        ((continuousOn_const.mul hδ_c).aestronglyMeasurable measurableSet_Icc) fun x hx ↦ by
          rw [abs_mul]; exact mul_le_mul hw0_unif (hδ_bdd x hx) (abs_nonneg _) hCu_nn
    exact (abs_integral_mul_le_l2Norm01 ((hw_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (((continuousOn_const.mul hδ_c).pow 2).intervalIntegrable_of_Icc zero_le_one) hi_δ).trans
      ((mul_le_mul (hw_l2_bdd t ht) hδ_l2 (l2Norm01_nonneg _) hCw_nn).trans_eq (by ring))
  rw [hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have ht1 := abs_add_le
    ((∫ x in (0 : ℝ)..1, w x t * wx x t) + (∫ x in (0 : ℝ)..1, w x t * Af x) -
      ∫ x in (0 : ℝ)..1, w x t * Ωf x) (∫ x in (0 : ℝ)..1, w x t * (w 0 t * δf x))
  have ht2 := abs_sub ((∫ x in (0 : ℝ)..1, w x t * wx x t) + (∫ x in (0 : ℝ)..1, w x t * Af x))
    (∫ x in (0 : ℝ)..1, w x t * Ωf x)
  have ht3 := abs_add_le (∫ x in (0 : ℝ)..1, w x t * wx x t) (∫ x in (0 : ℝ)..1, w x t * Af x)
  linarith

/-- **Section 5 Global Stability and Barbalat Convergence** (`\label{eq:alpha_infty_bound_lyap}`,
lines 728–841): under the hypotheses of `lyapunov_vdot_bound` (allowing `ε = 0` as well as
`0 < ε < lyapunovEps0 B c`), proves the parameter bound `|βhat| ≤ B`, $\varepsilon$-independent
global exponential stability `Γ(t) ≤ R (exp (ρ Γ(0)) - 1)`, $L^2 \cap L^\infty$ estimates on `w`,
the characteristic transport bounds on `α` and `u`, Barbalat convergence `‖w(t)‖ → 0`, and uniform
as well as pointwise convergence `u(x, t) → 0`. -/
theorem lyapunov_stability_of_vdot {B c ε γ : ℝ}
    {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hB : 0 < B) (hc : 0 < c) (hε0 : 0 ≤ ε) (hε : ε < lyapunovEps0 B c)
    (hγ0 : 0 < γ) (hγ : γ < lyapunovGamma0 B c)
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
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t)
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) (hβhat0_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B)
    (hβhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
      (projOp B (lyapunovTau γ c (fun y ↦ khat y t)
        (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x) (βhat x t))
      (Ici (0 : ℝ)) t)
    (hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hkt_acc : ∀ t ≥ 0, l2Norm01 (fun y ↦ khat_t y t) ≤
      l2Norm01 (kernelDerivOp (fun y ↦ βhat y t) (fun x ↦ projOp B (lyapunovTau γ c
        (fun y ↦ khat y t) (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x)
        (βhat x t))) + ε) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let α : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (exactKernelOp β) x
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
    (∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
      lyapunovGlobalR γ B * (Real.exp (lyapunovGlobalRho γ c B *
        lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1)) ∧
    IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ w x t)) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ (w 0 t) ^ 2) (Ici (0 : ℝ)) volume ∧
    (∃ Cw : ℝ, ∀ t ≥ 0, l2Norm01 (fun x ↦ w x t) ≤ Cw) ∧
    (∃ Cu : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |u x t| ≤ Cu) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t →
      |α x t| ≤ (B * Real.exp B + kbar1 B) * (1 + lbar1 B) *
        l2Norm01 (fun y ↦ w y (t + x - 1))) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t →
      |u x t| ≤ ((B * Real.exp B + kbar1 B) + B * (1 + B * Real.exp B)) * (1 + lbar1 B) *
        l2Norm01 (fun y ↦ w y (t + x - 1))) ∧
    Tendsto (fun t ↦ l2Sq01 (fun x ↦ w x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ l2Norm01 (fun x ↦ w x t)) atTop (𝓝 0) ∧
    (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0)) := by
  intro w α; have hε1 : ε ≤ 1 := hε.le.trans (lyapunovEps0_le_one B c)
  obtain ⟨hβhat_bdd, V', hV'_deriv, hV'_le⟩ := lyapunov_vdot_bound hB hc hε0 hε hγ0 hγ
    hu hux hut hkhat hβ hβhat hu_dx hu_dt hkhat_dt hkhat_t_meas hkhat_t_bdd hpde hbc
    hβ_bdd hβhat0_bdd hβhat_dt hk_acc hkt_acc
  obtain ⟨hw_c, hwx_c, hw1, hw0, hw_dx, hw_dt, hpde_w⟩ := backstepping_transformed_pde
    hu hux hut hkhat hβ hβhat hu_dx hu_dt hkhat_dt hkhat_t_meas hkhat_t_bdd hpde
  let wt := lyapunovTransformedWt u ut khat khat_t
  have hwt_meas := aestronglyMeasurable_lyapunovTransformedWt hu hut hkhat hkhat_t_meas
  have hwt_bdd := exists_bound_lyapunovTransformedWt hu hut hkhat hkhat_t_bdd
  let Wc : ℝ → ℝ := fun t ↦ weightedL2Sq01 c (fun x ↦ w x t)
  let W : ℝ → ℝ := fun t ↦ l2Sq01 (fun x ↦ w x t)
  let V : ℝ → ℝ := fun t ↦ lyapunovFunctional γ c (fun x ↦ w x t) β (fun x ↦ βhat x t)
  let q : ℝ → ℝ :=
    fun t ↦ (c / 4) * (Wc t / (1 + Wc t)) + (1 / 8 : ℝ) * ((w 0 t) ^ 2 / (1 + Wc t))
  have hWc_deriv : ∀ t ≥ 0, HasDerivWithinAt Wc
      (2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * wt x t) (Ici (0 : ℝ)) t :=
    fun t ht ↦ hasDerivWithinAt_weightedL2Sq01 c hw_c hw_dt hwt_meas hwt_bdd ht
  have hWc_cont : ContinuousOn Wc (Ici (0 : ℝ)) := fun t ht ↦ (hWc_deriv t ht).continuousWithinAt
  have hw0_cont : ContinuousOn (fun t ↦ w 0 t) (Ici (0 : ℝ)) :=
    hw_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have h1Wc_pos : ∀ t, 0 < 1 + Wc t := fun t ↦ by
    linarith [weightedL2Sq01_nonneg c (fun x ↦ w x t)]
  have hq_cont : ContinuousOn q (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hWc_cont.div (continuousOn_const.add hWc_cont)
      fun t _ ↦ (h1Wc_pos t).ne')).add
      (continuousOn_const.mul ((hw0_cont.pow 2).div (continuousOn_const.add hWc_cont)
        fun t _ ↦ (h1Wc_pos t).ne'))
  have hanti := antitoneOn_add_integral_of_hasDerivWithinAt_le hV'_deriv hq_cont fun t ht ↦ by
    dsimp [q, Wc]; linarith [hV'_le t ht]
  have hV_nn : ∀ t : ℝ, 0 ≤ V t := fun t ↦ by
    have hlog : 0 ≤ Real.log (1 + Wc t) :=
      Real.log_nonneg (by linarith [weightedL2Sq01_nonneg c (fun x ↦ w x t)])
    dsimp [V]; rw [lyapunovFunctional_apply]; dsimp [Wc] at hlog
    have := l2Sq01_nonneg (fun x ↦ β x - βhat x t); positivity
  have hq_nn : ∀ t ≥ 0, 0 ≤ q t := fun t _ ↦ by
    have := weightedL2Sq01_nonneg c (fun x ↦ w x t); have := h1Wc_pos t; dsimp [q, Wc]; positivity
  have hV_le_V0 : ∀ t ≥ 0, V t ≤ V 0 := fun t ht ↦ by
    have hq_i : 0 ≤ ∫ s in (0 : ℝ)..t, q s :=
      intervalIntegral.integral_nonneg (μ := volume) ht fun s hs ↦ hq_nn s hs.1
    have ha := hanti le_rfl ht; change V t + ∫ s in (0 : ℝ)..t, q s ≤ V 0 at ha; linarith
  have hq_int_le := integrableOn_Ici_and_integral_le_of_intervalIntegral_le (C := V 0) hq_cont
    hq_nn fun T hT ↦ by
      have ha := hanti le_rfl hT; change V T + ∫ s in (0 : ℝ)..T, q s ≤ V 0 at ha
      linarith [hV_nn T]
  have hWc_le_exp : ∀ t ≥ 0, 1 + Wc t ≤ Real.exp (2 * V 0) := fun t ht ↦ by
    have h1 : (1 / 2 : ℝ) * Real.log (1 + Wc t) ≤ V t := by
      dsimp [V, Wc]; rw [lyapunovFunctional_apply]
      linarith [mul_nonneg (one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * γ))
        (l2Sq01_nonneg (fun x ↦ β x - βhat x t))]
    rw [← Real.exp_log (h1Wc_pos t)]
    exact Real.exp_le_exp.mpr (by linarith [h1.trans (hV_le_V0 t ht)])
  have hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W
      (2 * ∫ x in (0 : ℝ)..1, w x t * wt x t) (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hd := hasDerivWithinAt_weightedL2Sq01 0 hw_c hw_dt hwt_meas hwt_bdd ht
    have hfun : (fun s ↦ weightedL2Sq01 0 (fun x ↦ w x s)) = W := funext fun s ↦ by
      simp [W, l2Sq01_apply, weightedL2Sq01_apply]
    have hval : 2 * ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * w x t * wt x t =
        2 * ∫ x in (0 : ℝ)..1, w x t * wt x t := by simp
    rwa [hfun, hval] at hd
  have hW_cont : ContinuousOn W (Ici (0 : ℝ)) := fun t ht ↦ (hW_deriv t ht).continuousWithinAt
  have hInt_q : ∀ {f : ℝ → ℝ} (K : ℝ), ContinuousOn f (Ici (0 : ℝ)) → (∀ t ≥ 0, 0 ≤ f t) →
      (∀ t ≥ 0, f t / (1 + Wc t) ≤ K * q t) → IntegrableOn f (Ici (0 : ℝ)) volume := by
    intro f K hf_c hf_nn hfk
    refine Integrable.mono' (hq_int_le.1.const_mul (Real.exp (2 * V 0) * K))
      (hf_c.aestronglyMeasurable measurableSet_Ici) ?_
    rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with t ht
    rw [Real.norm_of_nonneg (hf_nn t ht)]
    calc f t = (1 + Wc t) * (f t / (1 + Wc t)) := by field_simp [(h1Wc_pos t).ne']
      _ ≤ Real.exp (2 * V 0) * (f t / (1 + Wc t)) :=
          mul_le_mul_of_nonneg_right (hWc_le_exp t ht) (div_nonneg (hf_nn t ht) (h1Wc_pos t).le)
      _ ≤ Real.exp (2 * V 0) * (K * q t) :=
          mul_le_mul_of_nonneg_left (hfk t ht) (Real.exp_pos _).le
      _ = Real.exp (2 * V 0) * K * q t := by ring
  have hW_int : IntegrableOn W (Ici (0 : ℝ)) volume :=
    hInt_q (4 / c) hW_cont (fun _ _ ↦ l2Sq01_nonneg _) fun t ht ↦ by
      have h1 : (c / 4) * (Wc t / (1 + Wc t)) ≤ q t := le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (h1Wc_pos t).le))
      have hWc_q : Wc t / (1 + Wc t) ≤ (4 / c) * q t := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / c), show (4 / c) *
          ((c / 4) * (Wc t / (1 + Wc t))) = Wc t / (1 + Wc t) by field_simp [hc.ne']]
      exact (div_le_div_of_nonneg_right (l2Sq01_le_weightedL2Sq01_of_continuousOn hc.le
        (intervalIntegral.continuousOn_slice_left hw_c ht)) (h1Wc_pos t).le).trans hWc_q
  have hw0_int : IntegrableOn (fun t ↦ (w 0 t) ^ 2) (Ici (0 : ℝ)) volume :=
    hInt_q 8 (hw0_cont.pow 2) (fun _ _ ↦ sq_nonneg _) fun t _ ↦ by
      have h1 : (1 / 8 : ℝ) * ((w 0 t) ^ 2 / (1 + Wc t)) ≤ q t :=
        le_add_of_nonneg_left (mul_nonneg (by positivity)
          (div_nonneg (weightedL2Sq01_nonneg c _) (h1Wc_pos t).le))
      linarith
  set Cw : ℝ := Real.sqrt (Real.exp (2 * V 0) - 1); have hCw_nn : 0 ≤ Cw := Real.sqrt_nonneg _
  have hw_l2_bdd : ∀ t ≥ 0, l2Norm01 (fun x ↦ w x t) ≤ Cw := fun t ht ↦ by
    rw [l2Norm01_def]; exact Real.sqrt_le_sqrt ((l2Sq01_le_weightedL2Sq01_of_continuousOn hc.le
      (intervalIntegral.continuousOn_slice_left hw_c ht)).trans (by linarith [hWc_le_exp t ht]))
  obtain ⟨hΓ_V, hV0_Γ⟩ := lyapunov_global_exp_bound hB hc hε0 hε1 hγ0 hu hkhat hβhat_bdd hk_acc
  have hglob : ∀ t ≥ 0, lyapunovStateNormSq (fun x ↦ u x t) β (fun x ↦ βhat x t) ≤
      lyapunovGlobalR γ B * (Real.exp (lyapunovGlobalRho γ c B *
        lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1) := fun t ht ↦ by
    have h2 : Real.exp (2 * V t) - 1 ≤ Real.exp (lyapunovGlobalRho γ c B *
        lyapunovStateNormSq (fun x ↦ u x 0) β (fun x ↦ βhat x 0)) - 1 := by
      linarith [Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hV_le_V0 t ht)
        (by norm_num : (0 : ℝ) ≤ 2)).trans hV0_Γ)]
    exact (hΓ_V t ht).trans (mul_le_mul_of_nonneg_left h2 (lyapunovGlobalR_pos hγ0).le)
  obtain ⟨hα_char, hu_char, Cu, hCu_nn, hu_unif⟩ := characteristic_bounds_of_backstepping
    hB hε0 hε1 hCw_nn hu hux hut hkhat hβ hu_dx hu_dt hpde hbc hβ_bdd hβhat_bdd hk_acc hw_l2_bdd
  obtain ⟨MW, hW'_bdd⟩ := w_l2_deriv_bound_of_vdot hB hc hε0 hε1 hγ0 hCw_nn hCu_nn
    (Real.exp_pos _).le hkhat hβ hβhat hw_c hwx_c hw1 hw0 hw_dx hpde_w hbc
    hβ_bdd hβhat_bdd hk_acc hkt_acc hkhat_t_meas hkhat_t_bdd hw_l2_bdd hWc_le_exp hu_unif
  set W' : ℝ → ℝ := fun t ↦ 2 * ∫ x in (0 : ℝ)..1, w x t * wt x t
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    have hmemLp : MemLp W' ⊤ (volume.restrict (Ici (0 : ℝ))) := memLp_top_of_bound
      (aestronglyMeasurable_derivWithin_Ici hW_cont hW_deriv) MW
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hW'_bdd t ht))
    exact (ODE.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hW_int hW_cont
      (fun t ht ↦ by simpa only [Pi.zero_apply, zero_add] using
        ((hW_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).hasDerivWithinAt)
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici (0 : ℝ)) volume) hmemLp).2
  have hw_lim : Tendsto (fun t ↦ l2Norm01 (fun x ↦ w x t)) atTop (𝓝 0) := by
    rw [show (fun t ↦ l2Norm01 (fun x ↦ w x t)) = Real.sqrt ∘ W from
      funext fun t ↦ l2Norm01_def _]
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hW_lim
  have hu_unif_conv : ∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) 1, |u x t| < δ := by
    intro δ hδ
    set C_uw : ℝ := ((B * Real.exp B + kbar1 B) + B * (1 + B * Real.exp B)) * (1 + lbar1 B)
    have hC_uw_pos : 0 < C_uw := by
      have := kbar1_pos hB.le; have := lbar1_pos hB.le; dsimp [C_uw]; positivity
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hw_lim (δ / C_uw) (div_pos hδ hC_uw_pos)
    refine ⟨max T₀ 0 + 1, by positivity, fun t ht x hx ↦ ?_⟩
    have hw_lt : l2Norm01 (fun y ↦ w y (t + x - 1)) < δ / C_uw := by
      have hd := hT₀ (t + x - 1) (by linarith [hx.1, le_max_left T₀ 0])
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm01_nonneg _)] at hd
    exact (hu_char x hx t (by linarith [le_max_right T₀ 0])
      (by linarith [hx.1, le_max_right T₀ 0])).trans_lt
      ((mul_lt_mul_of_pos_left hw_lt hC_uw_pos).trans_eq (mul_div_cancel₀ δ hC_uw_pos.ne'))
  have hu_pt_conv : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ u x t) atTop (𝓝 0) := fun x hx ↦ by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨T, _, hT⟩ := hu_unif_conv δ hδ
    exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq, sub_zero] using hT t ht x hx⟩
  exact ⟨hβhat_bdd, hglob, hW_int, hw0_int, ⟨Cw, hw_l2_bdd⟩, ⟨Cu, hu_unif⟩,
    hα_char, hu_char, hW_lim, hw_lim, hu_unif_conv, hu_pt_conv⟩

end LyapunovStabilityProofs

end Papers.arxiv_2401_07862
