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

public import Papers.arxiv_2401_07862.NeuralOperatorApprox

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Passive Observer-Based Adaptive Identifier and Calculus Helpers

This module formalizes the passive observer-based adaptive identifier definitions and Section 6
Lemma 4 of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`), together with reusable calculus and
improper-integral helpers used across the passive target system and observer Lyapunov analyses:

1. **Calculus and improper-integral helpers**: dominated differentiation of parameter-dependent
   integrals on `[0, x]` and `[0, 1]`, continuity and right-derivative rules for running integrals
   on `[t₀, ∞)`, integral comparison on half-lines, $L^2([0, 1])$ time-continuity, FTC on
   `[0, 1]`, and global $C^1$ extension from `[0, 1]`.
2. **Passive identifier definitions**: `passiveTau`, `passiveIdentifierLyapunov`,
   `passiveStateNormSq`, and the approximation accuracy threshold `passiveEps0`.
3. **Section 6 Lemma 4 (`passive_identifier_properties`)**: observer error PDE, projection-enforced
   parameter bounds $|\hat{\beta}(x, t)| \le B$ and $\|\hat{\beta}(t)\| \le B$, identifier Lyapunov
   dissipation $\dot{V}_1(t) \le -e(0, t)^2 - \|e(t)\|^2 - 2\gamma_0 \|e(t)\|^2 u(0, t)^2$, and
   $L^2([0, \infty)) \cap L^\infty([0, \infty))$ bounds on $\|e\|$, $|e(0, \cdot)|$,
   $\|e\||u(0, \cdot)|$, and $\|\hat{\beta}_t\|$.

## Main declarations

- `Papers.arxiv_2401_07862.passiveTau`,
  `Papers.arxiv_2401_07862.passiveIdentifierLyapunov`,
  `Papers.arxiv_2401_07862.passiveStateNormSq`,
  `Papers.arxiv_2401_07862.passiveEps0`
- `Papers.arxiv_2401_07862.ut_eq_ux_add_beta_mul_u0_on_Icc_of_Ico`,
  `Papers.arxiv_2401_07862.passive_identifier_properties`

## Source correspondence

- Section 6, lines 874–913, 935, 967, 1025, 1104, 1112–1126 (`arXiv:2401.07862v1`):
  `passiveTau`, `passiveIdentifierLyapunov`, `passiveStateNormSq`, `passiveEps0`,
  `passive_identifier_properties`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 1. Calculus and Improper-Integral Helpers -/

section CalculusHelpers

private lemma uIcc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    uIcc a b ⊆ Ici t₀ := fun _ hx ↦ (le_min ha hb).trans hx.1

/-- Dominated differentiation under the integral sign on `[0, x]` within `[t₁, t₂]`. -/
theorem hasDerivWithinAt_setIntegral_Icc_of_dominated {F Ft : ℝ → ℝ → ℝ}
    {x t₁ t₂ t₀ M : ℝ} (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hF_int : ∀ t ∈ Icc t₁ t₂, IntegrableOn (F t) (Icc (0 : ℝ) x))
    (hderiv : ∀ y ∈ Icc (0 : ℝ) x, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F τ y) (Ft t y) (Icc t₁ t₂) t)
    (hbound : ∀ y ∈ Icc (0 : ℝ) x, ∀ t ∈ Icc t₁ t₂, |Ft t y| ≤ M) :
    HasDerivWithinAt (fun t ↦ ∫ y in Icc (0 : ℝ) x, F t y)
      (∫ y in Icc (0 : ℝ) x, Ft t₀ y) (Icc t₁ t₂) t₀ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) x); rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ t in 𝓝[Icc t₁ t₂ \ {t₀}] t₀,
      slope (fun s ↦ ∫ y in Icc (0 : ℝ) x, F s y) t₀ t =
        ∫ y, slope (fun s ↦ F s y) t₀ t ∂μ := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    rw [← integral_sub (hF_int t ht.1) (hF_int t₀ ht₀), ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ ↦ max M 0) ?_ ?_ (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      hasDerivWithinAt_iff_tendsto_slope.mp (hderiv y hy t₀ ht₀))).congr'
    (hslope_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (((hF_int t ht.1).sub (hF_int t₀ ht₀)).aestronglyMeasurable).const_smul (t - t₀)⁻¹
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ F τ y) (f' := fun τ ↦ Ft τ y) (s := Icc t₁ t₂) (C := max M 0)
      (fun τ hτ ↦ hderiv y hy τ hτ)
      (fun τ hτ ↦ (Real.norm_eq_abs _).trans_le ((hbound y hy τ hτ).trans (le_max_left _ _)))
      (convex_Icc t₁ t₂) ht₀ ht.1
    simp only [slope, vsub_eq_sub, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht.2))]
    simpa [Real.norm_eq_abs, mul_comm] using hmvt

/-- Dominated differentiation under the interval integral on `[0, 1]` within `[0, ∞)`. -/
theorem hasDerivWithinAt_integral01_Ici_of_dominated {F Ft : ℝ → ℝ → ℝ}
    (hF_int : ∀ s ≥ 0, IntervalIntegrable (F s) volume 0 1)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun τ ↦ F τ x) (Ft t x) (Ici (0 : ℝ)) t)
    (hbound : ∀ T > 0, ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |Ft t x| ≤ M)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..1, F t x)
      (∫ x in (0 : ℝ)..1, Ft t₀ x) (Ici (0 : ℝ)) t₀ := by
  set T : ℝ := t₀ + 1; obtain ⟨M, hM⟩ := hbound T (by dsimp [T]; linarith)
  have hdom := hasDerivWithinAt_setIntegral_Icc_of_dominated (F := F) (Ft := Ft) (M := M)
    (x := 1) (t₁ := 0) (t₂ := T) (t₀ := t₀) ⟨ht₀, by dsimp [T]; linarith⟩
    (fun s hs ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hF_int s hs.1))
    (fun x hx s hs ↦ (hderiv x hx s hs.1).mono Icc_subset_Ici_self) hM
  have hfun : (fun s ↦ ∫ x in Icc (0 : ℝ) 1, F s x) = fun s ↦ ∫ x in (0 : ℝ)..1, F s x :=
    funext fun s ↦ by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hval : ∫ x in Icc (0 : ℝ) 1, Ft t₀ x = ∫ x in (0 : ℝ)..1, Ft t₀ x := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hfun, hval] at hdom
  exact hdom.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio,
    by change t₀ < T; dsimp [T]; linarith, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)

/-- Continuity of the running integral $t \mapsto \int_{t_0}^t q(s)\,ds$ on $[t_0, \infty)$. -/
theorem continuousOn_intervalIntegral_Ici {q : ℝ → ℝ} {t₀ : ℝ}
    (hq : ContinuousOn q (Ici t₀)) : ContinuousOn (fun t ↦ ∫ s in t₀..t, q s) (Ici t₀) := by
  intro t ht; set T : ℝ := t + 1
  have hF : ContinuousOn (Function.uncurry fun s (_ : ℝ) ↦ q s) (Icc t₀ T ×ˢ Icc t₀ T) :=
    (hq.mono Icc_subset_Ici_self).comp continuousOn_fst fun _ hp ↦ hp.1
  exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
    ⟨le_rfl, by dsimp [T]; linarith [mem_Ici.mp ht]⟩ continuousOn_id (fun _ hs ↦ hs)
    t ⟨ht, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio T, isOpen_Iio, by change t < T; dsimp [T]; linarith, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)

/-- Fundamental theorem of calculus derivative of $t \mapsto \int_{t_0}^t q(\tau)\,d\tau$ at
$s > t_0$ for $q$ continuous on $[t_0, \infty)$. -/
theorem hasDerivAt_intervalIntegral_of_gt {q : ℝ → ℝ} {t₀ s : ℝ}
    (hq : ContinuousOn q (Ici t₀)) (hs : t₀ < s) :
    HasDerivAt (fun t ↦ ∫ τ in t₀..t, q τ) (q s) s := by
  set T : ℝ := s + 1
  have hF : ContinuousOn (Function.uncurry fun τ (_ : ℝ) ↦ q τ) (Icc t₀ T ×ˢ Icc t₀ T) :=
    (hq.mono Icc_subset_Ici_self).comp continuousOn_fst fun _ hp ↦ hp.1
  have hd := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun τ _ ↦ q τ) (Ft := fun _ _ ↦ 0) hF continuousOn_const
    (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _) ⟨le_rfl, by dsimp [T]; linarith⟩
    ⟨hs.le, by dsimp [T]; linarith⟩ eventually_mem_nhdsWithin (hasDerivWithinAt_id s (Icc t₀ T))
  exact (hd.congr_deriv (by simp)).hasDerivAt (Icc_mem_nhds hs (by dsimp [T]; linarith))

/-- Integral comparison on $[t_0, \infty)$: $V'(t) + q(t) \le 0$ implies
$V(t_2) + \int_{t_1}^{t_2} q(s)\,ds \le V(t_1)$ for $t_0 \le t_1 \le t_2$. -/
theorem antitoneOn_add_integral_of_hasDerivWithinAt_le {V V' q : ℝ → ℝ} {t₀ : ℝ}
    (hV_deriv : ∀ t ≥ t₀, HasDerivWithinAt V (V' t) (Ici t₀) t)
    (hq_cont : ContinuousOn q (Ici t₀)) (hle : ∀ t ≥ t₀, V' t + q t ≤ 0) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → V t₂ + ∫ s in t₁..t₂, q s ≤ V t₁ := by
  let Φ : ℝ → ℝ := fun t ↦ V t + ∫ s in t₀..t, q s
  have hanti : AntitoneOn Φ (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ V' t + q t) (convex_Ici t₀)
      (ContinuousOn.add (fun t ht ↦ (hV_deriv t ht).continuousWithinAt)
        (continuousOn_intervalIntegral_Ici hq_cont)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht ⊢
      exact (((hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).add
        (hasDerivAt_intervalIntegral_of_gt hq_cont ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht; exact hle t ht.le
  intro t₁ t₂ ht₁ ht₁₂; have hle_Φ := hanti ht₁ (ht₁.trans ht₁₂) ht₁₂
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hq_cont.mono (uIcc_subset_Ici_of_le le_rfl ht₁)).intervalIntegrable (μ := volume))
    ((hq_cont.mono (uIcc_subset_Ici_of_le ht₁ (ht₁.trans ht₁₂))).intervalIntegrable (μ := volume))
  dsimp [Φ] at hle_Φ; linarith

/-- Improper integrability and integral bound on $[t_0, \infty)$ for a nonnegative continuous
function with uniformly bounded partial integrals $\int_{t_0}^T q(s)\,ds \le C$. -/
theorem integrableOn_Ici_and_integral_le_of_intervalIntegral_le {q : ℝ → ℝ} {t₀ C : ℝ}
    (hq_cont : ContinuousOn q (Ici t₀)) (hq_nn : ∀ t ≥ t₀, 0 ≤ q t)
    (hbdd : ∀ T ≥ t₀, ∫ s in t₀..T, q s ≤ C) :
    IntegrableOn q (Ici t₀) volume ∧ ∫ s in Ici t₀, q s ≤ C := by
  have hint_Ioi : IntegrableOn q (Ioi t₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := C) (a := t₀) (b := fun T ↦ T)
      (l := atTop) (fun T ↦ ?_) tendsto_id ?_
    · by_cases hT : t₀ ≤ T
      · exact ((hq_cont.mono (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_lt.mpr (le_of_not_ge hT))]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop t₀] with T hT
      have hcongr : ∫ s in t₀..T, ‖q s‖ = ∫ s in t₀..T, q s :=
        intervalIntegral.integral_congr fun s hs ↦
          Real.norm_of_nonneg (hq_nn s (uIcc_of_le hT ▸ hs).1)
      rw [hcongr]; exact hbdd T hT
  have hint_Ici : IntegrableOn q (Ici t₀) volume := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨hint_Ici, ?_⟩; rw [integral_Ici_eq_integral_Ioi]
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi t₀ hint_Ioi tendsto_id)
    ((eventually_ge_atTop t₀).mono fun T hT ↦ hbdd T hT)

/-- Time-continuity on $[0, \infty)$ of $t \mapsto \mathrm{l2Sq01}(f(\cdot, t))$ for jointly
continuous $f$ on $[0, 1] \times [0, \infty)$. -/
theorem continuousOn_l2Sq01_Ici {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun t ↦ l2Sq01 (fun x ↦ f x t)) (Ici (0 : ℝ)) := by
  simp only [l2Sq01_apply]; intro t ht; set T : ℝ := t + 1
  have hF : ContinuousOn (Function.uncurry fun x s ↦ (f x s) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) :=
    (hf.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).pow 2
  exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
    ⟨le_rfl, zero_le_one⟩ (continuousOn_const (c := (1 : ℝ))) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    t ⟨ht, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio,
    by change t < T; dsimp [T]; linarith, fun s (hs : s ∈ Iio T ∩ Ici (0 : ℝ)) ↦
      ⟨hs.2, le_of_lt hs.1⟩⟩)

/-- Fundamental theorem of calculus on $[0, 1]$ from `HasDerivWithinAt` on $[0, 1]$. -/
theorem integral_eq_sub_of_hasDerivWithinAt_Icc01 {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc (0 : ℝ) 1) x)
    (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, g' x = g 1 - g 0 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (fun x hx ↦ (hg_deriv x hx).continuousWithinAt)
    (fun x hx ↦ ((hg_deriv x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (hg'_cont.intervalIntegrable_of_Icc zero_le_one)

/-- Global $C^1(\mathbb{R})$ extension of a $C^1([0, 1])$ function with linear extensions outside
$[0, 1]$. -/
theorem exists_hasDerivAt_ext_Icc01 {v vx : ℝ → ℝ}
    (hv_deriv : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (vx y) (Icc (0 : ℝ) 1) y)
    (hvx_cont : ContinuousOn vx (Icc (0 : ℝ) 1)) :
    ∃ ve vxe : ℝ → ℝ, EqOn ve v (Icc (0 : ℝ) 1) ∧ EqOn vxe vx (Icc (0 : ℝ) 1) ∧
      Continuous ve ∧ Continuous vxe ∧ ∀ y : ℝ, HasDerivAt ve (vxe y) y := by
  let ve : ℝ → ℝ := fun y ↦
    if y < 0 then v 0 + y * vx 0 else if 1 < y then v 1 + (y - 1) * vx 1 else v y
  let vxe : ℝ → ℝ := fun y ↦ vx (Set.projIcc (0 : ℝ) 1 zero_le_one y)
  have hve_eq : EqOn ve v (Icc (0 : ℝ) 1) := fun y hy ↦ by
    simp [ve, not_lt.mpr hy.1, not_lt.mpr hy.2]
  have hvxe_eq : EqOn vxe vx (Icc (0 : ℝ) 1) := fun y hy ↦ by
    simp [vxe, Set.projIcc_of_mem zero_le_one hy]
  have hvxe_cont : Continuous vxe := hvx_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc)
    fun y ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one y).2
  have hd : ∀ y : ℝ, HasDerivAt ve (vxe y) y := fun y ↦ by
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · have hp := congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hy0.le)
      have hvxe0 : vxe y = vx 0 := by dsimp [vxe]; rw [hp]
      rw [hvxe0]
      have hlin : HasDerivAt (fun η ↦ v 0 + η * vx 0) (vx 0) y := by
        simpa using ((hasDerivAt_id y).mul_const (vx 0)).const_add (v 0)
      exact hlin.congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hy0) fun η hη ↦ by simp [ve, show η < 0 from hη])
    · have hlin : HasDerivWithinAt (fun η ↦ v 0 + η * vx 0) (vx 0) (Iic (0 : ℝ)) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).mul_const (vx 0)).const_add (v 0)
      have hl : HasDerivWithinAt ve (vx 0) (Iic (0 : ℝ)) 0 :=
        hlin.congr (fun η hη ↦ by
          rcases eq_or_lt_of_le (mem_Iic.mp hη) with rfl | h <;> simp [ve, *]) (by simp [ve])
      have hr : HasDerivWithinAt ve (vx 0) (Ici (0 : ℝ)) 0 :=
        ((hv_deriv 0 ⟨le_rfl, zero_le_one⟩).congr (fun η hη ↦ hve_eq hη)
          (hve_eq ⟨le_rfl, zero_le_one⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
      rw [hvxe_eq ⟨le_rfl, zero_le_one⟩, ← hasDerivWithinAt_univ,
        ← Iic_union_Ici (a := (0 : ℝ))]
      exact hl.union hr
    · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
      · rw [hvxe_eq ⟨hy0.le, hy1.le⟩]
        exact ((hv_deriv y ⟨hy0.le, hy1.le⟩).congr (fun η hη ↦ hve_eq hη)
          (hve_eq ⟨hy0.le, hy1.le⟩)).hasDerivAt (Icc_mem_nhds hy0 hy1)
      · have hl : HasDerivWithinAt ve (vx 1) (Iic (1 : ℝ)) 1 :=
          ((hv_deriv 1 ⟨zero_le_one, le_rfl⟩).congr (fun η hη ↦ hve_eq hη)
            (hve_eq ⟨zero_le_one, le_rfl⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
        have hlin : HasDerivWithinAt (fun η ↦ v 1 + (η - 1) * vx 1) (vx 1) (Ici (1 : ℝ)) 1 := by
          simpa using
            (((hasDerivWithinAt_id (1 : ℝ) (Ici 1)).sub_const 1).mul_const (vx 1)).const_add (v 1)
        have hr : HasDerivWithinAt ve (vx 1) (Ici (1 : ℝ)) 1 :=
          hlin.congr (fun η hη ↦ by
            rcases eq_or_lt_of_le (mem_Ici.mp hη) with hEq | hgt
            · subst hEq; simp [ve]
            · simp [ve, hgt, show ¬ η < 0 by linarith]) (by simp [ve])
        rw [hvxe_eq ⟨zero_le_one, le_rfl⟩, ← hasDerivWithinAt_univ,
          ← Iic_union_Ici (a := (1 : ℝ))]
        exact hl.union hr
      · have hp := congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hy1.le)
        have hvxe1 : vxe y = vx 1 := by dsimp [vxe]; rw [hp]
        rw [hvxe1]
        have hlin : HasDerivAt (fun η ↦ v 1 + (η - 1) * vx 1) (vx 1) y := by
          simpa using (((hasDerivAt_id y).sub_const 1).mul_const (vx 1)).const_add (v 1)
        exact hlin.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hy1)
          fun η hη ↦ by have hgt : 1 < η := hη; simp [ve, hgt, show ¬ η < 0 by linarith])
  exact ⟨ve, vxe, hve_eq, hvxe_eq, continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt,
    hvxe_cont, hd⟩

end CalculusHelpers

/-! ### 2. Definitions for Passive Identifier, Target System, and Lyapunov Estimates -/

section Definitions

/-- Unprojected passive-identifier adaptation rate
$\tau(x, t) := \gamma (u(x, t) - \hat{u}(x, t)) u(0, t)$ (Section 6, line 874). -/
noncomputable def passiveTau (γ : ℝ) (u uhat : ℝ → ℝ) (x : ℝ) : ℝ :=
  γ * (u x - uhat x) * u 0
/-- Function-level definitional equation for `passiveTau`. -/
theorem passiveTau_def (γ : ℝ) (u uhat : ℝ → ℝ) :
    passiveTau γ u uhat = fun x ↦ γ * (u x - uhat x) * u 0 := by rfl
/-- Pointwise evaluation equation for `passiveTau`. -/
@[simp] theorem passiveTau_apply (γ : ℝ) (u uhat : ℝ → ℝ) (x : ℝ) :
    passiveTau γ u uhat x = γ * (u x - uhat x) * u 0 := by rfl

/-- Passive identifier Lyapunov functional
$V_1(t) := \int_0^1 (1 + x)\bigl(e(x)^2 + \frac{1}{\gamma}(\beta(x) - \hat{\beta}(x))^2\bigr)\,dx$
(`\label{eq:V1_identifier_def}`, line 1112). -/
noncomputable def passiveIdentifierLyapunov (γ : ℝ) (e β βhat : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 + x) * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2)
/-- Function-level definitional equation for `passiveIdentifierLyapunov`. -/
theorem passiveIdentifierLyapunov_def (γ : ℝ) (e β βhat : ℝ → ℝ) :
    passiveIdentifierLyapunov γ e β βhat =
      ∫ x in (0 : ℝ)..1, (1 + x) * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2) := by rfl
/-- Pointwise evaluation equation for `passiveIdentifierLyapunov`. -/
@[simp] theorem passiveIdentifierLyapunov_apply (γ : ℝ) (e β βhat : ℝ → ℝ) :
    passiveIdentifierLyapunov γ e β βhat =
      ∫ x in (0 : ℝ)..1, (1 + x) * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2) := by rfl

/-- Nonnegativity of `passiveIdentifierLyapunov` for $\gamma \ge 0$. -/
theorem passiveIdentifierLyapunov_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (e β βhat : ℝ → ℝ) :
    0 ≤ passiveIdentifierLyapunov γ e β βhat :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ mul_nonneg (by linarith [hx.1])
    (add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg zero_le_one hγ) (sq_nonneg _)))

/-- Lower bound $\|e\|^2 + \frac{1}{\gamma}\|\beta - \hat{\beta}\|^2 \le V_1$ on `[0, 1]`. -/
theorem l2Sq01_add_le_passiveIdentifierLyapunov {γ : ℝ} (hγ : 0 ≤ γ) {e β βhat : ℝ → ℝ}
    (he : ContinuousOn e (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn βhat (Icc (0 : ℝ) 1)) :
    l2Sq01 e + (1 / γ) * l2Sq01 (fun x ↦ β x - βhat x) ≤
      passiveIdentifierLyapunov γ e β βhat := by
  have he_sq : IntervalIntegrable (fun x ↦ (e x) ^ 2) volume 0 1 :=
    (he.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hβ_sq : IntervalIntegrable (fun x ↦ (β x - βhat x) ^ 2) volume 0 1 :=
    ((hβ.sub hβhat).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hrhs : IntervalIntegrable
      (fun x ↦ (1 + x) * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2)) volume 0 1 :=
    (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul
      ((he.pow 2).add ((continuousOn_const (c := 1 / γ)).mul
        ((hβ.sub hβhat).pow 2)))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [l2Sq01_apply, l2Sq01_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add he_sq (hβ_sq.const_mul (1 / γ)),
    passiveIdentifierLyapunov_apply]
  refine intervalIntegral.integral_mono_on zero_le_one (he_sq.add (hβ_sq.const_mul (1 / γ))) hrhs
    fun x hx ↦ ?_
  have hnn := add_nonneg (sq_nonneg (e x))
    (mul_nonneg (div_nonneg zero_le_one hγ) (sq_nonneg (β x - βhat x)))
  nlinarith [hx.1]

/-- Upper bound $V_1 \le 2 \|e\|^2 + \frac{2}{\gamma}\|\beta - \hat{\beta}\|^2$ on `[0, 1]`. -/
theorem passiveIdentifierLyapunov_le_two_mul {γ : ℝ} (hγ : 0 ≤ γ) {e β βhat : ℝ → ℝ}
    (he : ContinuousOn e (Icc (0 : ℝ) 1)) (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn βhat (Icc (0 : ℝ) 1)) :
    passiveIdentifierLyapunov γ e β βhat ≤
      2 * l2Sq01 e + (2 / γ) * l2Sq01 (fun x ↦ β x - βhat x) := by
  have he_sq : IntervalIntegrable (fun x ↦ (e x) ^ 2) volume 0 1 :=
    (he.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hβ_sq : IntervalIntegrable (fun x ↦ (β x - βhat x) ^ 2) volume 0 1 :=
    ((hβ.sub hβhat).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hlhs : IntervalIntegrable
      (fun x ↦ (1 + x) * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2)) volume 0 1 :=
    (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul
      ((he.pow 2).add ((continuousOn_const (c := 1 / γ)).mul
        ((hβ.sub hβhat).pow 2)))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hle : passiveIdentifierLyapunov γ e β βhat ≤
      ∫ x in (0 : ℝ)..1, 2 * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hlhs
      ((he_sq.add (hβ_sq.const_mul (1 / γ))).const_mul 2) fun x hx ↦ by
      have hnn := add_nonneg (sq_nonneg (e x))
        (mul_nonneg (div_nonneg zero_le_one hγ) (sq_nonneg (β x - βhat x)))
      nlinarith [hx.2]
  have hrhs_eq : ∫ x in (0 : ℝ)..1, 2 * ((e x) ^ 2 + (1 / γ) * (β x - βhat x) ^ 2) =
      2 * l2Sq01 e + (2 / γ) * l2Sq01 (fun x ↦ β x - βhat x) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add he_sq
      (hβ_sq.const_mul (1 / γ)), intervalIntegral.integral_const_mul, l2Sq01_apply, l2Sq01_apply]
    ring
  exact hle.trans_eq hrhs_eq

/-- Total squared $L^2([0, 1])$ closed-loop state norm
$S := \|u\|^2 + \|\hat{u}\|^2 + \|\beta - \hat{\beta}\|^2$
(`\label{eq:s_gs_identifier_def}`, lines 967, 1104). -/
noncomputable def passiveStateNormSq (u uhat β βhat : ℝ → ℝ) : ℝ :=
  l2Sq01 u + l2Sq01 uhat + l2Sq01 (fun x ↦ β x - βhat x)
/-- Function-level definitional equation for `passiveStateNormSq`. -/
theorem passiveStateNormSq_def (u uhat β βhat : ℝ → ℝ) :
    passiveStateNormSq u uhat β βhat =
      l2Sq01 u + l2Sq01 uhat + l2Sq01 (fun x ↦ β x - βhat x) := by rfl
/-- Pointwise evaluation equation for `passiveStateNormSq`. -/
@[simp] theorem passiveStateNormSq_apply (u uhat β βhat : ℝ → ℝ) :
    passiveStateNormSq u uhat β βhat =
      l2Sq01 u + l2Sq01 uhat + l2Sq01 (fun x ↦ β x - βhat x) := by rfl
/-- Nonnegativity of `passiveStateNormSq`. -/
theorem passiveStateNormSq_nonneg (u uhat β βhat : ℝ → ℝ) :
    0 ≤ passiveStateNormSq u uhat β βhat :=
  add_nonneg (add_nonneg (l2Sq01_nonneg u) (l2Sq01_nonneg uhat)) (l2Sq01_nonneg _)

/-- Kernel-approximation accuracy threshold
$\varepsilon_0(B) := \frac{e^{-3/2}}{\sqrt{2}(1 + B)}$
(`\label{eq:epsilon_0_identifier}`, lines 935, 1025). -/
noncomputable def passiveEps0 (B : ℝ) : ℝ := Real.exp (-3 / 2) / (Real.sqrt 2 * (1 + B))
/-- Definitional equation for `passiveEps0`. -/
theorem passiveEps0_def (B : ℝ) :
    passiveEps0 B = Real.exp (-3 / 2) / (Real.sqrt 2 * (1 + B)) := by rfl
/-- Pointwise evaluation equation for `passiveEps0`. -/
@[simp] theorem passiveEps0_apply (B : ℝ) :
    passiveEps0 B = Real.exp (-3 / 2) / (Real.sqrt 2 * (1 + B)) := by rfl
/-- Strict positivity of `passiveEps0 B` for $B > 0$. -/
theorem passiveEps0_pos {B : ℝ} (hB : 0 < B) : 0 < passiveEps0 B := by
  rw [passiveEps0_apply]; positivity

/-- For $B > 0$ and $0 \le \varepsilon < \varepsilon_0(B)$, the observer Lyapunov decay coefficient
satisfies $1 - e^3 \varepsilon^2 (1 + B)^2 > \frac{1}{2}$ (Section 6, line 1028). -/
theorem half_lt_one_sub_exp_three_mul_sq_of_lt_passiveEps0 {B ε : ℝ}
    (hB : 0 < B) (hε0 : 0 ≤ ε) (hε : ε < passiveEps0 B) :
    1 / 2 < 1 - Real.exp 3 * ε ^ 2 * (1 + B) ^ 2 := by
  have hsq_lt : ε ^ 2 < (passiveEps0 B) ^ 2 := pow_lt_pow_left₀ hε hε0 (by decide)
  have heps_sq : Real.exp 3 * (passiveEps0 B) ^ 2 * (1 + B) ^ 2 = 1 / 2 := by
    rw [passiveEps0_apply, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : Real.exp 3 * Real.exp (-3 / 2) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    have hne : (1 + B) ^ 2 ≠ 0 := by positivity
    calc Real.exp 3 * (Real.exp (-3 / 2) ^ 2 / (2 * (1 + B) ^ 2)) * (1 + B) ^ 2
        = (Real.exp 3 * Real.exp (-3 / 2) ^ 2) * (1 + B) ^ 2 / (2 * (1 + B) ^ 2) := by ring
      _ = 1 * (1 + B) ^ 2 / (2 * (1 + B) ^ 2) := by rw [hexp]
      _ = 1 / 2 := by field_simp [hne]
  have hpos : 0 < Real.exp 3 * (1 + B) ^ 2 := by positivity
  nlinarith

end Definitions

/-! ### 3. Section 6 Lemma 4: Properties of Passive Identifier -/

section PassiveIdentifierProperties

private lemma aestronglyMeasurable_l2Sq01_projOp {B γ : ℝ} {u uhat βhat : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    AEStronglyMeasurable (fun t ↦ l2Sq01 (fun x ↦
      projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)))
      (volume.restrict (Ici (0 : ℝ))) := by
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ), max 0 p.1)
  have hc : Continuous clamp := (continuous_subtype_val.comp (continuous_projIcc.comp
    continuous_snd)).prodMk (continuous_const.max continuous_fst)
  have hmem : ∀ p, clamp p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    fun p ↦ ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one p.2).2, le_max_left 0 p.1⟩
  let uc : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry u (clamp p)
  let uhatc : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry uhat (clamp p)
  let βhatc : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry βhat (clamp p)
  let u0c : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry u (0, max 0 p.1)
  have hu0c : Continuous u0c := hu_cont.comp_continuous
    (continuous_const.prodMk (continuous_const.max continuous_fst))
    fun p ↦ ⟨⟨le_rfl, zero_le_one⟩, le_max_left 0 p.1⟩
  let τc : ℝ × ℝ → ℝ := fun p ↦ γ * (uc p - uhatc p) * u0c p
  have hτc_m : Measurable τc := (measurable_const.mul ((hu_cont.comp_continuous hc
    hmem).measurable.sub (huhat_cont.comp_continuous hc hmem).measurable)).mul hu0c.measurable
  have hβc_m : Measurable βhatc := (hβhat_cont.comp_continuous hc hmem).measurable
  let P : Set (ℝ × ℝ) := {p | B ≤ |βhatc p| ∧ 0 < τc p * βhatc p}
  have hP : MeasurableSet P := (measurableSet_le measurable_const
    (continuous_abs.measurable.comp hβc_m)).inter
      (measurableSet_lt measurable_const (hτc_m.mul hβc_m))
  let F : ℝ × ℝ → ℝ := (Set.univ ×ˢ Ioc (0 : ℝ) 1).indicator fun p ↦ (Pᶜ.indicator τc p) ^ 2
  have hF_m : Measurable F := ((hτc_m.indicator hP.compl).pow_const 2).indicator
    (MeasurableSet.univ.prod measurableSet_Ioc)
  refine ⟨fun t ↦ ∫ x, F (t, x), hF_m.stronglyMeasurable.integral_prod_right', ?_⟩
  change ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), _; rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards with t ht; have hmax : max 0 t = t := max_eq_right ht
  rw [l2Sq01_apply, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hcl : clamp (t, x) = (x, t) := by
      ext <;> simp [clamp, Set.projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hx), hmax]
    have hτeq : τc (t, x) = passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x := by
      simp [τc, uc, uhatc, u0c, hcl, hmax, passiveTau_apply]
    have hβeq : βhatc (t, x) = βhat x t := by simp [βhatc, hcl]
    dsimp only [F]
    rw [Set.indicator_of_mem hx,
      Set.indicator_of_mem (⟨trivial, hx⟩ : (t, x) ∈ Set.univ ×ˢ Ioc (0 : ℝ) 1), projOp_def]
    split_ifs with hcond
    · have hPmem : (t, x) ∈ P := by simpa [P, hτeq, hβeq] using hcond
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hPmem)]
    · have hPnot : (t, x) ∈ Pᶜ := by simpa [P, hτeq, hβeq] using hcond
      rw [Set.indicator_of_mem hPnot, hτeq]
  · simp [Set.indicator_of_notMem hx, F, Set.indicator_of_notMem
      (fun (h : (t, x) ∈ Set.univ ×ˢ Ioc (0 : ℝ) 1) ↦ hx h.2)]

/-- Extension of the plant transport PDE $u_t(x, t) = u_x(x, t) + \beta(x) u(0, t)$ from
$[0, 1) \times [0, \infty)$ to $[0, 1] \times [0, \infty)$ by integrating
in time on $[0, t]$, passing to the spatial limit $x \to 1^-$, and differentiating at
$t \in [0, \infty)$. -/
theorem ut_eq_ux_add_beta_mul_u0_on_Icc_of_Ico {β : ℝ → ℝ} {u ut ux : ℝ → ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hu_pde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t := by
  intro x hx t ht
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact hu_pde x ⟨hx.1, hlt⟩ t ht
  let g : ℝ → ℝ → ℝ := fun y s ↦ ux y s + β y * u 0 s
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hux_cont.add
      ((hβ_cont.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦
          hp.1).mul
        (hu_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦
            ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩))
  have hint_eq : ∀ b ≥ (0 : ℝ), ∫ s in (0 : ℝ)..b, g 1 s = u 1 b - u 1 0 := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · have hy_eq : EqOn (fun y ↦ ∫ s in (0 : ℝ)..b, g y s) (fun y ↦ u y b - u y 0)
          (Ico (0 : ℝ) 1) := by
        intro y hy
        have hy_icc : y ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hy
        have hg_y_cont : ContinuousOn (fun s ↦ g y s) (Icc (0 : ℝ) b) :=
          (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) ↦ ⟨hy_icc, hs⟩).mono Icc_subset_Ici_self
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb_pos.le
          (fun s hs ↦ (hu_t y hy_icc s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
          (fun s hs ↦ ?_) (hg_y_cont.intervalIntegrable_of_Icc hb_pos.le)
        have hs0 : 0 ≤ s := hs.1.le
        have hd := (hu_t y hy_icc s hs0).hasDerivAt (Ici_mem_nhds hs.1)
        rw [hu_pde y hy s hs0] at hd
        exact hd.hasDerivWithinAt
      have hF_cont : ContinuousOn (Function.uncurry fun s y ↦ g y s)
          (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) 1) :=
        (hg_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp
          continuous_swap.continuousOn
          fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) 1) ↦ ⟨hp.2, hp.1⟩
      have hlhs_cont : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..b, g y s) (Icc (0 : ℝ) 1) :=
        intervalIntegral.continuousOn_integral_of_continuousOn hF_cont
          continuousOn_const continuousOn_const
          (fun _ _ ↦ ⟨le_rfl, hb_pos.le⟩) (fun _ _ ↦ ⟨hb_pos.le, le_rfl⟩)
      have hrhs_cont : ContinuousOn (fun y ↦ u y b - u y 0) (Icc (0 : ℝ) 1) :=
        (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) ↦ ⟨hy, hb_pos.le⟩).sub
          (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) ↦ ⟨hy, le_rfl⟩)
      have hicc_eq : EqOn (fun y ↦ ∫ s in (0 : ℝ)..b, g y s) (fun y ↦ u y b - u y 0)
          (Icc (0 : ℝ) 1) :=
        hy_eq.of_subset_closure hlhs_cont hrhs_cont Ico_subset_Icc_self
          (closure_Ico (zero_ne_one' ℝ)).symm.subset
      exact hicc_eq ⟨zero_le_one, le_rfl⟩
  let g₀ : ℝ → ℝ := fun s ↦ g 1 (max s 0)
  have hg₀_cont : Continuous g₀ := hg_cont.comp_continuous
    (continuous_const.prodMk (continuous_id.max continuous_const))
    fun s ↦ ⟨⟨zero_le_one, le_rfl⟩, le_max_right s 0⟩
  have hu1_eq : ∀ b ∈ Ici (0 : ℝ), u 1 b = u 1 0 + ∫ s in (0 : ℝ)..b, g₀ s := by
    intro b hb
    have hcongr : ∫ s in (0 : ℝ)..b, g₀ s = ∫ s in (0 : ℝ)..b, g 1 s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (uIcc_of_le hb ▸ hs).1
      simp [g₀, max_eq_left hs0]
    rw [hcongr, hint_eq b hb, add_sub_cancel]
  have hd1 : HasDerivWithinAt (fun s ↦ u 1 s) (g 1 t) (Ici (0 : ℝ)) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hg₀_cont.intervalIntegrable 0 t)
      (hg₀_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg₀_cont.continuousAt).const_add (u 1 0)).hasDerivWithinAt.congr
      hu1_eq (hu1_eq t ht) |>.congr_deriv (by simp [g₀, max_eq_left ht])
  exact ((hu_t 1 ⟨zero_le_one, le_rfl⟩ t ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)).symm.trans (hd1.derivWithin (uniqueDiffOn_Ici 0 t ht))

/-- **Section 6 Lemma 4 (`\label{lemma:ppties_e}`, lines 888–913 & 1111–1122)**:
Properties of the passive observer-based identifier
(`\label{eq:hat_ut_def}`–`\label{eq:hat_u_1_def}`):
error PDE, uniform and $L^2$ parameter bounds $|\hat{\beta}(x, t)| \le B$ and
$\|\hat{\beta}(t)\| \le B$, identifier Lyapunov dissipation
$\dot{V}_1(t) \le -e(0, t)^2 - \|e(t)\|^2 - 2\gamma_0 \|e(t)\|^2 u(0, t)^2$, and $L^\infty$ /
$L^2$ properties of $\|e\|$, $|e(0, \cdot)|$,
$\|e\||u(0, \cdot)|$, and $\|\hat{\beta}_t\|$. -/
theorem passive_identifier_properties {B γ γ₀ : ℝ} {β U : ℝ → ℝ}
    {u ut ux uhat uhatt uhatx βhat : ℝ → ℝ → ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1)) (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat0_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici 0) t)
    (hu_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc 0 1) x)
    (hu_pde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hu_bc : ∀ t ≥ 0, u 1 t = U t)
    (huhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici 0) t)
    (huhat_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc 0 1) x)
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2)
    (huhat_bc : ∀ t ≥ 0, uhat 1 t = U t)
    (hβhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ βhat x s)
        (projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)) (Ici 0) t) :
    let e : ℝ → ℝ → ℝ := fun x t ↦ u x t - uhat x t
    let βhat_t : ℝ → ℝ → ℝ := fun x t ↦
      projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t)
    let V₁ : ℝ → ℝ := fun t ↦ passiveIdentifierLyapunov γ (fun x ↦ e x t) β (fun x ↦ βhat x t)
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      ut x t - uhatt x t =
        (ux x t - uhatx x t) + (β x - βhat x t) * u 0 t - γ₀ * e x t * (u 0 t) ^ 2) ∧
    (∀ t ≥ 0, e 1 t = 0) ∧ (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
    (∀ t ≥ 0, l2Norm01 (fun x ↦ βhat x t) ≤ B) ∧
    (∃ V₁' : ℝ → ℝ, ∀ t ≥ 0,
      HasDerivWithinAt V₁ (V₁' t) (Ici (0 : ℝ)) t ∧
      V₁' t ≤ -(e 0 t) ^ 2 - l2Sq01 (fun x ↦ e x t) -
        2 * γ₀ * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2) ∧
    (∀ t ≥ 0, V₁ t ≤ V₁ 0) ∧
    (∀ T ≥ 0,
      (∫ t in (0 : ℝ)..T, (e 0 t) ^ 2) + (∫ t in (0 : ℝ)..T, l2Sq01 (fun x ↦ e x t)) +
        2 * γ₀ * (∫ t in (0 : ℝ)..T, l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2) ≤ V₁ 0) ∧
    (∀ t ≥ 0, l2Sq01 (fun x ↦ e x t) ≤ V₁ 0) ∧
    IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ e x t)) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ (e 0 t) ^ 2) (Ici (0 : ℝ)) volume ∧
    (∫ t in Ici (0 : ℝ), (e 0 t) ^ 2) ≤ V₁ 0 ∧
    IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2) (Ici (0 : ℝ)) volume ∧
    (∫ t in Ici (0 : ℝ), l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2) ≤ V₁ 0 / (2 * γ₀) ∧
    (∀ t ≥ 0, l2Sq01 (fun x ↦ βhat_t x t) ≤ γ ^ 2 * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2) ∧
    IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ βhat_t x t)) (Ici (0 : ℝ)) volume ∧
    (∫ t in Ici (0 : ℝ), l2Sq01 (fun x ↦ βhat_t x t)) ≤ (γ ^ 2 / (2 * γ₀)) * V₁ 0 := by
  intro e βhat_t V₁
  have hu_pde_all := ut_eq_ux_add_beta_mul_u0_on_Icc_of_Ico hβ_cont hu_cont hux_cont hu_t hu_pde
  have he_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ut x t - uhatt x t =
      (ux x t - uhatx x t) + (β x - βhat x t) * u 0 t - γ₀ * e x t * (u 0 t) ^ 2 :=
    fun x hx t ht ↦ by rw [hu_pde_all x hx t ht, huhat_pde x hx t ht]; dsimp [e]; ring
  have he_bc : ∀ t ≥ 0, e 1 t = 0 := fun t ht ↦ by
    dsimp [e]; rw [hu_bc t ht, huhat_bc t ht, sub_self]
  have hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B := fun x hx ↦
    abs_le_of_hasDerivWithinAt_projOp hB (hβhat0_bdd x hx) fun t ht ↦ hβhat_t x hx t ht
  have hβhat_l2 : ∀ t ≥ 0, l2Norm01 (fun x ↦ βhat x t) ≤ B := fun t ht ↦
    l2Norm01_le_of_bdd hB.le
      ((intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)).aestronglyMeasurable
        measurableSet_Icc) (fun x hx ↦ hβhat_bdd x hx t ht)
  have he_cont : ContinuousOn (Function.uncurry e) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hu_cont.sub huhat_cont
  have hex_cont : ContinuousOn (Function.uncurry fun x t ↦ ux x t - uhatx x t)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := hux_cont.sub huhatx_cont
  have hu0_prod : ContinuousOn (fun p : ℝ × ℝ ↦ u 0 p.2) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hu_cont.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have hβ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ β p.1) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hβ_cont.comp continuousOn_fst fun _ hp ↦ hp.1
  have het_cont : ContinuousOn (Function.uncurry fun x t ↦ ut x t - uhatt x t)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    ((hex_cont.add ((hβ_prod.sub hβhat_cont).mul hu0_prod)).sub
      (((continuousOn_const (c := γ₀)).mul he_cont).mul (hu0_prod.pow 2))).congr
      fun p hp ↦ by simpa [Function.uncurry] using he_pde p.1 hp.1 p.2 hp.2
  have hβt_slice : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)) ∧
      ∃ Cbt ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, |βhat_t x t| ≤ Cbt := fun t ht ↦ by
    have he_sl := intervalIntegral.continuousOn_slice_left he_cont (mem_Ici.mpr ht)
    obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn he_sl
    refine ⟨aestronglyMeasurable_projOp B
      ((((continuousOn_const (c := γ)).mul he_sl).mul
        (continuousOn_const (c := u 0 t))).aestronglyMeasurable measurableSet_Icc)
      ((intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)).aestronglyMeasurable
        measurableSet_Icc), γ * max Ce 0 * |u 0 t|, by positivity, fun x hx ↦ ?_⟩
    refine (abs_projOp_le B _ _).trans ?_; rw [passiveTau_apply, abs_mul, abs_mul, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((Real.norm_eq_abs _).symm.trans_le (hCe x hx)).trans (le_max_left _ _)) hγ.le)
      (abs_nonneg _)
  let V₁' : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (1 + x) *
    (2 * e x t * (ut x t - uhatt x t) - (2 / γ) * (β x - βhat x t) * βhat_t x t)
  have hV₁_deriv : ∀ t ≥ 0, HasDerivWithinAt V₁ (V₁' t) (Ici (0 : ℝ)) t := fun t₀ ht₀ ↦ by
    let F : ℝ → ℝ → ℝ := fun s x ↦ (1 + x) * ((e x s) ^ 2 + (1 / γ) * (β x - βhat x s) ^ 2)
    let Ft : ℝ → ℝ → ℝ := fun s x ↦ (1 + x) *
      (2 * e x s * (ut x s - uhatt x s) - (2 / γ) * (β x - βhat x s) * βhat_t x s)
    refine hasDerivWithinAt_integral01_Ici_of_dominated (F := F) (Ft := Ft)
      (fun s hs ↦ (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul
        (((intervalIntegral.continuousOn_slice_left he_cont (mem_Ici.mpr hs)).pow 2).add
          ((continuousOn_const (c := 1 / γ)).mul ((hβ_cont.sub
            (intervalIntegral.continuousOn_slice_left hβhat_cont
              (mem_Ici.mpr hs))).pow 2)))).intervalIntegrable_of_Icc zero_le_one)
      (fun x hx s hs ↦ ?_) (fun T _ ↦ ?_) ht₀
    · have hd_e2 : HasDerivWithinAt (fun τ ↦ (e x τ) ^ 2) (2 * e x s * (ut x s - uhatt x s))
          (Ici 0) s := ((((hu_t x hx s hs).sub (huhat_t x hx s hs)).pow 2).congr
        (fun _ _ ↦ rfl) rfl).congr_deriv (by dsimp [e]; ring)
      have hd_β : HasDerivWithinAt (fun τ ↦ β x - βhat x τ) (-βhat_t x s) (Ici 0) s :=
        ((hasDerivWithinAt_const s (Ici 0) (β x)).sub (hβhat_t x hx s hs)).congr_deriv (by ring)
      have hd_β2 : HasDerivWithinAt (fun τ ↦ (1 / γ) * (β x - βhat x τ) ^ 2)
          ((2 / γ) * (β x - βhat x s) * (-βhat_t x s)) (Ici 0) s :=
        (((hd_β.pow 2).const_mul (1 / γ)).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
      exact ((hd_e2.add hd_β2).const_mul (1 + x)).congr_deriv (by dsimp [Ft]; ring)
    · have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
        Set.prod_mono Subset.rfl Icc_subset_Ici_self
      have hK := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
        (isCompact_Icc : IsCompact (Icc (0 : ℝ) T))
      obtain ⟨Ce, hCe⟩ := hK.exists_bound_of_continuousOn (he_cont.mono hsub)
      obtain ⟨Cet, hCet⟩ := hK.exists_bound_of_continuousOn (het_cont.mono hsub)
      obtain ⟨Cu0, hCu0⟩ := hK.exists_bound_of_continuousOn (hu0_prod.mono hsub)
      refine ⟨2 * (2 * max Ce 0 * max Cet 0 + (2 / γ) * (2 * B) * (γ * max Ce 0 * max Cu0 0)),
        fun x hx s hs ↦ ?_⟩
      have he_b : |e x s| ≤ max Ce 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hCe (x, s) ⟨hx, hs⟩)).trans (le_max_left _ _)
      have het_b : |ut x s - uhatt x s| ≤ max Cet 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hCet (x, s) ⟨hx, hs⟩)).trans (le_max_left _ _)
      have hu0_b : |u 0 s| ≤ max Cu0 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hCu0 (x, s) ⟨hx, hs⟩)).trans (le_max_left _ _)
      have hβd : |β x - βhat x s| ≤ 2 * B := by
        linarith [abs_sub (β x) (βhat x s), hβ_bdd x hx, hβhat_bdd x hx s hs.1]
      have hproj : |βhat_t x s| ≤ γ * max Ce 0 * max Cu0 0 := by
        refine (abs_projOp_le B _ _).trans ?_
        rw [passiveTau_apply, abs_mul, abs_mul, abs_of_pos hγ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left he_b hγ.le) hu0_b (abs_nonneg _)
          (mul_nonneg hγ.le (le_max_right _ _))
      have h1x : |1 + x| ≤ 2 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
      have ht1 : |2 * e x s * (ut x s - uhatt x s)| ≤ 2 * max Ce 0 * max Cet 0 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (by linarith) het_b (abs_nonneg _) (by positivity)
      have ht2 : |(2 / γ) * (β x - βhat x s) * βhat_t x s| ≤
          (2 / γ) * (2 * B) * (γ * max Ce 0 * max Cu0 0) := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos hγ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hβd (div_nonneg two_pos.le hγ.le))
          hproj (abs_nonneg _) (by positivity)
      dsimp [Ft]; rw [abs_mul]
      exact mul_le_mul h1x ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _)
        (by norm_num)
  have hV₁_le : ∀ t ≥ 0, V₁' t ≤ -(e 0 t) ^ 2 - l2Sq01 (fun x ↦ e x t) -
      2 * γ₀ * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 := fun t ht ↦ by
    have he_sl := intervalIntegral.continuousOn_slice_left he_cont (mem_Ici.mpr ht)
    have hex_sl := intervalIntegral.continuousOn_slice_left hex_cont (mem_Ici.mpr ht)
    have hβhat_sl := intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)
    obtain ⟨hβhatt_m, Cbt, hCbt0, hCbt⟩ := hβt_slice t ht
    have hV₁'_int : IntervalIntegrable (fun x ↦ (1 + x) *
        (2 * e x t * (ut x t - uhatt x t) - (2 / γ) * (β x - βhat x t) * βhat_t x t))
        volume 0 1 := by
      have h1 := (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul
        (((continuousOn_const (c := (2 : ℝ))).mul he_sl).mul
          (intervalIntegral.continuousOn_slice_left het_cont
            (mem_Ici.mpr ht)))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have h2 := intervalIntegrable_of_aestronglyMeasurable_bdd
        ((((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).aestronglyMeasurable
          measurableSet_Icc).mul
          ((((continuousOn_const (c := 2 / γ)).mul (hβ_cont.sub hβhat_sl)).aestronglyMeasurable
            measurableSet_Icc).mul hβhatt_m)) (C := 2 * ((2 / γ) * (2 * B) * Cbt)) fun x hx ↦ by
        have h1x : |1 + x| ≤ 2 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
        have hβd : |β x - βhat x t| ≤ 2 * B := by
          linarith [abs_sub (β x) (βhat x t), hβ_bdd x hx, hβhat_bdd x hx t ht]
        change |(1 + x) * ((2 / γ) * (β x - βhat x t) * βhat_t x t)| ≤ _
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos two_pos hγ)]
        exact mul_le_mul h1x (mul_le_mul (mul_le_mul_of_nonneg_left hβd
          (div_nonneg two_pos.le hγ.le)) (hCbt x hx) (abs_nonneg _) (by positivity))
          (by positivity) (by norm_num)
      rw [show (fun x ↦ (1 + x) * (2 * e x t * (ut x t - uhatt x t) -
          (2 / γ) * (β x - βhat x t) * βhat_t x t)) = fun x ↦
          (1 + x) * (2 * e x t * (ut x t - uhatt x t)) -
            (1 + x) * ((2 / γ) * (β x - βhat x t) * βhat_t x t) from funext fun _ ↦ by ring]
      exact h1.sub h2
    let rhs : ℝ → ℝ := fun x ↦
      (1 + x) * (2 * e x t * (ux x t - uhatx x t)) - 2 * γ₀ * (e x t) ^ 2 * (u 0 t) ^ 2
    have hi1 : IntervalIntegrable (fun x ↦ (1 + x) * (2 * e x t * (ux x t - uhatx x t)))
        volume 0 1 :=
      (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul
        (((continuousOn_const (c := (2 : ℝ))).mul he_sl).mul hex_sl)).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ 2 * γ₀ * (e x t) ^ 2 * (u 0 t) ^ 2) volume 0 1 :=
      (((continuousOn_const (c := 2 * γ₀)).mul (he_sl.pow 2)).mul
        (continuousOn_const (c := (u 0 t) ^ 2))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hint_le : V₁' t ≤ ∫ x in (0 : ℝ)..1, rhs x := by
      refine intervalIntegral.integral_mono_on zero_le_one hV₁'_int (hi1.sub hi2) fun x hx ↦ ?_
      have hp := he_pde x hx t ht
      have hproj := neg_sub_mul_projOp_le
        (a := passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (b := βhat x t) (hβ_bdd x hx)
      rw [passiveTau_apply] at hproj
      have hmul := mul_le_mul_of_nonneg_left hproj
        (mul_nonneg (div_nonneg two_pos.le hγ.le) (by linarith [hx.1] : 0 ≤ 1 + x))
      have hcancel : (2 / γ * (1 + x)) * (-(β x - βhat x t) * (γ * e x t * u 0 t)) =
          -(1 + x) * (2 * e x t * ((β x - βhat x t) * u 0 t)) := by
        dsimp [e]; field_simp [hγ.ne']
      have hdamp : 0 ≤ 2 * γ₀ * x * (e x t) ^ 2 * (u 0 t) ^ 2 := by have := hx.1; positivity
      have hsub_le : (1 + x) * (2 * e x t * (ut x t - uhatt x t) -
            (2 / γ) * (β x - βhat x t) * βhat_t x t) ≤
          (1 + x) * (2 * e x t * (ut x t - uhatt x t)) -
            (1 + x) * (2 * e x t * ((β x - βhat x t) * u 0 t)) := by
        calc (1 + x) * (2 * e x t * (ut x t - uhatt x t) -
                (2 / γ) * (β x - βhat x t) * βhat_t x t)
            = (1 + x) * (2 * e x t * (ut x t - uhatt x t)) +
                (2 / γ * (1 + x)) * (-(β x - βhat x t) * βhat_t x t) := by ring
          _ ≤ (1 + x) * (2 * e x t * (ut x t - uhatt x t)) +
                (2 / γ * (1 + x)) * (-(β x - βhat x t) * (γ * e x t * u 0 t)) := by
              dsimp only [βhat_t, e] at hmul ⊢
              rw [passiveTau_apply]
              exact add_le_add le_rfl hmul
          _ = _ := by rw [hcancel]; ring
      have hre : (1 + x) * (2 * e x t * (ut x t - uhatt x t)) -
            (1 + x) * (2 * e x t * ((β x - βhat x t) * u 0 t)) =
          rhs x - 2 * γ₀ * x * (e x t) ^ 2 * (u 0 t) ^ 2 := by rw [hp]; dsimp [rhs, e]; ring
      linarith
    have hibp : ∫ x in (0 : ℝ)..1, (1 + x) * (2 * e x t * (ux x t - uhatx x t)) =
        -(e 0 t) ^ 2 - l2Sq01 (fun x ↦ e x t) := by
      have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y ↦ (1 + y) * (e y t) ^ 2)
          ((e x t) ^ 2 + (1 + x) * (2 * e x t * (ux x t - uhatx x t))) (Icc (0 : ℝ) 1) x := by
        intro x hx
        have hde2 : HasDerivWithinAt (fun y ↦ (e y t) ^ 2) (2 * e x t * (ux x t - uhatx x t))
            (Icc (0 : ℝ) 1) x := ((((hu_x x hx t ht).sub (huhat_x x hx t ht)).pow 2).congr
          (fun _ _ ↦ rfl) rfl).congr_deriv (by dsimp [e]; ring)
        have hd1 : HasDerivWithinAt (fun y : ℝ ↦ 1 + y) 1 (Icc (0 : ℝ) 1) x :=
          ((hasDerivWithinAt_id x (Icc (0 : ℝ) 1)).const_add 1).congr_deriv (by ring)
        exact (hd1.mul hde2).congr_deriv (by dsimp [e]; ring)
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc01 hd
        ((he_sl.pow 2).add (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul
          (((continuousOn_const (c := (2 : ℝ))).mul he_sl).mul hex_sl)))
      have hbc := he_bc t ht; dsimp [e] at hbc hftc ⊢; rw [hbc] at hftc
      have hsplit := intervalIntegral.integral_add
        ((he_sl.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one) hi1
      have hsplit' : (∫ x in (0 : ℝ)..1, (e x t) ^ 2) +
          ∫ x in (0 : ℝ)..1, (1 + x) * (2 * e x t * (ux x t - uhatx x t)) =
          ∫ x in (0 : ℝ)..1, ((e x t) ^ 2 + (1 + x) * (2 * e x t * (ux x t - uhatx x t))) := by
        simpa [Pi.add_apply, Pi.pow_apply] using hsplit.symm
      rw [l2Sq01_apply]; dsimp [e] at hsplit' ⊢; linarith
    have hfactor : ∫ x in (0 : ℝ)..1, 2 * γ₀ * (e x t) ^ 2 * (u 0 t) ^ 2 =
        2 * γ₀ * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 := by
      rw [show (fun x ↦ 2 * γ₀ * (e x t) ^ 2 * (u 0 t) ^ 2) =
          fun x ↦ (2 * γ₀ * (u 0 t) ^ 2) * (e x t) ^ 2 from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, l2Sq01_apply]; ring
    dsimp [rhs] at hint_le; rwa [intervalIntegral.integral_sub hi1 hi2, hibp, hfactor] at hint_le
  let q₁ : ℝ → ℝ := fun t ↦ (e 0 t) ^ 2; let q₂ : ℝ → ℝ := fun t ↦ l2Sq01 (fun x ↦ e x t)
  let q₃ : ℝ → ℝ := fun t ↦ l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2
  let q : ℝ → ℝ := fun t ↦ q₁ t + q₂ t + 2 * γ₀ * q₃ t
  have hq₁_cont : ContinuousOn q₁ (Ici (0 : ℝ)) :=
    (he_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩).pow 2
  have hq₂_cont : ContinuousOn q₂ (Ici (0 : ℝ)) := continuousOn_l2Sq01_Ici he_cont
  have hq₃_cont : ContinuousOn q₃ (Ici (0 : ℝ)) := hq₂_cont.mul
    ((hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩).pow 2)
  have hanti := antitoneOn_add_integral_of_hasDerivWithinAt_le hV₁_deriv
    ((hq₁_cont.add hq₂_cont).add ((continuousOn_const (c := 2 * γ₀)).mul hq₃_cont))
    fun t ht ↦ by dsimp [q, q₁, q₂, q₃]; linarith [hV₁_le t ht]
  have hV₁_nn : ∀ t ≥ 0, 0 ≤ V₁ t := fun t _ ↦ passiveIdentifierLyapunov_nonneg hγ.le _ _ _
  have hV₁_mono : ∀ t ≥ 0, V₁ t ≤ V₁ 0 := fun t ht ↦ by
    have hq_nn : 0 ≤ ∫ s in (0 : ℝ)..t, q s := intervalIntegral.integral_nonneg (μ := volume) ht
      fun s _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (l2Sq01_nonneg _))
        (mul_nonneg (by positivity) (mul_nonneg (l2Sq01_nonneg _) (sq_nonneg _)))
    have ha := hanti le_rfl ht; change V₁ t + ∫ s in (0 : ℝ)..t, q s ≤ V₁ 0 at ha; linarith
  have hsum_int : ∀ T ≥ 0, (∫ t in (0 : ℝ)..T, q₁ t) + (∫ t in (0 : ℝ)..T, q₂ t) +
      2 * γ₀ * (∫ t in (0 : ℝ)..T, q₃ t) ≤ V₁ 0 := fun T hT ↦ by
    have h1 := (hq₁_cont.mono (uIcc_subset_Ici_of_le le_rfl hT)).intervalIntegrable (μ := volume)
    have h2 := (hq₂_cont.mono (uIcc_subset_Ici_of_le le_rfl hT)).intervalIntegrable (μ := volume)
    have h3 := (hq₃_cont.mono (uIcc_subset_Ici_of_le le_rfl hT)).intervalIntegrable (μ := volume)
    have ha := hanti le_rfl hT; change V₁ T + ∫ s in (0 : ℝ)..T, q s ≤ V₁ 0 at ha
    have hsplit : ∫ t in (0 : ℝ)..T, q t = (∫ t in (0 : ℝ)..T, q₁ t) +
        (∫ t in (0 : ℝ)..T, q₂ t) + 2 * γ₀ * (∫ t in (0 : ℝ)..T, q₃ t) := by
      dsimp [q]; rw [intervalIntegral.integral_add (h1.add h2) (h3.const_mul _),
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    linarith [hV₁_nn T hT]
  have he_l2_bdd : ∀ t ≥ 0, l2Sq01 (fun x ↦ e x t) ≤ V₁ 0 := fun t ht ↦ by
    have hlb := l2Sq01_add_le_passiveIdentifierLyapunov hγ.le
      (intervalIntegral.continuousOn_slice_left he_cont (mem_Ici.mpr ht)) hβ_cont
      (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht))
    have hnn :=
      mul_nonneg (div_nonneg zero_le_one hγ.le) (l2Sq01_nonneg (fun x ↦ β x - βhat x t))
    linarith [hV₁_mono t ht]
  have hq₁_int := integrableOn_Ici_and_integral_le_of_intervalIntegral_le (C := V₁ 0) hq₁_cont
    (fun _ _ ↦ sq_nonneg _) fun T hT ↦ by
      have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, q₂ s :=
        intervalIntegral.integral_nonneg (μ := volume) hT fun s _ ↦ l2Sq01_nonneg (fun x ↦ e x s)
      have h3 : 0 ≤ ∫ s in (0 : ℝ)..T, q₃ s :=
        intervalIntegral.integral_nonneg (μ := volume) hT fun s _ ↦
          mul_nonneg (l2Sq01_nonneg (fun x ↦ e x s)) (sq_nonneg (u 0 s))
      nlinarith [hsum_int T hT]
  have hq₂_int := integrableOn_Ici_and_integral_le_of_intervalIntegral_le (C := V₁ 0) hq₂_cont
    (fun _ _ ↦ l2Sq01_nonneg _) fun T hT ↦ by
      have h1 : 0 ≤ ∫ s in (0 : ℝ)..T, q₁ s :=
        intervalIntegral.integral_nonneg (μ := volume) hT fun s _ ↦ sq_nonneg (e 0 s)
      have h3 : 0 ≤ ∫ s in (0 : ℝ)..T, q₃ s :=
        intervalIntegral.integral_nonneg (μ := volume) hT fun s _ ↦
          mul_nonneg (l2Sq01_nonneg (fun x ↦ e x s)) (sq_nonneg (u 0 s))
      nlinarith [hsum_int T hT]
  have hq₃_int := integrableOn_Ici_and_integral_le_of_intervalIntegral_le (C := V₁ 0 / (2 * γ₀))
    hq₃_cont (fun _ _ ↦ mul_nonneg (l2Sq01_nonneg _) (sq_nonneg _)) fun T hT ↦ by
      have h1 : 0 ≤ ∫ s in (0 : ℝ)..T, q₁ s :=
        intervalIntegral.integral_nonneg (μ := volume) hT fun s _ ↦ sq_nonneg (e 0 s)
      have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, q₂ s :=
        intervalIntegral.integral_nonneg (μ := volume) hT fun s _ ↦ l2Sq01_nonneg (fun x ↦ e x s)
      exact (le_div_iff₀ (by positivity : 0 < 2 * γ₀)).mpr (by linarith [hsum_int T hT])
  have hβhatt_l2_le : ∀ t ≥ 0,
      l2Sq01 (fun x ↦ βhat_t x t) ≤ γ ^ 2 * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 := fun t ht ↦ by
    have he_sl := intervalIntegral.continuousOn_slice_left he_cont (mem_Ici.mpr ht)
    obtain ⟨hβhatt_m, _, _, hCbt⟩ := hβt_slice t ht
    rw [l2Sq01_apply, show γ ^ 2 * l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 =
        ∫ x in (0 : ℝ)..1, (γ * e x t * u 0 t) ^ 2 from by
      rw [show (fun x ↦ (γ * e x t * u 0 t) ^ 2) =
          fun x ↦ (γ ^ 2 * (u 0 t) ^ 2) * (e x t) ^ 2 from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, l2Sq01_apply]; ring]
    have hrhs_int : IntervalIntegrable (fun x ↦ (γ * e x t * u 0 t) ^ 2) volume 0 1 :=
      ((((continuousOn_const (c := γ)).mul he_sl).mul
        (continuousOn_const (c := u 0 t))).pow 2).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    exact intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hβhatt_m hCbt) hrhs_int
      fun x _ ↦ projOp_sq_le B (γ * e x t * u 0 t) (βhat x t)
  have hβhatt_int : IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ βhat_t x t)) (Ici (0 : ℝ)) volume := by
    refine Integrable.mono' (hq₃_int.1.const_mul (γ ^ 2))
      (aestronglyMeasurable_l2Sq01_projOp hu_cont huhat_cont hβhat_cont) ?_
    rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with t ht
    rw [Real.norm_of_nonneg (l2Sq01_nonneg _)]
    exact (hβhatt_l2_le t ht).trans_eq (by dsimp [q₃]; ring)
  have hβhatt_int_le :
      (∫ t in Ici (0 : ℝ), l2Sq01 (fun x ↦ βhat_t x t)) ≤ (γ ^ 2 / (2 * γ₀)) * V₁ 0 := by
    have hmono := setIntegral_mono_on hβhatt_int (hq₃_int.1.const_mul (γ ^ 2)) measurableSet_Ici
      fun t ht ↦ (hβhatt_l2_le t ht).trans_eq (by dsimp [q₃]; ring)
    rw [MeasureTheory.integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hq₃_int.2 (sq_nonneg γ)).trans_eq (by ring))
  exact ⟨he_pde, he_bc, hβhat_bdd, hβhat_l2, ⟨V₁', fun t ht ↦ ⟨hV₁_deriv t ht, hV₁_le t ht⟩⟩,
    hV₁_mono, hsum_int, he_l2_bdd, hq₂_int.1, hq₁_int.1, hq₁_int.2, hq₃_int.1, hq₃_int.2,
    hβhatt_l2_le, hβhatt_int, hβhatt_int_le⟩

end PassiveIdentifierProperties

end Papers.arxiv_2401_07862
