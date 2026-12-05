module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2404_15188.HomogFourierInversion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Geometry.Convex.Tomography.SphericalAverage
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Parseval Identities for Smooth Even Homogeneous Functions

Formalizes the spherical Parseval identities for smooth even homogeneous functions on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms, together with the explicit dimension-5
counterexample to the literal dual-degree display in Section 2 of `arXiv:2404.15188`:

1. **Equal-degree self-adjoint spherical Parseval identity**: `spherical_parseval_same_deg`.
2. **Dual-degree spherical Parseval identity**: `spherical_parseval_dual_deg`.
3. **Literal-exponent counterexample in dimension 5**:
   `spherical_parseval_literal_counterexample_fin_five`.

## Main declarations

- `Papers.«arxiv-2404.15188».spherical_parseval_same_deg`
- `Papers.«arxiv-2404.15188».spherical_parseval_dual_deg`
- `Papers.«arxiv-2404.15188».spherical_parseval_literal_counterexample_fin_five`

## Source correspondence

`main.tex`, Section 2 (`Preliminaries`, lines 156–160,
`\eqref{Parseval}`, eq. (5)) and Section 4 (`\eqref{IntH}`, line 335):
- `spherical_parseval_same_deg`
- `spherical_parseval_dual_deg`
- `spherical_parseval_literal_counterexample_fin_five`

## Formalization notes

In `arXiv:2404.15188`, Section 2, lines 156–158 (`\eqref{Parseval}`, eq. (5)), the display writes
$\int_{S^{n-1}} \widehat{f}(\xi) g(\xi)\,d\xi = \int_{S^{n-1}} f(\xi) \widehat{g}(\xi)\,d\xi$
under the hypothesis that $f$ has degree $-k$ and $g$ has degree $-n + k$ ($0 < k < n$). Under those
dual degrees, Koldobsky's Parseval identity has Fourier transforms on the same side
(`spherical_parseval_dual_deg`), whereas the self-adjoint identity with one transform on each side
holds when $f$ and $g$ share the same homogeneity degree $-k$ (`spherical_parseval_same_deg`, which
is the version applied in Section 4 at `\eqref{IntH}` and line 335). For $n = 5$, $k = 1$,
$f(x) = \|x\|^{-1}$ (degree $-1$), and $g(x) = \|x\|^{-4}$ (degree $-4 = -5 + 1$), the literal
left- and right-hand sides equal $16\pi^2 |S^4|$ and $2\pi^3 |S^4|$, which are distinct
(`spherical_parseval_literal_counterexample_fin_five`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2404_15188

/-- **Spherical Parseval identity (self-adjoint equal-degree form)**: for smooth even functions
$f, g$ on $\mathbb{R}^n \setminus \{0\}$ sharing the same homogeneity degree $-k$ ($0 < k < n$),
$$\int_{\mathbb{S}^{n-1}} \widehat{f}(\xi)\,g(\xi)\,d\xi =
  \int_{\mathbb{S}^{n-1}} f(\xi)\,\widehat{g}(\xi)\,d\xi.$$
This is the Parseval identity invoked in Section 4 of `arXiv:2404.15188` (`\eqref{IntH}` and
line 335, both with $k = 1$). -/
theorem spherical_parseval_same_deg {n : ℕ} {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (hf_even : ∀ x, f (-x) = f x)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-k) * g x)
    (hg_even : ∀ x, g (-x) = g x) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier f u.1 * g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u.1 * homogFourier g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hα : -(n : ℝ) < -k := by linarith
  let R : ℝ := 3
  have hR_gt2 : (2 : ℝ) < R := by norm_num [R]
  have hR_gt1 : (1 : ℝ) < R := by norm_num [R]
  have hR_pos : (0 : ℝ) < R := by norm_num [R]
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR_gt1
  let b0 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.smoothTransition (2 - ‖y‖)
  let bR : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ b0 (R⁻¹ • y)
  let Δb : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ bR y - b0 y
  have hb0_cd : ContDiff ℝ (⊤ : ℕ∞) b0 := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      have hev : b0 =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with z hz
        have hz1 : ‖z‖ < 1 := by simpa using hz
        exact Real.smoothTransition.one_of_one_le (by linarith)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact Real.smoothTransition.contDiffAt.comp y
        (contDiffAt_const.sub (contDiffAt_id.norm ℝ hy0))
  have hb0_supp : HasCompactSupport b0 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hy (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hb0_one : b0 =ᶠ[𝓝 0] 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hΔb_zero_on_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Δb y = 0 := by
    intro y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    have hRy1 : ‖R⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le]
      calc R⁻¹ * ‖y‖ ≤ R⁻¹ * 1 := mul_le_mul_of_nonneg_left hy1.le (inv_pos.mpr hR_pos).le
        _ ≤ 1 := by norm_num [R]
    have h1 : b0 y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : bR y = 1 := by
      change Real.smoothTransition (2 - ‖R⁻¹ • y‖) = 1
      exact Real.smoothTransition.one_of_one_le (by linarith)
    dsimp [Δb]; linarith
  have hΔb_supp : HasCompactSupport Δb :=
    (hb0_supp.comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR_pos.ne')))).sub
      hb0_supp
  let ψ_fun : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ((Δb y * g y : ℝ) : ℂ)
  have hψ_supp : HasCompactSupport ψ_fun :=
    HasCompactSupport.comp_left hΔb_supp.mul_right Complex.ofReal_zero
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_fun := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    have hΔb_cd : ContDiff ℝ (⊤ : ℕ∞) Δb :=
      (hb0_cd.comp (contDiff_id.const_smul R⁻¹)).sub hb0_cd
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      have hev : (fun z ↦ Δb z * g z) =ᶠ[𝓝 0] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with z hz
        simp [hΔb_zero_on_ball z hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact hΔb_cd.contDiffAt.mul
        (hg_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hy0))
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hψ_supp.toSchwartzMap hψ_cd
  have hψ_apply : ∀ y, ψ y = ((Δb y * g y : ℝ) : ℂ) := fun y ↦
    HasCompactSupport.toSchwartzMap_toFun hψ_supp hψ_cd y
  have hdual_C := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ↦ (T ψ).re)
    (angularFourierDist_homogTemperedDist_eq hk_pos hk_lt hf_smooth hf_hom hf_even)
  rw [angularFourierDist_apply, homogTemperedDist_apply, homogTemperedDist_apply] at hdual_C
  have hFrullani : ∀ (Ψ : ℝ → ℝ) (L : ℝ),
      ContinuousOn Ψ (Set.Ioi 0) →
      (∃ C₀ α₀ : ℝ, 0 < α₀ ∧ ∀ r ∈ Set.Ioo 0 1, |Ψ r| ≤ C₀ * r ^ α₀) →
      (∃ C₁ β₁ : ℝ, 0 < β₁ ∧ ∀ r : ℝ, 1 ≤ r → |Ψ r - L| ≤ C₁ * r ^ (-β₁)) →
      IntegrableOn (fun r : ℝ ↦ (Ψ (R * r) - Ψ r) * r⁻¹) (Set.Ioi 0) ∧
        (∫ r in Set.Ioi (0 : ℝ), (Ψ (R * r) - Ψ r) * r⁻¹) = Real.log R * L := by
    intro Ψ L hΨ_cont ⟨C₀, α₀, hα₀, hbd0⟩ ⟨C₁, β₁, hβ₁, hbd1⟩
    have hmeas_diff : AEStronglyMeasurable (fun r : ℝ ↦ (Ψ (R * r) - Ψ r) * r⁻¹)
        (volume.restrict (Set.Ioi 0)) :=
      (((hΨ_cont.comp (continuousOn_const.mul continuousOn_id)
        (fun r hr ↦ show (fun x ↦ R * x) r ∈ Set.Ioi 0 from mul_pos hR_pos hr)).sub
        hΨ_cont).mul (continuousOn_inv₀.mono fun r (hr : 0 < r) ↦ hr.ne')).aestronglyMeasurable
        measurableSet_Ioi
    have hint_small : IntegrableOn (fun r : ℝ ↦ (Ψ (R * r) - Ψ r) * r⁻¹) (Set.Ioo 0 (R⁻¹)) := by
      have hdom0 : IntegrableOn (fun r : ℝ ↦ (|C₀| * R ^ α₀ + |C₀|) * r ^ (α₀ - 1))
          (Set.Ioo 0 (R⁻¹)) :=
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R⁻¹)
          (by linarith : -1 < α₀ - 1)).1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
      refine hdom0.mono' (hmeas_diff.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, hrR⟩
      have hr1 : r < 1 := hrR.trans (by norm_num [R])
      have hRr1 : R * r < 1 := by
        calc R * r < R * R⁻¹ := mul_lt_mul_of_pos_left hrR hR_pos
          _ = 1 := mul_inv_cancel₀ hR_pos.ne'
      have hb1 := (hbd0 r ⟨hr0, hr1⟩).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))
      have hb2 := (hbd0 (R * r) ⟨mul_pos hR_pos hr0, hRr1⟩).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))
      rw [Real.mul_rpow hR_pos.le hr0.le] at hb2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
      calc |Ψ (R * r) - Ψ r| * r⁻¹
          ≤ (|Ψ (R * r)| + |Ψ r|) * r⁻¹ :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (inv_pos.mpr hr0).le
        _ ≤ (|C₀| * (R ^ α₀ * r ^ α₀) + |C₀| * r ^ α₀) * r⁻¹ :=
            mul_le_mul_of_nonneg_right (add_le_add hb2 hb1) (inv_pos.mpr hr0).le
        _ = (|C₀| * R ^ α₀ + |C₀|) * (r ^ α₀ * r ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = (|C₀| * R ^ α₀ + |C₀|) * r ^ (α₀ - 1) := by
            rw [← Real.rpow_add hr0, sub_eq_add_neg]
    have hint_mid : IntegrableOn (fun r : ℝ ↦ (Ψ (R * r) - Ψ r) * r⁻¹) (Set.Icc (R⁻¹) 1) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine ((hΨ_cont.comp (continuousOn_const.mul continuousOn_id) ?_).sub
        (hΨ_cont.mono ?_)).mul (continuousOn_inv₀.mono ?_)
      · intro r hr; exact mul_pos hR_pos (lt_of_lt_of_le (inv_pos.mpr hR_pos) hr.1)
      · intro r hr; exact lt_of_lt_of_le (inv_pos.mpr hR_pos) hr.1
      · intro r hr; exact (lt_of_lt_of_le (inv_pos.mpr hR_pos) hr.1).ne'
    have hint_large : IntegrableOn (fun r : ℝ ↦ (Ψ (R * r) - Ψ r) * r⁻¹) (Set.Ioi 1) := by
      have hdom1 : IntegrableOn (fun r : ℝ ↦ 2 * |C₁| * r ^ (-β₁ - 1)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
      refine hdom1.mono' (hmeas_diff.mono_measure (Measure.restrict_mono
        (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hRr1 : 1 ≤ R * r := by nlinarith
      have hb1 := (hbd1 r hr1.le).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
      have hb2 := (hbd1 (R * r) hRr1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
      have hRbeta : (R * r) ^ (-β₁) ≤ r ^ (-β₁) :=
        Real.rpow_le_rpow_of_nonpos hr0 (by nlinarith) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
      calc |Ψ (R * r) - Ψ r| * r⁻¹
          = |(Ψ (R * r) - L) - (Ψ r - L)| * r⁻¹ := by ring_nf
        _ ≤ (|Ψ (R * r) - L| + |Ψ r - L|) * r⁻¹ :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (inv_pos.mpr hr0).le
        _ ≤ (|C₁| * (R * r) ^ (-β₁) + |C₁| * r ^ (-β₁)) * r⁻¹ :=
            mul_le_mul_of_nonneg_right (add_le_add hb2 hb1) (inv_pos.mpr hr0).le
        _ ≤ (|C₁| * r ^ (-β₁) + |C₁| * r ^ (-β₁)) * r⁻¹ :=
            mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left hRbeta (abs_nonneg _)) le_rfl)
              (inv_pos.mpr hr0).le
        _ = 2 * |C₁| * (r ^ (-β₁) * r ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = 2 * |C₁| * r ^ (-β₁ - 1) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 (R⁻¹) ∪ Set.Icc (R⁻¹) 1 ∪ Set.Ioi 1 := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · intro hr
        rcases lt_or_ge r (R⁻¹) with h1 | h1
        · exact Or.inl (Or.inl ⟨hr, h1⟩)
        · rcases le_or_gt r 1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | hr)
        · exact hr
        · exact lt_of_lt_of_le (inv_pos.mpr hR_pos) hr
        · exact zero_lt_one.trans hr
    have hint_all : IntegrableOn (fun r : ℝ ↦ (Ψ (R * r) - Ψ r) * r⁻¹) (Set.Ioi 0) := by
      rw [hunion]
      exact (hint_small.union hint_mid).union hint_large
    refine ⟨hint_all, ?_⟩
    have hlim_int : Tendsto (fun m : ℕ ↦
        ∫ r in ((m : ℝ) + 4)⁻¹..((m : ℝ) + 4), (Ψ (R * r) - Ψ r) * r⁻¹)
        atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), (Ψ (R * r) - Ψ r) * r⁻¹)) := by
      let f_i : ℝ → ℝ := fun r ↦ (Ψ (R * r) - Ψ r) * r⁻¹
      have ht_bot : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 4)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ)))),
          Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (by positivity)⟩
      have ht_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ)))
      have h1 : Tendsto (fun m : ℕ ↦ ∫ r in (1 : ℝ)..((m : ℝ) + 4), f_i r) atTop
          (𝓝 (∫ r in Set.Ioi (1 : ℝ), f_i r)) :=
        intervalIntegral_tendsto_integral_Ioi 1
          (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ht_top
      have h2 : Tendsto (fun m : ℕ ↦ ∫ r in ((m : ℝ) + 4)⁻¹..(1 : ℝ), f_i r) atTop
          (𝓝 (∫ r in Set.Ioc (0 : ℝ) 1, f_i r)) := by
        have ht_ge : ∀ m : ℕ, ((m : ℝ) + 4)⁻¹ ≤ 1 := fun m ↦
          inv_le_one_of_one_le₀ (by change (1 : ℝ) ≤ (m : ℝ) + 4; linarith)
        have hf_int_Ioc : IntegrableOn f_i (Set.Ioc 0 1) :=
          hint_all.mono_set Set.Ioc_subset_Ioi_self
        have hdom_all : Tendsto (fun m : ℕ ↦
            ∫ r in Set.Ioc 0 1, Set.indicator (Set.Ioc ((m : ℝ) + 4)⁻¹ 1) f_i r)
            atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ) 1, f_i r)) := by
          refine tendsto_integral_of_dominated_convergence (fun r ↦ ‖f_i r‖)
            (fun m ↦ hf_int_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
            hf_int_Ioc.norm (fun m ↦ ?_) ?_
          · filter_upwards with r
            by_cases hr : r ∈ Set.Ioc ((m : ℝ) + 4)⁻¹ 1
            · simp [Set.indicator_of_mem hr]
            · simp [Set.indicator_of_notMem hr]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr_mem
            have hr0 : 0 < r := hr_mem.1
            have hr1 : r ≤ 1 := hr_mem.2
            have hev : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 4)⁻¹ < r := by
              have ht0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 4)⁻¹) atTop (𝓝 (0 : ℝ)) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
              exact ht0.eventually (Iio_mem_nhds hr0)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with m hm
            rw [Set.indicator_of_mem (show r ∈ Set.Ioc ((m : ℝ) + 4)⁻¹ 1 from ⟨hm, hr1⟩)]
        refine hdom_all.congr fun m ↦ ?_
        have hsub : Set.Ioc ((m : ℝ) + 4)⁻¹ 1 ⊆ Set.Ioc 0 1 :=
          Set.Ioc_subset_Ioc_left (by positivity)
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
          intervalIntegral.integral_of_le (ht_ge m)]
      have hsplit_m : ∀ m : ℕ,
          (∫ r in ((m : ℝ) + 4)⁻¹..((m : ℝ) + 4), f_i r) =
            (∫ r in ((m : ℝ) + 4)⁻¹..(1 : ℝ), f_i r) +
              (∫ r in (1 : ℝ)..((m : ℝ) + 4), f_i r) := fun m ↦ by
        have hm0 : 0 < ((m : ℝ) + 4)⁻¹ := by positivity
        have hm1 : ((m : ℝ) + 4)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by change (1 : ℝ) ≤ (m : ℝ) + 4; linarith)
        have h1m : (1 : ℝ) ≤ (m : ℝ) + 4 := by linarith
        have hint_a : IntervalIntegrable f_i volume ((m : ℝ) + 4)⁻¹ 1 :=
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hm1]
            exact fun x hx ↦ lt_of_lt_of_le hm0 hx.1)).intervalIntegrable
        have hint_b : IntervalIntegrable f_i volume 1 ((m : ℝ) + 4) :=
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le h1m]
            exact fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1)).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hint_a hint_b).symm
      have hsplit_all : (∫ r in Set.Ioi (0 : ℝ), f_i r) =
          (∫ r in Set.Ioc (0 : ℝ) 1, f_i r) + (∫ r in Set.Ioi (1 : ℝ), f_i r) := by
        have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
          ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
          · intro hx; exact (le_or_gt x 1).imp (fun h ↦ ⟨hx, h⟩) id
          · rintro (⟨hx, _⟩ | hx) <;> linarith
        rw [hun, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_all.mono_set Set.Ioc_subset_Ioi_self)
          (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
      rw [hsplit_all]
      exact (h2.add h1).congr fun m ↦ (hsplit_m m).symm
    have htele : ∀ m : ℕ,
        (∫ r in ((m : ℝ) + 4)⁻¹..((m : ℝ) + 4), (Ψ (R * r) - Ψ r) * r⁻¹) =
        (∫ s in ((m : ℝ) + 4)..(R * ((m : ℝ) + 4)), Ψ s * s⁻¹) -
          ∫ s in ((m : ℝ) + 4)⁻¹..(R * ((m : ℝ) + 4)⁻¹), Ψ s * s⁻¹ := fun m ↦ by
      let a : ℝ := ((m : ℝ) + 4)⁻¹
      let B : ℝ := (m : ℝ) + 4
      have ha_pos : 0 < a := by positivity
      have hB_pos : 0 < B := by positivity
      have ha_lt_B : a ≤ B := by
        have h1 : a ≤ 1 := inv_le_one_of_one_le₀ (by change (1 : ℝ) ≤ (m : ℝ) + 4; linarith)
        have h2 : (1 : ℝ) ≤ B := by change (1 : ℝ) ≤ (m : ℝ) + 4; linarith
        linarith
      have hcont_sub : ∀ c d : ℝ, 0 < c → c ≤ d →
          IntervalIntegrable (fun s : ℝ ↦ Ψ s * s⁻¹) volume c d := fun c d hc hcd ↦ by
        refine (ContinuousOn.mul (hΨ_cont.mono ?_) (continuousOn_inv₀.mono ?_)).intervalIntegrable
        · rw [Set.uIcc_of_le hcd]; exact fun s hs ↦ lt_of_lt_of_le hc hs.1
        · rw [Set.uIcc_of_le hcd]; exact fun s hs ↦ (lt_of_lt_of_le hc hs.1).ne'
      have hi1 : IntervalIntegrable (fun r : ℝ ↦ Ψ (R * r) * r⁻¹) volume a B := by
        refine (ContinuousOn.mul (hΨ_cont.comp (continuousOn_const.mul continuousOn_id) ?_)
          (continuousOn_inv₀.mono ?_)).intervalIntegrable
        · rw [Set.uIcc_of_le ha_lt_B]
          exact fun r hr ↦ mul_pos hR_pos (lt_of_lt_of_le ha_pos hr.1)
        · rw [Set.uIcc_of_le ha_lt_B]
          exact fun r hr ↦ (lt_of_lt_of_le ha_pos hr.1).ne'
      have hi2 : IntervalIntegrable (fun r : ℝ ↦ Ψ r * r⁻¹) volume a B :=
        hcont_sub a B ha_pos ha_lt_B
      have hsplit1 : (∫ r in a..B, (Ψ (R * r) - Ψ r) * r⁻¹) =
          (∫ r in a..B, Ψ (R * r) * r⁻¹) - ∫ r in a..B, Ψ r * r⁻¹ := by
        simp_rw [sub_mul]
        exact intervalIntegral.integral_sub hi1 hi2
      have hchg_R : (∫ r in a..B, Ψ (R * r) * r⁻¹) = ∫ s in (R * a)..(R * B), Ψ s * s⁻¹ := by
        have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := a) (b := B)
          (f := fun s ↦ Ψ s * s⁻¹) R
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        change Ψ (R * r) * r⁻¹ = R * (Ψ (R * r) * (R * r)⁻¹)
        rw [mul_inv_rev, mul_comm r⁻¹ R⁻¹]
        field_simp [hR_pos.ne']
      rw [hsplit1, hchg_R]
      have haRa : a ≤ R * a := by nlinarith
      have hBRB : B ≤ R * B := by nlinarith
      have hRaB : R * a ≤ B := by
        have h1 : a ≤ 1 / 4 := by
          change ((m : ℝ) + 4)⁻¹ ≤ 1 / 4
          rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
        have h2 : R * a ≤ 3 / 4 := by nlinarith [show R = 3 from rfl]
        have h3 : (4 : ℝ) ≤ B := by change (4 : ℝ) ≤ (m : ℝ) + 4; linarith
        linarith
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub a (R * a) ha_pos haRa) (hcont_sub (R * a) B (mul_pos hR_pos ha_pos) hRaB)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub (R * a) B (mul_pos hR_pos ha_pos) hRaB)
        (hcont_sub B (R * B) hB_pos hBRB)
      linarith
    have hsmall_zero : Tendsto (fun m : ℕ ↦
        ∫ s in ((m : ℝ) + 4)⁻¹..(R * ((m : ℝ) + 4)⁻¹), Ψ s * s⁻¹) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (g := fun m : ℕ ↦ |C₀| * (R ^ α₀ - 1) / α₀ * (((m : ℝ) + 4)⁻¹) ^ α₀)
          (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
      · let a : ℝ := ((m : ℝ) + 4)⁻¹
        have ha_pos : 0 < a := by positivity
        have haRa : a ≤ R * a := by nlinarith
        have hRa_lt1 : R * a < 1 := by
          change R * ((m : ℝ) + 4)⁻¹ < 1
          rw [← div_eq_mul_inv, div_lt_one (by positivity)]
          dsimp [R]; linarith
        have hdom_bd : (∫ s in a..(R * a), ‖Ψ s * s⁻¹‖) ≤
            |C₀| * (R ^ α₀ - 1) / α₀ * a ^ α₀ := by
          have hint_pow : IntervalIntegrable (fun s : ℝ ↦ |C₀| * s ^ (α₀ - 1)) volume a (R * a) :=
            (ContinuousOn.mul continuousOn_const (continuousOn_id.rpow_const fun s hs ↦ by
              rw [Set.uIcc_of_le haRa] at hs
              exact Or.inl (ha_pos.trans_le hs.1).ne')).intervalIntegrable
          calc (∫ s in a..(R * a), ‖Ψ s * s⁻¹‖)
              ≤ ∫ s in a..(R * a), |C₀| * s ^ (α₀ - 1) := by
                refine intervalIntegral.integral_mono_on haRa ?_ hint_pow fun s hs ↦ ?_
                · refine (ContinuousOn.norm (ContinuousOn.mul (hΨ_cont.mono ?_)
                    (continuousOn_inv₀.mono ?_))).intervalIntegrable
                  · rw [Set.uIcc_of_le haRa]; exact fun x hx ↦ ha_pos.trans_le hx.1
                  · rw [Set.uIcc_of_le haRa]; exact fun x hx ↦ (ha_pos.trans_le hx.1).ne'
                · have hs0 : 0 < s := ha_pos.trans_le hs.1
                  have hs1 : s < 1 := hs.2.trans_lt hRa_lt1
                  have hb := (hbd0 s ⟨hs0, hs1⟩).trans
                    (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs0)]
                  calc |Ψ s| * s⁻¹ ≤ (|C₀| * s ^ α₀) * s⁻¹ :=
                        mul_le_mul_of_nonneg_right hb (inv_pos.mpr hs0).le
                    _ = |C₀| * (s ^ α₀ * s ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
                    _ = |C₀| * s ^ (α₀ - 1) := by rw [← Real.rpow_add hs0, sub_eq_add_neg]
            _ = |C₀| * ((R * a) ^ α₀ - a ^ α₀) / α₀ := by
                rw [intervalIntegral.integral_const_mul,
                  integral_rpow (Or.inl (by linarith : -1 < α₀ - 1)),
                  show α₀ - 1 + 1 = α₀ by ring]
                ring
            _ = |C₀| * (R ^ α₀ - 1) / α₀ * a ^ α₀ := by
                rw [Real.mul_rpow hR_pos.le ha_pos.le]; ring
        exact (intervalIntegral.norm_integral_le_integral_norm haRa).trans hdom_bd
      · have ht0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 4)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
        simpa [Real.zero_rpow hα₀.ne'] using (tendsto_const_nhds
          (x := |C₀| * (R ^ α₀ - 1) / α₀)).mul
          ((Real.continuous_rpow_const hα₀.le).tendsto 0 |>.comp ht0)
    have hbig_lim : Tendsto (fun m : ℕ ↦
        ∫ s in ((m : ℝ) + 4)..(R * ((m : ℝ) + 4)), Ψ s * s⁻¹) atTop (𝓝 (Real.log R * L)) := by
      have hdiff_zero : Tendsto (fun m : ℕ ↦
          (∫ s in ((m : ℝ) + 4)..(R * ((m : ℝ) + 4)), Ψ s * s⁻¹) - Real.log R * L)
          atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (g := fun m : ℕ ↦ |C₁| * (1 - R ^ (-β₁)) / β₁ * ((m : ℝ) + 4) ^ (-β₁))
            (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
        · let B : ℝ := (m : ℝ) + 4
          have hB_ge1 : 1 ≤ B := by change (1 : ℝ) ≤ (m : ℝ) + 4; linarith
          have hB_pos : 0 < B := by positivity
          have hBRB : B ≤ R * B := by nlinarith
          have hlog : (∫ s in B..(R * B), L * s⁻¹) = Real.log R * L := by
            rw [intervalIntegral.integral_const_mul,
              integral_inv_of_pos hB_pos (mul_pos hR_pos hB_pos),
              mul_div_cancel_right₀ _ hB_pos.ne']
            ring
          have hi_psi : IntervalIntegrable (fun s : ℝ ↦ Ψ s * s⁻¹) volume B (R * B) := by
            refine (ContinuousOn.mul (hΨ_cont.mono ?_)
              (continuousOn_inv₀.mono ?_)).intervalIntegrable
            · rw [Set.uIcc_of_le hBRB]; exact fun s hs ↦ hB_pos.trans_le hs.1
            · rw [Set.uIcc_of_le hBRB]; exact fun s hs ↦ (hB_pos.trans_le hs.1).ne'
          have hi_L : IntervalIntegrable (fun s : ℝ ↦ L * s⁻¹) volume B (R * B) := by
            refine (continuousOn_const.mul (continuousOn_inv₀.mono ?_)).intervalIntegrable
            rw [Set.uIcc_of_le hBRB]; exact fun s hs ↦ (hB_pos.trans_le hs.1).ne'
          rw [← hlog, ← intervalIntegral.integral_sub hi_psi hi_L]
          have hbd_int : (∫ s in B..(R * B), ‖Ψ s * s⁻¹ - L * s⁻¹‖) ≤
              |C₁| * (1 - R ^ (-β₁)) / β₁ * B ^ (-β₁) := by
            have hint_pow : IntervalIntegrable (fun s : ℝ ↦ |C₁| * s ^ (-β₁ - 1))
                volume B (R * B) :=
              (ContinuousOn.mul continuousOn_const (continuousOn_id.rpow_const fun s hs ↦ by
                rw [Set.uIcc_of_le hBRB] at hs
                exact Or.inl (hB_pos.trans_le hs.1).ne')).intervalIntegrable
            calc (∫ s in B..(R * B), ‖Ψ s * s⁻¹ - L * s⁻¹‖)
                ≤ ∫ s in B..(R * B), |C₁| * s ^ (-β₁ - 1) := by
                  refine intervalIntegral.integral_mono_on hBRB ?_ hint_pow fun s hs ↦ ?_
                  · refine (ContinuousOn.norm ((ContinuousOn.mul (hΨ_cont.mono ?_)
                      (continuousOn_inv₀.mono ?_)).sub (continuousOn_const.mul
                        (continuousOn_inv₀.mono ?_)))).intervalIntegrable
                    · rw [Set.uIcc_of_le hBRB]; exact fun x hx ↦ hB_pos.trans_le hx.1
                    · rw [Set.uIcc_of_le hBRB]; exact fun x hx ↦ (hB_pos.trans_le hx.1).ne'
                    · rw [Set.uIcc_of_le hBRB]; exact fun x hx ↦ (hB_pos.trans_le hx.1).ne'
                  · have hs1 : 1 ≤ s := hB_ge1.trans hs.1
                    have hs0 : 0 < s := hB_pos.trans_le hs.1
                    have hb := (hbd1 s hs1).trans
                      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
                    rw [Real.norm_eq_abs, show Ψ s * s⁻¹ - L * s⁻¹ = (Ψ s - L) * s⁻¹ by ring,
                      abs_mul, abs_of_pos (inv_pos.mpr hs0)]
                    calc |Ψ s - L| * s⁻¹ ≤ (|C₁| * s ^ (-β₁)) * s⁻¹ :=
                          mul_le_mul_of_nonneg_right hb (inv_pos.mpr hs0).le
                      _ = |C₁| * (s ^ (-β₁) * s ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
                      _ = |C₁| * s ^ (-β₁ - 1) := by rw [← Real.rpow_add hs0, sub_eq_add_neg]
              _ = |C₁| * (B ^ (-β₁) - (R * B) ^ (-β₁)) / β₁ := by
                  rw [intervalIntegral.integral_const_mul,
                    integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hB_pos
                      (mul_pos hR_pos hB_pos)⟩),
                    show -β₁ - 1 + 1 = -β₁ by ring]
                  ring
              _ = |C₁| * (1 - R ^ (-β₁)) / β₁ * B ^ (-β₁) := by
                  rw [Real.mul_rpow hR_pos.le hB_pos.le]; ring
          exact (intervalIntegral.norm_integral_le_integral_norm hBRB).trans hbd_int
        · have ht_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 4) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ)))
          simpa using (tendsto_const_nhds (x := |C₁| * (1 - R ^ (-β₁)) / β₁)).mul
            ((tendsto_rpow_neg_atTop hβ₁).comp ht_top)
      simpa using hdiff_zero.add_const (Real.log R * L)
    have hdiff_lim : Tendsto (fun m : ℕ ↦
        (∫ s in ((m : ℝ) + 4)..(R * ((m : ℝ) + 4)), Ψ s * s⁻¹) -
          ∫ s in ((m : ℝ) + 4)⁻¹..(R * ((m : ℝ) + 4)⁻¹), Ψ s * s⁻¹)
        atTop (𝓝 (Real.log R * L)) := by
      simpa using hbig_lim.sub hsmall_zero
    exact tendsto_nhds_unique hlim_int (hdiff_lim.congr fun m ↦ (htele m).symm)
  -- Evaluate LHS = (log R) * ∫_S hat{f} * g
  have hLHS_eq : (∫ y : EuclideanSpace ℝ (Fin n),
      ψ y * (homogFourier f y : ℂ)).re =
      Real.log R * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier f u.1 * g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier f) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
      contDiffOn_homogFourier hα hf_smooth hf_hom
    have hF_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
        homogFourier f (t • y) = t ^ (-(n : ℝ) + k) * homogFourier f y :=
      fun t ht y hy ↦ homogFourier_smul_pos hk_lt hf_smooth hf_hom ht hy
    have hint_lhs : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        Δb y * g y * homogFourier f y) := by
      have hint_fg := integrable_schwartz_mul_homog (n := n) (k := (n : ℝ) - k)
        (by linarith) (by linarith) hF_smooth.continuousOn
        (fun t ht y hy ↦ by
          simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using hF_hom t ht y hy) ψ
      refine (Complex.reCLM.integrable_comp hint_fg).congr (Eventually.of_forall fun y ↦ ?_)
      change Complex.reCLM (ψ y * (homogFourier f y : ℂ)) = Δb y * g y * homogFourier f y
      rw [Complex.reCLM_apply, hψ_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_lhs : (∫ y : EuclideanSpace ℝ (Fin n), ψ y * (homogFourier f y : ℂ)).re =
        ∫ y : EuclideanSpace ℝ (Fin n), Δb y * g y * homogFourier f y := by
      have hint_fg := integrable_schwartz_mul_homog (n := n) (k := (n : ℝ) - k)
        (by linarith) (by linarith) hF_smooth.continuousOn
        (fun t ht y hy ↦ by
          simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using hF_hom t ht y hy) ψ
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_fg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change Complex.reCLM (ψ y * (homogFourier f y : ℂ)) = Δb y * g y * homogFourier f y
      rw [Complex.reCLM_apply, hψ_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_lhs, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_lhs,
      finrank_euclideanSpace_fin]
    have hu_eval : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) •
          (Δb (r • u.1) * g (r • u.1) * homogFourier f (r • u.1))) =
        Real.log R * (homogFourier f u.1 * g u.1) := fun u ↦ by
      have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
      let b_rad : ℝ → ℝ := fun r ↦ Real.smoothTransition (2 - r)
      have hb_rad_eq : ∀ r : ℝ, 0 ≤ r → ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          b0 (r • v.1) = b_rad r := fun r hr v ↦ by
        dsimp [b0, b_rad]
        rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere v, mul_one]
      have hb_cont : ContinuousOn (fun r ↦ 1 - b_rad r) (Set.Ioi 0) :=
        (continuous_const.sub (Real.smoothTransition.continuous.comp
          (continuous_const.sub continuous_id))).continuousOn
      have hb_0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |1 - b_rad r| ≤ 1 * r ^ (1 : ℝ) := fun r hr ↦ by
        have h1 : b_rad r = 1 := Real.smoothTransition.one_of_one_le (by linarith [hr.2])
        rw [h1, sub_self, abs_zero]
        exact mul_nonneg zero_le_one (Real.rpow_nonneg hr.1.le _)
      have hb_1 : ∀ r : ℝ, 1 ≤ r → |(1 - b_rad r) - 1| ≤ 2 * r ^ (-1 : ℝ) := fun r hr1 ↦ by
        rcases le_or_gt r 2 with hr2 | hr2
        · have hnn : 0 ≤ b_rad r := Real.smoothTransition.nonneg _
          have hle1 : b_rad r ≤ 1 := Real.smoothTransition.le_one _
          rw [show (1 - b_rad r) - 1 = -b_rad r by ring, abs_neg, abs_of_nonneg hnn]
          calc b_rad r ≤ 1 := hle1
            _ = 2 * 2⁻¹ := by norm_num
            _ ≤ 2 * r⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hr2) two_pos.le
            _ = 2 * r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        · have h0 : b_rad r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          simp only [h0, sub_zero, sub_self, abs_zero]
          positivity
      obtain ⟨hint_Fr, hval_Fr⟩ := hFrullani (fun r ↦ 1 - b_rad r) 1 hb_cont
        ⟨1, 1, one_pos, hb_0⟩ ⟨2, 1, one_pos, hb_1⟩
      have hsub : (∫ r in Set.Ioi (0 : ℝ),
            r ^ (n - 1) • (Δb (r • u.1) * g (r • u.1) * homogFourier f (r • u.1))) =
          ∫ s in Set.Ioi (0 : ℝ), R • ((R * s) ^ (n - 1) •
            (Δb ((R * s) • u.1) * g ((R * s) • u.1) * homogFourier f ((R * s) • u.1))) := by
        let f_rad : ℝ → ℝ := fun t ↦ t ^ (n - 1) •
          (Δb (t • u.1) * g (t • u.1) * homogFourier f (t • u.1))
        have hcomp := Measure.integral_comp_mul_left
          (fun r : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f_rad r) R
        have himg : ∀ s : ℝ, (Set.Ioi (0 : ℝ)).indicator f_rad (R * s) =
            (Set.Ioi (0 : ℝ)).indicator (fun s ↦ f_rad (R * s)) s := fun s ↦ by
          by_cases hs : 0 < s
          · have hRs : 0 < R * s := mul_pos hR_pos hs
            simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
              Set.indicator_of_mem (Set.mem_Ioi.mpr hRs)]
          · have hRs : ¬ (0 < R * s) := fun h ↦ hs (pos_of_mul_pos_right h hR_pos.le)
            simp [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs),
              Set.indicator_of_notMem (show R * s ∉ Set.Ioi (0 : ℝ) from hRs)]
        have hcomp' : (∫ s : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun s ↦ f_rad (R * s)) s) =
            |R⁻¹| • ∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator f_rad y := by
          simpa [himg] using hcomp
        have hind_smul : (fun s : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun s ↦ R • f_rad (R * s)) s) =
            fun s ↦ R • (Set.Ioi (0 : ℝ)).indicator (fun s ↦ f_rad (R * s)) s := by
          ext s; by_cases hs : s ∈ Set.Ioi (0 : ℝ) <;> simp [hs]
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        change (∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator f_rad y) =
          ∫ s : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun s ↦ R • f_rad (R * s)) s
        rw [hind_smul, integral_smul, hcomp', abs_inv, abs_of_pos hR_pos, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
      have hcongr : (∫ s in Set.Ioi (0 : ℝ), R • ((R * s) ^ (n - 1) •
            (Δb ((R * s) • u.1) * g ((R * s) • u.1) * homogFourier f ((R * s) • u.1)))) =
          (homogFourier f u.1 * g u.1) *
            ∫ s in Set.Ioi (0 : ℝ), ((1 - b_rad (R * s)) - (1 - b_rad s)) * s⁻¹ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        have hRs : 0 < R * s := mul_pos hR_pos hs
        have hΔ : Δb ((R * s) • u.1) = (1 - b_rad (R * s)) - (1 - b_rad s) := by
          dsimp [Δb, bR]
          rw [smul_smul, ← mul_assoc R⁻¹ R s, inv_mul_cancel₀ hR_pos.ne', one_mul,
            hb_rad_eq s hs.le u, hb_rad_eq (R * s) hRs.le u]
          ring
        have hg_s := hg_hom (R * s) hRs u.1 hu_ne
        have hF_s := hF_hom (R * s) hRs u.1 hu_ne
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : 1 ≤ n := hn_pos; rw [Nat.cast_sub this, Nat.cast_one]
        rw [smul_eq_mul, smul_eq_mul, hΔ, hg_s, hF_s, ← Real.rpow_natCast (R * s) (n - 1), hn1]
        have hrp_prod : (R * s) ^ ((n : ℝ) - 1) *
            ((R * s) ^ (-k) * g u.1 * ((R * s) ^ (-(n : ℝ) + k) * homogFourier f u.1)) =
            (homogFourier f u.1 * g u.1) * (R * s)⁻¹ := by
          calc (R * s) ^ ((n : ℝ) - 1) *
                ((R * s) ^ (-k) * g u.1 * ((R * s) ^ (-(n : ℝ) + k) * homogFourier f u.1))
              = (homogFourier f u.1 * g u.1) *
                  (((R * s) ^ ((n : ℝ) - 1) * (R * s) ^ (-k)) * (R * s) ^ (-(n : ℝ) + k)) := by
                  ring
            _ = (homogFourier f u.1 * g u.1) * (R * s) ^ (-1 : ℝ) := by
                  rw [← Real.rpow_add hRs, ← Real.rpow_add hRs]
                  congr 2; ring
            _ = (homogFourier f u.1 * g u.1) * (R * s)⁻¹ := by rw [Real.rpow_neg_one]
        calc R * ((R * s) ^ ((n : ℝ) - 1) *
              (((1 - b_rad (R * s)) - (1 - b_rad s)) *
                ((R * s) ^ (-k) * g u.1) * ((R * s) ^ (-(n : ℝ) + k) * homogFourier f u.1)))
            = R * (((1 - b_rad (R * s)) - (1 - b_rad s)) *
                ((R * s) ^ ((n : ℝ) - 1) *
                  ((R * s) ^ (-k) * g u.1 * ((R * s) ^ (-(n : ℝ) + k) * homogFourier f u.1)))) := by
                ring
          _ = R * (((1 - b_rad (R * s)) - (1 - b_rad s)) *
                ((homogFourier f u.1 * g u.1) * (R * s)⁻¹)) := by rw [hrp_prod]
          _ = (homogFourier f u.1 * g u.1) * (((1 - b_rad (R * s)) - (1 - b_rad s)) * s⁻¹) := by
                rw [mul_inv_rev, mul_comm s⁻¹ R⁻¹]; field_simp [hR_pos.ne']
      rw [hsub, hcongr, hval_Fr, mul_one, mul_comm]
    simp_rw [hu_eval, integral_const_mul]
  -- Evaluate RHS = (log R) * ∫_S f * hat{g}
  have hRHS_eq : (∫ x : EuclideanSpace ℝ (Fin n),
      angularFourierSchwartz ψ x * (f x : ℂ)).re =
      Real.log R * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u.1 * homogFourier g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier g) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
      contDiffOn_homogFourier hα hg_smooth hg_hom
    have hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
        homogFourier g (t • x) = t ^ (-(n : ℝ) + k) * homogFourier g x :=
      fun t ht x hx ↦ homogFourier_smul_pos hk_lt hg_smooth hg_hom ht hx
    let I_one_g : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ)) • (b0 x • (g x : ℂ))
    let I_R_g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (bR x • (g x : ℂ))
    have hgC_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (g x : ℂ)) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hg_smooth
    have hψ_split : ∀ ξ : EuclideanSpace ℝ (Fin n),
        angularFourierSchwartz ψ ξ = I_R_g ξ - I_one_g ξ := fun ξ ↦ by
      rw [angularFourierSchwartz_apply]
      have hbR_supp : HasCompactSupport bR :=
        hb0_supp.comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR_pos.ne')))
      have hbR_cont : Continuous bR := hb0_cd.continuous.comp (continuous_id.const_smul R⁻¹)
      have hint_R := MeasureTheory.integrable_cutoff_smul_homog hα
        hgC_smooth.continuousOn
        (homog_complex_ofReal_comp hg_hom) hbR_supp hbR_cont
      have hint_1 := MeasureTheory.integrable_cutoff_smul_homog hα
        hgC_smooth.continuousOn
        (homog_complex_ofReal_comp hg_hom) hb0_supp hb0_cd.continuous
      have hint_R_exp : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • (bR y • (g y : ℂ))) := by
        refine hint_R.norm.mono' (((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ))).aestronglyMeasurable).smul
            hint_R.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
        rw [norm_smul, show -Complex.I * (⟪y, ξ⟫_ℝ : ℂ) = ((-⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hint_1_exp : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • (b0 y • (g y : ℂ))) := by
        refine hint_1.norm.mono' (((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ))).aestronglyMeasurable).smul
            hint_1.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
        rw [norm_smul, show -Complex.I * (⟪y, ξ⟫_ℝ : ℂ) = ((-⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      dsimp only [I_R_g, I_one_g]
      rw [← integral_sub hint_R_exp hint_1_exp]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change ψ y * Complex.exp (-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) = _
      rw [hψ_apply, real_inner_comm]
      dsimp only [Δb, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    have hI_R_scale : ∀ x : EuclideanSpace ℝ (Fin n),
        I_R_g x = (R ^ ((n : ℝ) - k)) • I_one_g (R • x) := fun x ↦ by
      let g_sc : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
        Complex.exp (-Complex.I * (⟪y, R • x⟫_ℝ : ℂ)) • (b0 y • (g y : ℂ))
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume) g_sc R⁻¹
        (hR := (inv_pos.mpr hR_pos).le)
      rw [finrank_euclideanSpace_fin] at hcomp
      have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      have hae : (fun y ↦ g_sc (R⁻¹ • y)) =ᵐ[volume] fun y ↦
          (R⁻¹ ^ (-k)) •
            (Complex.exp (-Complex.I * (⟪y, x⟫_ℝ : ℂ)) • (bR y • (g y : ℂ))) := by
        filter_upwards [h0_ae] with y hy0
        dsimp only [g_sc, bR]
        rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hR_pos.ne',
          hg_hom R⁻¹ (inv_pos.mpr hR_pos) y hy0]
        simp only [Complex.real_smul, smul_eq_mul]; push_cast; ring
      rw [integral_congr_ae hae, integral_smul] at hcomp
      have hc := congrArg (fun v : ℂ ↦ ((R⁻¹) ^ k) • v) hcomp
      rw [smul_smul, ← Real.rpow_add (inv_pos.mpr hR_pos), add_neg_cancel, Real.rpow_zero,
        one_smul, smul_smul, inv_pow, inv_inv, ← Real.rpow_natCast R n,
        Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos,
        show -k + (n : ℝ) = (n : ℝ) - k by ring] at hc
      exact hc
    have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (angularFourierSchwartz ψ x).re * f x) := by
      have hint_base := integrable_schwartz_mul_homog hk_pos hk_lt hf_smooth.continuousOn hf_hom
        (angularFourierSchwartz ψ)
      refine (Complex.reCLM.integrable_comp hint_base).congr (Eventually.of_forall fun x ↦ ?_)
      change Complex.reCLM (angularFourierSchwartz ψ x * (f x : ℂ)) =
        (angularFourierSchwartz ψ x).re * f x
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    have hre_rhs : (∫ x : EuclideanSpace ℝ (Fin n), angularFourierSchwartz ψ x * (f x : ℂ)).re =
        ∫ x : EuclideanSpace ℝ (Fin n), (angularFourierSchwartz ψ x).re * f x := by
      have hint_base := integrable_schwartz_mul_homog hk_pos hk_lt hf_smooth.continuousOn hf_hom
        (angularFourierSchwartz ψ)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_base]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change Complex.reCLM (angularFourierSchwartz ψ x * (f x : ℂ)) =
        (angularFourierSchwartz ψ x).re * f x
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [hre_rhs, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_rhs,
      finrank_euclideanSpace_fin]
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := MeasureTheory.exists_bound_norm_fourier_cutoff_homog hα
      hgC_smooth.continuousOn
      (homog_complex_ofReal_comp hg_hom) hb0_supp hb0_cd.continuous
    let M_deg : ℕ := ⌈(n : ℝ) - k⌉₊ + 1
    obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
      MeasureTheory.exists_bound_norm_fourier_cutoff_sub_homogPrincipalSymbol hα
        hgC_smooth (homog_complex_ofReal_comp hg_hom)
        hb0_supp hb0_cd hb0_one M_deg
    have hI_cd : ContDiff ℝ (⊤ : ℕ∞) I_one_g :=
      MeasureTheory.contDiff_fourier_cutoff_homog hα
        hgC_smooth (homog_complex_ofReal_comp hg_hom)
        hb0_supp hb0_cd hb0_one
    have hu_eval : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) •
          ((angularFourierSchwartz ψ (r • u.1)).re * f (r • u.1))) =
        Real.log R * (f u.1 * homogFourier g u.1) := fun u ↦ by
      have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
      let Ψ : ℝ → ℝ := fun r ↦ r ^ ((n : ℝ) - k) * (I_one_g (r • u.1)).re
      have hΨ_cont : ContinuousOn Ψ (Set.Ioi 0) :=
        ((continuous_id.rpow_const fun x ↦ Or.inr (by linarith : 0 ≤ (n : ℝ) - k)).mul
          (Complex.continuous_re.comp (hI_cd.continuous.comp
            (continuous_id.smul continuous_const)))).continuousOn
      have hΨ_0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |Ψ r| ≤ B₀ * r ^ ((n : ℝ) - k) := by
        intro r hr
        dsimp [Ψ]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        have hre_bd : |(I_one_g (r • u.1)).re| ≤ ‖I_one_g (r • u.1)‖ :=
          Complex.abs_re_le_norm _
        calc r ^ ((n : ℝ) - k) * |(I_one_g (r • u.1)).re|
            ≤ r ^ ((n : ℝ) - k) * B₀ :=
              mul_le_mul_of_nonneg_left (hre_bd.trans (hB₀ _)) (Real.rpow_pos_of_pos hr.1 _).le
          _ = B₀ * r ^ ((n : ℝ) - k) := mul_comm _ _
      let β₁ : ℝ := (M_deg : ℝ) - ((n : ℝ) - k)
      have hβ₁_pos : 0 < β₁ := by
        have := Nat.le_ceil ((n : ℝ) - k); dsimp [β₁, M_deg]; push_cast; linarith
      have hΨ_1 : ∀ r : ℝ, 1 ≤ r → |Ψ r - homogFourier g u.1| ≤ C₁ * r ^ (-β₁) := by
        intro r hr1
        have hr_pos : 0 < r := zero_lt_one.trans_le hr1
        have hnorm_ru : ‖r • u.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
        have hsym_ru : (MeasureTheory.homogPrincipalSymbol (fun z ↦ (g z : ℂ)) (r • u.1)).re =
            r ^ (-((n : ℝ) - k)) * homogFourier g u.1 := by
          rw [homogPrincipalSymbol_of_even hα hg_smooth hg_hom hg_even (r • u.1), Complex.ofReal_re,
            hG_hom r hr_pos u.1 hu_ne]
          congr 1; ring_nf
        have hsub_bd := hC₁ (r • u.1) (by simpa [hnorm_ru] using hr1)
        rw [hnorm_ru] at hsub_bd
        have hre_sub : |(I_one_g (r • u.1)).re - r ^ (-((n : ℝ) - k)) * homogFourier g u.1| ≤
            ‖I_one_g (r • u.1) -
              MeasureTheory.homogPrincipalSymbol (fun z ↦ (g z : ℂ)) (r • u.1)‖ := by
          rw [← hsym_ru, ← Complex.sub_re]
          exact Complex.abs_re_le_norm _
        have hfactor : Ψ r - homogFourier g u.1 = r ^ ((n : ℝ) - k) *
            ((I_one_g (r • u.1)).re - r ^ (-((n : ℝ) - k)) * homogFourier g u.1) := by
          dsimp [Ψ]
          rw [mul_sub, ← mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero,
            one_mul]
        rw [hfactor, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        calc r ^ ((n : ℝ) - k) *
              |(I_one_g (r • u.1)).re - r ^ (-((n : ℝ) - k)) * homogFourier g u.1|
            ≤ r ^ ((n : ℝ) - k) * (C₁ * r ^ (-(M_deg : ℝ))) :=
              mul_le_mul_of_nonneg_left (hre_sub.trans hsub_bd) (Real.rpow_pos_of_pos hr_pos _).le
          _ = C₁ * (r ^ ((n : ℝ) - k) * r ^ (-(M_deg : ℝ))) := by ring
          _ = C₁ * r ^ (-β₁) := by
              rw [← Real.rpow_add hr_pos]
              congr 2; dsimp [β₁]; ring
      obtain ⟨hint_Fr, hval_Fr⟩ := hFrullani Ψ (homogFourier g u.1) hΨ_cont
        ⟨B₀, (n : ℝ) - k, by linarith, hΨ_0⟩ ⟨C₁, β₁, hβ₁_pos, hΨ_1⟩
      have hcongr : (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) •
            ((angularFourierSchwartz ψ (r • u.1)).re * f (r • u.1))) =
          f u.1 * ∫ r in Set.Ioi (0 : ℝ), (Ψ (R * r) - Ψ r) * r⁻¹ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        have hRs : 0 < R * r := mul_pos hR_pos hr
        have hψ_ru : (angularFourierSchwartz ψ (r • u.1)).re =
            R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re - (I_one_g (r • u.1)).re := by
          rw [hψ_split, Complex.sub_re, hI_R_scale (r • u.1), smul_smul, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : 1 ≤ n := hn_pos; rw [Nat.cast_sub this, Nat.cast_one]
        rw [smul_eq_mul, hψ_ru, hf_hom r hr u.1 hu_ne, ← Real.rpow_natCast r (n - 1), hn1]
        have hrp_diff : r ^ ((n : ℝ) - 1) * (R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re -
            (I_one_g (r • u.1)).re) * r ^ (-k) = (Ψ (R * r) - Ψ r) * r⁻¹ := by
          dsimp [Ψ]
          rw [Real.mul_rpow hR_pos.le hr.le, ← Real.rpow_neg_one r]
          have h1 : r ^ ((n : ℝ) - 1) * r ^ (-k) = r ^ ((n : ℝ) - k) * r ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr,
              show (n : ℝ) - 1 + -k = (n : ℝ) - k + -1 by ring]
          calc r ^ ((n : ℝ) - 1) * (R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re -
                (I_one_g (r • u.1)).re) * r ^ (-k)
              = (r ^ ((n : ℝ) - 1) * r ^ (-k)) *
                  (R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re - (I_one_g (r • u.1)).re) := by
                  ring
            _ = (r ^ ((n : ℝ) - k) * r ^ (-1 : ℝ)) *
                  (R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re - (I_one_g (r • u.1)).re) := by
                  rw [h1]
            _ = (R ^ ((n : ℝ) - k) * r ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re -
                  r ^ ((n : ℝ) - k) * (I_one_g (r • u.1)).re) * r ^ (-1 : ℝ) := by ring
        calc r ^ ((n : ℝ) - 1) *
              ((R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re - (I_one_g (r • u.1)).re) *
                (r ^ (-k) * f u.1))
            = f u.1 * (r ^ ((n : ℝ) - 1) *
                (R ^ ((n : ℝ) - k) * (I_one_g ((R * r) • u.1)).re - (I_one_g (r • u.1)).re) *
                r ^ (-k)) := by ring
          _ = f u.1 * ((Ψ (R * r) - Ψ r) * r⁻¹) := by rw [hrp_diff]
      rw [hcongr, hval_Fr]; ring
    simp_rw [hu_eval, integral_const_mul]
  rw [hLHS_eq, hRHS_eq] at hdual_C
  exact mul_left_cancel₀ hlogR_pos.ne' hdual_C.symm

/-- **Dual-degree spherical Parseval identity** (repaired scaling of `\eqref{Parseval}` for dual
homogeneity degrees $-k$ and $-n + k$, $0 < k < n$):
$$\int_{\mathbb{S}^{n-1}} \widehat{f}(\xi)\,\widehat{g}(\xi)\,d\xi =
  (2\pi)^n \int_{\mathbb{S}^{n-1}} f(\xi)\,g(\xi)\,d\xi.$$ -/
theorem spherical_parseval_dual_deg {n : ℕ} {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (hf_even : ∀ x, f (-x) = f x)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-(n : ℝ) + k) * g x)
    (hg_even : ∀ x, g (-x) = g x) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier f u.1 * homogFourier g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      (2 * Real.pi) ^ n *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u.1 * g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hα : -(n : ℝ) < -k := by linarith
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier f) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier hα hf_smooth hf_hom
  have hF_hom : ∀ t : ℝ, 0 < t → ∀ ξ ≠ (0 : EuclideanSpace ℝ (Fin n)),
      homogFourier f (t • ξ) = t ^ (-((n : ℝ) - k)) * homogFourier f ξ := fun t ht ξ hξ ↦ by
    simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using
      homogFourier_smul_pos hk_lt hf_smooth hf_hom ht hξ
  have hF_even : ∀ ξ, homogFourier f (-ξ) = homogFourier f ξ :=
    homogFourier_neg_arg_of_even hα hf_smooth hf_hom hf_even
  have hP := spherical_parseval_same_deg (n := n) (k := (n : ℝ) - k)
    (by linarith) (by linarith) hF_smooth hF_hom hF_even hg_smooth
    (fun t ht x hx ↦ by simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using hg_hom t ht x hx)
    hg_even
  have hcongr : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier (homogFourier f) u.1 * g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      (2 * Real.pi) ^ n *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u.1 * g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    dsimp only
    rw [homogFourier_homogFourier_of_even hk_pos hk_lt hf_smooth hf_hom hf_even hu_ne]
    ring
  rw [← hcongr, ← hP]

/-- **Source note counterexample (`arXiv:2404.15188`, Section 2, eq. `\eqref{Parseval}`)**:
In dimension $n = 5$ with $k = 1$, $f(x) = \|x\|^{-1}$ (degree $-1$) and $g(x) = \|x\|^{-4}$
(degree $-5 + 1 = -4$) satisfy every hypothesis of `\eqref{Parseval}`, yet
$\int_{S^4} \widehat{f}(\xi) g(\xi)\,d\xi = 16 \pi^2 |S^4| \neq 2 \pi^3 |S^4| =
\int_{S^4} f(\xi) \widehat{g}(\xi)\,d\xi$. -/
theorem spherical_parseval_literal_counterexample_fin_five :
    let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ ‖x‖⁻¹
    let g : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ ‖x‖ ^ (-4 : ℝ)
    ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin 5))}ᶜ ∧
    (∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-1 : ℝ) * f x) ∧
    (∀ x, f (-x) = f x) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin 5))}ᶜ ∧
    (∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-(5 : ℝ) + 1) * g x) ∧
    (∀ x, g (-x) = g x) ∧
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
        homogFourier f u.1 * g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere) ≠
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
        f u.1 * homogFourier g u.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere := by
  intro f g
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin 5))}ᶜ :=
    (contDiffOn_norm_rpow (-1 : ℝ)).congr fun x _ ↦ by simp [f, Real.rpow_neg_one]
  have hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin 5)),
      f (t • x) = t ^ (-1 : ℝ) * f x := fun t ht x _ ↦ by
    dsimp [f]; rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, Real.rpow_neg_one]
  have hf_even : ∀ x, f (-x) = f x := fun x ↦ by dsimp [f]; rw [norm_neg]
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin 5))}ᶜ :=
    contDiffOn_norm_rpow (-4 : ℝ)
  have hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin 5)),
      g (t • x) = t ^ (-(5 : ℝ) + 1) * g x := fun t ht x hx ↦ by
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_pos_iff.mpr hx).le,
      show (-(5 : ℝ) + 1) = -4 by norm_num]
  have hg_even : ∀ x, g (-x) = g x := fun x ↦ by dsimp [g]; rw [norm_neg]
  refine ⟨hf_cd, hf_hom, hf_even, hg_cd, hg_hom, hg_even, ?_⟩
  have hΓ2 : Real.Gamma (2 : ℝ) = 1 := by
    have h := Real.Gamma_nat_eq_factorial 1
    rw [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one, Nat.cast_one] at h
    exact h
  have hL_pt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      homogFourier f u.1 * g u.1 = 16 * Real.pi ^ 2 := fun u ↦ by
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    have hnorm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
    dsimp [f, g]
    rw [homogFourier_inv_norm (n := 5) (by norm_num) hu_ne, paperConstC_def, hnorm]
    norm_num [hΓ2]
  have hR_pt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      f u.1 * homogFourier g u.1 = 2 * Real.pi ^ 3 := fun u ↦ by
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    have hnorm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
    dsimp [f, g]
    rw [homogFourier_norm_rpow (n := 5) (by norm_num : -(5 : ℝ) < -4) hu_ne,
      MeasureTheory.homogFourierConst_def, hnorm]
    have hΓhalf : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    have hsqrt : Real.pi ^ ((5 : ℝ) / 2) * Real.sqrt Real.pi = Real.pi ^ (3 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos,
        show (5 : ℝ) / 2 + 1 / 2 = (3 : ℝ) by norm_num]
      norm_cast
    rw [Real.one_rpow, inv_one, one_mul,
      show (((5 : ℕ) : ℝ) + -4) / 2 = 1 / 2 by norm_num,
      show -(-4 : ℝ) / 2 = 2 by norm_num, hΓhalf, hΓ2,
      show ((5 : ℕ) : ℝ) + -4 = 1 by norm_num, Real.rpow_one]
    calc 2 * Real.pi ^ ((5 : ℝ) / 2) * √Real.pi / 1 * 1
        = 2 * (Real.pi ^ ((5 : ℝ) / 2) * √Real.pi) := by ring
      _ = 2 * Real.pi ^ (3 : ℕ) := by rw [hsqrt]
  simp_rw [hL_pt, hR_pt, integral_const, smul_eq_mul]
  have hS_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real Set.univ :=
    Convex.toSphere_volume_real_univ_pos (k := 5) (by norm_num)
  intro heq
  have hpi : 16 * Real.pi ^ 2 = 2 * Real.pi ^ 3 := by
    have hc := mul_right_cancel₀ hS_pos.ne' (by simpa [mul_comm] using heq)
    linarith
  have hpi_eq : Real.pi = 8 := by
    have hp : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
    have h0 : Real.pi ^ 2 * (8 - Real.pi) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 hp
    · linarith
  have h4 : Real.pi < 4 := Real.pi_lt_four
  linarith

end Papers.arxiv_2404_15188

end
