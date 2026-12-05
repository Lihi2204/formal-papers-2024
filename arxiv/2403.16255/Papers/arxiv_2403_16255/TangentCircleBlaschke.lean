module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Papers.arxiv_2403_16255.CircleConfigurations
public import Papers.arxiv_2403_16255.DisjointCircles
public import Papers.arxiv_2403_16255.MobiusAutomorphisms

import PaperLib.Analysis.Complex.DiskSpace.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hardy Lifting, Circle Reflection, and Tangent-Circle Blaschke Rigidity

Technical machinery supporting Cases (1)–(4) of Theorem 2.16 (`\label{thm:fivecases}`,
`phase_mar27.tex`, lines 616–649) of Isabelle Chalendar and Jonathan R. Partington, *Phase
retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`), proved under standard Lean axioms.

## Main declarations

- `exists_diskHardyOne_of_continuousOn_closedBall`: lifting a function holomorphic on
  `Metric.ball (0 : ℂ) 1` and continuous on `Metric.closedBall (0 : ℂ) 1` to
  `Complex.DiskHardySpace 1` with boundary trace agreeing a.e. on `unitCircleMeasure`.
- `exists_sphere_inv_conj`: circle inversion-reflection `ζ ↦ r / conj ζ` for a positive-radius
  `EuclideanGeometry.Sphere ℂ` exterior to `Metric.closedBall (0 : ℂ) r`.
- `eq_circle_mul_blaschkeProduct_of_eqOn_norm_tangent_sphere`: unimodular rigidity of finite
  Blaschke products sharing moduli on an internally tangent circle
  `Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ`.
- `eq_circle_mul_of_analyticOnNhd_closedBall_eqOn_norm_sphere_and_tangent`: analytic closed-disc
  boundary formulation of Corollary 2.14 (`\label{cor:fin}`).
- `eq_const_mul_of_blaschke_param_on_reflected_circle`: inverse-point Blaschke parametrization
  rigidity across a reflected circle `C₂''`.
- Shared pull-back and boundary-accumulation helpers (`sphere_infinite`,
  `eqOn_ball_of_eqOn_open`, `eq_const_mul_of_psiOmegaAlpha_one_pullback`,
  `analyticOnNhd_affine_closedBall`, `eq_const_mul_of_affine_pullback`,
  `circle_nhdsWithin_diff_singleton_neBot`, `blaschkeProduct_circle_mul`).

## Source correspondence

- `phase_mar27.tex`, Subsection 2.4, Theorem 2.16
  (`\label{thm:fivecases}`, lines 616–649): internal Blaschke/reflection reductions for Cases
  (1)–(4).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Polynomial Real

namespace Papers.arxiv_2403_16255

section HardyAndReflectionHelpers

theorem exists_diskHardyOne_of_continuousOn_closedBall {h : ℂ → ℂ}
    (hcont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1))
    (hdiff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) :
    ∃ H : Complex.DiskHardySpace 1,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, H z = h z) ∧
      ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ H : AddCircle (1 : ℝ) → ℂ) θ =
          h (PolydiscHardyCore.circleChar θ) := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  let M' : ℝ := max M 0
  have hmul_cl : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := fun hr0 hr1 θ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1
  have hmul_ball : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun hr0 hr1 θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1
  have hrad_bd : Complex.DiskHardySpace.SatisfiesHardyBound 1 h := by
    refine ⟨M', fun r hr ↦ ?_⟩; rw [Complex.DiskHardySpace.radialMean_def]
    have hc : Continuous fun θ : AddCircle (1 : ℝ) ↦
        ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 : ℝ) :=
      ((hcont.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (hmul_cl hr.1 hr.2.le)).norm).rpow_const fun _ ↦ Or.inr zero_le_one
    calc ∫ θ, ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 : ℝ)
          ∂PolydiscHardyCore.unitCircleMeasure
        ≤ ∫ _ : AddCircle (1 : ℝ), M' ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const M') fun θ ↦ by
              rw [Real.rpow_one]; exact (hM _ (hmul_cl hr.1 hr.2.le θ)).trans (le_max_left M 0)
      _ = M' := by simp [MeasureTheory.probReal_univ]
  let H : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.mkOfDifferentiableOn h hdiff hrad_bd
  refine ⟨H, fun z hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hdiff hrad_bd hz,
    ?_⟩
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_pos : ∀ n : ℕ, 0 < rseq n := fun n ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rseq]; linarith
  have hrseq_lt1 : ∀ n : ℕ, rseq n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hrseq_tend : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hrseq_lt1⟩
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [rseq] using tendsto_const_nhds.sub hinv
  have ht1 : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun (n : ℕ) (θ : AddCircle (1 : ℝ)) ↦ h ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop ((Complex.DiskHardySpace.boundaryLp 1 H : AddCircle (1 : ℝ) → ℂ)) := by
    have hlp_seq : Tendsto (fun n : ℕ ↦
        Complex.DiskHardySpace.radialSliceLp 1 (rseq n) (hrseq_pos n).le (hrseq_lt1 n) H)
        atTop (𝓝 (Complex.DiskHardySpace.boundaryLp 1 H)) :=
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 H).comp hrseq_tend).congr
        fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [dite_eq_left ⟨(hrseq_pos n).le, hrseq_lt1 n⟩]
    have hm := tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr zero_lt_one).ne' (by
      have hnorm := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_iff_norm_sub_tendsto_zero.mp hlp_seq)
      simp only [ENNReal.ofReal_zero] at hnorm; refine hnorm.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _))
    refine hm.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    filter_upwards [Complex.DiskHardySpace.radialSliceLp_ae_eq
      (rseq n) (hrseq_pos n).le (hrseq_lt1 n) H] with θ hθ
    rw [hθ]; exact Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hdiff hrad_bd
      (hmul_ball (hrseq_pos n).le (hrseq_lt1 n) θ)
  have ht2 : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun (n : ℕ) (θ : AddCircle (1 : ℝ)) ↦ h ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (fun θ ↦ h (PolydiscHardyCore.circleChar θ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hcont.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (hmul_cl (hrseq_pos n).le (hrseq_lt1 n).le)).aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ (hcont _ (by rw [mem_closedBall_zero_iff,
        PolydiscHardyCore.norm_circleChar])).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨by
          simpa [Function.comp_def] using ((by fun_prop : Continuous fun t : ℝ ↦
            (t : ℂ) * PolydiscHardyCore.circleChar θ).tendsto 1).comp
            (tendsto_nhdsWithin_iff.mp hrseq_tend).1,
          Eventually.of_forall fun n ↦ hmul_cl (hrseq_pos n).le (hrseq_lt1 n).le θ⟩))
  exact tendstoInMeasure_ae_unique ht1 ht2

theorem exists_sphere_inv_conj (C : EuclideanGeometry.Sphere ℂ) (hC : 0 < C.radius) {r : ℝ}
    (hr : 0 < r) (hC_out : r + C.radius ≤ ‖C.center‖) :
    ∃ C' : EuclideanGeometry.Sphere ℂ,
      0 < C'.radius ∧
      C'.center ≠ 0 ∧
      C'.radius + ‖C'.center‖ = r / (‖C.center‖ - C.radius) ∧
      (∀ w ∈ (C : Set ℂ), w ≠ 0 ∧ (r : ℂ) / starRingEnd ℂ w ∈ (C' : Set ℂ)) ∧
      (∀ ζ ∈ (C' : Set ℂ), ζ ≠ 0 ∧ (r : ℂ) / starRingEnd ℂ ζ ∈ (C : Set ℂ)) := by
  let c := C.center; let R := C.radius
  have hc_gt_R : R < ‖c‖ := by linarith
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (lt_trans hC hc_gt_R).ne'
  let D : ℝ := ‖c‖ ^ 2 - R ^ 2
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  let c' : ℂ := ((r : ℂ) * c) / (D : ℂ); let R' : ℝ := r * R / D
  have hR'_pos : 0 < R' := div_pos (mul_pos hr hC) hD_pos
  let C' : EuclideanGeometry.Sphere ℂ := ⟨c', R'⟩
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc'_norm : ‖C'.center‖ = r * ‖c‖ / D := by
    dsimp [C', c']
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_of_nonneg hD_pos.le]
  have hsum : C'.radius + ‖C'.center‖ = r / (‖C.center‖ - C.radius) := by
    change r * R / D + ‖C'.center‖ = r / (‖c‖ - R); rw [hc'_norm]; dsimp [D]
    have h2 : ‖c‖ + R ≠ 0 := by positivity
    calc r * R / (‖c‖ ^ 2 - R ^ 2) + r * ‖c‖ / (‖c‖ ^ 2 - R ^ 2)
        = (r * (‖c‖ + R)) / ((‖c‖ - R) * (‖c‖ + R)) := by ring
      _ = r / (‖c‖ - R) := mul_div_mul_right r (‖c‖ - R) h2
  have halg : ∀ ζ : ℂ, ζ ≠ 0 →
      Complex.normSq ((r : ℂ) / starRingEnd ℂ ζ - c) - R ^ 2 =
        (D / Complex.normSq ζ) * (Complex.normSq (ζ - c') - R' ^ 2) := by
    intro ζ hζ; have hcz : starRingEnd ℂ ζ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hζ
    have hns_pos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
    have hsub : (r : ℂ) / starRingEnd ℂ ζ - c =
        ((r : ℂ) - c * starRingEnd ℂ ζ) / starRingEnd ℂ ζ := by field_simp [hcz]
    rw [hsub, map_div₀, Complex.normSq_conj, div_sub' hns_pos.ne', div_mul_eq_mul_div]; congr 1
    have hid1 : Complex.normSq ((r : ℂ) - c * starRingEnd ℂ ζ) - R ^ 2 * Complex.normSq ζ =
        D * Complex.normSq ζ - 2 * r * (starRingEnd ℂ c * ζ).re + r ^ 2 := by
      dsimp [D]; rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hid2 : D * (Complex.normSq (ζ - c') - R' ^ 2) =
        D * Complex.normSq ζ - 2 * r * (starRingEnd ℂ c * ζ).re + r ^ 2 := by
      have hsub_eq : D * (Complex.normSq (ζ - c') - R' ^ 2) =
          D * Complex.normSq ζ - 2 * r * (starRingEnd ℂ c * ζ).re +
            r ^ 2 * (‖c‖ ^ 2 - R ^ 2) / D := by
        dsimp [c', R']; rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.div_ofReal_re, Complex.div_ofReal_im]; field_simp [hD_pos.ne']; ring
      rw [hsub_eq]; change _ + r ^ 2 * D / D = _; rw [mul_div_cancel_right₀ _ hD_pos.ne']
    have hcomm : R ^ 2 * Complex.normSq ζ = Complex.normSq ζ * R ^ 2 := mul_comm _ _
    linarith [hid1, hid2, hcomm]
  have hiff : ∀ ζ : ℂ, ζ ≠ 0 → ((r : ℂ) / starRingEnd ℂ ζ ∈ (C : Set ℂ) ↔ ζ ∈ (C' : Set ℂ)) := by
    intro ζ hζ
    change (r : ℂ) / starRingEnd ℂ ζ ∈ Metric.sphere C.center C.radius ↔
      ζ ∈ Metric.sphere C'.center C'.radius
    rw [mem_sphere_iff_norm, mem_sphere_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) hC.le, ← sq_eq_sq₀ (norm_nonneg _) hR'_pos.le,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← sub_eq_zero (b := R ^ 2), ← sub_eq_zero (b := R' ^ 2), halg ζ hζ, mul_eq_zero,
      or_iff_right (div_ne_zero hD_pos.ne' (Complex.normSq_pos.mpr hζ).ne')]
  have hinv_invol : ∀ z : ℂ, z ≠ 0 → (r : ℂ) / starRingEnd ℂ ((r : ℂ) / starRingEnd ℂ z) = z := by
    intro z hz; rw [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]; field_simp [hr_ne, hz]
  refine ⟨C', hR'_pos,
    div_ne_zero (mul_ne_zero hr_ne hc_ne) (Complex.ofReal_ne_zero.mpr hD_pos.ne'),
    hsum, fun w hw ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_eq_norm,
        h0, zero_sub, norm_neg] at hw
      linarith
    exact ⟨hw_ne, (hiff _ (div_ne_zero hr_ne ((map_ne_zero (starRingEnd ℂ)).mpr hw_ne))).mp
      (by rwa [hinv_invol w hw_ne])⟩
  · have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
      rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_eq_norm,
        h0, zero_sub, norm_neg] at hζ
      have hrad_lt : C'.radius < ‖C'.center‖ := by
        rw [hc'_norm]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc_gt_R hr) hD_pos
      linarith
    exact ⟨hζ_ne, (hiff ζ hζ_ne).mpr hζ⟩

end HardyAndReflectionHelpers

section BlaschkeAndAnalyticHelpers

private lemma eq_of_exp_ofReal_mul_I_eq {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : θ₁ < 2 * Real.pi)
    (h3 : 0 ≤ θ₂) (h4 : θ₂ < 2 * Real.pi)
    (hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    θ₁ = θ₂ := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re,
    Complex.intCast_im] at him
  norm_num at him
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      nlinarith [Real.pi_pos]
  subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at him; exact him

theorem sphere_infinite (C : EuclideanGeometry.Sphere ℂ) (hC : 0 < C.radius) :
    (C : Set ℂ).Infinite := by
  refine ((Set.Ioo_infinite (zero_lt_one (α := ℝ))).image
    (f := fun θ : ℝ ↦ C.center + (C.radius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ?_).mono ?_
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have h1 : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne') (add_left_cancel heq)
    exact eq_of_exp_ofReal_mul_I_eq hθ₁.1.le (by linarith [Real.two_le_pi, hθ₁.2])
      hθ₂.1.le (by linarith [Real.two_le_pi, hθ₂.2]) h1
  · rintro _ ⟨θ, -, rfl⟩
    change C.center + (C.radius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
      Metric.sphere C.center C.radius
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hC.le, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem eqOn_ball_of_eqOn_open {f g : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball (0 : ℂ) 1)
    (hU_ne : U.Nonempty) (heq : ∀ z ∈ U, f z = c * g z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  obtain ⟨z₀, hz₀⟩ := hU_ne
  refine hf.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz ↦ analyticAt_const.mul (hg z hz))
    (convex_ball (0 : ℂ) 1).isPreconnected (hU_sub hz₀) ?_
  filter_upwards [hU_open.mem_nhds hz₀] with z hz using heq z hz

theorem eq_const_mul_of_psiOmegaAlpha_one_pullback {f g : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      f (psiOmegaAlpha 1 α w) = c * g (psiOmegaAlpha 1 α w)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  have hψ_cont : ContinuousOn (psiOmegaAlpha 1 α) (Metric.ball (0 : ℂ) 1) :=
    ((analyticOnNhd_psiOmegaAlpha_closedBall 1 hα).mono
      Metric.ball_subset_closedBall).continuousOn
  refine eqOn_ball_of_eqOn_open hf hg
    (U := Metric.ball (0 : ℂ) 1 ∩ psiOmegaAlpha 1 α ⁻¹' Metric.ball (0 : ℂ) r₁)
    (hψ_cont.isOpen_inter_preimage isOpen_ball isOpen_ball)
    Set.inter_subset_left ⟨α, hα, ?_⟩ fun z hz ↦ ?_
  · rw [Set.mem_preimage, psiOmegaAlpha_apply, sub_self, zero_div, mul_zero]
    exact Metric.mem_ball_self hr₁
  · have h1 := heq (psiOmegaAlpha 1 α z) hz.2
    rwa [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall hz.1)] at h1

theorem analyticOnNhd_affine_closedBall {C : EuclideanGeometry.Sphere ℂ}
    (hC : SphereContainedInUnitDisc C)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun w ↦ f (C.center + (C.radius : ℂ) * w)) (Metric.closedBall (0 : ℂ) 1) := by
  have hmaps : Set.MapsTo (fun w ↦ C.center + (C.radius : ℂ) * w)
      (Metric.closedBall (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le C.center ((C.radius : ℂ) * w)
    rw [norm_mul, Complex.norm_of_nonneg hC.1.le] at htri
    have hmul : C.radius * ‖w‖ ≤ C.radius :=
      mul_le_of_le_one_right hC.1.le (mem_closedBall_zero_iff.mp hw)
    linarith [hC.2]
  have hcont : Continuous fun w : ℂ ↦ C.center + (C.radius : ℂ) * w :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hdiff_pre : DifferentiableOn ℂ (fun w ↦ f (C.center + (C.radius : ℂ) * w))
      ((fun w ↦ C.center + (C.radius : ℂ) * w) ⁻¹' Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ ((hf.differentiableAt (isOpen_ball.mem_nhds hw)).comp w
      ((differentiableAt_const _).add
        ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt
  exact (hdiff_pre.analyticOnNhd (isOpen_ball.preimage hcont)).mono hmaps

theorem eq_const_mul_of_affine_pullback {f g : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    {C : EuclideanGeometry.Sphere ℂ} (hC : SphereContainedInUnitDisc C)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      f (C.center + (C.radius : ℂ) * w) = c * g (C.center + (C.radius : ℂ) * w)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  have hopen : IsOpen (Metric.ball C.center C.radius) := isOpen_ball
  have hne : (Metric.ball C.center C.radius).Nonempty :=
    ⟨C.center, Metric.mem_ball_self hC.1⟩
  refine eqOn_ball_of_eqOn_open hf hg hopen (ball_subset_ball_zero_one hC) hne fun z hz ↦ ?_
  have hw : (z - C.center) / (C.radius : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hC.1.le,
      div_lt_one hC.1]
    exact mem_ball_iff_norm.mp hz
  have h1 := heq _ hw
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC.1.ne'), add_sub_cancel] at h1

theorem circle_nhdsWithin_diff_singleton_neBot {c : ℂ} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z ∈ Metric.sphere c r) :
    (𝓝[Metric.sphere c r \ {z}] z).NeBot := by
  rw [Filter.neBot_iff, ne_eq, nhdsWithin, Filter.inf_principal_eq_bot, _root_.mem_nhds_iff]
  rintro ⟨U, hdisj, hU_open, hzU⟩
  have hU : U ∈ 𝓝 z := hU_open.mem_nhds hzU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  let θ : ℝ := min (δ / (2 * r)) 1
  have hθ_pos : 0 < θ := lt_min (by positivity) zero_lt_one
  have hθ_lt : θ < 2 * Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  let w : ℂ := c + (z - c) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_sph : w ∈ Metric.sphere c r := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul,
      mem_sphere_iff_norm.mp hz, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_ne : w ≠ z := by
    intro hwz
    have h1 : (z - c) * Complex.exp ((θ : ℂ) * Complex.I) = (z - c) * 1 := by linear_combination hwz
    have hzc : z - c ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_iff_norm.mp hz]; exact hr.ne')
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using mul_left_cancel₀ hzc h1
    have h0 := eq_of_exp_ofReal_mul_I_eq hθ_pos.le hθ_lt le_rfl (by positivity) hexp
    linarith
  have hw_dist : dist w z < δ := by
    rw [dist_eq_norm, show w - z = (z - c) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) by
      dsimp [w]; ring, norm_mul, mem_sphere_iff_norm.mp hz]
    have hlip := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rw [mul_comm Complex.I (θ : ℂ), Real.norm_of_nonneg hθ_pos.le] at hlip
    calc r * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ r * θ :=
          mul_le_mul_of_nonneg_left hlip hr.le
      _ ≤ r * (δ / (2 * r)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
      _ = δ / 2 := by field_simp [hr.ne']
      _ < δ := half_lt_self hδ_pos
  exact hdisj (hδ_sub (mem_ball.mpr hw_dist)) ⟨hw_sph, hw_ne⟩

theorem blaschkeProduct_circle_mul (u : Circle) (A : Multiset ℂ) (v : Circle) (z : ℂ) :
    Complex.blaschkeProduct u A ((v : ℂ) * z) =
      Complex.blaschkeProduct (u * v ^ A.card) (A.map fun a ↦ (v⁻¹ : ℂ) * a) z := by
  have haux : ∀ (w : Circle) (s : Multiset ℂ),
      (w : ℂ) * (s.map fun a ↦ a.blaschkeFactor ((v : ℂ) * z)).prod =
        (w : ℂ) * (v : ℂ) ^ s.card *
          ((s.map fun a ↦ (v⁻¹ : ℂ) * a).map fun a ↦ a.blaschkeFactor z).prod := by
    intro w s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      have hassoc : (w : ℂ) * (a.blaschkeFactor ((v : ℂ) * z) *
          (Multiset.map (fun a ↦ a.blaschkeFactor ((v : ℂ) * z)) s).prod) =
          a.blaschkeFactor ((v : ℂ) * z) *
            ((w : ℂ) * (Multiset.map (fun a ↦ a.blaschkeFactor ((v : ℂ) * z)) s).prod) := by ring
      rw [hassoc, ih, pow_succ]
      have hfac1 : a.blaschkeFactor ((v : ℂ) * z) =
          (v : ℂ) * (((v⁻¹ : ℂ) * a).blaschkeFactor z) := by
        simp only [Complex.blaschkeFactor_def, map_mul]
        have hmul2 : starRingEnd ℂ (v : ℂ) * (v : ℂ) = 1 := by
          rw [Complex.conj_mul', Circle.norm_coe]; norm_num
        have hconj_inv : starRingEnd ℂ ((v : ℂ)⁻¹) = (v : ℂ) := by
          rw [map_inv₀ (starRingEnd ℂ) (v : ℂ), inv_eq_of_mul_eq_one_right hmul2]
        have hden_eq : 1 - starRingEnd ℂ a * ((v : ℂ) * z) =
            1 - (starRingEnd ℂ ((v : ℂ)⁻¹) * starRingEnd ℂ a) * z := by
          rw [hconj_inv]; ring
        rw [hden_eq, mul_div_assoc']; congr 1
        field_simp [Circle.coe_ne_zero v]
      rw [hfac1]; ring
  simp only [Complex.blaschkeProduct_def, Circle.coe_mul, Circle.coe_pow]
  exact haux u A

end BlaschkeAndAnalyticHelpers

section TangentBlaschkeRigidity

theorem eq_circle_mul_blaschkeProduct_of_eqOn_norm_tangent_sphere (u₁ u₂ : Circle)
    {A₁ A₂ : Multiset ℂ}
    (hA₁ : Complex.IsUnitDiscBlaschkeZeros A₁) (hA₂ : Complex.IsUnitDiscBlaschkeZeros A₂)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : ∀ z ∈ Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ,
      ‖Complex.blaschkeProduct u₁ A₁ z‖ = ‖Complex.blaschkeProduct u₂ A₂ z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.blaschkeProduct u₁ A₁ z = (c : ℂ) * Complex.blaschkeProduct u₂ A₂ z := by
  classical
  let k : ℝ := (1 - ρ) / ρ
  have hk_pos : 0 < k := div_pos (sub_pos.mpr hρ.2) hρ.1
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  let w : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * Complex.I
  let ζ : ℝ → ℂ := fun t ↦ ((k : ℂ) * w t - 1) / ((k : ℂ) * w t + 1)
  have hden_w : ∀ t : ℝ, (k : ℂ) * w t + 1 ≠ 0 := fun t h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [w, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    linarith
  have hζ_sph : ∀ t : ℝ, ζ t ∈ Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ := fun t ↦ by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hρ.1.le, ← Complex.normSq_eq_norm_sq]
    have hsub : ζ t - ((1 - ρ : ℝ) : ℂ) =
        (((k : ℂ) * w t - 1) - ((1 - ρ : ℝ) : ℂ) * ((k : ℂ) * w t + 1)) / ((k : ℂ) * w t + 1) := by
      dsimp [ζ]; rw [div_sub' (hden_w t)]; ring
    rw [hsub, map_div₀, div_eq_iff (Complex.normSq_pos.mpr (hden_w t)).ne']
    dsimp [k, w]; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    field_simp [hρ.1.ne']; ring
  let p : ℂ → ℂ := fun a ↦ (1 + a) / ((k : ℂ) * (1 - a))
  have h1a_ne : ∀ {a : ℂ}, ‖a‖ < 1 → 1 - a ≠ 0 := fun ha h0 ↦ by
    have h1 := sub_eq_zero.mp h0; subst h1; simp at ha
  have hfac_norm : ∀ {a : ℂ}, ‖a‖ < 1 → ∀ t : ℝ,
      ‖Complex.blaschkeFactor a (ζ t)‖ = ‖w t - p a‖ / ‖w t - (2 + p a)‖ := by
    intro a ha t; have h1a := h1a_ne ha
    have h1ca : 1 - starRingEnd ℂ a ≠ 0 := fun h0 ↦
      h1a (by simpa using congrArg (starRingEnd ℂ) h0)
    have hrew : Complex.blaschkeFactor a (ζ t) =
        ((k : ℂ) * (1 - a) * (w t - p a)) /
          ((k : ℂ) * (1 - starRingEnd ℂ a) * (w t + starRingEnd ℂ (p a))) := by
      rw [Complex.blaschkeFactor_def]; dsimp [ζ, p]
      have hnum : ((k : ℂ) * w t - 1) / ((k : ℂ) * w t + 1) - a =
          (((k : ℂ) * w t - 1) - a * ((k : ℂ) * w t + 1)) / ((k : ℂ) * w t + 1) := by
        rw [div_sub' (hden_w t)]; ring
      have hden : 1 - starRingEnd ℂ a * (((k : ℂ) * w t - 1) / ((k : ℂ) * w t + 1)) =
          (((k : ℂ) * w t + 1) - starRingEnd ℂ a * ((k : ℂ) * w t - 1)) / ((k : ℂ) * w t + 1) := by
        rw [← mul_div_assoc, one_sub_div (hden_w t)]
      rw [hnum, hden, div_div_div_cancel_right₀ (hden_w t),
        mul_sub ((k : ℂ) * (1 - a)), mul_div_cancel₀ _ (mul_ne_zero hk_ne h1a),
        map_div₀, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal,
        mul_add ((k : ℂ) * (1 - starRingEnd ℂ a)), mul_div_cancel₀ _ (mul_ne_zero hk_ne h1ca)]
      congr 1 <;> ring
    have hcn : ‖(k : ℂ) * (1 - starRingEnd ℂ a)‖ = ‖(k : ℂ) * (1 - a)‖ := by
      rw [norm_mul, norm_mul, show 1 - starRingEnd ℂ a = starRingEnd ℂ (1 - a) by simp,
        Complex.norm_conj]
    have hdn : ‖w t + starRingEnd ℂ (p a)‖ = ‖w t - (2 + p a)‖ := by
      rw [← Complex.norm_conj (w t + starRingEnd ℂ (p a)), ← norm_neg]
      congr 1; apply Complex.ext <;> simp [w] <;> ring
    rw [hrew, norm_div, norm_mul ((k : ℂ) * (1 - a)),
      norm_mul ((k : ℂ) * (1 - starRingEnd ℂ a)), hcn, hdn,
      mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (mul_ne_zero hk_ne h1a))]
  have hp_re_pos : ∀ {a : ℂ}, ‖a‖ < 1 → 0 < (p a).re := fun {a} ha ↦ by
    have hns1a : 0 < Complex.normSq (1 - a) := Complex.normSq_pos.mpr (h1a_ne ha)
    have hre : (p a).re = (1 - Complex.normSq a) / (k * Complex.normSq (1 - a)) := by
      have hp_eq : p a = ((1 + a) / (1 - a)) / (k : ℂ) := by
        dsimp [p]; field_simp [hk_ne, h1a_ne ha]
      have hdiv : ((1 + a) / (1 - a)).re = (1 - Complex.normSq a) / Complex.normSq (1 - a) := by
        rw [Complex.div_re]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        ring
      rw [hp_eq, Complex.div_ofReal_re, hdiv, div_div, mul_comm (Complex.normSq (1 - a)) k]
    have ha2 : Complex.normSq a < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    rw [hre]; exact div_pos (sub_pos.mpr ha2) (mul_pos hk_pos hns1a)
  have hp_inj : ∀ {a b : ℂ}, ‖a‖ < 1 → ‖b‖ < 1 → p a = p b → a = b := fun {a b} ha hb heq ↦ by
    dsimp [p] at heq
    rw [div_eq_div_iff (mul_ne_zero hk_ne (h1a_ne ha)) (mul_ne_zero hk_ne (h1a_ne hb))] at heq
    have h2 : (2 : ℂ) * (k : ℂ) * (a - b) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hk_ne))
  let rootPair : ℂ → Multiset ℂ := fun r ↦
    {r.im + (1 - r.re) * Complex.I, r.im - (1 - r.re) * Complex.I}
  let quadPoly : ℂ → ℂ[X] := fun r ↦
    ((rootPair r).map fun z ↦ Polynomial.X - Polynomial.C z).prod
  have hquad_eval : ∀ (r : ℂ) (t : ℝ),
      (quadPoly r).eval (t : ℂ) = ((‖w t - r‖ ^ 2 : ℝ) : ℂ) := fun r t ↦ by
    apply Complex.ext <;>
      simp [quadPoly, rootPair, w, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring
  have hprod_roots : ∀ M : Multiset ℂ, ((M.map quadPoly).prod).roots = M.bind rootPair := fun M ↦ by
    have heq : (M.map quadPoly).prod =
        ((M.bind rootPair).map fun z ↦ Polynomial.X - Polynomial.C z).prod := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [quadPoly, Multiset.cons_bind, ih]
    rw [heq, Polynomial.roots_multiset_prod_X_sub_C]
  have hζ_inj : Function.Injective ζ := fun t₁ t₂ heq ↦ by
    dsimp [ζ] at heq; rw [div_eq_div_iff (hden_w t₁) (hden_w t₂)] at heq
    have h2 : (2 : ℂ) * (k : ℂ) * (w t₁ - w t₂) = 0 := by linear_combination heq
    have hw12 : w t₁ = w t₂ := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero two_ne_zero hk_ne))
    have him := congrArg Complex.im hw12
    simp only [w, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
    exact him
  have hind : ∀ (n : ℕ) (M₁ M₂ : Multiset ℂ), M₁.card + M₂.card = n →
      Complex.IsUnitDiscBlaschkeZeros M₁ → Complex.IsUnitDiscBlaschkeZeros M₂ →
      (∀ t : ℝ, ‖Complex.blaschkeProduct u₁ M₁ (ζ t)‖ =
        ‖Complex.blaschkeProduct u₂ M₂ (ζ t)‖) →
      ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.blaschkeProduct u₁ M₁ z = (c : ℂ) * Complex.blaschkeProduct u₂ M₂ z := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro M₁ M₂ hcard hM₁ hM₂ hteq
      by_cases h0 : M₁ + M₂ = 0
      · have hc0 := congrArg Multiset.card h0
        simp only [Multiset.card_add, Multiset.card_zero] at hc0
        have h1 : M₁ = 0 := Multiset.card_eq_zero.mp (by omega)
        have h2 : M₂ = 0 := Multiset.card_eq_zero.mp (by omega)
        subst h1 h2; refine ⟨u₁ * u₂⁻¹, fun z _ ↦ ?_⟩
        simp only [Complex.blaschkeProduct_zero, Circle.coe_mul, Circle.coe_inv]
        field_simp [Circle.coe_ne_zero u₂]
      · obtain ⟨a₀, ha₀_fs, ha₀_max⟩ :=
          Finset.exists_max_image (M₁ + M₂).toFinset (fun a ↦ (p a).re)
            (Multiset.toFinset_nonempty.mpr h0)
        have ha₀_mem : a₀ ∈ M₁ + M₂ := Multiset.mem_toFinset.mp ha₀_fs
        have ha₀_lt : ‖a₀‖ < 1 := by
          rcases Multiset.mem_add.mp ha₀_mem with h1 | h2
          · exact hM₁ a₀ h1
          · exact hM₂ a₀ h2
        let P₁ : ℂ[X] := ((M₁.map p + M₂.map fun b ↦ 2 + p b).map quadPoly).prod
        let P₂ : ℂ[X] := ((M₂.map p + M₁.map fun a ↦ 2 + p a).map quadPoly).prod
        have hP_eq : P₁ = P₂ := by
          refine Polynomial.eq_of_infinite_eval_eq P₁ P₂
            ((Set.Infinite.image (fun (_ : ℝ) _ (_ : ℝ) _ h ↦ Complex.ofReal_inj.mp h)
              Set.infinite_univ).mono ?_)
          rintro _ ⟨t, -, rfl⟩; change P₁.eval (t : ℂ) = P₂.eval (t : ℂ)
          have hnormB : ∀ (u : Circle) (M : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros M →
              ((‖Complex.blaschkeProduct u M (ζ t)‖ ^ 2 : ℝ) : ℂ) *
                ((M.map fun a ↦ quadPoly (2 + p a)).prod).eval (t : ℂ) =
              ((M.map fun a ↦ quadPoly (p a)).prod).eval (t : ℂ) := by
            intro u M hM; induction M using Multiset.induction_on with
            | empty => simp [Complex.blaschkeProduct_zero, Circle.norm_coe]
            | cons a s ihM =>
              rw [Complex.isUnitDiscBlaschkeZeros_cons] at hM
              have hden0 : ‖w t - (2 + p a)‖ ≠ 0 := fun hd0 ↦ by
                have hre := congrArg Complex.re (norm_eq_zero.mp hd0)
                simp [w] at hre; linarith [hp_re_pos hM.1]
              have hdiv : (‖w t - p a‖ ^ 2 / ‖w t - (2 + p a)‖ ^ 2) * ‖w t - (2 + p a)‖ ^ 2 =
                  ‖w t - p a‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hden0)
              have hdivC : ((‖w t - p a‖ ^ 2 / ‖w t - (2 + p a)‖ ^ 2 : ℝ) : ℂ) *
                  ((‖w t - (2 + p a)‖ ^ 2 : ℝ) : ℂ) = ((‖w t - p a‖ ^ 2 : ℝ) : ℂ) := by
                exact_mod_cast hdiv
              rw [Complex.blaschkeProduct_cons, norm_mul, mul_pow, hfac_norm hM.1 t, div_pow,
                Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
                Polynomial.eval_mul, Polynomial.eval_mul, Complex.ofReal_mul, hquad_eval,
                hquad_eval]
              linear_combination
                ((‖Complex.blaschkeProduct u s (ζ t)‖ ^ 2 : ℝ) : ℂ) *
                  ((s.map fun a ↦ quadPoly (2 + p a)).prod).eval (t : ℂ) * hdivC +
                ((‖w t - p a‖ ^ 2 : ℝ) : ℂ) * ihM hM.2
          simp only [P₁, P₂, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
            Function.comp_def, Polynomial.eval_mul]
          have h1 := hnormB u₁ M₁ hM₁; have h2 := hnormB u₂ M₂ hM₂
          rw [hteq t] at h1
          linear_combination
            ((M₁.map fun a ↦ quadPoly (2 + p a)).prod).eval (t : ℂ) * h2 -
            ((M₂.map fun b ↦ quadPoly (2 + p b)).prod).eval (t : ℂ) * h1
        have hroots_eq :
            ((M₁.map p).bind rootPair) + ((M₂.map fun b ↦ 2 + p b).bind rootPair) =
            ((M₂.map p).bind rootPair) + ((M₁.map fun a ↦ 2 + p a).bind rootPair) := by
          have hr := congrArg Polynomial.roots hP_eq; rw [hprod_roots, hprod_roots] at hr
          simpa only [Multiset.add_bind] using hr
        let z₀ : ℂ := (p a₀).im + (1 + (p a₀).re) * Complex.I
        have hz₀_not_p : ∀ a ∈ M₁ + M₂, z₀ ∉ rootPair (p a) := by
          intro a ha hmem; have hle := ha₀_max a (Multiset.mem_toFinset.mpr ha)
          have ha_lt : ‖a‖ < 1 := by
            rcases Multiset.mem_add.mp ha with h1 | h2
            · exact hM₁ a h1
            · exact hM₂ a h2
          simp only [rootPair, Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at hmem
          rcases hmem with heq | heq <;> (
            have him := congrArg Complex.im heq; simp [z₀] at him
            linarith [hp_re_pos ha₀_lt, hp_re_pos ha_lt])
        have hz₀_2p_iff : ∀ b ∈ M₁ + M₂, z₀ ∈ rootPair (2 + p b) ↔ b = a₀ := by
          intro b hb; have hb_lt : ‖b‖ < 1 := by
            rcases Multiset.mem_add.mp hb with h1 | h2
            · exact hM₁ b h1
            · exact hM₂ b h2
          simp only [rootPair, Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton]
          refine ⟨fun hmem ↦ ?_, fun hba ↦ Or.inr (by
            subst hba; apply Complex.ext <;> simp [z₀]; ring)⟩
          rcases hmem with heq | heq
          · have him := congrArg Complex.im heq; simp [z₀] at him
            linarith [hp_re_pos ha₀_lt, hp_re_pos hb_lt]
          · apply hp_inj hb_lt ha₀_lt; apply Complex.ext
            · have him := congrArg Complex.im heq; simp [z₀] at him; linarith
            · have hre := congrArg Complex.re heq; simp [z₀] at hre; exact hre.symm
        have hmem_lhs : z₀ ∈ ((M₁.map p).bind rootPair) +
            ((M₂.map fun b ↦ 2 + p b).bind rootPair) ↔ a₀ ∈ M₂ := by
          simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map]
          refine ⟨?_, fun ha₂ ↦ Or.inr ⟨2 + p a₀, ⟨a₀, ha₂, rfl⟩,
            (hz₀_2p_iff a₀ ha₀_mem).mpr rfl⟩⟩
          rintro (⟨_, ⟨a, ha₁, rfl⟩, hmem⟩ | ⟨_, ⟨b, hb₂, rfl⟩, hmem⟩)
          · exact False.elim (hz₀_not_p a (Multiset.mem_add.mpr (Or.inl ha₁)) hmem)
          · rwa [(hz₀_2p_iff b (Multiset.mem_add.mpr (Or.inr hb₂))).mp hmem] at hb₂
        have hmem_rhs : z₀ ∈ ((M₂.map p).bind rootPair) +
            ((M₁.map fun a ↦ 2 + p a).bind rootPair) ↔ a₀ ∈ M₁ := by
          simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map]
          refine ⟨?_, fun ha₁ ↦ Or.inr ⟨2 + p a₀, ⟨a₀, ha₁, rfl⟩,
            (hz₀_2p_iff a₀ ha₀_mem).mpr rfl⟩⟩
          rintro (⟨_, ⟨b, hb₂, rfl⟩, hmem⟩ | ⟨_, ⟨a, ha₁, rfl⟩, hmem⟩)
          · exact False.elim (hz₀_not_p b (Multiset.mem_add.mpr (Or.inr hb₂)) hmem)
          · rwa [(hz₀_2p_iff a (Multiset.mem_add.mpr (Or.inl ha₁))).mp hmem] at ha₁
        have ha₀_M₁ : a₀ ∈ M₁ := hmem_rhs.mp (hroots_eq ▸ (by
          rcases Multiset.mem_add.mp ha₀_mem with h1 | h2
          · exact hroots_eq.symm ▸ (hmem_rhs.mpr h1)
          · exact hmem_lhs.mpr h2))
        have ha₀_M₂ : a₀ ∈ M₂ := hmem_lhs.mp (hroots_eq ▸ (hmem_rhs.mpr ha₀_M₁))
        obtain ⟨M₁', rfl⟩ := Multiset.exists_cons_of_mem ha₀_M₁
        obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem ha₀_M₂
        rw [Complex.isUnitDiscBlaschkeZeros_cons] at hM₁ hM₂
        have hlt_n : M₁'.card + M₂'.card < n := by
          simp only [Multiset.card_cons] at hcard; omega
        have hζ_cont : Continuous ζ :=
          ((continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const).div
            ((continuous_const.mul (continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const))).add continuous_const) hden_w
        have hζ_cl : ∀ t : ℝ, ζ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦ by
          have hs := mem_sphere_iff_norm.mp (hζ_sph t)
          rw [mem_closedBall_zero_iff]
          have htri := norm_add_le (ζ t - ((1 - ρ : ℝ) : ℂ)) ((1 - ρ : ℝ) : ℂ)
          rw [sub_add_cancel, Complex.norm_of_nonneg (sub_nonneg.mpr hρ.2.le)] at htri
          linarith [hs]
        have hB_cont : ∀ (u : Circle) (M : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros M →
            Continuous fun t : ℝ ↦ ‖Complex.blaschkeProduct u M (ζ t)‖ := fun u M hM ↦
          (((Complex.analyticOnNhd_blaschkeProduct_closedBall u hM).continuousOn.comp_continuous
            hζ_cont hζ_cl)).norm
        obtain ⟨c, hc⟩ := ih (M₁'.card + M₂'.card) hlt_n M₁' M₂' rfl hM₁.2 hM₂.2 fun t ↦ by
          have hev_ne : ∀ᶠ s in 𝓝[≠] t, ζ s ≠ a₀ := by
            by_cases hzt : ζ t = a₀
            · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ t)
              exact fun hza ↦ hs (hζ_inj (hza.trans hzt.symm))
            · exact nhdsWithin_le_nhds ((isOpen_ne.preimage hζ_cont).mem_nhds hzt)
          have hev : ∀ᶠ s in 𝓝[≠] t,
              ‖Complex.blaschkeProduct u₁ M₁' (ζ s)‖ = ‖Complex.blaschkeProduct u₂ M₂' (ζ s)‖ := by
            filter_upwards [hev_ne] with s hza
            have hden_ne : 1 - starRingEnd ℂ a₀ * ζ s ≠ 0 :=
              TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
                (mem_closedBall_zero_iff.mp (hζ_cl s)) ha₀_lt
            have hfac_ne : ‖Complex.blaschkeFactor a₀ (ζ s)‖ ≠ 0 := by
              rw [Complex.blaschkeFactor_def, norm_div, div_ne_zero_iff]
              exact ⟨norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza), norm_ne_zero_iff.mpr hden_ne⟩
            have h1 := hteq s
            rw [Complex.blaschkeProduct_cons, Complex.blaschkeProduct_cons,
              norm_mul, norm_mul] at h1
            exact mul_left_cancel₀ hfac_ne h1
          exact tendsto_nhds_unique ((hB_cont u₁ M₁' hM₁.2).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) (((hB_cont u₂ M₂' hM₂.2).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))
        refine ⟨c, fun z hz ↦ ?_⟩
        rw [Complex.blaschkeProduct_cons, Complex.blaschkeProduct_cons, hc z hz]; ring
  exact hind (A₁.card + A₂.card) A₁ A₂ rfl hA₁ hA₂ fun t ↦ hnorm (ζ t) (hζ_sph t)

private lemma exists_one_lt_ball_analyticOnNhd {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1)) :
    ∃ R : ℝ, 1 < R ∧ AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R) ∧
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R) := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    ((isOpen_analyticAt (𝕜 := ℂ) (f := f)).inter (isOpen_analyticAt (𝕜 := ℂ) (f := g)))
    fun z hz ↦ ⟨hf z hz, hg z hz⟩
  refine ⟨1 + δ / 2, by linarith, fun z hz ↦ (hδ_sub ?_).1, fun z hz ↦ (hδ_sub ?_).2⟩
  all_goals
    have hzR : ‖z‖ < 1 + δ / 2 := mem_ball_zero_iff.mp hz
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · exact Metric.self_subset_thickening hδ_pos _ (mem_closedBall_zero_iff.mpr hle)
    · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hgt
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      refine Metric.mem_thickening_iff.mpr ⟨z / (‖z‖ : ℂ), by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hz_pos.le,
          div_self hz_pos.ne'], ?_⟩
      rw [dist_eq_norm, show z - z / (‖z‖ : ℂ) = ((‖z‖ - 1 : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) by
          push_cast; field_simp [hne], norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith),
        norm_div, Complex.norm_of_nonneg hz_pos.le, div_self hz_pos.ne', mul_one]; linarith

private lemma analyticOnNhd_dslope_ball {φ : ℂ → ℂ} {R : ℝ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R)) {a : ℂ} (haR : a ∈ Metric.ball (0 : ℂ) R) :
    AnalyticOnNhd ℂ (dslope φ a) (Metric.ball (0 : ℂ) R) := by
  intro z hz
  by_cases hza : z = a
  · subst hza; exact (hφ z hz).dslope z
  · have hev : dslope φ a =ᶠ[𝓝 z] fun w ↦ (w - a)⁻¹ * (φ w - φ a) := by
      filter_upwards [isOpen_ne.mem_nhds hza] with w hw
      rw [dslope_of_ne _ hw, slope_def_field, div_eq_inv_mul]
    exact (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hza)).mul
      ((hφ z hz).sub analyticAt_const)).congr hev.symm

private lemma analyticOrderAt_id_sub_self' (w : ℂ) : analyticOrderAt (fun z : ℂ ↦ z - w) w = 1 := by
  rw [show (fun z : ℂ ↦ z - w) = fun z : ℂ ↦ (z - w) ^ 1 • (1 : ℂ) from
    _root_.funext fun _ ↦ by simp]
  exact ((analyticAt_id.sub (analyticAt_const (v := w))).pow 1 |>.smul
    (analyticAt_const (v := (1 : ℂ)))).analyticOrderAt_eq_natCast.mpr
    ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩

private lemma eq_norm_on_circle_of_dslope {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {a : ℂ} (hfa_an : AnalyticAt ℂ f a) (hga_an : AnalyticAt ℂ g a)
    (hfa : f a = 0) (hga : g a = 0)
    (hnorm : ∀ z ∈ Metric.sphere c r, ‖f z‖ = ‖g z‖) :
    ∀ z ∈ Metric.sphere c r, ‖dslope f a z‖ = ‖dslope g a z‖ := by
  have hne : ∀ z ∈ Metric.sphere c r, z ≠ a → ‖dslope f a z‖ = ‖dslope g a z‖ := by
    intro z hz hza
    have hf_fac := sub_smul_dslope f a z; rw [smul_eq_mul, hfa, sub_zero] at hf_fac
    have hg_fac := sub_smul_dslope g a z; rw [smul_eq_mul, hga, sub_zero] at hg_fac
    have hmod := hnorm z hz; rw [← hf_fac, ← hg_fac, norm_mul, norm_mul] at hmod
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)) hmod
  intro z hz
  by_cases hza : z = a
  · subst hza
    have : (𝓝[Metric.sphere c r \ {z}] z).NeBot :=
      circle_nhdsWithin_diff_singleton_neBot hr hz
    refine tendsto_nhds_unique
      (((hfa_an.dslope z).continuousAt.norm.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Metric.sphere c r \ {z})))
      ((((hga_an.dslope z).continuousAt.norm.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Metric.sphere c r \ {z}))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hne w hw.1 hw.2).symm
  · exact hne z hz hza

/-- **Corollary 2.14 (`\label{cor:fin}`, analytic closed-disc boundary version)**: If `f` and `g`
are holomorphic on the closed unit disc and `‖f z‖ = ‖g z‖` on `Metric.sphere (0 : ℂ) 1` and on an
internally tangent circle `Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ` (`0 < ρ < 1`), then `f = c • g` on
`Metric.ball (0 : ℂ) 1` for some `c : Circle`. -/
theorem eq_circle_mul_of_analyticOnNhd_closedBall_eqOn_norm_sphere_and_tangent
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ = ‖g z‖)
    (htan : ∀ z ∈ Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  classical
  by_cases hg0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 0
  · have hg_eqon : Set.EqOn g (0 : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := hg0
    have hg_cl : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = 0 :=
      hg_eqon.of_subset_closure hg.continuousOn continuousOn_const Metric.ball_subset_closedBall
        (by rw [closure_ball (0 : ℂ) one_ne_zero])
    have hf_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ 0 := fun z hz ↦ by
      rw [hsph z hz, hg_cl z (Metric.sphere_subset_closedBall hz), norm_zero]
    have hf_cl : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z = 0 := fun z hz ↦ norm_le_zero_iff.mp <|
      Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_closedBall (x := (0 : ℂ)) (r := 1))
        ⟨hf.differentiableOn, hf.continuousOn.mono isClosed_closedBall.closure_subset⟩
        (fun z hz' ↦ by
          rw [frontier_closedBall (0 : ℂ) one_ne_zero] at hz'; exact hf_sph z hz')
        (subset_closure hz)
    exact ⟨1, fun z hz ↦ by simp [hf_cl z (Metric.ball_subset_closedBall hz), hg0 z hz]⟩
  push Not at hg0; obtain ⟨zg, hzg_ball, hzg_ne⟩ := hg0
  obtain ⟨R, hR, hf_an, hg_an⟩ := exists_one_lt_ball_analyticOnNhd hf hg
  have hg_ord_nt : ∀ w ∈ Metric.ball (0 : ℂ) R, analyticOrderAt g w ≠ ⊤ := fun w hw htop ↦
    hzg_ne (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hw (analyticOrderAt_eq_top.mp htop)
      (Metric.ball_subset_ball hR.le hzg_ball))
  let D := MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1)
  let S : Finset ℂ := (D.finiteSupport (isCompact_closedBall 0 1)).toFinset
  let A_sph : Multiset ℂ := (S.val.bind fun a ↦ Multiset.replicate (D a).toNat a).filter
    (· ∈ Metric.sphere (0 : ℂ) 1)
  have hA_count : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      (A_sph.count w : ℕ∞) = analyticOrderAt g w := fun w hw ↦ by
    have hcount : (S.val.bind fun a ↦ Multiset.replicate (D a).toNat a).count w = (D w).toNat := by
      rw [Multiset.count_bind]
      change ∑ b ∈ S, Multiset.count w (Multiset.replicate (D b).toNat b) = (D w).toNat
      by_cases hwS : w ∈ S
      · rw [Finset.sum_eq_single w (fun b _ hbw ↦ Multiset.count_eq_zero.mpr fun hm ↦
          hbw (Multiset.eq_of_mem_replicate hm).symm) (fun hnot ↦ False.elim (hnot hwS)),
          Multiset.count_replicate_self]
      · have hDw0 : D w = 0 := by
          by_contra hne
          exact hwS ((D.finiteSupport (isCompact_closedBall 0 1)).mem_toFinset.mpr hne)
        rw [hDw0, Int.toNat_zero]; exact Finset.sum_eq_zero fun b hbS ↦
          Multiset.count_eq_zero.mpr fun hm ↦ by
            have hbw := Multiset.eq_of_mem_replicate hm; subst hbw; exact hwS hbS
    dsimp [A_sph, D]; rw [Multiset.count_filter_of_pos hw, hcount,
      MeromorphicOn.AnalyticOnNhd.divisor_apply (hg_an.mono (Metric.closedBall_subset_ball hR))
        (Metric.sphere_subset_closedBall hw),
      ← ENat.natCast_toNat (hg_ord_nt w (Metric.closedBall_subset_ball hR
        (Metric.sphere_subset_closedBall hw)))]; simp
  have hpeel : ∀ (A : Multiset ℂ) (φ ψ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) → AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) R) →
      (∀ a ∈ A, a ∈ Metric.sphere (0 : ℂ) 1) →
      (∀ w ∈ Metric.sphere (0 : ℂ) 1, (A.count w : ℕ∞) ≤ analyticOrderAt ψ w) →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ = ‖ψ z‖) →
      (∀ z ∈ Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ, ‖φ z‖ = ‖ψ z‖) →
      ∃ φ₀ ψ₀ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ₀ (Metric.ball (0 : ℂ) R) ∧
        AnalyticOnNhd ℂ ψ₀ (Metric.ball (0 : ℂ) R) ∧
        (∀ z : ℂ, φ z = (A.map fun a ↦ z - a).prod * φ₀ z) ∧
        (∀ z : ℂ, ψ z = (A.map fun a ↦ z - a).prod * ψ₀ z) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ₀ z‖ = ‖ψ₀ z‖) ∧
        (∀ z ∈ Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ, ‖φ₀ z‖ = ‖ψ₀ z‖) := by
    intro A; induction A using Multiset.induction_on with
    | empty =>
      intro φ ψ hφ hψ _ _ hs ht
      exact ⟨φ, ψ, hφ, hψ, fun _ ↦ by simp, fun _ ↦ by simp, hs, ht⟩
    | cons a s ih =>
      intro φ ψ hφ hψ hA_sph hvan hs ht
      have ha_sph : a ∈ Metric.sphere (0 : ℂ) 1 := hA_sph a (Multiset.mem_cons_self a s)
      have haR : a ∈ Metric.ball (0 : ℂ) R :=
        Metric.closedBall_subset_ball hR (Metric.sphere_subset_closedBall ha_sph)
      have hψa : ψ a = 0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hψ a haR)).mp
        ((Nat.cast_le.mpr (by rw [Multiset.count_cons_self]; omega)).trans (hvan a ha_sph))
        0 zero_lt_one
      have hφa : φ a = 0 := norm_eq_zero.mp (by rw [hs a ha_sph, hψa, norm_zero])
      have hφ_fac : ∀ z : ℂ, φ z = (z - a) * dslope φ a z := fun z ↦ by
        have h := sub_smul_dslope φ a z; rw [smul_eq_mul, hφa, sub_zero] at h; exact h.symm
      have hψ_fac : ∀ z : ℂ, ψ z = (z - a) * dslope ψ a z := fun z ↦ by
        have h := sub_smul_dslope ψ a z; rw [smul_eq_mul, hψa, sub_zero] at h; exact h.symm
      obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hφ₁_eq, hψ₁_eq, hs₁, ht₁⟩ := ih (dslope φ a) (dslope ψ a)
        (analyticOnNhd_dslope_ball hφ haR) (analyticOnNhd_dslope_ball hψ haR)
        (fun b hb ↦ hA_sph b (Multiset.mem_cons_of_mem hb))
        (fun w hw ↦ by
          have hord := hvan w hw
          have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
          have hfun : ψ = (fun z ↦ z - a) * dslope ψ a := _root_.funext hψ_fac
          have hwR := Metric.closedBall_subset_ball hR (Metric.sphere_subset_closedBall hw)
          rw [hfun, analyticOrderAt_mul hlin (analyticOnNhd_dslope_ball hψ haR w hwR)] at hord
          by_cases hwa : w = a
          · subst hwa; rw [analyticOrderAt_id_sub_self' w, Multiset.count_cons_self, Nat.cast_add,
              Nat.cast_one, add_comm] at hord
            exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top 1)).mp hord
          · rw [(hlin.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr hwa), zero_add,
              Multiset.count_cons_of_ne hwa] at hord; exact hord)
        (eq_norm_on_circle_of_dslope zero_lt_one (hφ a haR) (hψ a haR) hφa hψa hs)
        (eq_norm_on_circle_of_dslope hρ.1 (hφ a haR) (hψ a haR) hφa hψa ht)
      exact ⟨φ₀, ψ₀, hφ₀, hψ₀,
        fun z ↦ by rw [hφ_fac z, hφ₁_eq z, Multiset.map_cons, Multiset.prod_cons]; ring,
        fun z ↦ by rw [hψ_fac z, hψ₁_eq z, Multiset.map_cons, Multiset.prod_cons]; ring,
        hs₁, ht₁⟩
  obtain ⟨f₀, g₀, hf₀_an, hg₀_an, hf₀_eq, hg₀_eq, hs₀, ht₀⟩ := hpeel A_sph f g hf_an hg_an
    (fun _ ha ↦ (Multiset.mem_filter.mp ha).2) (fun w hw ↦ (hA_count w hw).le) hsph htan
  have hg₀_ne_sph : ∀ w ∈ Metric.sphere (0 : ℂ) 1, g₀ w ≠ 0 := fun w hw hgw ↦ by
    have hwR := Metric.closedBall_subset_ball hR (Metric.sphere_subset_closedBall hw)
    have hP_an : AnalyticAt ℂ (fun z ↦ (A_sph.map fun a ↦ z - a).prod) w := by
      suffices ∀ A : Multiset ℂ, AnalyticAt ℂ (fun z ↦ (A.map fun a ↦ z - a).prod) w from this A_sph
      intro A; induction A using Multiset.induction_on with
      | empty => simp [analyticAt_const]
      | cons a s ih =>
        have ih' := ih
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (analyticAt_id.sub analyticAt_const).mul ih'
    have hsum : analyticOrderAt g w =
        analyticOrderAt (fun z ↦ (A_sph.map fun a ↦ z - a).prod) w + analyticOrderAt g₀ w := by
      rw [(_root_.funext hg₀_eq : g = (fun z ↦ (A_sph.map fun a ↦ z - a).prod) * g₀),
        analyticOrderAt_mul hP_an (hg₀_an w hwR)]
    have hP_ord : analyticOrderAt (fun z ↦ (A_sph.map fun a ↦ z - a).prod) w =
        (A_sph.count w : ℕ∞) := by
      suffices ∀ A : Multiset ℂ,
          analyticOrderAt (fun z ↦ (A.map fun a ↦ z - a).prod) w = (A.count w : ℕ∞) from this A_sph
      intro A; induction A using Multiset.induction_on with
      | empty => simp [(analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
      | cons a s ih =>
        have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
        have hs_an : AnalyticAt ℂ (fun z ↦ (s.map fun b ↦ z - b).prod) w := by
          suffices ∀ t : Multiset ℂ, AnalyticAt ℂ (fun z ↦ (t.map fun b ↦ z - b).prod) w from this s
          intro t; induction t using Multiset.induction_on with
          | empty => simp [analyticAt_const]
          | cons b u ihu =>
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact (analyticAt_id.sub analyticAt_const).mul ihu
        rw [show (fun z ↦ ((a ::ₘ s).map fun b ↦ z - b).prod) =
            (fun z ↦ z - a) * (fun z ↦ (s.map fun b ↦ z - b).prod) from
          _root_.funext fun _ ↦ by simp, analyticOrderAt_mul hlin hs_an, ih]
        by_cases hwa : w = a
        · subst hwa; rw [analyticOrderAt_id_sub_self' w, Multiset.count_cons_self, Nat.cast_add,
            Nat.cast_one, add_comm]
        · rw [(hlin.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr hwa), zero_add,
            Multiset.count_cons_of_ne hwa]
    rw [hP_ord, ← hA_count w hw] at hsum
    have hg₀_ord_ne : analyticOrderAt g₀ w ≠ 0 :=
      mt (AnalyticAt.analyticOrderAt_eq_zero (hg₀_an w hwR)).mp (not_not.mpr hgw)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (show analyticOrderAt g₀ w ≠ ⊤ from fun htop ↦ by
      rw [htop, add_top] at hsum; exact hg_ord_nt w hwR ((hA_count w hw).symm.trans hsum))
    rw [← hk] at hsum hg₀_ord_ne
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hg₀_ord_ne)
    have heq_nat : A_sph.count w = A_sph.count w + k :=
      Nat.cast_inj.mp (hsum.trans (Nat.cast_add _ _).symm)
    omega
  have htan_sub : Metric.sphere ((1 - ρ : ℝ) : ℂ) ρ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz; rw [mem_closedBall_zero_iff]
    have h1 := mem_sphere_iff_norm.mp hz
    have htri := norm_add_le (z - ((1 - ρ : ℝ) : ℂ)) ((1 - ρ : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_of_nonneg (sub_nonneg.mpr hρ.2.le)] at htri; linarith
  let D_in := MeromorphicOn.divisor g₀ (Metric.closedBall (0 : ℂ) 1)
  let S_in : Finset ℂ := (D_in.finiteSupport (isCompact_closedBall 0 1)).toFinset
  let A_in : Multiset ℂ := (S_in.val.bind fun a ↦ Multiset.replicate (D_in a).toNat a).filter
    (· ∈ Metric.ball (0 : ℂ) 1)
  have hg₀_ord_nt : ∀ w ∈ Metric.ball (0 : ℂ) R, analyticOrderAt g₀ w ≠ ⊤ := fun w hw htop ↦ by
    have hw₁ : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr norm_one
    exact hg₀_ne_sph 1 hw₁ (hg₀_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hw (analyticOrderAt_eq_top.mp htop)
      (Metric.closedBall_subset_ball hR (Metric.sphere_subset_closedBall hw₁)))
  have hAin_count : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (A_in.count w : ℕ∞) = analyticOrderAt g₀ w := fun w hw ↦ by
    have hcount : (S_in.val.bind fun a ↦ Multiset.replicate (D_in a).toNat a).count w =
        (D_in w).toNat := by
      rw [Multiset.count_bind]
      change ∑ b ∈ S_in, Multiset.count w (Multiset.replicate (D_in b).toNat b) = (D_in w).toNat
      by_cases hwS : w ∈ S_in
      · rw [Finset.sum_eq_single w (fun b _ hbw ↦ Multiset.count_eq_zero.mpr fun hm ↦
          hbw (Multiset.eq_of_mem_replicate hm).symm) (fun hnot ↦ False.elim (hnot hwS)),
          Multiset.count_replicate_self]
      · have hDw0 : D_in w = 0 := by
          by_contra hne
          exact hwS ((D_in.finiteSupport (isCompact_closedBall 0 1)).mem_toFinset.mpr hne)
        rw [hDw0, Int.toNat_zero]; exact Finset.sum_eq_zero fun b hbS ↦
          Multiset.count_eq_zero.mpr fun hm ↦ by
            have hbw := Multiset.eq_of_mem_replicate hm; subst hbw; exact hwS hbS
    dsimp [A_in, D_in]; rw [Multiset.count_filter_of_pos hw, hcount,
      MeromorphicOn.AnalyticOnNhd.divisor_apply (hg₀_an.mono (Metric.closedBall_subset_ball hR))
        (Metric.ball_subset_closedBall hw),
      ← ENat.natCast_toNat (hg₀_ord_nt w (Metric.ball_subset_ball hR.le hw))]; simp
  have hpeel_in : ∀ (A : Multiset ℂ) (R' : ℝ) (ψ : ℂ → ℂ),
      1 < R' → R' ≤ R →
      AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) R') →
      (∀ a ∈ A, a ∈ Metric.ball (0 : ℂ) 1) →
      (∀ w ∈ Metric.ball (0 : ℂ) 1, (A.count w : ℕ∞) ≤ analyticOrderAt ψ w) →
      (∀ w ∈ Metric.sphere (0 : ℂ) 1, ψ w ≠ 0) →
      ∃ (R'' : ℝ) (ψ₁ : ℂ → ℂ),
        1 < R'' ∧ R'' ≤ R' ∧
        AnalyticOnNhd ℂ ψ₁ (Metric.ball (0 : ℂ) R'') ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ψ z = Complex.blaschkeProduct 1 A z * ψ₁ z) ∧
        (∀ w ∈ Metric.sphere (0 : ℂ) 1, ψ₁ w ≠ 0) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1,
          (A.count w : ℕ∞) + analyticOrderAt ψ₁ w = analyticOrderAt ψ w) := by
    intro A; induction A using Multiset.induction_on with
    | empty =>
      intro R' ψ hR'1 hR'R hψ _ _ hψ_sph
      exact ⟨R', ψ, hR'1, le_rfl, hψ, fun _ _ ↦ by simp, hψ_sph, fun _ _ ↦ by simp⟩
    | cons a s ih =>
      intro R' ψ hR'1 hR'R hψ hA_ball hvan hψ_sph
      have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := hA_ball a (Multiset.mem_cons_self a s)
      have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
      have haR' : a ∈ Metric.ball (0 : ℂ) R' := Metric.ball_subset_ball hR'1.le ha_ball
      have hψa : ψ a = 0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hψ a haR')).mp
        ((Nat.cast_le.mpr (by rw [Multiset.count_cons_self]; omega)).trans (hvan a ha_ball))
        0 zero_lt_one
      have hψ_fac : ∀ z : ℂ, ψ z = (z - a) * dslope ψ a z := fun z ↦ by
        have h := sub_smul_dslope ψ a z; rw [smul_eq_mul, hψa, sub_zero] at h; exact h.symm
      let R₁ : ℝ := min R' (1 + (1 - ‖a‖) / 2)
      have hR₁_gt1 : 1 < R₁ := lt_min hR'1 (by linarith)
      have hR₁_le : R₁ ≤ R' := min_le_left _ _
      have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) R₁, 1 - starRingEnd ℂ a * z ≠ 0 := fun z hz ↦ by
        have hz_lt : ‖z‖ < R₁ := mem_ball_zero_iff.mp hz
        have hmul_lt : ‖starRingEnd ℂ a * z‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          rcases eq_or_ne ‖a‖ 0 with ha0 | ha_pos
          · simp [ha0]
          · have ha_pos' : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) ha_pos.symm
            have hmul_lt_R1 : ‖a‖ * R₁ < 1 := by
              have h1 : R₁ ≤ 1 + (1 - ‖a‖) / 2 := min_le_right _ _
              nlinarith
            calc ‖a‖ * ‖z‖ < ‖a‖ * R₁ := mul_lt_mul_of_pos_left hz_lt ha_pos'
              _ < 1 := hmul_lt_R1
        intro h0
        have h1 : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp h0).symm
        rw [h1, norm_one] at hmul_lt; exact lt_irrefl 1 hmul_lt
      let ψ' : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope ψ a z
      have hψ'_an : AnalyticOnNhd ℂ ψ' (Metric.ball (0 : ℂ) R₁) := fun z hz ↦
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
          (analyticOnNhd_dslope_ball hψ haR' z (Metric.ball_subset_ball hR₁_le hz))
      have hψ'_sph : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ψ' w ≠ 0 := fun w hw hw0 ↦ by
        have h1 := hψ_fac w
        have hwa : w ≠ a := fun hwa ↦ by
          rw [hwa, mem_sphere_zero_iff_norm] at hw; linarith
        have hd0 : dslope ψ a w = 0 := (mul_eq_zero.mp hw0).resolve_left
          (hden_ne w (Metric.closedBall_subset_ball hR₁_gt1 (Metric.sphere_subset_closedBall hw)))
        rw [hd0, mul_zero] at h1; exact hψ_sph w hw h1
      have hord_step : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          (if w = a then (1 : ℕ∞) else 0) + analyticOrderAt ψ' w = analyticOrderAt ψ w := by
        intro w hw
        have hwR₁ : w ∈ Metric.ball (0 : ℂ) R₁ := Metric.ball_subset_ball hR₁_gt1.le hw
        have hwR' : w ∈ Metric.ball (0 : ℂ) R' := Metric.ball_subset_ball hR₁_le hwR₁
        have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
        have hden_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) w :=
          analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
        have hdsl_an : AnalyticAt ℂ (dslope ψ a) w := analyticOnNhd_dslope_ball hψ haR' w hwR'
        have hfun : ψ = (fun z ↦ z - a) * dslope ψ a := _root_.funext hψ_fac
        have h1 : analyticOrderAt ψ w =
            analyticOrderAt (fun z ↦ z - a) w + analyticOrderAt (dslope ψ a) w := by
          have hmul := analyticOrderAt_mul hlin hdsl_an
          have hfu : ((fun z : ℂ ↦ z - a) * dslope ψ a) = ψ := hfun.symm
          rwa [hfu] at hmul
        have h2 : analyticOrderAt ψ' w =
            analyticOrderAt (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) w +
              analyticOrderAt (dslope ψ a) w :=
          analyticOrderAt_mul hden_an hdsl_an
        rw [(hden_an.analyticOrderAt_eq_zero).mpr (hden_ne w hwR₁), zero_add] at h2
        rw [h1, h2]; split_ifs with hwa
        · subst hwa; rw [analyticOrderAt_id_sub_self' w]
        · rw [(hlin.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr hwa), zero_add]
      obtain ⟨R'', ψ₁, hR''1, hR''R₁, hψ₁_an, hψ₁_eq, hψ₁_sph, hψ₁_ord⟩ :=
        ih R₁ ψ' hR₁_gt1 (hR₁_le.trans hR'R) hψ'_an
          (fun b hb ↦ hA_ball b (Multiset.mem_cons_of_mem hb))
          (fun w hw ↦ by
            have h1 := hord_step w hw; have h2 := hvan w hw
            rw [Multiset.count_cons] at h2; split_ifs at h1 h2 with hwa
            · rw [Nat.cast_add, Nat.cast_one, add_comm] at h2; rw [← h1] at h2
              exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top 1)).mp h2
            · rw [zero_add] at h1; rwa [h1])
          hψ'_sph
      refine ⟨R'', ψ₁, hR''1, hR''R₁.trans hR₁_le, hψ₁_an, fun z hz ↦ ?_, hψ₁_sph, fun w hw ↦ ?_⟩
      · have hψ1' : (1 - starRingEnd ℂ a * z) * dslope ψ a z =
            Complex.blaschkeProduct 1 s z * ψ₁ z := hψ₁_eq z hz
        rw [Complex.blaschkeProduct_cons, Complex.blaschkeFactor_def, hψ_fac z]
        have hd_ne := hden_ne z (Metric.closedBall_subset_ball hR₁_gt1 hz)
        have hsol : dslope ψ a z =
            (Complex.blaschkeProduct 1 s z * ψ₁ z) / (1 - starRingEnd ℂ a * z) :=
          eq_div_of_mul_eq hd_ne (by linear_combination hψ1')
        rw [hsol]; field_simp [hd_ne]
      · have h1 := hord_step w hw; have h2 := hψ₁_ord w hw
        rw [Multiset.count_cons]; split_ifs at h1 h2 ⊢ with hwa
        · rw [Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℕ∞), add_assoc, h2, h1]
        · rw [add_zero, h2, ← h1, zero_add]
  obtain ⟨R₁, g₁, hR₁_gt1, _, hg₁_an, hg₀_B1, hg₁_sph, hg₁_ord⟩ :=
    hpeel_in A_in R g₀ hR le_rfl hg₀_an
      (fun _ ha ↦ (Multiset.mem_filter.mp ha).2) (fun w hw ↦ (hAin_count w hw).le) hg₀_ne_sph
  have hg₁_ne_cl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, g₁ w ≠ 0 := by
    intro w hw hgw
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
    · have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      have hwR := Metric.ball_subset_ball hR.le hw_ball
      have hwR₁ := Metric.ball_subset_ball hR₁_gt1.le hw_ball
      have h1 := hg₁_ord w hw_ball
      rw [hAin_count w hw_ball] at h1
      have hg₁_ord_ne : analyticOrderAt g₁ w ≠ 0 :=
        mt (AnalyticAt.analyticOrderAt_eq_zero (hg₁_an w hwR₁)).mp (not_not.mpr hgw)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (show analyticOrderAt g₁ w ≠ ⊤ from fun htop ↦ by
        rw [htop, add_top] at h1; exact hg₀_ord_nt w hwR h1.symm)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hg₀_ord_nt w hwR)
      have h1' : (m : ℕ∞) + (k : ℕ∞) = (m : ℕ∞) := by rwa [hk, hm]
      have hg₁_ord_ne' : (k : ℕ∞) ≠ 0 := by rwa [hk]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hg₁_ord_ne')
      have heq_nat : m + k = m := by exact_mod_cast h1'
      omega
    · exact hg₁_sph w (mem_sphere_zero_iff_norm.mpr heq) hgw
  have hquot_an : AnalyticOnNhd ℂ (fun z ↦ f₀ z / g₁ z) (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦
    (hf₀_an z (Metric.closedBall_subset_ball hR hz)).div
      (hg₁_an z (Metric.closedBall_subset_ball hR₁_gt1 hz)) (hg₁_ne_cl z hz)
  have hquot_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f₀ z / g₁ z‖ = 1 := fun z hz ↦ by
    have hz_cl := Metric.sphere_subset_closedBall hz
    rw [norm_div, hs₀ z hz, hg₀_B1 z hz_cl, norm_mul,
      Complex.norm_blaschkeProduct_eq_one 1
        (fun _ ha ↦ mem_ball_zero_iff.mp (Multiset.mem_filter.mp ha).2) hz,
      one_mul, div_self (norm_ne_zero_iff.mpr (hg₁_ne_cl z hz_cl))]
  obtain ⟨u, A, hA, hquot_B⟩ :=
    exists_blaschkeProduct_eq_of_analyticOnNhd_closedBall_of_norm_eq_one hquot_an hquot_sph
  obtain ⟨c, hc⟩ := eq_circle_mul_blaschkeProduct_of_eqOn_norm_tangent_sphere u 1 (A₂ := A_in) hA
    (fun _ ha ↦ mem_ball_zero_iff.mp (Multiset.mem_filter.mp ha).2) hρ fun z hz ↦ by
      have hz_cl := htan_sub hz
      have h1 : f₀ z = Complex.blaschkeProduct u A z * g₁ z :=
        (div_eq_iff (hg₁_ne_cl z hz_cl)).mp (hquot_B z hz_cl)
      have h2 := congrArg norm h1
      rw [norm_mul, ht₀ z hz, hg₀_B1 z hz_cl, norm_mul] at h2
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (hg₁_ne_cl z hz_cl)) h2.symm
  refine ⟨c, fun z hz ↦ ?_⟩
  have hz_cl := Metric.ball_subset_closedBall hz
  have h1 : f₀ z = Complex.blaschkeProduct u A z * g₁ z :=
    (div_eq_iff (hg₁_ne_cl z hz_cl)).mp (hquot_B z hz_cl)
  rw [hf₀_eq z, hg₀_eq z, h1, hg₀_B1 z hz_cl, hc z hz]; ring

theorem eq_const_mul_of_blaschke_param_on_reflected_circle
    {f₁ g₁ : ℂ → ℂ} (hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1))
    (hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) 1))
    {r₁ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    {C₂' C₂'' : EuclideanGeometry.Sphere ℂ}
    (hC₂' : SphereContainedInUnitDisc C₂') (hC₂''_pos : 0 < C₂''.radius)
    (hC₂'_ge : ∀ w ∈ (C₂' : Set ℂ), r₁ ≤ ‖w‖)
    (hC₂''_im : (C₂'' : Set ℂ) =
      (fun w : ℂ ↦ ((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w)⁻¹) '' (C₂' : Set ℂ))
    (hnorm₂' : ∀ w ∈ (C₂' : Set ℂ), ‖f₁ w‖ = ‖g₁ w‖)
    (u₁ u₂ : Circle) {A₁ A₂ : Multiset ℂ}
    (hA₁ : Complex.IsUnitDiscBlaschkeZeros A₁) (hA₂ : Complex.IsUnitDiscBlaschkeZeros A₂)
    (hparam : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (∀ a ∈ A₁, starRingEnd ℂ a * (w / (r₁ : ℂ)) ≠ 1) →
      (∀ b ∈ A₂, starRingEnd ℂ b * (w / (r₁ : ℂ)) ≠ 1) →
      Complex.blaschkeProduct u₁ A₁ (w / (r₁ : ℂ)) * f₁ w =
        Complex.blaschkeProduct u₂ A₂ (w / (r₁ : ℂ)) * g₁ w)
    (hB_step : (∀ ζ ∈ (C₂'' : Set ℂ),
        ‖Complex.blaschkeProduct u₁ A₁ (ζ / (r₁ : ℂ))‖ =
          ‖Complex.blaschkeProduct u₂ A₂ (ζ / (r₁ : ℂ))‖) →
      ∃ c : Circle, ∀ w ∈ Metric.ball (0 : ℂ) r₁,
        Complex.blaschkeProduct u₁ A₁ (w / (r₁ : ℂ)) =
          (c : ℂ) * Complex.blaschkeProduct u₂ A₂ (w / (r₁ : ℂ))) :
    ∃ c : Circle, ∀ w ∈ Metric.ball (0 : ℂ) 1, f₁ w = (c : ℂ) * g₁ w := by
  classical
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.1.ne'
  have hcl_sub := closedBall_subset_ball_zero_one hC₂'
  by_cases hf₁_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1, f₁ w = 0
  · refine ⟨1, fun w hw ↦ ?_⟩
    have hg₁_c2 : ∀ z ∈ (C₂' : Set ℂ), g₁ z = 0 := fun z hz ↦
      norm_eq_zero.mp (by
        rw [← hnorm₂' z hz, hf₁_zero z (sphere_subset_ball_zero_one hC₂' hz), norm_zero])
    obtain ⟨z₀, hz₀_cl, hz₀_acc⟩ :=
      (sphere_infinite C₂' hC₂'.1).exists_accPt_of_subset_isCompact
        (isCompact_closedBall C₂'.center C₂'.radius) Metric.sphere_subset_closedBall
    rw [accPt_iff_frequently_nhdsNE] at hz₀_acc
    have hg₁_zero := hg₁_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (hcl_sub hz₀_cl)
      (hz₀_acc.mono fun z hz ↦ hg₁_c2 z hz) hw
    simp [hf₁_zero w hw, hg₁_zero]
  · push Not at hf₁_zero; obtain ⟨w₀, hw₀_ball, hw₀_ne⟩ := hf₁_zero
    let D := MeromorphicOn.divisor f₁ (Metric.closedBall C₂'.center C₂'.radius)
    let Z_f : Set ℂ := (D.finiteSupport (isCompact_closedBall C₂'.center C₂'.radius)).toFinset
    have hZf_fin : Z_f.Finite := Finset.finite_toSet _
    have hf₁_nz_of_notMem : ∀ w ∈ (C₂' : Set ℂ), w ∉ Z_f → f₁ w ≠ 0 := by
      intro w hw hwZ hfw0
      have hw_cl := Metric.sphere_subset_closedBall hw
      have hord_nt : analyticOrderAt f₁ w ≠ ⊤ := fun htop ↦
        hw₀_ne (hf₁_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected (hcl_sub hw_cl)
          (analyticOrderAt_eq_top.mp htop) hw₀_ball)
      have hf₁_cl : AnalyticOnNhd ℂ f₁ (Metric.closedBall C₂'.center C₂'.radius) :=
        hf₁_an.mono hcl_sub
      have hord_ne0 : analyticOrderAt f₁ w ≠ 0 :=
        mt (AnalyticAt.analyticOrderAt_eq_zero (hf₁_an w (hcl_sub hw_cl))).mp (not_not.mpr hfw0)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_nt
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
        rw [← hk] at hord_ne0; exact_mod_cast hord_ne0)
      have hDw_ne : D w ≠ 0 := by
        dsimp [D]; rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁_cl hw_cl, ← hk]; simp; omega
      exact hwZ (Finset.mem_coe.mpr
        ((D.finiteSupport (isCompact_closedBall C₂'.center C₂'.radius)).mem_toFinset.mpr hDw_ne))
    let P_set : Set ℂ :=
      (((A₁ + A₂).filter (· ≠ 0)).map fun a ↦ (r₁ : ℂ) * (starRingEnd ℂ a)⁻¹).toFinset
    have hP_fin : P_set.Finite := Finset.finite_toSet _
    let refl : ℂ → ℂ := fun w ↦ ((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w)⁻¹
    let F_bad : Set ℂ := refl '' (Z_f ∪ P_set)
    have hF_fin : F_bad.Finite := (hZf_fin.union hP_fin).image refl
    have hB_off_F : ∀ ζ ∈ (C₂'' : Set ℂ) \ F_bad,
        ‖Complex.blaschkeProduct u₁ A₁ (ζ / (r₁ : ℂ))‖ =
          ‖Complex.blaschkeProduct u₂ A₂ (ζ / (r₁ : ℂ))‖ := by
      rintro ζ ⟨hζ_c2'', hζ_notF⟩
      rcases hC₂''_im.subset hζ_c2'' with ⟨w, hw_c2', rfl⟩
      have hw_not_bad : w ∉ Z_f ∪ P_set := fun hm ↦ hζ_notF (Set.mem_image_of_mem refl hm)
      have hw_nz : w ≠ 0 := norm_ne_zero_iff.mp (by linarith [hr₁.1, hC₂'_ge w hw_c2'])
      have hden_ok : ∀ {A : Multiset ℂ}, (∀ a ∈ A, a ∈ A₁ + A₂) →
          ∀ a ∈ A, starRingEnd ℂ a * (w / (r₁ : ℂ)) ≠ 1 := by
        intro A hsub a ha h1
        have ha0 : a ≠ 0 := fun ha0 ↦ by simp [ha0] at h1
        have hw_eq : w = (r₁ : ℂ) * (starRingEnd ℂ a)⁻¹ := by
          have hca : starRingEnd ℂ a ≠ 0 := fun h ↦ ha0 (by simpa using congrArg (starRingEnd ℂ) h)
          calc w = (starRingEnd ℂ a * (w / (r₁ : ℂ))) * ((r₁ : ℂ) * (starRingEnd ℂ a)⁻¹) := by
                field_simp [hr₁_ne, hca]
            _ = 1 * ((r₁ : ℂ) * (starRingEnd ℂ a)⁻¹) := by rw [h1]
            _ = (r₁ : ℂ) * (starRingEnd ℂ a)⁻¹ := one_mul _
        exact hw_not_bad (Or.inr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨hsub a ha, ha0⟩, hw_eq.symm⟩))))
      have heq_w := hparam w (sphere_subset_ball_zero_one hC₂' hw_c2')
        (hden_ok fun _ ha ↦ Multiset.mem_add.mpr (Or.inl ha))
        (hden_ok fun _ hb ↦ Multiset.mem_add.mpr (Or.inr hb))
      have hmod_w := congrArg norm heq_w
      rw [norm_mul, norm_mul, hnorm₂' w hw_c2'] at hmod_w
      have hBw_eq : ‖Complex.blaschkeProduct u₁ A₁ (w / (r₁ : ℂ))‖ =
          ‖Complex.blaschkeProduct u₂ A₂ (w / (r₁ : ℂ))‖ :=
        mul_right_cancel₀ (norm_ne_zero_iff.mpr (by
          rw [← norm_ne_zero_iff, ← hnorm₂' w hw_c2', norm_ne_zero_iff]
          exact hf₁_nz_of_notMem w hw_c2' (fun hm ↦ hw_not_bad (Or.inl hm)))) hmod_w
      have hζ_div : refl w / (r₁ : ℂ) = (starRingEnd ℂ (w / (r₁ : ℂ)))⁻¹ := by
        dsimp [refl]; push_cast
        rw [map_div₀, Complex.conj_ofReal, inv_div]; field_simp [hr₁_ne]
      rw [hζ_div, Complex.blaschkeProduct_inv_conj u₁ A₁ (div_ne_zero hw_nz hr₁_ne),
        Complex.blaschkeProduct_inv_conj u₂ A₂ (div_ne_zero hw_nz hr₁_ne),
        norm_inv, norm_inv, Complex.norm_conj, Complex.norm_conj, hBw_eq]
    have hB_on_c2'' : ∀ ζ ∈ (C₂'' : Set ℂ),
        ‖Complex.blaschkeProduct u₁ A₁ (ζ / (r₁ : ℂ))‖ =
          ‖Complex.blaschkeProduct u₂ A₂ (ζ / (r₁ : ℂ))‖ := by
      intro ζ hζ
      have hζ_le : ‖ζ‖ ≤ r₁ := by
        rcases hC₂''_im.subset hζ with ⟨w, hw, rfl⟩
        have hw_ge := hC₂'_ge w hw; have hw_pos : 0 < ‖w‖ := hr₁.1.trans_le hw_ge
        push_cast
        rw [norm_mul, Complex.norm_pow, Complex.norm_of_nonneg hr₁.1.le, norm_inv,
          Complex.norm_conj, sq, mul_assoc]
        exact mul_le_of_le_one_right hr₁.1.le ((div_le_one hw_pos).mpr hw_ge)
      have hB_cont : ∀ {u : Circle} {A : Multiset ℂ}, Complex.IsUnitDiscBlaschkeZeros A →
          ContinuousAt (fun z : ℂ ↦ ‖Complex.blaschkeProduct u A (z / (r₁ : ℂ))‖) ζ := by
        intro u A hA
        have hζ_cl : ζ / (r₁ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hr₁.1.le]
          exact (div_le_one hr₁.1).mpr hζ_le
        have hdiv_cont : ContinuousAt (fun z : ℂ ↦ z / (r₁ : ℂ)) ζ :=
          (continuous_id.div_const (r₁ : ℂ)).continuousAt
        have h1 : ContinuousAt (Complex.blaschkeProduct u A) (ζ / (r₁ : ℂ)) :=
          (Complex.analyticOnNhd_blaschkeProduct_closedBall u hA (ζ / (r₁ : ℂ)) hζ_cl).continuousAt
        exact (h1.comp_of_eq hdiv_cont rfl).norm
      have hacc : (𝓝[(C₂'' : Set ℂ) \ F_bad] ζ).NeBot := by
        have hne_nhds : (𝓝[Metric.sphere C₂''.center C₂''.radius \ {ζ}] ζ).NeBot :=
          circle_nhdsWithin_diff_singleton_neBot hC₂''_pos hζ
        have hclosed : IsClosed (F_bad \ {ζ}) := (hF_fin.subset Set.sdiff_subset).isClosed
        have hmem_nhds : (F_bad \ {ζ})ᶜ ∈ 𝓝 ζ :=
          hclosed.compl_mem_nhds (fun h ↦ h.2 rfl)
        have hmono : 𝓝[(C₂'' : Set ℂ) \ {ζ}] ζ ≤ 𝓝[(C₂'' : Set ℂ) \ F_bad] ζ := by
          rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
          filter_upwards [hmem_nhds] with x hx hx_mem
          exact ⟨hx_mem.1, fun hxF ↦ hx ⟨hxF, hx_mem.2⟩⟩
        exact hne_nhds.mono hmono
      exact tendsto_nhds_unique ((hB_cont hA₁).tendsto.mono_left nhdsWithin_le_nhds)
        (((hB_cont hA₂).tendsto.mono_left nhdsWithin_le_nhds).congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx; exact (hB_off_F x hx).symm))
    obtain ⟨c, hc⟩ := hB_step hB_on_c2''
    let Φ₂ : ℂ → ℂ := fun w ↦ Complex.blaschkeProduct u₂ A₂ (w / (r₁ : ℂ))
    have hΦ₂_cont : ContinuousOn Φ₂ (Metric.ball (0 : ℂ) r₁) := by
      have hmaps : Set.MapsTo (fun w : ℂ ↦ w / (r₁ : ℂ))
          (Metric.ball (0 : ℂ) r₁) (Metric.closedBall (0 : ℂ) 1) := fun w hw ↦ by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hr₁.1.le]
        exact ((div_lt_one hr₁.1).mpr (mem_ball_zero_iff.mp hw)).le
      exact ((Complex.analyticOnNhd_blaschkeProduct_closedBall u₂ hA₂).continuousOn).comp
        (continuous_id.div_const (r₁ : ℂ)).continuousOn hmaps
    have hU_ne : (Metric.ball (0 : ℂ) r₁ ∩ {w | Φ₂ w ≠ 0}).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hB2_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.blaschkeProduct u₂ A₂ z = 0 := by
        intro z hz
        have hw : (r₁ : ℂ) * z ∈ Metric.ball (0 : ℂ) r₁ := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr₁.1.le]
          exact mul_lt_of_lt_one_right hr₁.1 (mem_ball_zero_iff.mp hz)
        by_contra hnz
        have hmem : (r₁ : ℂ) * z ∈ Metric.ball (0 : ℂ) r₁ ∩ {w | Φ₂ w ≠ 0} := ⟨hw, by
          dsimp [Φ₂]; rwa [mul_div_cancel_left₀ _ hr₁_ne]⟩
        rw [hempty] at hmem; exact hmem
      have hB2_1 : Complex.blaschkeProduct u₂ A₂ 1 = 0 := by
        let seq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
        have hseq_ball : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          constructor <;> nlinarith [one_div_pos.mpr hpos, mul_one_div_cancel hpos.ne']
        have hseq_cl : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦
          Metric.ball_subset_closedBall (hseq_ball n)
        have ht_real : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 (1 : ℝ)) := by
          have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
              fun n ↦ by dsimp; push_cast; ring
          simpa using tendsto_const_nhds.sub h0
        have ht : Filter.Tendsto seq Filter.atTop (𝓝 (1 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).comp ht_real
        have hlim := ((Complex.analyticOnNhd_blaschkeProduct_closedBall
          u₂ hA₂).continuousOn.continuousWithinAt
            (mem_closedBall_zero_iff.mpr norm_one.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ht
            (Filter.Eventually.of_forall hseq_cl))
        have hzero : Filter.Tendsto (Complex.blaschkeProduct u₂ A₂ ∘ seq)
            Filter.atTop (𝓝 (0 : ℂ)) :=
          tendsto_const_nhds.congr fun n ↦ (hB2_ball (seq n) (hseq_ball n)).symm
        exact tendsto_nhds_unique hlim hzero
      have h1 := Complex.norm_blaschkeProduct_eq_one u₂ hA₂
        (mem_sphere_zero_iff_norm.mpr norm_one)
      rw [hB2_1, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨c⁻¹, eqOn_ball_of_eqOn_open (c := ((c⁻¹ : Circle) : ℂ)) hf₁_an hg₁_an
      (hΦ₂_cont.isOpen_inter_preimage isOpen_ball isOpen_ne)
      (Set.inter_subset_left.trans (Metric.ball_subset_ball hr₁.2.le)) hU_ne fun w hw ↦ ?_⟩
    have hw_div : w / (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr₁.1.le]
      exact (div_lt_one hr₁.1).mpr (mem_ball_zero_iff.mp hw.1)
    have h1 := hparam w (Metric.ball_subset_ball hr₁.2.le hw.1)
      (fun a ha hcon ↦ Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA₁ ha
        (Metric.ball_subset_closedBall hw_div) (sub_eq_zero.mpr hcon.symm))
      (fun b hb hcon ↦ Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA₂ hb
        (Metric.ball_subset_closedBall hw_div) (sub_eq_zero.mpr hcon.symm))
    change Complex.blaschkeProduct u₁ A₁ (w / (r₁ : ℂ)) * f₁ w = Φ₂ w * g₁ w at h1
    rw [hc w hw.1] at h1
    have h2 : Φ₂ w * ((c : ℂ) * f₁ w) = Φ₂ w * g₁ w := by linear_combination h1
    have h3 : (c : ℂ) * f₁ w = g₁ w := mul_left_cancel₀ hw.2 h2
    have hcinv : ((c⁻¹ : Circle) : ℂ) = (c : ℂ)⁻¹ := Circle.coe_inv c
    calc f₁ w = ((c : ℂ)⁻¹ * (c : ℂ)) * f₁ w := by
          rw [inv_mul_cancel₀ (Circle.coe_ne_zero c), one_mul]
      _ = (c : ℂ)⁻¹ * ((c : ℂ) * f₁ w) := by rw [mul_assoc]
      _ = ((c⁻¹ : Circle) : ℂ) * g₁ w := by rw [hcinv, h3]

end TangentBlaschkeRigidity

end Papers.arxiv_2403_16255
