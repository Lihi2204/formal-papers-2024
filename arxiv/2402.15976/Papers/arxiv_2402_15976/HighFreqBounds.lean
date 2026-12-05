module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.LowFreqBounds

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.IteratedGradient.Contraction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# High-Frequency Sobolev Tail Bound

This module proves via $2d$-fold weak directional integration by parts that for any compactly
supported Sobolev source $f \in \mathcal{C}_{M,d}$ ($d \ge 1$, $4d > n$), the high-frequency
Fourier tail $I_2(s) = \int_{\|\xi\| > s} \|\widehat{f}(\xi)\|^2\,d\xi$ satisfies the
polynomial decay estimate
$$I_2(s) \le C\,\frac{M^2}{s^{4d - n}} \qquad (s > 0),$$
where $C = \mathrm{fourierGeomConst}\;n\;R = |\mathbb{S}^{n-1}|\,|B_R| > 0$ depends only on $n$
and $R$.

## Main declarations

* `Papers.arxiv_2402_15976.highFreqIntegral_tail_bound`: high-frequency Sobolev tail bound
  $I_2(s) \le C M^2 / s^{4d - n}$ for $f \in \mathcal{C}_{M,d}$ when $d \ge 1$ and $4d > n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* Lemma 3.2, `\label{lem3.8}` and `\label{I_2}` (`main.tex:305-350`) —
  `highFreqIntegral_tail_bound`.

## Formalization Notes

In `main.tex:305-312`, the standing regularity-dimension condition $4d > n$
from `main.tex:187` is implicitly carried so that $\int_s^{+\infty} k^{n - 1 - 4d}\,dk$
converges with $4d - n > 0$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Real Topology

/-! ### Weak Directional Integration by Parts and High-Frequency Tail Bound -/

private lemma integral_iterate_lineDerivCLM_mul_wkp_value {n : ℕ} :
    ∀ (m : ℕ) (w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 (m + 1))
      (v : EuclideanSpace ℝ (Fin n))
      (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
      (∫ x : EuclideanSpace ℝ (Fin n),
          (((TestFunction.lineDerivCLM ℝ v)^[m + 1] φ :
            𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
            EuclideanSpace ℝ (Fin n) → ℝ) x *
            TauCeti.Wkp.value (m + 1) w x) =
        (-1 : ℝ) ^ (m + 1) *
          ∫ x : EuclideanSpace ℝ (Fin n),
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
              TauCeti.IteratedGradient.fullContractL m v
                (TauCeti.Wkp.iteratedGradient m w x)
  | 0, w, v, φ => by
      have hw := (TauCeti.Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v
      have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul φ
      simp only [smul_eq_mul, TauCeti.IteratedGradient.fullContractL_zero] at hibp ⊢
      rw [Function.iterate_one, pow_one, neg_one_mul]
      have hdφ : ∀ x, ((TestFunction.lineDerivCLM ℝ v φ :
          𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
          EuclideanSpace ℝ (Fin n) → ℝ) x = lineDeriv ℝ (φ : _ → ℝ) x v := fun x ↦
        TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top
      simp_rw [hdφ, innerSL_apply_apply]
      simp_rw [innerSL_apply_apply] at hibp
      rw [hibp]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm])
  | m + 1, w, v, φ => by
      let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := TestFunction.lineDerivCLM ℝ v φ
      have hiter : (TestFunction.lineDerivCLM ℝ v)^[m + 1 + 1] φ =
          (TestFunction.lineDerivCLM ℝ v)^[m + 1] ψ := Function.iterate_succ_apply _ (m + 1) φ
      rw [hiter, TauCeti.Wkp.value_succ]
      rw [integral_iterate_lineDerivCLM_mul_wkp_value m (TauCeti.Wkp.lowerOrder (m + 1) w) v ψ]
      have hw := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient m w).hasWeakLineDerivOn v).clm_comp
        (TauCeti.IteratedGradient.fullContractL m v)
      have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hdφ : ∀ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x = lineDeriv ℝ (φ : _ → ℝ) x v :=
        fun _ ↦ TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top
      simp only [smul_eq_mul] at hibp
      simp_rw [hdφ]
      rw [hibp]
      have hsucc : ∀ x, TauCeti.IteratedGradient.fullContractL m v
            (TauCeti.Wkp.iteratedGradient (m + 1) w x v) =
          TauCeti.IteratedGradient.fullContractL (m + 1) v
            (TauCeti.Wkp.iteratedGradient (m + 1) w x) := fun _ ↦ by
        rw [TauCeti.IteratedGradient.fullContractL_succ]; rfl
      simp_rw [hsucc]
      rw [pow_succ]
      ring

private lemma iterate_two_lineDerivCLM_cos_sin_on_ball {n : ℕ}
    {r₁ r : ℝ} {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    ∀ (d : ℕ) (a : ℝ)
      (φc φs : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁,
        (φc : EuclideanSpace ℝ (Fin n) → ℝ) y = a * Real.cos ⟪r • θ, y⟫_ℝ) →
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁,
        (φs : EuclideanSpace ℝ (Fin n) → ℝ) y = a * Real.sin ⟪r • θ, y⟫_ℝ) →
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁,
        (((TestFunction.lineDerivCLM ℝ θ)^[2 * d] φc : _) : _ → ℝ) y =
          ((-r ^ 2) ^ d * a) * Real.cos ⟪r • θ, y⟫_ℝ ∧
        (((TestFunction.lineDerivCLM ℝ θ)^[2 * d] φs : _) : _ → ℝ) y =
          ((-r ^ 2) ^ d * a) * Real.sin ⟪r • θ, y⟫_ℝ
  | 0, a, φc, φs, hc, hs, y, hy => by
      simp [hc y hy, hs y hy]
  | d + 1, a, φc, φs, hc, hs, y, hy => by
      let E := EuclideanSpace ℝ (Fin n)
      let Dθ : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ θ
      have hθθ : ⟪r • θ, θ⟫_ℝ = r := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
      have hray : ∀ z : E, Continuous (fun t : ℝ ↦ z + t • θ) := fun z ↦
        continuous_const.add (continuous_smul.comp (continuous_id.prodMk continuous_const))
      have hd1_c : ∀ z ∈ Metric.ball (0 : E) r₁,
          (Dθ φc : E → ℝ) z = (-a * r) * Real.sin ⟪r • θ, z⟫_ℝ := by
        intro z hz
        rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top]
        have heq_t : (fun t : ℝ ↦ (φc : E → ℝ) (z + t • θ)) =ᶠ[𝓝 0]
            fun t : ℝ ↦ a * Real.cos ⟪r • θ, z + t • θ⟫_ℝ := by
          filter_upwards [(hray z).continuousAt.preimage_mem_nhds
            (by simpa using Metric.isOpen_ball.mem_nhds hz)] with t ht
          exact hc (z + t • θ) ht
        have hd_cos : HasDerivAt (fun t : ℝ ↦ a * Real.cos ⟪r • θ, z + t • θ⟫_ℝ)
            ((-a * r) * Real.sin ⟪r • θ, z⟫_ℝ) 0 := by
          have hlin : ∀ t : ℝ, ⟪r • θ, z + t • θ⟫_ℝ = ⟪r • θ, z⟫_ℝ + t * r := fun t ↦ by
            rw [inner_add_right, real_inner_smul_right, hθθ]
          simp_rw [hlin]
          have h1 := ((Real.hasDerivAt_cos (⟪r • θ, z⟫_ℝ + (0 : ℝ) * r)).comp 0
            ((hasDerivAt_const (0 : ℝ) ⟪r • θ, z⟫_ℝ).fun_add
              ((hasDerivAt_id 0).mul_const r))).const_mul a
          exact h1.congr_deriv (by simp; ring)
        exact (hd_cos.congr_of_eventuallyEq heq_t).deriv
      have hd1_s : ∀ z ∈ Metric.ball (0 : E) r₁,
          (Dθ φs : E → ℝ) z = (a * r) * Real.cos ⟪r • θ, z⟫_ℝ := by
        intro z hz
        rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top]
        have heq_t : (fun t : ℝ ↦ (φs : E → ℝ) (z + t • θ)) =ᶠ[𝓝 0]
            fun t : ℝ ↦ a * Real.sin ⟪r • θ, z + t • θ⟫_ℝ := by
          filter_upwards [(hray z).continuousAt.preimage_mem_nhds
            (by simpa using Metric.isOpen_ball.mem_nhds hz)] with t ht
          exact hs (z + t • θ) ht
        have hd_sin : HasDerivAt (fun t : ℝ ↦ a * Real.sin ⟪r • θ, z + t • θ⟫_ℝ)
            ((a * r) * Real.cos ⟪r • θ, z⟫_ℝ) 0 := by
          have hlin : ∀ t : ℝ, ⟪r • θ, z + t • θ⟫_ℝ = ⟪r • θ, z⟫_ℝ + t * r := fun t ↦ by
            rw [inner_add_right, real_inner_smul_right, hθθ]
          simp_rw [hlin]
          have h1 := ((Real.hasDerivAt_sin (⟪r • θ, z⟫_ℝ + (0 : ℝ) * r)).comp 0
            ((hasDerivAt_const (0 : ℝ) ⟪r • θ, z⟫_ℝ).fun_add
              ((hasDerivAt_id 0).mul_const r))).const_mul a
          exact h1.congr_deriv (by simp; ring)
        exact (hd_sin.congr_of_eventuallyEq heq_t).deriv
      have hd2_c : ∀ z ∈ Metric.ball (0 : E) r₁,
          (Dθ (Dθ φc) : E → ℝ) z = ((-r ^ 2) * a) * Real.cos ⟪r • θ, z⟫_ℝ := by
        intro z hz
        rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top]
        have heq_t : (fun t : ℝ ↦ (Dθ φc : E → ℝ) (z + t • θ)) =ᶠ[𝓝 0]
            fun t : ℝ ↦ (-a * r) * Real.sin ⟪r • θ, z + t • θ⟫_ℝ := by
          filter_upwards [(hray z).continuousAt.preimage_mem_nhds
            (by simpa using Metric.isOpen_ball.mem_nhds hz)] with t ht
          exact hd1_c (z + t • θ) ht
        have hd_sin : HasDerivAt (fun t : ℝ ↦ (-a * r) * Real.sin ⟪r • θ, z + t • θ⟫_ℝ)
            (((-r ^ 2) * a) * Real.cos ⟪r • θ, z⟫_ℝ) 0 := by
          have hlin : ∀ t : ℝ, ⟪r • θ, z + t • θ⟫_ℝ = ⟪r • θ, z⟫_ℝ + t * r := fun t ↦ by
            rw [inner_add_right, real_inner_smul_right, hθθ]
          simp_rw [hlin]
          have h1 := ((Real.hasDerivAt_sin (⟪r • θ, z⟫_ℝ + (0 : ℝ) * r)).comp 0
            ((hasDerivAt_const (0 : ℝ) ⟪r • θ, z⟫_ℝ).fun_add
              ((hasDerivAt_id 0).mul_const r))).const_mul (-a * r)
          exact h1.congr_deriv (by simp; ring)
        exact (hd_sin.congr_of_eventuallyEq heq_t).deriv
      have hd2_s : ∀ z ∈ Metric.ball (0 : E) r₁,
          (Dθ (Dθ φs) : E → ℝ) z = ((-r ^ 2) * a) * Real.sin ⟪r • θ, z⟫_ℝ := by
        intro z hz
        rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top]
        have heq_t : (fun t : ℝ ↦ (Dθ φs : E → ℝ) (z + t • θ)) =ᶠ[𝓝 0]
            fun t : ℝ ↦ (a * r) * Real.cos ⟪r • θ, z + t • θ⟫_ℝ := by
          filter_upwards [(hray z).continuousAt.preimage_mem_nhds
            (by simpa using Metric.isOpen_ball.mem_nhds hz)] with t ht
          exact hd1_s (z + t • θ) ht
        have hd_cos : HasDerivAt (fun t : ℝ ↦ (a * r) * Real.cos ⟪r • θ, z + t • θ⟫_ℝ)
            (((-r ^ 2) * a) * Real.sin ⟪r • θ, z⟫_ℝ) 0 := by
          have hlin : ∀ t : ℝ, ⟪r • θ, z + t • θ⟫_ℝ = ⟪r • θ, z⟫_ℝ + t * r := fun t ↦ by
            rw [inner_add_right, real_inner_smul_right, hθθ]
          simp_rw [hlin]
          have h1 := ((Real.hasDerivAt_cos (⟪r • θ, z⟫_ℝ + (0 : ℝ) * r)).comp 0
            ((hasDerivAt_const (0 : ℝ) ⟪r • θ, z⟫_ℝ).fun_add
              ((hasDerivAt_id 0).mul_const r))).const_mul (a * r)
          exact h1.congr_deriv (by simp; ring)
        exact (hd_cos.congr_of_eventuallyEq heq_t).deriv
      obtain ⟨ihc, ihs⟩ := iterate_two_lineDerivCLM_cos_sin_on_ball hθ d ((-r ^ 2) * a)
        (Dθ (Dθ φc)) (Dθ (Dθ φs)) hd2_c hd2_s y hy
      have hadd : 2 * (d + 1) = 2 * d + 2 := by omega
      have hit_c : (Dθ^[2 * (d + 1)] φc) = Dθ^[2 * d] (Dθ (Dθ φc)) := by
        rw [hadd, Function.iterate_add_apply]; rfl
      have hit_s : (Dθ^[2 * (d + 1)] φs) = Dθ^[2 * d] (Dθ (Dθ φs)) := by
        rw [hadd, Function.iterate_add_apply]; rfl
      rw [hit_c, hit_s]
      change (Dθ^[2 * d] (Dθ (Dθ φc)) : E → ℝ) y = _ ∧ (Dθ^[2 * d] (Dθ (Dθ φs)) : E → ℝ) y = _
      rw [ihc, ihs, pow_succ]
      exact ⟨by ring, by ring⟩

private lemma norm_angularFourier_sq_le_of_memSourceClass {n : ℕ}
    {R M : ℝ} {d : ℕ} (hR : 0 < R) (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemSourceClass R M d f)
    {r : ℝ} (hr : 0 < r) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖angularFourier f (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2 ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 R)) * M ^ 2 /
        r ^ (4 * d) := by
  let E := EuclideanSpace ℝ (Fin n)
  let U := ballOpens n R
  obtain ⟨hf_int, -, -⟩ := memLp_and_integral_norm_sq_le_of_memSourceClass hf
  rcases memSourceClass_iff.mp hf with ⟨hsupp, wRe, wIm, hRe, hIm, hnorm⟩
  -- Choose `0 < r₀ < r₁ < r₂ < R` with `tsupport f ⊆ closedBall 0 r₀`.
  have hK : IsCompact (tsupport f) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport f)
      (hsupp.trans Metric.ball_subset_closedBall)
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hsupp_r₀⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ tsupport f ⊆ Metric.closedBall 0 r₀ := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < R := by simpa using hsupp hx₀
      refine ⟨max ‖x₀‖ (R / 2), by positivity, max_lt hx₀_lt (half_lt_self hR), fun x hx ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      exact (hmax hx).trans (le_max_left _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨R / 2, half_pos hR, half_lt_self hR, by simp [hne]⟩
  let r₁ : ℝ := (r₀ + R) / 2
  let r₂ : ℝ := (r₁ + R) / 2
  have hr₀₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := hr₀_pos.trans hr₀₁
  have hr₁₂ : r₁ < r₂ := by dsimp [r₂, r₁]; linarith
  have hr₂R : r₂ < R := by dsimp [r₂, r₁]; linarith
  let χ : ContDiffBump (0 : E) := ⟨r₁, r₂, hr₁_pos, hr₁₂⟩
  let ξ : E := r • (θ : E)
  have hθ_norm : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  let φc : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun y ↦ χ y * Real.cos ⟪ξ, y⟫_ℝ,
      χ.contDiff.mul (Real.contDiff_cos.comp (innerSL ℝ ξ).contDiff),
      χ.hasCompactSupport.mul_right, subset_univ _⟩
  let φs : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun y ↦ χ y * Real.sin ⟪ξ, y⟫_ℝ,
      χ.contDiff.mul (Real.contDiff_sin.comp (innerSL ℝ ξ).contDiff),
      χ.hasCompactSupport.mul_right, subset_univ _⟩
  have hφc_ball : ∀ y ∈ Metric.ball (0 : E) r₁,
      (φc : E → ℝ) y = 1 * Real.cos ⟪ξ, y⟫_ℝ := fun y hy ↦ by
    change χ y * Real.cos ⟪ξ, y⟫_ℝ = 1 * Real.cos ⟪ξ, y⟫_ℝ
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have hφs_ball : ∀ y ∈ Metric.ball (0 : E) r₁,
      (φs : E → ℝ) y = 1 * Real.sin ⟪ξ, y⟫_ℝ := fun y hy ↦ by
    change χ y * Real.sin ⟪ξ, y⟫_ℝ = 1 * Real.sin ⟪ξ, y⟫_ℝ
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  let m : ℕ := 2 * d - 1
  have hm : m + 1 = 2 * d := Nat.sub_add_cancel (by omega)
  revert wRe wIm hRe hIm hnorm
  rw [← hm]
  intro wRe wIm hRe hIm hnorm
  have hf_zero_out : ∀ x ∉ Metric.closedBall (0 : E) r₀, f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp_r₀ hmem)
  have hvol_top : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  -- Componentwise weak-derivative integration by parts for `cos` and `sin`.
  have hibp_part : ∀ (w : TauCeti.Wkp (volume : Measure E) ⊤ 2 (m + 1)) (fp : E → ℝ),
      Integrable fp volume →
      (TauCeti.Wkp.value (m + 1) w : E → ℝ) =ᵐ[
        (volume : Measure E).restrict ((⊤ : Opens E) : Set E)] fp →
      (∀ x ∉ Metric.closedBall (0 : E) r₀, fp x = 0) →
      ((-r ^ 2) ^ d) * (∫ x : E, fp x * Real.cos ⟪ξ, x⟫_ℝ) =
        (∫ x in Metric.ball (0 : E) R,
          Real.cos ⟪ξ, x⟫_ℝ *
            TauCeti.IteratedGradient.fullContractL m (θ : E)
              (TauCeti.Wkp.iteratedGradient m w x)) ∧
      ((-r ^ 2) ^ d) * (∫ x : E, fp x * Real.sin ⟪ξ, x⟫_ℝ) =
        (∫ x in Metric.ball (0 : E) R,
          Real.sin ⟪ξ, x⟫_ℝ *
            TauCeti.IteratedGradient.fullContractL m (θ : E)
              (TauCeti.Wkp.iteratedGradient m w x)) := by
    intro w fp hfp_int hval hfp_out
    have hval_vol : (TauCeti.Wkp.value (m + 1) w : E → ℝ) =ᵐ[volume] fp := by
      simpa [hvol_top] using hval
    have hgrad_out0 : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E),
        x ∈ (Metric.closedBall (0 : E) r₀)ᶜ →
          TauCeti.Wkp.iteratedGradient m w x = 0 := by
      refine TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen m w
        isClosed_closedBall.isOpen_compl ?_
      filter_upwards [hval] with x hx hxc
      rw [hx, hfp_out x hxc]
    have hgrad_out : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : E) r₀ →
        TauCeti.Wkp.iteratedGradient m w x = 0 := by
      simpa [hvol_top] using hgrad_out0
    have hsign : (-1 : ℝ) ^ (m + 1) = 1 := by
      rw [hm, pow_mul]; norm_num
    have hc_eq := integral_iterate_lineDerivCLM_mul_wkp_value m w (θ : E) φc
    have hs_eq := integral_iterate_lineDerivCLM_mul_wkp_value m w (θ : E) φs
    rw [hsign, one_mul] at hc_eq hs_eq
    have hlhs_c : (∫ x : E,
          (((TestFunction.lineDerivCLM ℝ (θ : E))^[m + 1] φc : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) x *
            TauCeti.Wkp.value (m + 1) w x) =
        ((-r ^ 2) ^ d) * ∫ x : E, fp x * Real.cos ⟪ξ, x⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hval_vol.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, hm]
      by_cases hxr : x ∈ Metric.closedBall (0 : E) r₀
      · have hxb1 : x ∈ Metric.ball (0 : E) r₁ :=
          mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hxr).trans_lt hr₀₁)
        have hit := (iterate_two_lineDerivCLM_cos_sin_on_ball hθ_norm d 1 φc φs
          hφc_ball hφs_ball x hxb1).1
        rw [hit]; ring
      · simp [hfp_out x hxr]
    have hlhs_s : (∫ x : E,
          (((TestFunction.lineDerivCLM ℝ (θ : E))^[m + 1] φs : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) x *
            TauCeti.Wkp.value (m + 1) w x) =
        ((-r ^ 2) ^ d) * ∫ x : E, fp x * Real.sin ⟪ξ, x⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hval_vol.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, hm]
      by_cases hxr : x ∈ Metric.closedBall (0 : E) r₀
      · have hxb1 : x ∈ Metric.ball (0 : E) r₁ :=
          mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hxr).trans_lt hr₀₁)
        have hit := (iterate_two_lineDerivCLM_cos_sin_on_ball hθ_norm d 1 φc φs
          hφc_ball hφs_ball x hxb1).2
        rw [hit]; ring
      · simp [hfp_out x hxr]
    have hrhs_c : (∫ x : E, (φc : E → ℝ) x *
          TauCeti.IteratedGradient.fullContractL m (θ : E)
            (TauCeti.Wkp.iteratedGradient m w x)) =
        ∫ x in Metric.ball (0 : E) R,
          Real.cos ⟪ξ, x⟫_ℝ *
            TauCeti.IteratedGradient.fullContractL m (θ : E)
              (TauCeti.Wkp.iteratedGradient m w x) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (hgrad_out.mono fun x hx ↦ ?_)
      by_cases hxr : x ∈ Metric.closedBall (0 : E) r₀
      · have hxb1 : x ∈ Metric.ball (0 : E) r₁ :=
          mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hxr).trans_lt hr₀₁)
        have hxbR : x ∈ Metric.ball (0 : E) R :=
          mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hxb1).trans (hr₁₂.trans hr₂R))
        dsimp only
        rw [Set.indicator_of_mem hxbR, hφc_ball x hxb1, one_mul]
      · dsimp only
        rw [hx hxr, map_zero, mul_zero]
        by_cases hxbR : x ∈ Metric.ball (0 : E) R <;> simp [hxbR, hx hxr]
    have hrhs_s : (∫ x : E, (φs : E → ℝ) x *
          TauCeti.IteratedGradient.fullContractL m (θ : E)
            (TauCeti.Wkp.iteratedGradient m w x)) =
        ∫ x in Metric.ball (0 : E) R,
          Real.sin ⟪ξ, x⟫_ℝ *
            TauCeti.IteratedGradient.fullContractL m (θ : E)
              (TauCeti.Wkp.iteratedGradient m w x) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (hgrad_out.mono fun x hx ↦ ?_)
      by_cases hxr : x ∈ Metric.closedBall (0 : E) r₀
      · have hxb1 : x ∈ Metric.ball (0 : E) r₁ :=
          mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hxr).trans_lt hr₀₁)
        have hxbR : x ∈ Metric.ball (0 : E) R :=
          mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hxb1).trans (hr₁₂.trans hr₂R))
        dsimp only
        rw [Set.indicator_of_mem hxbR, hφs_ball x hxb1, one_mul]
      · dsimp only
        rw [hx hxr, map_zero, mul_zero]
        by_cases hxbR : x ∈ Metric.ball (0 : E) R <;> simp [hxbR, hx hxr]
    exact ⟨by linarith [hc_eq, hlhs_c, hrhs_c], by linarith [hs_eq, hlhs_s, hrhs_s]⟩
  have hfRe_int : Integrable (fun x : E ↦ (f x).re) volume := Complex.reCLM.integrable_comp hf_int
  have hfIm_int : Integrable (fun x : E ↦ (f x).im) volume := Complex.imCLM.integrable_comp hf_int
  obtain ⟨hRe_c, hRe_s⟩ := hibp_part wRe (fun x ↦ (f x).re) hfRe_int hRe
    fun x hx ↦ by simp [hf_zero_out x hx]
  obtain ⟨hIm_c, hIm_s⟩ := hibp_part wIm (fun x ↦ (f x).im) hfIm_int hIm
    fun x hx ↦ by simp [hf_zero_out x hx]
  -- Assemble the complex directional-derivative representation of `angularFourier f ξ`.
  let gRe : E → ℝ := fun x ↦
    TauCeti.IteratedGradient.fullContractL m (θ : E) (TauCeti.Wkp.iteratedGradient m wRe x)
  let gIm : E → ℝ := fun x ↦
    TauCeti.IteratedGradient.fullContractL m (θ : E) (TauCeti.Wkp.iteratedGradient m wIm x)
  let G : E → ℂ := fun x ↦ (gRe x : ℂ) + (gIm x : ℂ) * Complex.I
  have hgRe_lp : MemLp gRe 2 volume := by
    have h0 : MemLp (TauCeti.Wkp.iteratedGradient m wRe) 2 volume := by
      simpa [hvol_top] using Lp.memLp (TauCeti.Wkp.iteratedGradient m wRe)
    exact (TauCeti.IteratedGradient.fullContractL m (θ : E)).comp_memLp' h0
  have hgIm_lp : MemLp gIm 2 volume := by
    have h0 : MemLp (TauCeti.Wkp.iteratedGradient m wIm) 2 volume := by
      simpa [hvol_top] using Lp.memLp (TauCeti.Wkp.iteratedGradient m wIm)
    exact (TauCeti.IteratedGradient.fullContractL m (θ : E)).comp_memLp' h0
  have hG_lp : MemLp G 2 (volume.restrict (Metric.ball 0 R)) :=
    (hgRe_lp.restrict (Metric.ball 0 R)).ofReal.add
      ((hgIm_lp.restrict (Metric.ball 0 R)).ofReal.mul_const Complex.I)
  have hfin_b : volume (Metric.ball (0 : E) R) < ⊤ := measure_ball_lt_top
  have : Fact (volume (Metric.ball (0 : E) R) < ⊤) := ⟨hfin_b⟩
  have hgRe_intB : IntegrableOn gRe (Metric.ball 0 R) volume :=
    (hgRe_lp.restrict (Metric.ball 0 R)).integrable one_le_two
  have hgIm_intB : IntegrableOn gIm (Metric.ball 0 R) volume :=
    (hgIm_lp.restrict (Metric.ball 0 R)).integrable one_le_two
  have hcos_bdd : ∀ (h : E → ℝ) {μ : Measure E}, Integrable h μ →
      Integrable (fun x ↦ h x * Real.cos ⟪ξ, x⟫_ℝ) μ ∧
      Integrable (fun x ↦ h x * Real.sin ⟪ξ, x⟫_ℝ) μ := by
    intro h μ hh
    have hc_meas : AEStronglyMeasurable (fun x : E ↦ Real.cos ⟪ξ, x⟫_ℝ) μ :=
      (Real.continuous_cos.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    have hs_meas : AEStronglyMeasurable (fun x : E ↦ Real.sin ⟪ξ, x⟫_ℝ) μ :=
      (Real.continuous_sin.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    refine ⟨Integrable.mono' hh.norm (hh.aestronglyMeasurable.mul hc_meas)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)),
      Integrable.mono' hh.norm (hh.aestronglyMeasurable.mul hs_meas)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))⟩
  obtain ⟨hRe_c_int, hRe_s_int⟩ := hcos_bdd _ hfRe_int
  obtain ⟨hIm_c_int, hIm_s_int⟩ := hcos_bdd _ hfIm_int
  obtain ⟨hgRe_c_int, hgRe_s_int⟩ := hcos_bdd _ hgRe_intB
  obtain ⟨hgIm_c_int, hgIm_s_int⟩ := hcos_bdd _ hgIm_intB
  have hexp_trig : ∀ (z : ℂ) (x : E),
      z * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
        (((z.re * Real.cos ⟪ξ, x⟫_ℝ + z.im * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) +
          ((z.im * Real.cos ⟪ξ, x⟫_ℝ - z.re * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    intro z x
    have he : Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
        (Real.cos ⟪ξ, x⟫_ℝ : ℂ) - (Real.sin ⟪ξ, x⟫_ℝ : ℂ) * Complex.I := by
      have harg : -Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    conv_lhs => rw [← Complex.re_add_im z, he]
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcomplex_ibp : ((-r ^ 2 : ℂ) ^ d) * angularFourier f ξ =
      ∫ x in Metric.ball (0 : E) R, G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
    have hlhs : angularFourier f ξ =
        (((∫ x : E, (f x).re * Real.cos ⟪ξ, x⟫_ℝ) +
            (∫ x : E, (f x).im * Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) +
          (((∫ x : E, (f x).im * Real.cos ⟪ξ, x⟫_ℝ) -
              (∫ x : E, (f x).re * Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [angularFourier_apply]
      simp_rw [hexp_trig (f _)]
      have hi1 : Integrable (fun x : E ↦
          (((f x).re * Real.cos ⟪ξ, x⟫_ℝ + (f x).im * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ)) volume :=
        (hRe_c_int.add hIm_s_int).ofReal
      have hi2 : Integrable (fun x : E ↦
          (((f x).im * Real.cos ⟪ξ, x⟫_ℝ - (f x).re * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I)
          volume :=
        ((hIm_c_int.sub hRe_s_int).ofReal).mul_const Complex.I
      rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal,
        integral_complex_ofReal, integral_add hRe_c_int hIm_s_int,
        integral_sub hIm_c_int hRe_s_int]
    have hrhs : (∫ x in Metric.ball (0 : E) R,
          G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) =
        (((∫ x in Metric.ball (0 : E) R, gRe x * Real.cos ⟪ξ, x⟫_ℝ) +
            (∫ x in Metric.ball (0 : E) R, gIm x * Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) +
          (((∫ x in Metric.ball (0 : E) R, gIm x * Real.cos ⟪ξ, x⟫_ℝ) -
              (∫ x in Metric.ball (0 : E) R, gRe x * Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
      have hG_re_im : ∀ x : E, (G x).re = gRe x ∧ (G x).im = gIm x := fun x ↦ by
        dsimp [G]; constructor <;> simp
      have heq_G : ∀ x : E, G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
          (((gRe x * Real.cos ⟪ξ, x⟫_ℝ + gIm x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) +
            ((gIm x * Real.cos ⟪ξ, x⟫_ℝ - gRe x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        intro x
        rw [hexp_trig (G x), (hG_re_im x).1, (hG_re_im x).2]
      simp_rw [heq_G]
      have hi1 : IntegrableOn (fun x : E ↦
          (((gRe x * Real.cos ⟪ξ, x⟫_ℝ + gIm x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ)))
          (Metric.ball 0 R) volume :=
        (hgRe_c_int.add hgIm_s_int).ofReal
      have hi2 : IntegrableOn (fun x : E ↦
          (((gIm x * Real.cos ⟪ξ, x⟫_ℝ - gRe x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I))
          (Metric.ball 0 R) volume :=
        ((hgIm_c_int.sub hgRe_s_int).ofReal).mul_const Complex.I
      rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal,
        integral_complex_ofReal, integral_add hgRe_c_int hgIm_s_int,
        integral_sub hgIm_c_int hgRe_s_int]
    have hcomm : ∀ (h : E → ℝ) (φ : E → ℝ),
        (∫ x in Metric.ball (0 : E) R, φ x * h x) = ∫ x in Metric.ball (0 : E) R, h x * φ x :=
      fun _ _ ↦ setIntegral_congr_fun measurableSet_ball fun _ _ ↦ mul_comm _ _
    rw [hcomm gRe (fun x ↦ Real.cos ⟪ξ, x⟫_ℝ)] at hRe_c
    rw [hcomm gRe (fun x ↦ Real.sin ⟪ξ, x⟫_ℝ)] at hRe_s
    rw [hcomm gIm (fun x ↦ Real.cos ⟪ξ, x⟫_ℝ)] at hIm_c
    rw [hcomm gIm (fun x ↦ Real.sin ⟪ξ, x⟫_ℝ)] at hIm_s
    rw [hlhs, hrhs]
    have hcast : ((-r ^ 2 : ℂ) ^ d) = (((-r ^ 2 : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    -- Distributing `((-r ^ 2) ^ d : ℝ)` across the real and imaginary parts closes by `hRe_c..s`!
    rw [← Complex.ofReal_inj] at *
    push_cast
    rw [← hRe_c, ← hRe_s, ← hIm_c, ← hIm_s]
    push_cast
    ring
  -- Bound the RHS norm squared via Cauchy–Schwarz and `norm_fullContractL_apply_le`.
  let V : ℝ := (volume : Measure E).real (Metric.ball 0 R)
  let rRe := TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) (m + 1) wRe
  let rIm := TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) (m + 1) wIm
  have hpart_norm_le : ∀ (w : TauCeti.Wkp (volume : Measure E) ⊤ 2 (m + 1)),
      ∫ x in Metric.ball (0 : E) R,
        (TauCeti.IteratedGradient.fullContractL m (θ : E)
          (TauCeti.Wkp.iteratedGradient m w x)) ^ 2 ≤
        ‖TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) (m + 1) w‖ ^ 2 := by
    intro w
    let rw := TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) (m + 1) w
    have hae := TauCeti.Wkp.iteratedGradient_restrictL_ae (le_top : U ≤ ⊤) m w
    have hle1 : ∫ x in Metric.ball (0 : E) R,
          (TauCeti.IteratedGradient.fullContractL m (θ : E)
            (TauCeti.Wkp.iteratedGradient m w x)) ^ 2 ≤
        ∫ x in Metric.ball (0 : E) R, ‖TauCeti.Wkp.iteratedGradient m w x‖ ^ 2 := by
      have hg_lp : MemLp (fun x ↦ TauCeti.IteratedGradient.fullContractL m (θ : E)
          (TauCeti.Wkp.iteratedGradient m w x)) 2 (volume.restrict (Metric.ball 0 R)) := by
        have h0 : MemLp (TauCeti.Wkp.iteratedGradient m w) 2 volume := by
          simpa [hvol_top] using Lp.memLp (TauCeti.Wkp.iteratedGradient m w)
        exact ((TauCeti.IteratedGradient.fullContractL m (θ : E)).comp_memLp' h0).restrict _
      have hw_lp : MemLp (fun x ↦ ‖TauCeti.Wkp.iteratedGradient m w x‖) 2
          (volume.restrict (Metric.ball 0 R)) := by
        have h0 : MemLp (TauCeti.Wkp.iteratedGradient m w) 2 volume := by
          simpa [hvol_top] using Lp.memLp (TauCeti.Wkp.iteratedGradient m w)
        exact (h0.restrict _).norm
      refine integral_mono hg_lp.integrable_sq hw_lp.integrable_sq fun x ↦ ?_
      dsimp only
      have hb := TauCeti.IteratedGradient.norm_fullContractL_apply_le m (θ : E)
        (TauCeti.Wkp.iteratedGradient m w x)
      rw [hθ_norm, one_pow, mul_one, Real.norm_eq_abs] at hb
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have heq2 : ∫ x in Metric.ball (0 : E) R, ‖TauCeti.Wkp.iteratedGradient m w x‖ ^ 2 =
        ∫ x, ‖TauCeti.Wkp.iteratedGradient m rw x‖ ^ 2 ∂volume.restrict U := by
      dsimp only [U, rw]
      rw [← coe_ballOpens n R]
      refine integral_congr_ae (hae.symm.mono fun x hx ↦ ?_)
      simp [hx]
    rw [heq2, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq] at hle1
    exact hle1.trans (pow_le_pow_left₀ (norm_nonneg _)
      (TauCeti.Wkp.norm_iteratedGradient_le m rw) 2)
  have hG_sq_le : ∫ x in Metric.ball (0 : E) R, ‖G x‖ ^ 2 ≤ M ^ 2 := by
    have hsplit : ∀ x : E, ‖G x‖ ^ 2 = gRe x ^ 2 + gIm x ^ 2 := fun x ↦ by
      have hre : (G x).re = gRe x := by simp [G]
      have him : (G x).im = gIm x := by simp [G]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    simp_rw [hsplit]
    rw [integral_add (hgRe_lp.restrict _).integrable_sq (hgIm_lp.restrict _).integrable_sq]
    linarith [hpart_norm_le wRe, hpart_norm_le wIm, hnorm]
  have hr4_pos : 0 < r ^ (4 * d) := pow_pos hr (4 * d)
  rw [le_div_iff₀ hr4_pos]
  have hlhs_norm : ‖((-r ^ 2 : ℂ) ^ d) * angularFourier f ξ‖ ^ 2 =
      r ^ (4 * d) * ‖angularFourier f ξ‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_pow, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le, ← pow_mul, ← pow_mul]
    congr 2
    omega
  calc
    ‖angularFourier f ξ‖ ^ 2 * r ^ (4 * d) =
        ‖((-r ^ 2 : ℂ) ^ d) * angularFourier f ξ‖ ^ 2 := by linarith [hlhs_norm]
    _ = ‖∫ x in Metric.ball (0 : E) R, G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ ^ 2 := by
      rw [hcomplex_ibp]
    _ ≤ (∫ x in Metric.ball (0 : E) R, ‖G x‖) ^ 2 := by
      have hle : ‖∫ x in Metric.ball (0 : E) R,
            G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤
          ∫ x in Metric.ball (0 : E) R, ‖G x‖ := by
        calc
          ‖∫ x in Metric.ball (0 : E) R, G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤
              ∫ x in Metric.ball (0 : E) R,
                ‖G x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ :=
            norm_integral_le_integral_norm _
          _ = ∫ x in Metric.ball (0 : E) R, ‖G x‖ := by
            refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
            have hexp1 : ‖Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
              have harg : -Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hexp1, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ V * ∫ x in Metric.ball (0 : E) R, ‖G x‖ ^ 2 := sq_setIntegral_ball_le hR hG_lp.norm
    _ ≤ V * M ^ 2 := mul_le_mul_of_nonneg_left hG_sq_le ENNReal.toReal_nonneg

/-- High-frequency Sobolev tail bound on $I_2(s) = \int_{\|\xi\| > s} \|\widehat{f}(\xi)\|^2\,d\xi$:
for any $n \ge 1$, $R > 0$, $d \ge 1$ with $4d > n$, any source $f \in \mathcal{C}_{M,d}$, and any
$s > 0$,
$$I_2(s) \le C\,\frac{M^2}{s^{4d - n}},$$
where $C = \mathrm{fourierGeomConst}\;n\;R = |\mathbb{S}^{n-1}|\,|B_R| > 0$ depends only on $n$
and $R$. -/
theorem highFreqIntegral_tail_bound {n : ℕ} [NeZero n]
    {R M : ℝ} {d : ℕ} (hR : 0 < R) (hd : 0 < d) (hnd : n < 4 * d)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemSourceClass R M d f)
    {s : ℝ} (hs : 0 < s) :
    highFreqIntegral f s ≤ fourierGeomConst n R * M ^ 2 / s ^ (4 * d - n) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    have hn : 0 < n := NeZero.pos n
    exact ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : E ↦ v ⟨0, hn⟩) h; simp at this⟩
  obtain ⟨hf_int, hf_lp, -⟩ := memLp_and_integral_norm_sq_le_of_memSourceClass hf
  obtain ⟨hang_int, -, -⟩ := plancherel_angularFourier_split hf_int hf_lp s
  let A : Set E := (Metric.closedBall (0 : E) s)ᶜ
  have hA_meas : MeasurableSet A := measurableSet_closedBall.compl
  have hint_ind : Integrable (A.indicator fun ξ : E ↦ ‖angularFourier f ξ‖ ^ 2) volume :=
    hang_int.integrableOn.integrable_indicator hA_meas
  rw [highFreqIntegral_def, ← integral_indicator hA_meas,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_ind, finrank_euclideanSpace_fin]
  -- Simplify the radial polar integral from `Ioi 0` to `Ioi s`.
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (n - 1) •
        (∫ θ : Metric.sphere (0 : E) 1,
          A.indicator (fun ξ : E ↦ ‖angularFourier f ξ‖ ^ 2) (r • (θ : E))
          ∂(volume : Measure E).toSphere) =
      (Set.Ioi s).indicator
        (fun r : ℝ ↦ r ^ (n - 1) *
          ∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2
            ∂(volume : Measure E).toSphere) r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hmem : ∀ θ : Metric.sphere (0 : E) 1, r • (θ : E) ∈ A ↔ s < r := fun θ ↦ by
      simp only [A, mem_compl_iff, mem_closedBall_zero_iff, norm_smul,
        mem_sphere_zero_iff_norm.mp θ.2, mul_one, Real.norm_of_nonneg hr_pos.le, not_le]
    by_cases hrs : s < r
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hrs), smul_eq_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      exact Set.indicator_of_mem ((hmem θ).mpr hrs) _
    · rw [Set.indicator_of_notMem (by simpa using hrs)]
      have h0 : ∀ θ : Metric.sphere (0 : E) 1,
          A.indicator (fun ξ : E ↦ ‖angularFourier f ξ‖ ^ 2) (r • (θ : E)) = 0 :=
        fun θ ↦ Set.indicator_of_notMem ((not_congr (hmem θ)).mpr hrs) _
      simp_rw [h0]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right hs.le]
  -- Bound the inner sphere integral for each `r > s` and integrate `r ^ ((n : ℝ) - 1 - 4 * d)`.
  let C_geom : ℝ := fourierGeomConst n R * M ^ 2
  have hC_nn : 0 ≤ C_geom := mul_nonneg (fourierGeomConst_pos hR).le (sq_nonneg M)
  let a : ℝ := (n : ℝ) - 1 - 4 * (d : ℝ)
  have ha_lt : a < -1 := by
    dsimp [a]
    have hnd_r : (n : ℝ) + 1 ≤ 4 * (d : ℝ) := by exact_mod_cast hnd
    linarith
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ C_geom * r ^ a) (Set.Ioi s) volume :=
    (integrableOn_Ioi_rpow_of_lt ha_lt hs).const_mul C_geom
  have hpt_r : ∀ r ∈ Set.Ioi s,
      r ^ (n - 1) *
        (∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2
          ∂(volume : Measure E).toSphere) ≤
      C_geom * r ^ a := by
    intro r hr_s
    have hr_pos : 0 < r := hs.trans hr_s
    let V : ℝ := (volume : Measure E).real (Metric.ball 0 R)
    let S_area : ℝ := (volume : Measure E).toSphere.real Set.univ
    have hsphere_le : (∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2
          ∂(volume : Measure E).toSphere) ≤
        C_geom / r ^ (4 * d) := by
      calc
        (∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2
            ∂(volume : Measure E).toSphere) ≤
            ∫ _ : Metric.sphere (0 : E) 1, (V * M ^ 2 / r ^ (4 * d))
              ∂(volume : Measure E).toSphere := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun θ ↦ ?_)
          exact norm_angularFourier_sq_le_of_memSourceClass hR hd hf hr_pos θ
        _ = C_geom / r ^ (4 * d) := by
          rw [MeasureTheory.integral_const, smul_eq_mul]
          dsimp only [C_geom]
          rw [fourierGeomConst_def]
          ring
    have hr_alg : r ^ (n - 1) * (C_geom / r ^ (4 * d)) = C_geom * r ^ a := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 :=
        Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos n)) |>.trans (by simp)
      have h1 : (r ^ (n - 1) : ℝ) = r ^ ((n : ℝ) - 1) := by
        rw [← hn1, Real.rpow_natCast]
      have h2 : (r ^ (4 * d) : ℝ)⁻¹ = r ^ (-(4 * (d : ℝ))) := by
        have h4d : ((4 * d : ℕ) : ℝ) = 4 * (d : ℝ) := by push_cast; ring
        rw [← Real.rpow_natCast, h4d, Real.rpow_neg hr_pos.le]
      rw [div_eq_mul_inv, show r ^ (n - 1) * (C_geom * (r ^ (4 * d))⁻¹) =
        C_geom * (r ^ (n - 1) * (r ^ (4 * d))⁻¹) by ring, h1, h2, ← Real.rpow_add hr_pos]
      congr 2
    calc
      r ^ (n - 1) *
          (∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2
            ∂(volume : Measure E).toSphere) ≤
          r ^ (n - 1) * (C_geom / r ^ (4 * d)) :=
        mul_le_mul_of_nonneg_left hsphere_le (pow_nonneg hr_pos.le _)
      _ = C_geom * r ^ a := hr_alg
  calc
    (∫ r in Set.Ioi s, r ^ (n - 1) *
        ∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2
          ∂(volume : Measure E).toSphere) ≤
        ∫ r in Set.Ioi s, C_geom * r ^ a := by
      refine integral_mono_of_nonneg ?_ hrpow_int ((ae_restrict_mem measurableSet_Ioi).mono hpt_r)
      refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr_s ↦ ?_
      exact mul_nonneg (pow_nonneg (hs.trans hr_s).le _) (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = C_geom * (-s ^ (a + 1) / (a + 1)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt ha_lt hs]
    _ ≤ C_geom / s ^ (4 * d - n) := by
      have ha1 : a + 1 = -((4 * d - n : ℕ) : ℝ) := by
        dsimp [a]
        rw [Nat.cast_sub hnd.le]
        push_cast; ring
      have hs_rpow : s ^ (a + 1) = (s ^ (4 * d - n))⁻¹ := by
        rw [ha1, Real.rpow_neg hs.le, Real.rpow_natCast]
      have hden_ge1 : (1 : ℝ) ≤ ((4 * d - n : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt hnd)
      have hden_pos : (0 : ℝ) < ((4 * d - n : ℕ) : ℝ) := zero_lt_one.trans_le hden_ge1
      have hfrac : -s ^ (a + 1) / (a + 1) ≤ 1 / s ^ (4 * d - n) := by
        rw [hs_rpow, ha1, neg_div_neg_eq, one_div]
        exact div_le_self (inv_nonneg.mpr (pow_nonneg hs.le _)) hden_ge1
      have hm := mul_le_mul_of_nonneg_left hfrac hC_nn
      simpa [div_eq_mul_inv] using hm

end Papers.arxiv_2402_15976
