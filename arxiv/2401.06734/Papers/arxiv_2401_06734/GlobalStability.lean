module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v2), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2401_06734.VolterraLyapunov
public import Papers.arxiv_2401_06734.WellPosedness
public import PaperLib.Analysis.ODE.CaputoODE.Matignon

import PaperLib.Analysis.ODE.CaputoODE.Comparison
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global Lyapunov Integral Inequality and Dimensional Scaling (`arXiv:2401.06734v2`)

Formalizes the fractional and integer-order Volterra–Goh Lyapunov integral inequality on
solutions in `posOctant` (`Params.IsPositive.volterraLyapunov_le_add_rlIntegral_of_isSolOn`)
and dimensional scaling lifts (`DimParams.IsPositive.isCaputoLyapunovStableOn_of_toParams`,
`DimParams.IsPositive.not_isCaputoGloballyAsymptoticallyStableOn_of_not_toParams`) for
Mondal and Bairagi (`arXiv:2401.06734v2`, Section 3, Theorem 5 / Remark 1).

See `Papers/arxiv_2401_06734/VolterraLyapunov.lean` and `GlobalExamples.lean` for the proof
that the Volterra–Goh pairing is locally indefinite near every interior equilibrium and the
concrete Case-2 refutation of Theorem 5 and
Remark 1 for all $m \in (0, 1]$.

## Main declarations

- `Params.IsPositive.volterraLyapunov_le_add_rlIntegral_of_isSolOn`: fractional and integer-order
  ($0 < m \le 1$) Volterra–Goh integral inequality
  $V(u(t)) \le V(u_0) + I_0^m(\langle \nabla V, F \rangle)(t)$ via Steklov moving-average
  regularization and dominated convergence.
- `Params.IsPositive.volterraLyapunov_le_add_rlIntegral_nonvacuous`: unconditional non-vacuity
  witness for the Volterra–Goh integral inequality on an interior equilibrium trajectory.
- `DimParams.IsPositive.isCaputoLyapunovStableOn_of_toParams`,
  `DimParams.IsPositive.not_isCaputoLyapunovStableOn_of_not_toParams`,
  `DimParams.IsPositive.not_isCaputoGloballyAsymptoticallyStableOn_of_not_toParams`: dimensional
  stability lift and contrapositives for $0 < m \le 1$ when $d_0 = d_1$.

## Source correspondence

- Source: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v2`,
  Section 3, Theorem 5 / Remark 1, lines 531–596).
-/

public section

open Filter MeasureTheory PaperLib PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

namespace Papers.arxiv_2401_06734

/-! ### 4. Fractional & Integer-Order Lyapunov and Global Asymptotic Stability -/

/-- Continuous clamping extension of `f` from `[0, T]` to `ℝ`. -/
private def clampExt (f : ℝ → ℝ) (T s : ℝ) : ℝ := f (max 0 (min T s))

private lemma continuous_clampExt {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) : Continuous (clampExt f T) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private lemma clampExt_eq_on_Icc {f : ℝ → ℝ} {T s : ℝ} (hs : s ∈ Icc 0 T) :
    clampExt f T s = f s := by dsimp only [clampExt]; rw [min_eq_right hs.2, max_eq_right hs.1]

/-- Steklov moving average $f_\delta(s) = \delta^{-1}\int_s^{s+\delta}\tilde{f}(\tau)\,d\tau$. -/
private noncomputable def steklovAvg (f : ℝ → ℝ) (T δ s : ℝ) : ℝ :=
  δ⁻¹ * ∫ τ in s..(s + δ), clampExt f T τ

private lemma hasDerivAt_steklovAvg {f : ℝ → ℝ} {T δ : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (s : ℝ) :
    HasDerivAt (steklovAvg f T δ) ((clampExt f T (s + δ) - clampExt f T s) / δ) s := by
  have hc := continuous_clampExt hT hf
  have h1 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (s + δ))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).comp s ((hasDerivAt_id' s).add_const δ)
  have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ((h1.sub h2).const_mul δ⁻¹).congr_deriv (by rw [mul_one, div_eq_inv_mul])
    |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  dsimp only [steklovAvg, Pi.sub_apply, Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r (r + δ)), add_sub_cancel_left]

private lemma contDiff_steklovAvg {f : ℝ → ℝ} {T δ : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) : ContDiff ℝ 1 (steklovAvg f T δ) := by
  have hc := continuous_clampExt hT hf; rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_steklovAvg hT hf s).differentiableAt, ?_⟩
  rw [show deriv (steklovAvg f T δ) = fun s ↦ (clampExt f T (s + δ) - clampExt f T s) / δ from
    funext fun s ↦ (hasDerivAt_steklovAvg hT hf s).deriv]
  exact ((hc.comp (continuous_id.add continuous_const)).sub hc).div_const δ

private lemma steklovAvg_uniform_approx {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 T, |steklovAvg f T δ s - f s| ≤ ε := by
  have hc := continuous_clampExt hT hf
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn :
      UniformContinuousOn (clampExt f T) (Icc 0 (T + 1))) ε hε
  refine ⟨min 1 (δ₀ / 2), lt_min zero_lt_one (half_pos hδ₀), fun s hs ↦ ?_⟩
  set δ := min 1 (δ₀ / 2); have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hδ₀)
  have hrew : steklovAvg f T δ s - f s = δ⁻¹ * ∫ τ in s..(s + δ), (clampExt f T τ - f s) := by
    dsimp only [steklovAvg]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable s (s + δ)) intervalIntegrable_const]
    simp [intervalIntegral.integral_const, add_sub_cancel_left, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hδ_pos.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
  have hbd : ‖∫ τ in s..(s + δ), (clampExt f T τ - f s)‖ ≤ ε * |(s + δ) - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hτ
    have hdist : dist τ s < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
      linarith [hτ.2, (min_le_right 1 (δ₀ / 2)).trans_lt (half_lt_self hδ₀)]
    simpa [Real.norm_eq_abs, clampExt_eq_on_Icc hs, Real.dist_eq] using
      (hδ₀_spec τ ⟨hs.1.trans hτ.1.le, by linarith [hs.2, hτ.2, min_le_left 1 (δ₀ / 2)]⟩
        s ⟨hs.1, by linarith [hs.2]⟩ hdist).le
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ_pos] at hbd
  calc δ⁻¹ * |∫ τ in s..(s + δ), (clampExt f T τ - f s)| ≤ δ⁻¹ * (ε * δ) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hδ_pos.le)
    _ = ε := by field_simp [hδ_pos.ne']

/-- Continuous unit-integral tent bump supported on `(0, 1)`. -/
private noncomputable def tentBump (r : ℝ) : ℝ := max 0 (2 - |4 * r - 2|)

private lemma continuous_tentBump : Continuous tentBump :=
  continuous_const.max
    (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs)

private lemma tentBump_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : tentBump r = 0 := by
  dsimp only [tentBump]; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)

private lemma integral_tentBump_zero_one : ∫ r in (0 : ℝ)..1, tentBump r = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_tentBump.intervalIntegrable 0 (1 / 2))
    (continuous_tentBump.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ r in (0 : ℝ)..(1 / 2), tentBump r = ∫ r in (0 : ℝ)..(1 / 2), (4 : ℝ) * r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hr; dsimp only [tentBump]
    rw [abs_of_nonpos (by linarith [hr.1, hr.2]), max_eq_right (by linarith [hr.1, hr.2])]; ring
  have h2 : ∫ r in (1 / 2 : ℝ)..1, tentBump r = ∫ r in (1 / 2 : ℝ)..1, ((4 : ℝ) - 4 * r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hr; dsimp only [tentBump]
    rw [abs_of_nonneg (by linarith [hr.1, hr.2]), max_eq_right (by linarith [hr.1, hr.2])]; ring
  have h1_val : ∫ r in (0 : ℝ)..(1 / 2), (4 : ℝ) * r = 1 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have h2_val : ∫ r in (1 / 2 : ℝ)..1, ((4 : ℝ) - 4 * r) = 1 / 2 := by
    have hd : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ 4 * x - 2 * x ^ 2) ((4 : ℝ) - 4 * r) r := fun r _ ↦ by
      refine (((hasDerivAt_id' r).const_mul 4).sub
        ((hasDerivAt_pow 2 r).const_mul 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h1_val, h2_val]; norm_num

/-- Smooth ($C^1$) step transition from `0` (on `(-∞, 0]`) to `1` (on `[1, ∞)`). -/
private noncomputable def smoothStep (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, tentBump r

private lemma smoothStep_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothStep u = 1 := by
  rw [smoothStep, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_tentBump.intervalIntegrable 0 1) (continuous_tentBump.intervalIntegrable 1 u),
    integral_tentBump_zero_one,
    intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
      rw [Set.uIcc_of_le hu] at hr; exact tentBump_eq_zero_of_one_le hr.1,
    intervalIntegral.integral_zero, add_zero]

private lemma smoothStep_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ smoothStep u :=
  intervalIntegral.integral_nonneg hu fun _ _ ↦ le_max_left 0 _

private lemma smoothStep_le_one {u : ℝ} (_hu : 0 ≤ u) : smoothStep u ≤ 1 := by
  rcases le_or_gt 1 u with h1 | h1
  · exact (smoothStep_eq_one_of_one_le h1).le
  · have hsub : 0 ≤ smoothStep 1 - smoothStep u := by
      rw [smoothStep, smoothStep, ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_tentBump.intervalIntegrable 0 u)
        (continuous_tentBump.intervalIntegrable u 1), add_sub_cancel_left]
      exact intervalIntegral.integral_nonneg h1.le fun _ _ ↦ le_max_left 0 _
    linarith [smoothStep_eq_one_of_one_le le_rfl]

private lemma contDiff_smoothStep : ContDiff ℝ 1 smoothStep := by
  have hd : ∀ u : ℝ, HasDerivAt smoothStep (tentBump u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_tentBump.intervalIntegrable 0 u)
      (continuous_tentBump.stronglyMeasurableAtFilter _ _) continuous_tentBump.continuousAt
  exact contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hd u).differentiableAt, by
    rw [show deriv smoothStep = tentBump from funext fun u ↦ (hd u).deriv]
    exact continuous_tentBump⟩

/-- Volterra–Lyapunov inequality for a $C^1$ forcing function vanishing at `0` (`0 < m < 1`). -/
private lemma volterraLogTerm_le_of_smooth_vanishing_forcing {m T x₀ xstar : ℝ} {f : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hT : 0 ≤ T) (hxstar : 0 < xstar)
    (hf_cd : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hx_pos : ∀ t ∈ Icc 0 T, 0 < x₀ + riemannLiouvilleIntegral m 0 f t) :
    ∀ t ∈ Icc 0 T,
      volterraLogTerm xstar (x₀ + riemannLiouvilleIntegral m 0 f t) ≤
        volterraLogTerm xstar x₀ +
          riemannLiouvilleIntegral m 0
            (fun s ↦ (1 - xstar / (x₀ + riemannLiouvilleIntegral m 0 f s)) * f s) t := by
  intro t ht; rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  · have hfd_cont : Continuous (deriv f) := hf_cd.continuous_deriv le_rfl
    have hIw_cont : ContinuousOn (riemannLiouvilleIntegral m 0 (deriv f)) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral hm0 hT hfd_cont.continuousOn
    let x : ℝ → ℝ := fun r ↦ x₀ + riemannLiouvilleIntegral m 0 f r
    have hf_eq_rl : ∀ s ∈ Icc 0 T, f s = riemannLiouvilleIntegral 1 0 (deriv f) s := fun s hs ↦ by
      rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hf_cd.differentiable one_ne_zero u).hasDerivAt)
          (hfd_cont.intervalIntegrable 0 s), hf0, sub_zero]
    have hx_eq_int : ∀ r ∈ Icc 0 T,
        x r = x₀ + ∫ s in (0 : ℝ)..r, riemannLiouvilleIntegral m 0 (deriv f) s := fun r hr ↦ by
      dsimp only [x]; congr 1
      rw [riemannLiouvilleIntegral_congr fun s hs ↦ hf_eq_rl s ⟨hs.1.le, hs.2.le.trans hr.2⟩,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hm0 zero_lt_one hfd_cont.continuousOn hr,
        add_comm m 1, ← riemannLiouvilleIntegral_riemannLiouvilleIntegral zero_lt_one hm0
          hfd_cont.continuousOn hr, riemannLiouvilleIntegral_one,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1]
    have hx_deriv : ∀ r ∈ Ioo 0 T, HasDerivAt x (riemannLiouvilleIntegral m 0 (deriv f) r) r := by
      intro r hr
      have hd := intervalIntegral.integral_hasDerivAt_right
        ((hIw_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((hIw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hIw_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
      refine (hd.const_add x₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu using hx_eq_int u ⟨hu.1.le, hu.2.le⟩
    have hx_cont : ContinuousOn x (Icc 0 T) := continuousOn_const.add
      (continuousOn_riemannLiouvilleIntegral hm0 hT hf_cd.continuous.continuousOn)
    have hx_cd : ContDiffOn ℝ 1 x (Icc 0 T) := by
      let w : ℝ → ℝ := clampExt (riemannLiouvilleIntegral m 0 (deriv f)) T
      have hw_cont : Continuous w := continuous_clampExt hT hIw_cont
      let W : ℝ → ℝ := fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, w s
      have hW_deriv : ∀ r : ℝ, HasDerivAt W (w r) r := fun r ↦
        (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 r)
          (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt).const_add x₀
      have hW_cd : ContDiff ℝ 1 W := contDiff_one_iff_deriv.mpr
        ⟨fun r ↦ (hW_deriv r).differentiableAt,
          by rwa [show deriv W = w from funext fun r ↦ (hW_deriv r).deriv]⟩
      refine hW_cd.contDiffOn.congr fun r hr ↦ ?_
      rw [hx_eq_int r hr]; dsimp only [W]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs; exact (clampExt_eq_on_Icc ⟨hs.1, hs.2.trans hr.2⟩).symm
    let Φ : ℝ → ℝ := fun u ↦ volterraLogTerm xstar u
    have hΦ_cd : ContDiffOn ℝ 1 Φ (Ioi 0) := by
      rw [show Φ = fun u ↦ u - xstar - xstar * Real.log (u / xstar) from
        funext fun u ↦ volterraLogTerm_def xstar u]
      exact (contDiffOn_id.sub contDiffOn_const).sub
        (contDiffOn_const.mul ((contDiffOn_id.div_const xstar).log fun u (hu : 0 < u) ↦
          div_ne_zero hu.ne' hxstar.ne'))
    have hΦx_cd : ContDiffOn ℝ 1 (Φ ∘ x) (Icc 0 T) := hΦ_cd.comp hx_cd hx_pos
    let g : ℝ → ℝ := fun s ↦ caputoDerivExact m 0 (Φ ∘ x) s
    have hg_cont : ContinuousOn g (Icc 0 T) := by
      have heq : EqOn g (riemannLiouvilleIntegral (1 - m) 0 (derivWithin (Φ ∘ x) (Icc 0 T)))
          (Icc 0 T) := fun s hs ↦ by
        dsimp only [g]
        rw [caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hm0)
          (by simpa using hm1), caputoDerivOrder_one, caputoDeriv_def]
        rcases hs.1.eq_or_lt with rfl | hs0
        · simp
        · exact riemannLiouvilleIntegral_congr fun u hu ↦
            (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))).symm
      exact (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hm1) hT
        (hΦx_cd.continuousOn_derivWithin
          (uniqueDiffOn_Icc (lt_of_lt_of_le ht0 ht.2)) le_rfl)).congr heq
    have hvolt := eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt
      hm0 hm1.le hΦx_cd.continuousOn hg_cont
      (fun s hs ↦ hasCaputoDerivAt_caputoDerivExact_of_contDiffOn
        hm0 hm1.le hΦx_cd hs) t ht
    have hcap_x : ∀ s ∈ Ioo 0 t, caputoRegularizedDeriv m 0 x s = f s := fun s hs ↦ by
      rw [caputoRegularizedDeriv_eq_caputoDerivExact hm0 hm1.le hx_cd
        ⟨hs.1, hs.2.trans_le ht.2⟩,
        caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hm0)
          (by simpa using hm1), caputoDerivOrder_one, caputoDeriv_def,
        riemannLiouvilleIntegral_congr fun u hu ↦
          (hx_deriv u ⟨hu.1, hu.2.trans (hs.2.trans_le ht.2)⟩).deriv,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hm1) hm0
          hfd_cont.continuousOn ⟨hs.1.le, hs.2.le.trans ht.2⟩,
        sub_add_cancel, ← hf_eq_rl s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    have hmono : riemannLiouvilleIntegral m 0 g t ≤
        riemannLiouvilleIntegral m 0 (fun s ↦ (1 - xstar / x s) * f s) t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_mono_on
        (ContinuousOn.riemannLiouvilleIntegrable hm0 (hg_cont.mono (Icc_subset_Icc_right ht.2)))
        (ContinuousOn.riemannLiouvilleIntegrable hm0
          (((continuousOn_const.sub (continuousOn_const.div
            (hx_cont.mono (Icc_subset_Icc_right ht.2))
            fun s hs ↦ (hx_pos s ⟨hs.1, hs.2.trans ht.2⟩).ne'))).mul
            (hf_cd.continuous.continuousOn.mono (Icc_subset_Icc_right ht.2))))
        measurableSet_Ioo fun s hs ↦ ?_
      rw [smul_eq_mul, smul_eq_mul]; have : 0 < t - s := sub_pos.mpr hs.2
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [g]; rw [← hcap_x s hs,
        ← caputoRegularizedDeriv_eq_caputoDerivExact hm0 hm1.le hΦx_cd
          ⟨hs.1, hs.2.trans_le ht.2⟩,
        show Φ ∘ x = fun r ↦ x r - xstar - xstar * Real.log (x r / xstar) from
          funext fun r ↦ volterraLogTerm_def xstar (x r)]
      exact paper_lemma6_volterra_lyapunov_of_contDiffOn
        hm0 hm1.le ⟨hs.1, hs.2.trans_le ht.2⟩ hxstar hx_cd hx_pos
    have hx0 : x 0 = x₀ := by dsimp only [x]; simp
    simpa only [Function.comp_apply, hx0] using hvolt.le.trans (add_le_add le_rfl hmono)

/-- Volterra–Lyapunov inequality for continuous forcing (`0 < m < 1`) via vanishing-at-zero
cut-off Steklov approximation. -/
private lemma volterraLogTerm_le_of_continuous_forcing {m T x₀ xstar : ℝ} {f : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hT : 0 ≤ T) (hxstar : 0 < xstar)
    (hf : ContinuousOn f (Icc 0 T))
    (hx_pos : ∀ t ∈ Icc 0 T, 0 < x₀ + riemannLiouvilleIntegral m 0 f t) :
    ∀ t ∈ Icc 0 T,
      volterraLogTerm xstar (x₀ + riemannLiouvilleIntegral m 0 f t) ≤
        volterraLogTerm xstar x₀ +
          riemannLiouvilleIntegral m 0
            (fun s ↦ (1 - xstar / (x₀ + riemannLiouvilleIntegral m 0 f s)) * f s) t := by
  let x : ℝ → ℝ := fun t ↦ x₀ + riemannLiouvilleIntegral m 0 f t
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    continuousOn_const.add (continuousOn_riemannLiouvilleIntegral hm0 hT hf)
  obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ hx_cont
  set xmin : ℝ := x r₀; have hxmin : 0 < xmin := hx_pos r₀ hr₀
  obtain ⟨B_f, hB_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hBf_nn : 0 ≤ B_f := (norm_nonneg _).trans (hB_f 0 ⟨le_rfl, hT⟩)
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  have hGm1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  set C_rl : ℝ := (T + 1) ^ m / Real.Gamma (m + 1)
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h1.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let η : ℕ → ℝ := fun n ↦ min (xmin / (4 * (C_rl + 1))) (1 / ((n : ℝ) + 1))
  have hη_pos : ∀ n, 0 < η n := fun n ↦ by dsimp only [η]; positivity
  have hη_tendsto : Tendsto η atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun n ↦ (hη_pos n).le) (fun _ ↦ min_le_right _ _)
  let δ₀ : ℕ → ℝ := fun n ↦ Classical.choose (steklovAvg_uniform_approx hT hf (hη_pos n))
  have hδ₀_pos : ∀ n, 0 < δ₀ n :=
    fun n ↦ (Classical.choose_spec (steklovAvg_uniform_approx hT hf (hη_pos n))).1
  have hδ₀_err : ∀ n, ∀ s ∈ Icc 0 T, |steklovAvg f T (δ₀ n) s - f s| ≤ η n :=
    fun n ↦ (Classical.choose_spec (steklovAvg_uniform_approx hT hf (hη_pos n))).2
  let δ : ℕ → ℝ := fun n ↦
    min (δ₀ n) (min (((xmin / 4) * Real.Gamma (m + 1) / (2 * B_f + 2)) ^ (1 / m))
      (1 / ((n : ℝ) + 1)))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    dsimp only [δ]; exact lt_min (hδ₀_pos n) (lt_min (by positivity) (by positivity))
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun n ↦ (hδ_pos n).le) (fun _ ↦ (min_le_right _ _).trans (min_le_right _ _))
  let fn : ℕ → ℝ → ℝ := fun n s ↦ smoothStep (s / δ n) * steklovAvg f T (δ₀ n) s
  have hfn_cd : ∀ n, ContDiff ℝ 1 (fn n) := fun n ↦
    (contDiff_smoothStep.comp (contDiff_id.div_const (δ n))).mul (contDiff_steklovAvg hT hf)
  have hfn0 : ∀ n, fn n 0 = 0 := fun n ↦ by simp [fn, smoothStep, intervalIntegral.integral_same]
  have hfn_bd : ∀ n, ∀ s ∈ Icc 0 T, |fn n s| ≤ B_f + 1 := fun n s hs ↦ by
    have hη1 : η n ≤ 1 := (min_le_right _ _).trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    have hBf_s : |f s| ≤ B_f := by simpa [Real.norm_eq_abs] using hB_f s hs
    have hst : |steklovAvg f T (δ₀ n) s| ≤ B_f + 1 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp (hδ₀_err n s hs)).1, (abs_le.mp hBf_s).1],
        by linarith [(abs_le.mp (hδ₀_err n s hs)).2, (abs_le.mp hBf_s).2]⟩
    have hstep_nn : 0 ≤ s / δ n := div_nonneg hs.1 (hδ_pos n).le
    dsimp only [fn]; rw [abs_mul, abs_of_nonneg (smoothStep_nonneg hstep_nn)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothStep_le_one hstep_nn)).trans hst
  let xn : ℕ → ℝ → ℝ := fun n t ↦ x₀ + riemannLiouvilleIntegral m 0 (fn n) t
  have hxn_err : ∀ n, ∀ s ∈ Icc 0 T,
      |xn n s - x s| ≤ (2 * B_f + 2) * (δ n) ^ m / Real.Gamma (m + 1) + η n * C_rl := by
    intro n s hs
    have hsub : xn n s - x s = riemannLiouvilleIntegral m 0 (fn n - f) s := by
      dsimp only [xn, x]; rw [add_sub_add_left_eq_sub,
        riemannLiouvilleIntegral_sub (ContinuousOn.riemannLiouvilleIntegrable hm0
          ((hfn_cd n).continuous.continuousOn.mono (Icc_subset_Icc_right hs.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hm0 (hf.mono (Icc_subset_Icc_right hs.2)))]
    rw [hsub]; rcases hs.1.eq_or_lt with rfl | hs0
    · simp only [riemannLiouvilleIntegral_def, Ioo_self, Measure.restrict_empty,
        integral_zero_measure, abs_zero]
      have : 0 ≤ (δ n) ^ m := Real.rpow_nonneg (hδ_pos n).le m
      have : 0 ≤ C_rl := by dsimp only [C_rl]; positivity
      have := hη_pos n; positivity
    · let a : ℝ := min s (δ n); have ha0 : 0 < a := lt_min hs0 (hδ_pos n)
      have has : a ≤ s := min_le_left _ _; have haδ : a ≤ δ n := min_le_right _ _
      have hint_diff : IntegrableOn
          (fun r ↦ ((s - r) ^ (m - 1) / Real.Gamma m) • (fn n - f) r) (Ioo 0 s) :=
        ContinuousOn.riemannLiouvilleIntegrable hm0
          (((hfn_cd n).continuous.continuousOn.sub hf).mono (Icc_subset_Icc_right hs.2))
      rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs0.le, ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha0.le).mpr
            (hint_diff.mono_set (Ioo_subset_Ioo_right has)))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le has).mpr
            (hint_diff.mono_set (Ioo_subset_Ioo_left ha0.le))),
        intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_of_le has,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      have hpart1 : ‖∫ r in Ioo 0 a,
          ((s - r) ^ (m - 1) / Real.Gamma m) • (fn n - f) r‖ ≤
          (2 * B_f + 2) * (δ n) ^ m / Real.Gamma (m + 1) := by
        have hmono := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (hint_diff.mono_set (Ioo_subset_Ioo_right has)).norm
          (ContinuousOn.riemannLiouvilleIntegrable hm0
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 * B_f + 2 : ℝ)) (Icc 0 a)))
          measurableSet_Ioo fun r hr ↦ by
            have har : 0 < a - r := sub_pos.mpr hr.2; have hsr : 0 < s - r := by linarith
            have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans (has.trans hs.2)⟩
            have hBf_r : |f r| ≤ B_f := by simpa [Real.norm_eq_abs] using hB_f r hrT
            have hdiff_le : |fn n r - f r| ≤ 2 * B_f + 2 := (abs_sub_le _ 0 _).trans
              (by rw [sub_zero, zero_sub, abs_neg]; linarith [hfn_bd n r hrT])
            have hpow : (s - r) ^ (m - 1) ≤ (a - r) ^ (m - 1) :=
              Real.rpow_le_rpow_of_nonpos har (by linarith) (by linarith)
            rw [Pi.sub_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul (div_le_div_of_nonneg_right hpow hGm.le) hdiff_le
              (abs_nonneg _) (by positivity))
        have hval_a := riemannLiouvilleIntegral_const hm0 ha0.le (2 * B_f + 2)
        rw [riemannLiouvilleIntegral_def, smul_eq_mul, sub_zero] at hval_a
        have hpow_a : a ^ m ≤ (δ n) ^ m := Real.rpow_le_rpow ha0.le haδ hm0.le
        calc ‖∫ r in Ioo 0 a, ((s - r) ^ (m - 1) / Real.Gamma m) • (fn n - f) r‖
            ≤ a ^ m / Real.Gamma (m + 1) * (2 * B_f + 2) := hmono.trans_eq hval_a
          _ ≤ (δ n) ^ m / Real.Gamma (m + 1) * (2 * B_f + 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_a hGm1.le) (by positivity)
          _ = (2 * B_f + 2) * (δ n) ^ m / Real.Gamma (m + 1) := by ring
      have hpart2 : ‖∫ r in Ioo a s,
          ((s - r) ^ (m - 1) / Real.Gamma m) • (fn n - f) r‖ ≤ η n * C_rl := by
        have hint_η : IntegrableOn
            (fun r ↦ ((s - r) ^ (m - 1) / Real.Gamma m) * η n) (Ioo 0 s) :=
          ContinuousOn.riemannLiouvilleIntegrable hm0
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ η n) (Icc 0 s))
        have hmono1 := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (hint_diff.mono_set (Ioo_subset_Ioo_left ha0.le)).norm
          (hint_η.mono_set (Ioo_subset_Ioo_left ha0.le)) measurableSet_Ioo fun r hr ↦ by
            have hsr : 0 < s - r := sub_pos.mpr hr.2
            have hrT : r ∈ Icc 0 T := ⟨(ha0.trans hr.1).le, hr.2.le.trans hs.2⟩
            have hr_ge_δ : δ n ≤ r := by
              by_contra hlt; exact lt_asymm hr.1 (lt_min hr.2 (not_le.mp hlt))
            have hfn_eq : fn n r = steklovAvg f T (δ₀ n) r := by
              simp [fn, smoothStep_eq_one_of_one_le ((one_le_div (hδ_pos n)).mpr hr_ge_δ)]
            rw [Pi.sub_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (hfn_eq ▸ hδ₀_err n r hrT) (by positivity))
        have hmono2 := setIntegral_mono_set hint_η
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
            have : 0 < s - r := sub_pos.mpr hr.2; have := hη_pos n; positivity)
          (ae_of_all _ fun r (hr : r ∈ Ioo a s) ↦ ⟨ha0.trans hr.1, hr.2⟩)
        have hval_s := riemannLiouvilleIntegral_const hm0 hs0.le (η n)
        rw [riemannLiouvilleIntegral_def, smul_eq_mul, sub_zero] at hval_s
        have hpow_s : s ^ m ≤ (T + 1) ^ m := Real.rpow_le_rpow hs0.le (by linarith [hs.2]) hm0.le
        calc ‖∫ r in Ioo a s, ((s - r) ^ (m - 1) / Real.Gamma m) • (fn n - f) r‖
            ≤ s ^ m / Real.Gamma (m + 1) * η n := (hmono1.trans hmono2).trans_eq hval_s
          _ ≤ (T + 1) ^ m / Real.Gamma (m + 1) * η n :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_s hGm1.le) (hη_pos n).le
          _ = η n * C_rl := by dsimp only [C_rl]; ring
      exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
  have hxn_ge : ∀ n, ∀ s ∈ Icc 0 T, xmin / 2 ≤ xn n s := by
    intro n s hs; have hxmin_s : xmin ≤ x s := hr₀_min hs
    have h1_abs := (abs_le.mp (hxn_err n s hs)).1
    have hδ_pow : (δ n) ^ m ≤ (xmin / 4) * Real.Gamma (m + 1) / (2 * B_f + 2) := by
      have hbase : δ n ≤ ((xmin / 4) * Real.Gamma (m + 1) / (2 * B_f + 2)) ^ (1 / m) :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc (δ n) ^ m ≤ (((xmin / 4) * Real.Gamma (m + 1) / (2 * B_f + 2)) ^ (1 / m)) ^ m :=
            Real.rpow_le_rpow (hδ_pos n).le hbase hm0.le
        _ = (xmin / 4) * Real.Gamma (m + 1) / (2 * B_f + 2) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one]
    have ht1 : (2 * B_f + 2) * (δ n) ^ m / Real.Gamma (m + 1) ≤ xmin / 4 := by
      calc (2 * B_f + 2) * (δ n) ^ m / Real.Gamma (m + 1)
          ≤ (2 * B_f + 2) * ((xmin / 4) * Real.Gamma (m + 1) / (2 * B_f + 2)) /
              Real.Gamma (m + 1) := by gcongr
        _ = xmin / 4 := by field_simp [hGm1.ne', (show (2 * B_f + 2 : ℝ) ≠ 0 by positivity)]
    have ht2 : η n * C_rl ≤ xmin / 4 := by
      calc η n * C_rl ≤ (xmin / (4 * (C_rl + 1))) * C_rl :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by dsimp only [C_rl]; positivity)
        _ ≤ xmin / 4 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  intro t ht
  have hstep : ∀ n, volterraLogTerm xstar (xn n t) ≤ volterraLogTerm xstar x₀ +
      riemannLiouvilleIntegral m 0 (fun s ↦ (1 - xstar / xn n s) * fn n s) t :=
    fun n ↦ volterraLogTerm_le_of_smooth_vanishing_forcing hm0 hm1 hT hxstar (hfn_cd n) (hfn0 n)
      (fun s hs ↦ lt_of_lt_of_le (half_pos hxmin) (hxn_ge n s hs)) t ht
  have hxn_lim : ∀ s ∈ Icc 0 T, Tendsto (fun n ↦ xn n s) atTop (𝓝 (x s)) := by
    intro s hs; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ hxn_err n s hs) ?_
    have hrp : Tendsto (fun n ↦ (δ n) ^ m) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hm0.ne'] using
        (Real.continuousAt_rpow_const 0 m (Or.inr hm0.le)).tendsto.comp hδ_tendsto
    simpa using ((tendsto_const_nhds.mul hrp).div_const (Real.Gamma (m + 1))).add
      (hη_tendsto.mul_const C_rl)
  have hlhs_lim : Tendsto (fun n ↦ volterraLogTerm xstar (xn n t)) atTop
      (𝓝 (volterraLogTerm xstar (x t))) := by
    simp_rw [volterraLogTerm_def]
    exact ((continuousAt_id.sub continuousAt_const).sub (continuousAt_const.mul
      ((continuousAt_id.div_const xstar).log
        (div_ne_zero (hx_pos t ht).ne' hxstar.ne')))).tendsto.comp (hxn_lim t ht)
  have hrhs_lim : Tendsto (fun n ↦ volterraLogTerm xstar x₀ +
      riemannLiouvilleIntegral m 0 (fun s ↦ (1 - xstar / xn n s) * fn n s) t) atTop
      (𝓝 (volterraLogTerm xstar x₀ +
        riemannLiouvilleIntegral m 0 (fun s ↦ (1 - xstar / x s) * f s) t)) := by
    refine tendsto_const_nhds.add ?_; rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · let dom : ℝ → ℝ :=
        fun s ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * ((1 + xstar / (xmin / 2)) * (B_f + 1))
      have hdom_int : IntegrableOn dom (Ioo 0 t) := by
        simpa [dom, smul_eq_mul] using (ContinuousOn.riemannLiouvilleIntegrable hm0
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦
            (1 + xstar / (xmin / 2)) * (B_f + 1)) (Icc 0 t)))
      simp only [riemannLiouvilleIntegral_def]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence dom
        (fun n ↦ (ContinuousOn.riemannLiouvilleIntegrable hm0
          (((continuousOn_const.sub (continuousOn_const.div
            ((continuousOn_const.add (continuousOn_riemannLiouvilleIntegral hm0 hT
              (hfn_cd n).continuous.continuousOn)).mono (Icc_subset_Icc_right ht.2))
            fun s hs ↦ (lt_of_lt_of_le (half_pos hxmin)
              (hxn_ge n s ⟨hs.1, hs.2.trans ht.2⟩)).ne'))).mul
            ((hfn_cd n).continuous.continuousOn.mono (Icc_subset_Icc_right ht.2))))
          |>.aestronglyMeasurable) hdom_int (fun n ↦ ?_) (?_ )
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h1x : |1 - xstar / xn n s| ≤ 1 + xstar / (xmin / 2) := by
          have hdiv := div_le_div_of_nonneg_left hxstar.le (half_pos hxmin) (hxn_ge n s hsT)
          rw [abs_le]; refine ⟨?_, ?_⟩ <;>
            linarith [div_nonneg hxstar.le (lt_of_lt_of_le (half_pos hxmin) (hxn_ge n s hsT)).le]
        rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h1x (hfn_bd n s hsT) (abs_nonneg _) (by positivity)) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hfn_s : Tendsto (fun n ↦ fn n s) atTop (𝓝 (f s)) := by
          obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδ_tendsto).2 s hs.1)
          have hev : ∀ᶠ n in atTop, fn n s = steklovAvg f T (δ₀ n) s :=
            eventually_atTop.mpr ⟨N, fun n hn ↦ by
              simp [fn, smoothStep_eq_one_of_one_le ((one_le_div (hδ_pos n)).mpr (hN n hn).le)]⟩
          refine (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ abs_nonneg _)
            (fun n ↦ hδ₀_err n s hsT) hη_tendsto)).congr' (hev.mono fun _ h ↦ h.symm)
        exact tendsto_const_nhds.smul ((tendsto_const_nhds.sub
          (tendsto_const_nhds.div (hxn_lim s hsT) (hx_pos s hsT).ne')).mul hfn_s)
  exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hstep

/-- **Fractional and integer-order Volterra–Goh Lyapunov integral inequality** on `[0, T]`
(`0 < m ≤ 1`): for any solution remaining in `posOctant`,
$V(u(t)) \le V(u_0) + I_0^m(\langle \nabla V(u), F(u)\rangle)(t)$. -/
theorem Params.IsPositive.volterraLyapunov_le_add_rlIntegral_of_isSolOn {P : Params}
    (hP : P.IsPositive) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {ustar u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hustar : ustar ∈ posOctant) (hu : P.IsSolOn m T u₀ u)
    (hpos : ∀ t ∈ Icc 0 T, u t ∈ posOctant) :
    ∀ t ∈ Icc 0 T,
      P.volterraLyapunov ustar (u t) ≤
        P.volterraLyapunov ustar u₀ +
          riemannLiouvilleIntegral m 0 (fun s ↦ P.volterraLyapunovPairing ustar (u s)) t := by
  have ha := hP.a_pos; have hβ := hP.β_pos; have hr := hP.r_pos
  have hw1 : 0 < (ustar 0 ^ 2 + P.a) / (P.a * P.β) := by positivity
  have hw2 : 0 < ustar 1 + P.r := by linarith [hustar.2.1]
  have hF_cont : ContinuousOn (fun s ↦ P.vectorField (u s)) (Icc 0 T) :=
    hP.continuousOn_vectorField_safeDomain.comp hu.continuousOn
      fun s hs ↦ hP.nonnegOctant_subset_safeDomain (posOctant_subset_nonnegOctant (hpos s hs))
  have hFi_cont : ∀ i : Fin 3, ContinuousOn (fun s ↦ P.vectorField (u s) i) (Icc 0 T) :=
    fun i ↦ (continuous_apply i).comp_continuousOn hF_cont
  have hterm_cont : ∀ i : Fin 3,
      ContinuousOn (fun s ↦ ((u s i - ustar i) / u s i) * P.vectorField (u s) i) (Icc 0 T) :=
    fun i ↦ ((((continuous_apply i).comp_continuousOn hu.continuousOn).sub continuousOn_const).div
      ((continuous_apply i).comp_continuousOn hu.continuousOn) fun s hs ↦ by
        fin_cases i <;> [exact (hpos s hs).1.ne'; exact (hpos s hs).2.1.ne';
          exact (hpos s hs).2.2.ne']).mul (hFi_cont i)
  have hpair_cont : ContinuousOn (fun s ↦ P.volterraLyapunovPairing ustar (u s)) (Icc 0 T) := by
    have hc1 : ContinuousOn (fun _ : ℝ ↦ (ustar 0 ^ 2 + P.a) / (P.a * P.β)) (Icc 0 T) :=
      continuousOn_const
    have hc2 : ContinuousOn (fun _ : ℝ ↦ ustar 1 + P.r) (Icc 0 T) := continuousOn_const
    exact ((hterm_cont 0).add ((hc1.mul (hterm_cont 1)).add (hc2.mul (hterm_cont 2)))).congr
      fun s _ ↦ by
        rw [Params.volterraLyapunovPairing_def]; dsimp only [Pi.add_apply, Pi.mul_apply]; ring
  intro t ht; have hT : 0 ≤ T := ht.1.trans ht.2
  rcases hm1.eq_or_lt with rfl | hm1_lt
  · rcases ht.1.eq_or_lt with rfl | ht0
    · simp [hu.init]
    · have hu_eq : ∀ s ∈ Icc 0 T,
          u s = u₀ + ∫ r in (0 : ℝ)..s, P.vectorField (u r) := fun s hs ↦ by
        have hvol := hu.eq_add_riemannLiouvilleIntegral zero_lt_one le_rfl hF_cont s hs
        rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hs.1] at hvol; exact hvol
      have hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (P.vectorField (u s)) s := fun s hs ↦ by
        have hd := intervalIntegral.integral_hasDerivAt_right
          ((hF_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
          ((hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hF_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
        refine (hd.const_add u₀).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hu_eq r ⟨hr.1.le, hr.2.le⟩
      have hV_cont : ContinuousOn (fun s ↦ P.volterraLyapunov ustar (u s)) (Icc 0 T) :=
        fun s hs ↦ ((continuousAt_volterraLyapunov P hustar (hpos s hs)).continuousWithinAt).comp
          (hu.continuousOn s hs) (mapsTo_univ _ _)
      have hV_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt (fun r ↦ P.volterraLyapunov ustar (u r))
            (P.volterraLyapunovPairing ustar (u s)) s := fun s hs ↦ by
        have hdi : ∀ i : Fin 3, HasDerivAt (fun r ↦ u r i) (P.vectorField (u s) i) s :=
          fun i ↦ show HasDerivAt ((ContinuousLinearMap.proj (R := ℝ) i) ∘ u)
            ((ContinuousLinearMap.proj (R := ℝ) i) (P.vectorField (u s))) s from
            (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hu_deriv s hs)
        have hlog_d : ∀ i : Fin 3, 0 < ustar i → 0 < u s i →
            HasDerivAt (fun r ↦ volterraLogTerm (ustar i) (u r i))
              (((u s i - ustar i) / u s i) * P.vectorField (u s) i) s := fun i hxi huxi ↦ by
          simp_rw [volterraLogTerm_def]
          refine (((hdi i).sub_const _).sub (((((hdi i).div_const (ustar i)).log
            (div_ne_zero huxi.ne' hxi.ne'))).const_mul (ustar i))).congr_deriv ?_
          field_simp [hxi.ne', huxi.ne']
        have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hsum := ((hlog_d 0 hustar.1 (hpos s hs').1).add
          ((hlog_d 1 hustar.2.1 (hpos s hs').2.1).const_mul
            ((ustar 0 ^ 2 + P.a) / (P.a * P.β)))).add
          ((hlog_d 2 hustar.2.2 (hpos s hs').2.2).const_mul (ustar 1 + P.r))
        refine (hsum.congr_deriv (by rw [Params.volterraLyapunovPairing_def]; ring))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
        dsimp only [Pi.add_apply]; rw [Params.volterraLyapunov_eq_sum]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hV_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hV_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hpair_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1, hftc, hu.init]; linarith
  · have hu_coord : ∀ i : Fin 3, ∀ s ∈ Icc 0 T,
        u s i = u₀ i + riemannLiouvilleIntegral m 0 (fun r ↦ P.vectorField (u r) i) s := by
      intro i s hs
      have hproj := congrArg (fun v : Fin 3 → ℝ ↦ v i)
        (hu.eq_add_riemannLiouvilleIntegral hm0 hm1 hF_cont s hs)
      dsimp only [Pi.add_apply] at hproj; rw [hproj]; congr 1
      have hint : IntegrableOn
          (fun r ↦ ((s - r) ^ (m - 1) / Real.Gamma m) • P.vectorField (u r)) (Ioo 0 s) :=
        ContinuousOn.riemannLiouvilleIntegrable hm0 (hF_cont.mono (Icc_subset_Icc_right hs.2))
      simpa only [riemannLiouvilleIntegral_def, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.map_smul_of_tower] using
        ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hint).symm
    have hcomp : ∀ i : Fin 3, 0 < ustar i →
        volterraLogTerm (ustar i) (u t i) ≤ volterraLogTerm (ustar i) (u₀ i) +
          riemannLiouvilleIntegral m 0
            (fun s ↦ ((u s i - ustar i) / u s i) * P.vectorField (u s) i) t := fun i hxi ↦ by
      have hpos_i : ∀ s ∈ Icc 0 T, 0 < u₀ i + riemannLiouvilleIntegral m 0
          (fun r ↦ P.vectorField (u r) i) s := fun s hs ↦ by
        rw [← hu_coord i s hs]; fin_cases i <;>
          [exact (hpos s hs).1; exact (hpos s hs).2.1; exact (hpos s hs).2.2]
      have hle_i := volterraLogTerm_le_of_continuous_forcing hm0 hm1_lt hT hxi (hFi_cont i)
        hpos_i t ht
      rw [← hu_coord i t ht] at hle_i
      refine hle_i.trans
        (add_le_add le_rfl (le_of_eq (riemannLiouvilleIntegral_congr fun s hs ↦ ?_)))
      rw [← hu_coord i s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      have huxi : 0 < u s i := by fin_cases i <;>
        [exact (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1;
         exact (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2.1;
         exact (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2.2]
      field_simp [huxi.ne']
    have hc0 := hcomp 0 hustar.1
    have hc1 := mul_le_mul_of_nonneg_left (hcomp 1 hustar.2.1) hw1.le
    have hc2 := mul_le_mul_of_nonneg_left (hcomp 2 hustar.2.2) hw2.le
    have hint0 : RiemannLiouvilleIntegrable m 0
        (fun s ↦ ((u s 0 - ustar 0) / u s 0) * P.vectorField (u s) 0) t :=
      ContinuousOn.riemannLiouvilleIntegrable hm0 ((hterm_cont 0).mono (Icc_subset_Icc_right ht.2))
    have hint_w : ∀ i : Fin 3, ∀ c : ℝ, RiemannLiouvilleIntegrable m 0
        (fun s ↦ c * (((u s i - ustar i) / u s i) * P.vectorField (u s) i)) t := fun i c ↦
      ContinuousOn.riemannLiouvilleIntegrable hm0
        ((continuousOn_const.mul (hterm_cont i)).mono (Icc_subset_Icc_right ht.2))
    rw [Params.volterraLyapunov_eq_sum, Params.volterraLyapunov_eq_sum]
    have hrw1 : ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) *
        riemannLiouvilleIntegral m 0
          (fun s ↦ ((u s 1 - ustar 1) / u s 1) * P.vectorField (u s) 1) t =
        riemannLiouvilleIntegral m 0
          (fun s ↦ ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) *
            (((u s 1 - ustar 1) / u s 1) * P.vectorField (u s) 1)) t := by
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]; rfl
    have hrw2 : (ustar 1 + P.r) *
        riemannLiouvilleIntegral m 0
          (fun s ↦ ((u s 2 - ustar 2) / u s 2) * P.vectorField (u s) 2) t =
        riemannLiouvilleIntegral m 0
          (fun s ↦ (ustar 1 + P.r) *
            (((u s 2 - ustar 2) / u s 2) * P.vectorField (u s) 2)) t := by
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]; rfl
    rw [mul_add, hrw1] at hc1; rw [mul_add, hrw2] at hc2
    have hadd12 := riemannLiouvilleIntegral_add hint0 (hint_w 1 ((ustar 0 ^ 2 + P.a) / (P.a * P.β)))
    have hadd123 := riemannLiouvilleIntegral_add
      (hint0.add (hint_w 1 ((ustar 0 ^ 2 + P.a) / (P.a * P.β)))) (hint_w 2 (ustar 1 + P.r))
    have hpair_eq : riemannLiouvilleIntegral m 0 (fun s ↦ P.volterraLyapunovPairing ustar (u s)) t =
        riemannLiouvilleIntegral m 0
          (((fun s ↦ ((u s 0 - ustar 0) / u s 0) * P.vectorField (u s) 0) +
            (fun s ↦ ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) *
              (((u s 1 - ustar 1) / u s 1) * P.vectorField (u s) 1))) +
            (fun s ↦ (ustar 1 + P.r) *
              (((u s 2 - ustar 2) / u s 2) * P.vectorField (u s) 2))) t :=
      riemannLiouvilleIntegral_congr fun s _ ↦ by
        rw [Params.volterraLyapunovPairing_def]; dsimp only [Pi.add_apply]; ring
    rw [hpair_eq, hadd123, hadd12]; linarith

/-- Non-vacuity witness for `Params.IsPositive.volterraLyapunov_le_add_rlIntegral_of_isSolOn`:
for `example5DimParams.toParams`, any interior equilibrium `ustar` gives a constant global
solution `fun _ ↦ ustar` in `posOctant` satisfying all integral-inequality hypotheses for every
`0 < m ≤ 1`. -/
theorem Params.IsPositive.volterraLyapunov_le_add_rlIntegral_nonvacuous :
    ∃ (P : Params) (m T : ℝ) (ustar u₀ : Fin 3 → ℝ) (u : ℝ → Fin 3 → ℝ),
      P.IsPositive ∧ 0 < m ∧ m ≤ 1 ∧ 0 < T ∧ ustar ∈ posOctant ∧ P.IsInteriorEq ustar ∧
      P.IsSolOn m T u₀ u ∧ (∀ t ∈ Icc 0 T, u t ∈ posOctant) ∧
      ∀ t ∈ Icc 0 T, P.volterraLyapunov ustar (u t) ≤
        P.volterraLyapunov ustar u₀ +
          riemannLiouvilleIntegral m 0 (fun s ↦ P.volterraLyapunovPairing ustar (u s)) t := by
  let D := example5DimParams
  have hD : D.IsPositive := example5DimParams_isPositive
  let P := D.toParams
  have hP : P.IsPositive := hD.toParams
  have ha : P.a = 6250 / 2209 := by
    rw [DimParams.toParams_a]
    change (25 / 100 : ℝ) ^ 2 * 10 / (47 / 100) ^ 2 = _; norm_num
  have hb : P.b = 21 / 94 := by
    rw [DimParams.toParams_b]; change (105 / 1000 : ℝ) / (47 / 100) = _; norm_num
  have hc : P.c = 5000 / 2209 := by
    rw [DimParams.toParams_c]; change (25 / 100 : ℝ) * 2 / (47 / 100) ^ 2 = _; norm_num
  have hs : P.s = 25 / 47 := by
    rw [DimParams.toParams_s]; change (25 / 100 : ℝ) / (47 / 100) = _; norm_num
  have hy : P.ystar = 150000 / 103823 := by
    rw [Params.ystar_def, DimParams.toParams_q, DimParams.toParams_p, DimParams.toParams_r]
    change (1 : ℝ) / (405 / 1000) /
      ((47 / 1000) * (47 / 100) ^ 2 / ((25 / 100) * 1 * (405 / 1000))) -
      20 * 1 * (25 / 100) / (47 / 100) ^ 2 = _
    norm_num
  have hcont : Continuous P.interiorCubic := by
    rw [show P.interiorCubic = fun x ↦ x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a) from
      funext P.interiorCubic_def]; fun_prop
  have hf0 : P.interiorCubic (31 / 40) < 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hf1 : 0 < P.interiorCubic (39 / 50) := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  obtain ⟨xstar, hx_Ioo, hcub⟩ := intermediate_value_Ioo
    (by norm_num : (31 / 40 : ℝ) ≤ 39 / 50) hcont.continuousOn ⟨hf0, hf1⟩
  have hb_lt : P.b < P.c * xstar / (P.a + xstar ^ 2) := by
    rw [ha, hb, hc, lt_div_iff₀ (by positivity)]
    nlinarith [hx_Ioo.1, hx_Ioo.2, sq_nonneg (xstar - 31 / 40)]
  let ustar : Fin 3 → ℝ := ![xstar, P.ystar, P.zstarOf xstar]
  have hustar : P.IsInteriorEq ustar :=
    isInteriorEq_of_interiorCubic_eq_zero hP (by rw [hy]; norm_num)
      ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩ hcub hb_lt
  have hsol : P.IsSolOn 1 1 ustar (fun _ ↦ ustar) :=
    (Params.isSolOn_iff).mpr (ODE.isCaputoIVPSolOn_iff.mpr
      ⟨continuousOn_const, rfl, fun t _ ↦ by
        have heq0 : P.vectorField ustar = 0 := hustar.2
        simpa only [heq0] using hasCaputoDerivAt_const 1 0 ustar t⟩)
  exact ⟨P, 1, 1, ustar, ustar, fun _ ↦ ustar, hP, zero_lt_one, le_rfl, zero_lt_one, hustar.1,
    hustar, hsol, fun _ _ ↦ hustar.1, fun t ht ↦
      hP.volterraLyapunov_le_add_rlIntegral_of_isSolOn zero_lt_one le_rfl hustar.1 hsol
        (fun _ _ ↦ hustar.1) t ht⟩

private lemma DimParams.IsPositive.toParams_sol_of_dim_sol {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {A : Set (Fin 3 → ℝ)}
    {X : ℝ → Fin 3 → ℝ} (hX_sol : D.IsSolIci m (X 0) X)
    (hX_A : ∀ s ∈ Ici (0 : ℝ), X s ∈ D.scaleState '' A) :
    let c : ℝ := D.a₀ ^ (1 / m)
    let x : ℝ → Fin 3 → ℝ := fun t ↦ D.unscaleState (X (c⁻¹ * t))
    (∀ s, D.scaleState (x (c * s)) = X s) ∧
      D.toParams.IsSolIci m (x 0) x ∧ ∀ t ∈ Ici (0 : ℝ), x t ∈ A := by
  intro c x; have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  have hX_eq : ∀ s, D.scaleState (x (c * s)) = X s := fun s ↦ by
    dsimp only [x]; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
      DimParams.scaleState_unscaleState hD]
  have hx0 : D.scaleState (x 0) = X 0 := by
    dsimp only [x]; rw [mul_zero, DimParams.scaleState_unscaleState hD]
  have hfn_eq : (fun s ↦ D.scaleState (x (c * s))) = X := funext hX_eq
  refine ⟨hX_eq, (DimParams.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mp ?_, fun t ht ↦ ?_⟩
  · rw [hx0, hfn_eq]; exact hX_sol
  · obtain ⟨y, hyA, hyX⟩ := hX_A (c⁻¹ * t) (mul_nonneg (inv_pos.mpr hc).le ht)
    dsimp only [x]; rw [← hyX, DimParams.unscaleState_scaleState hD]; exact hyA

/-- **Dimensional fractional and integer-order Lyapunov stability (`0 < m ≤ 1`)**:
when $D$ is positive and $d_0 = d_1$, Lyapunov stability of $E^*$ in $U$ lifts directly to
$\mathrm{scaleState}_D(E^*)$ in $\mathrm{scaleState}_D(U)$ for the dimensional Caputo system. -/
theorem DimParams.IsPositive.isCaputoLyapunovStableOn_of_toParams {D : DimParams}
    (hD : D.IsPositive) (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin 3 → ℝ)} {ustar : Fin 3 → ℝ}
    (hstab : ODE.IsCaputoLyapunovStableOn m D.toParams.vectorField 0 U ustar) :
    ODE.IsCaputoLyapunovStableOn m D.vectorField 0 (D.scaleState '' U) (D.scaleState ustar) := by
  obtain ⟨hustar_U, heq, hstab_eps⟩ := hstab
  refine ⟨mem_image_of_mem _ hustar_U,
    by rw [DimParams.vectorField_scaleState hD hd ustar, heq, ← DimParams.scaleStateCLM_apply,
      map_zero, smul_zero], fun ε hε ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hmap_eps⟩ := Metric.continuousAt_iff.mp (D.scaleStateCLM.continuous.continuousAt
    (x := ustar)) ε hε
  obtain ⟨δ₁, hδ₁, hball₁, hex₁, hstay₁⟩ := hstab_eps ε₁ hε₁
  obtain ⟨δ, hδ, hmap_del⟩ := Metric.continuousAt_iff.mp (D.unscaleStateCLM.continuous.continuousAt
    (x := D.scaleState ustar)) δ₁ hδ₁
  let c : ℝ := D.a₀ ^ (1 / m); have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  have hunsc_ball : ∀ {X₀}, X₀ ∈ Metric.ball (D.scaleState ustar) δ →
      D.unscaleState X₀ ∈ Metric.ball ustar δ₁ := fun hX₀ ↦ by
    simpa [DimParams.unscaleStateCLM_apply, DimParams.unscaleState_scaleState hD] using hmap_del hX₀
  refine ⟨δ, hδ, fun X₀ hX₀ ↦ by
      rw [← DimParams.scaleState_unscaleState hD X₀]
      exact mem_image_of_mem _ (hball₁ (hunsc_ball hX₀)),
    fun X₀ hX₀ ↦ ?_, fun X hX_sol hX_U hX₀ s hs ↦ ?_⟩
  · obtain ⟨x, hx_sol, hx_U⟩ := hex₁ (D.unscaleState X₀) (hunsc_ball hX₀)
    have hX_sol := (DimParams.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mpr hx_sol
    rw [DimParams.scaleState_unscaleState hD X₀] at hX_sol
    exact ⟨fun s ↦ D.scaleState (x (c * s)), hX_sol,
      fun s hs ↦ mem_image_of_mem _ (hx_U (c * s) (mul_nonneg hc.le hs))⟩
  · obtain ⟨_, hx_sol, hx_U⟩ := hD.toParams_sol_of_dim_sol hd hm0 hm1 hX_sol hX_U
    have hx₀ : D.unscaleState (X (c⁻¹ * 0)) ∈ Metric.ball ustar δ₁ := by
      simpa only [mul_zero] using hunsc_ball hX₀
    have hstep := hstay₁ _ hx_sol hx_U hx₀ (c * s) (mul_nonneg hc.le hs)
    have hsc_id : D.scaleState (D.unscaleState (X (c⁻¹ * (c * s)))) = X s := by
      rw [DimParams.scaleState_unscaleState hD, inv_mul_cancel_left₀ hc.ne']
    have hball_step := hmap_eps hstep
    rwa [DimParams.scaleStateCLM_apply, DimParams.scaleStateCLM_apply, hsc_id] at hball_step

/-- Contrapositive dimensional lift of local Lyapunov instability (`0 < m ≤ 1`). -/
theorem DimParams.IsPositive.not_isCaputoLyapunovStableOn_of_not_toParams
    {D : DimParams} (hD : D.IsPositive) (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin 3 → ℝ)} {ustar : Fin 3 → ℝ}
    (hnot : ¬ ODE.IsCaputoLyapunovStableOn m D.toParams.vectorField 0 U ustar) :
    ¬ ODE.IsCaputoLyapunovStableOn m D.vectorField 0
      (D.scaleState '' U) (D.scaleState ustar) := by
  intro hstab
  obtain ⟨hustar_U, heq, hstab_eps⟩ := hstab
  set c : ℝ := D.a₀ ^ (1 / m); have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  apply hnot
  have hustar_mem : ustar ∈ U := by
    obtain ⟨y, hy, hy_eq⟩ := hustar_U
    have hy' : D.unscaleState (D.scaleState y) = D.unscaleState (D.scaleState ustar) :=
      congrArg D.unscaleState hy_eq
    rw [DimParams.unscaleState_scaleState hD, DimParams.unscaleState_scaleState hD] at hy'
    exact hy' ▸ hy
  have hvf_eq : D.toParams.vectorField ustar = 0 := by
    have hsc := DimParams.vectorField_scaleState hD hd ustar
    rw [heq] at hsc
    have hunsc := congrArg D.unscaleStateCLM hsc
    rw [map_zero, map_smul, DimParams.unscaleStateCLM_apply,
      DimParams.unscaleState_scaleState hD] at hunsc
    exact (smul_eq_zero.mp hunsc.symm).resolve_left hD.a₀_pos.ne'
  refine ⟨hustar_mem, hvf_eq, fun ε hε ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hmap_eps⟩ :=
    Metric.continuousAt_iff.mp
      (D.unscaleStateCLM.continuous.continuousAt (x := D.scaleState ustar)) ε hε
  obtain ⟨δ₁, hδ₁, hball₁, hex₁, hstay₁⟩ := hstab_eps ε₁ hε₁
  obtain ⟨δ, hδ, hmap_del⟩ :=
    Metric.continuousAt_iff.mp (D.scaleStateCLM.continuous.continuousAt (x := ustar)) δ₁ hδ₁
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_, fun x hx_sol hx_U hx₀ s hs ↦ ?_⟩
  · have hmem := hball₁ (by simpa [DimParams.scaleStateCLM_apply] using hmap_del hx₀)
    obtain ⟨y, hy, hy_eq⟩ := hmem
    have hy' : D.unscaleState (D.scaleState y) = D.unscaleState (D.scaleState x₀) :=
      congrArg D.unscaleState hy_eq
    rw [DimParams.unscaleState_scaleState hD, DimParams.unscaleState_scaleState hD] at hy'
    exact hy' ▸ hy
  · obtain ⟨X, hX_sol, hX_U⟩ := hex₁ (D.scaleState x₀)
      (by simpa [DimParams.scaleStateCLM_apply] using hmap_del hx₀)
    have hX_sol' : D.IsSolIci m (X 0) X := by rw [hX_sol.init]; exact hX_sol
    obtain ⟨_, hx_sol, hx_U⟩ := hD.toParams_sol_of_dim_sol hd hm0 hm1 hX_sol' hX_U
    have hx_sol' : ODE.IsCaputoIVPSolIci m (fun _ ↦ D.toParams.vectorField) 0 x₀
        (fun s ↦ D.unscaleState (X (c⁻¹ * s))) := by
      have h0 : D.unscaleState (X (c⁻¹ * 0)) = x₀ := by
        rw [mul_zero, hX_sol.init, DimParams.unscaleState_scaleState hD]
      simpa only [c, h0] using (Params.isSolIci_iff).mp hx_sol
    exact ⟨fun s ↦ D.unscaleState (X (c⁻¹ * s)), hx_sol', hx_U⟩
  · let X : ℝ → Fin 3 → ℝ := fun t ↦ D.scaleState (x (c * t))
    have hX_sol : D.IsSolIci m (X 0) X := by
      have h0 : X 0 = D.scaleState (x 0) := by simp [X]
      rw [h0]
      exact (DimParams.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mpr hx_sol
    have hX_U : ∀ t ∈ Ici (0 : ℝ), X t ∈ D.scaleState '' U := fun t ht ↦
      mem_image_of_mem _ (hx_U (c * t) (mul_nonneg hc.le ht))
    have hX₀ : dist (X 0) (D.scaleState ustar) < δ₁ := by
      simpa [X, mul_zero, DimParams.scaleStateCLM_apply] using hmap_del hx₀
    have hstep := hstay₁ X hX_sol hX_U hX₀ (c⁻¹ * s) (mul_nonneg (inv_pos.mpr hc).le hs)
    have hball_step := hmap_eps hstep
    rw [DimParams.unscaleStateCLM_apply, DimParams.unscaleStateCLM_apply,
      DimParams.unscaleState_scaleState hD] at hball_step
    simpa only [X, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
      DimParams.unscaleState_scaleState hD] using hball_step

/-- Contrapositive dimensional lift of global asymptotic instability (`0 < m ≤ 1`). -/
theorem DimParams.IsPositive.not_isCaputoGloballyAsymptoticallyStableOn_of_not_toParams
    {D : DimParams} (hD : D.IsPositive) (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {S : Set (Fin 3 → ℝ)} {ustar : Fin 3 → ℝ}
    (hnot : ¬ ODE.IsCaputoGloballyAsymptoticallyStableOn m D.toParams.vectorField 0 S ustar) :
    ¬ ODE.IsCaputoGloballyAsymptoticallyStableOn m D.vectorField 0
      (D.scaleState '' S) (D.scaleState ustar) := by
  intro hgas
  obtain ⟨hustar_S, heq, hstab_eps, hattr⟩ := hgas
  set c : ℝ := D.a₀ ^ (1 / m); have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  apply hnot
  have hustar_mem : ustar ∈ S := by
    obtain ⟨y, hy, hy_eq⟩ := hustar_S
    have hy' : D.unscaleState (D.scaleState y) = D.unscaleState (D.scaleState ustar) :=
      congrArg D.unscaleState hy_eq
    rw [DimParams.unscaleState_scaleState hD, DimParams.unscaleState_scaleState hD] at hy'
    exact hy' ▸ hy
  have hvf_eq : D.toParams.vectorField ustar = 0 := by
    have hsc := DimParams.vectorField_scaleState hD hd ustar
    rw [heq] at hsc
    have hunsc := congrArg D.unscaleStateCLM hsc
    rw [map_zero, map_smul, DimParams.unscaleStateCLM_apply,
      DimParams.unscaleState_scaleState hD] at hunsc
    exact (smul_eq_zero.mp hunsc.symm).resolve_left hD.a₀_pos.ne'
  refine ⟨hustar_mem, hvf_eq, fun ε hε ↦ ?_, fun x hx_sol hx_S ↦ ?_⟩
  · obtain ⟨ε₁, hε₁, hmap_eps⟩ :=
      Metric.continuousAt_iff.mp
        (D.unscaleStateCLM.continuous.continuousAt (x := D.scaleState ustar)) ε hε
    obtain ⟨δ₁, hδ₁, hex₁, hstay₁⟩ := hstab_eps ε₁ hε₁
    obtain ⟨δ, hδ, hmap_del⟩ :=
      Metric.continuousAt_iff.mp (D.scaleStateCLM.continuous.continuousAt (x := ustar)) δ₁ hδ₁
    refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_, fun x hx_sol hx_S hx₀ s hs ↦ ?_⟩
    · obtain ⟨x₀_S, hx₀_ball⟩ := hx₀
      have hX₀_mem : D.scaleState x₀ ∈ (D.scaleState '' S) ∩ Metric.ball (D.scaleState ustar) δ₁ :=
        ⟨mem_image_of_mem _ x₀_S, by simpa [DimParams.scaleStateCLM_apply] using hmap_del hx₀_ball⟩
      obtain ⟨X, hX_sol, hX_S⟩ := hex₁ (D.scaleState x₀) hX₀_mem
      have hX_sol' : D.IsSolIci m (X 0) X := by rw [hX_sol.init]; exact hX_sol
      obtain ⟨_, hx_sol, hx_S⟩ := hD.toParams_sol_of_dim_sol hd hm0 hm1 hX_sol' hX_S
      have hx_sol' : ODE.IsCaputoIVPSolIci m (fun _ ↦ D.toParams.vectorField) 0 x₀
          (fun s ↦ D.unscaleState (X (c⁻¹ * s))) := by
        have h0 : D.unscaleState (X (c⁻¹ * 0)) = x₀ := by
          rw [mul_zero, hX_sol.init, DimParams.unscaleState_scaleState hD]
        simpa only [c, h0] using (Params.isSolIci_iff).mp hx_sol
      exact ⟨fun s ↦ D.unscaleState (X (c⁻¹ * s)), hx_sol', hx_S⟩
    · let X : ℝ → Fin 3 → ℝ := fun t ↦ D.scaleState (x (c * t))
      have hX_sol : D.IsSolIci m (X 0) X := by
        have h0 : X 0 = D.scaleState (x 0) := by simp [X]
        rw [h0]
        exact (DimParams.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mpr hx_sol
      have hX_S : ∀ t ∈ Ici (0 : ℝ), X t ∈ D.scaleState '' S := fun t ht ↦
        mem_image_of_mem _ (hx_S (c * t) (mul_nonneg hc.le ht))
      have hX₀ : dist (X 0) (D.scaleState ustar) < δ₁ := by
        simpa [X, mul_zero, DimParams.scaleStateCLM_apply] using hmap_del hx₀
      have hstep := hstay₁ X hX_sol hX_S hX₀ (c⁻¹ * s) (mul_nonneg (inv_pos.mpr hc).le hs)
      have hball_step := hmap_eps hstep
      rw [DimParams.unscaleStateCLM_apply, DimParams.unscaleStateCLM_apply,
        DimParams.unscaleState_scaleState hD] at hball_step
      simpa only [X, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
        DimParams.unscaleState_scaleState hD] using hball_step
  · let X : ℝ → Fin 3 → ℝ := fun t ↦ D.scaleState (x (c * t))
    have hX_sol : D.IsSolIci m (X 0) X := by
      have h0 : X 0 = D.scaleState (x 0) := by simp [X]
      rw [h0]
      exact (DimParams.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mpr hx_sol
    have hX_S : ∀ t ∈ Ici (0 : ℝ), X t ∈ D.scaleState '' S := fun t ht ↦
      mem_image_of_mem _ (hx_S (c * t) (mul_nonneg hc.le ht))
    have hlim := (D.unscaleStateCLM.continuous.tendsto (D.scaleState ustar)).comp
      ((hattr X hX_sol hX_S).comp (Filter.tendsto_id.const_mul_atTop (inv_pos.mpr hc)))
    have hfn_eq : (D.unscaleStateCLM ∘ X ∘ fun x_1 : ℝ ↦ c⁻¹ * id x_1) = x := funext fun s ↦ by
      simp only [Function.comp_apply, id_eq, X, DimParams.unscaleStateCLM_apply,
        ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, DimParams.unscaleState_scaleState hD]
    rwa [DimParams.unscaleStateCLM_apply, DimParams.unscaleState_scaleState hD, hfn_eq] at hlim

end Papers.arxiv_2401_06734

end
