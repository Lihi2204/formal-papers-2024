module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Papers.arxiv_2404_07666.Classes

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_07666.KeyLemmas
import TauCeti.Analysis.Calculus.Deriv.InjOn

/-!
# Theorem 6: Sense-Preserving Bounded-Derivative Landau Theorem and Refutation

Formalizes Theorem 6 (`\label{HLP-th12}`, `main.tex`, lines
629–631, 907–920, `arXiv:2404.07666`): `landauBoundedStretchExtremal Λ` is not sense-preserving
at `1 / Λ`, and univalence on `Metric.ball 0 (1 / Λ)` fails for `Λ = Real.exp (1 / 25)` while
holding for `9 / 5 ≤ Λ` (and on `Metric.ball 0 (1 / (2 * Λ))` for all `1 < Λ`).

## Main declarations
* `Papers.arxiv_2404_07666.exists_sensePreserving_bounded_deriv_h_witness`,
  `Papers.arxiv_2404_07666.not_isSensePreservingOn_landauBoundedStretchExtremal`
* `Papers.arxiv_2404_07666.exists_not_injOn_sensePreserving_bounded_deriv_h`,
  `Papers.arxiv_2404_07666.not_sensePreserving_bounded_deriv_h_landau`
* `Papers.arxiv_2404_07666.sensePreserving_bounded_deriv_h_injOn_ge_nine_fifths`,
  `Papers.arxiv_2404_07666.sensePreserving_bounded_deriv_h_injOn_half_inv`
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Non-vacuity witness and failure of `landauBoundedStretchExtremal` -/

section WitnessAndExtremal

/-- Non-vacuity witness: there exist `Λ > 1` and a non-holomorphic (`g ≠ 0`) sense-preserving
harmonic mapping `f = h + conj g` on `Metric.ball 0 1` satisfying `f 0 = h 0 = g 0 = 0`,
`planarWirtingerDeriv f 0 = 1`, `planarWirtingerDerivBar f 0 = 0`, and `‖deriv h z‖ < Λ` on
`Metric.ball 0 1`. -/
theorem exists_sensePreserving_bounded_deriv_h_witness :
    ∃ (Λ : ℝ) (f h g : ℂ → ℂ),
      1 < Λ ∧ IsSensePreservingOn f (ball 0 1) ∧
        AnalyticOnNhd ℂ h (ball 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        f 0 = 0 ∧ h 0 = 0 ∧ g 0 = 0 ∧
        planarWirtingerDeriv f 0 = 1 ∧ planarWirtingerDerivBar f 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ) ∧ g ≠ 0 := by
  let h : ℂ → ℂ := fun z ↦ z + z ^ 2 / 4; let g : ℂ → ℂ := fun z ↦ z ^ 2 / 4
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hdg_at (z : ℂ) : HasDerivAt g (z / 2) z :=
    ((by simpa using hasDerivAt_pow 2 z :
      HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * z) z).div_const 4).congr_deriv (by ring)
  have hdh_at (z : ℂ) : HasDerivAt h (1 + z / 2) z := (hasDerivAt_id' z).add (hdg_at z)
  have hh_diff : Differentiable ℂ h := fun z ↦ (hdh_at z).differentiableAt
  have hg_diff : Differentiable ℂ g := fun z ↦ (hdg_at z).differentiableAt
  have hsp : IsSensePreservingOn f (ball 0 1) := by
    rw [isSensePreservingOn_add_conj_iff (fun z _ ↦ hh_diff z) (fun z _ ↦ hg_diff z)]
    intro z hz
    have htri : 1 - ‖z / 2‖ ≤ ‖1 + z / 2‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-(z / 2))
    have hnorm : ‖z / 2‖ < 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp hz]
    rw [(hdh_at z).deriv, (hdg_at z).deriv]; linarith
  refine ⟨2, f, h, g, by norm_num, hsp,
    (hh_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _),
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _),
    fun _ _ ↦ rfl, by simp [f, h, g], by simp [h], by simp [g], ?_, ?_, ?_, ?_⟩
  · rw [planarWirtingerDeriv_add_conj (hh_diff 0) (hg_diff 0), (hdh_at 0).deriv]; simp
  · rw [planarWirtingerDerivBar_add_conj (hh_diff 0) (hg_diff 0), (hdg_at 0).deriv]; simp
  · intro z hz; rw [(hdh_at z).deriv]
    linarith [(norm_add_le (1 : ℂ) (z / 2)).trans_eq (by
      rw [norm_one, norm_div, Complex.norm_ofNat]), mem_ball_zero_iff.mp hz]
  · intro hg0; have h1 := congrFun hg0 2; norm_num [g] at h1

/-- For every `1 < Λ`, the extremal `landauBoundedStretchExtremal Λ` is not sense-preserving on
`Metric.ball 0 1`, since `1 / Λ ∈ Metric.ball 0 1` and its holomorphic derivative vanishes at
`1 / Λ`. -/
theorem not_isSensePreservingOn_landauBoundedStretchExtremal {Λ : ℝ} (hΛ : 1 < Λ) :
    ¬ IsSensePreservingOn (landauBoundedStretchExtremal Λ) (ball 0 1) := by
  intro hsp
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ; set z₀ : ℂ := ((1 / Λ : ℝ) : ℂ)
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_one hΛ0]
    exact hΛ
  have hda := (differentiableOn_landauBoundedStretchExtremal hΛ.le).differentiableAt
    (isOpen_ball.mem_nhds hz₀)
  have hd0 : deriv (landauBoundedStretchExtremal Λ) z₀ = 0 := by
    rw [deriv_landauBoundedStretchExtremal hΛ.le hz₀,
      show (1 : ℂ) - (Λ : ℂ) * z₀ = 0 by dsimp [z₀]; push_cast; field_simp [hΛ0.ne']; ring,
      mul_zero, zero_div]
  exact not_lt_of_ge (norm_nonneg _) (by simpa [planarWirtingerDeriv_of_differentiableAt hda,
    hd0] using (isSensePreservingOn_iff.mp hsp) z₀ hz₀)

end WitnessAndExtremal

/-! ### Direct counterexample to univalence on `ball 0 (1 / Λ)` -/

section Counterexample

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 from
    (le_total 0 x).elim (h x) fun hx ↦ by
      simpa [Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring] using h (-x) (neg_nonneg.mpr hx)
  intro y hy
  let φ : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hd : ∀ t : ℝ, HasDerivAt φ (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hd t).deriv]; exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset ht))
  have h0 : 0 ≤ φ y := by simpa [φ] using hmono le_rfl hy hy
  dsimp [φ] at h0; linarith

private noncomputable def ceE (s : ℝ) : ℝ := (1 / 25 : ℝ) * (39 / 400 - s ^ 2) / (1 / 400 + s ^ 2)

private noncomputable def ceTheta (s : ℝ) : ℝ := (2 / 25 : ℝ) * s / (1 / 400 + s ^ 2)

private lemma ceE_nonneg {s : ℝ} (hs : s ≤ 7 / 50) (hs0 : 0 ≤ s) : 0 ≤ ceE s :=
  div_nonneg (mul_nonneg (by norm_num) (by linarith [sq_le_sq' (by linarith) hs])) (by positivity)

private lemma ceE_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ceE t ≤ ceE s := by
  dsimp [ceE]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_le_sq' (by linarith) hst]

private lemma ceTheta_le_four_fifths (s : ℝ) : ceTheta s ≤ 4 / 5 := by
  dsimp [ceTheta]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (s - 1 / 20)]

private lemma ceTheta_min_le {t_lo t t_hi : ℝ} (h0 : 0 ≤ t_lo) (h1 : t_lo ≤ t) (h2 : t ≤ t_hi) :
    min (ceTheta t_lo) (ceTheta t_hi) ≤ ceTheta t := by
  rcases le_total t (1 / 20) with ht | ht <;> [refine (min_le_left _ _).trans ?_;
    refine (min_le_right _ _).trans ?_] <;>
    (dsimp [ceTheta]; rw [div_le_div_iff₀ (by positivity) (by positivity)])
  · nlinarith [show t_lo * t ≤ 1 / 400 by nlinarith]
  · nlinarith [show 1 / 400 ≤ t * t_hi by nlinarith]

private noncomputable def ceNumUb (t_lo t_hi : ℝ) : ℝ :=
  let th := min (ceTheta t_lo) (ceTheta t_hi)
  (1 / 20 : ℝ) * (1 - th ^ 2 / 2 + th ^ 4 / 24) - t_lo * (th - th ^ 3 / 6)

private noncomputable def ceSubintervalUb (t_lo t_hi : ℝ) : ℝ :=
  let e_lo := ceE t_hi; let e_hi := ceE t_lo; let num := ceNumUb t_lo t_hi
  if 0 ≤ num then (1 + e_lo + e_lo ^ 2 / 2)⁻¹ * num else max 0 (1 - e_hi) * num

private lemma ceIntegrand_le_subintervalUb {t_lo t t_hi : ℝ}
    (h0 : 0 ≤ t_lo) (h1 : t_lo ≤ t) (h2 : t ≤ t_hi) (h3 : t_hi ≤ 7 / 50) :
    Real.exp (-ceE t) * ((1 / 20 : ℝ) * Real.cos (ceTheta t) - t * Real.sin (ceTheta t)) ≤
      ceSubintervalUb t_lo t_hi := by
  set th := min (ceTheta t_lo) (ceTheta t_hi)
  have hth_nn : 0 ≤ th := by
    dsimp [th, ceTheta]; exact le_min (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity))
  have hth_le := ceTheta_min_le h0 h1 h2; have hθ_le := ceTheta_le_four_fifths t
  have hcos_ub : Real.cos (ceTheta t) ≤ 1 - th ^ 2 / 2 + th ^ 4 / 24 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi hth_nn
      (hθ_le.trans (by linarith [Real.two_le_pi])) hth_le).trans
      (cos_le_one_sub_sq_div_two_add_pow_four_div th)
  have hsin_lb : th - th ^ 3 / 6 ≤ Real.sin (ceTheta t) :=
    (Real.sin_ge_sub_cube hth_nn).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (hθ_le.trans (by linarith [Real.two_le_pi])) hth_le)
  have hnum_le : (1 / 20 : ℝ) * Real.cos (ceTheta t) - t * Real.sin (ceTheta t) ≤
      ceNumUb t_lo t_hi := by
    dsimp [ceNumUb, th]
    linarith [mul_le_mul h1 hsin_lb (by nlinarith [sq_nonneg th, hth_le.trans hθ_le])
      (h0.trans h1)]
  dsimp [ceSubintervalUb]; split_ifs with hnum_nn
  · have he_lo_nn := ceE_nonneg h3 (h0.trans (h1.trans h2))
    have hexp_ub : Real.exp (-ceE t) ≤ (1 + ceE t_hi + ceE t_hi ^ 2 / 2)⁻¹ :=
      (Real.exp_le_exp.mpr (by linarith [ceE_antitone (h0.trans h1) h2] :
        -ceE t ≤ -ceE t_hi)).trans <| by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (Real.quadratic_le_exp_of_nonneg he_lo_nn)
    exact (mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hexp_ub hnum_nn)
  · have hexp_lb : max 0 (1 - ceE t_lo) ≤ Real.exp (-ceE t) := max_le (Real.exp_pos _).le <|
      (by simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-ceE t_lo) :
        1 - ceE t_lo ≤ Real.exp (-ceE t_lo)).trans
        (Real.exp_le_exp.mpr (by linarith [ceE_antitone h0 h1]))
    exact (mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonpos_right hexp_lb (le_of_not_ge hnum_nn))

private lemma ceSubintervalUb_sum_neg :
    ∑ k ∈ Finset.range 10,
      (7 / 500 : ℝ) * ceSubintervalUb ((k : ℝ) * (7 / 500)) (((k : ℝ) + 1) * (7 / 500)) < 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [ceSubintervalUb, ceNumUb, ceE, ceTheta]

private lemma conj_of_deriv_conj_ball {u u' : ℂ → ℂ} (hu0 : u 0 = 0)
    (hu'_diff : DifferentiableOn ℂ u' (ball 0 1))
    (hdu : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt u (u' z) z)
    (hconj : ∀ z ∈ ball (0 : ℂ) 1, u' (conj z) = conj (u' z)) :
    ∀ z ∈ ball (0 : ℂ) 1, u (conj z) = conj (u z) := by
  have hseg (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
  have hint (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      IntervalIntegrable (fun s : ℝ ↦ u' ((s : ℂ) * w) * w) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable <| by
      rw [uIcc_of_le zero_le_one]
      exact (hu'_diff.continuousOn.comp (by fun_prop) (hseg w hw)).mul continuousOn_const
  have hftc (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      u w = ∫ s in (0 : ℝ)..1, u' ((s : ℂ) * w) * w := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact (hdu _ (hseg w hw t ht)).comp t
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w)) (hint w hw)
    simp only [Function.comp_apply, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      hu0, sub_zero] at h
    exact h.symm
  intro z hz
  rw [hftc (conj z) (by simpa [mem_ball_zero_iff, norm_conj] using hz), hftc z hz]
  calc ∫ s in (0 : ℝ)..1, u' ((s : ℂ) * conj z) * conj z
      = ∫ s in (0 : ℝ)..1, conj (u' ((s : ℂ) * z) * z) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          rw [show (s : ℂ) * conj z = conj ((s : ℂ) * z) by simp,
            hconj _ (hseg z hz s hs), map_mul]
    _ = conj (∫ s in (0 : ℝ)..1, u' ((s : ℂ) * z) * z) :=
        Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hint z hz)

/-- Direct univalence counterexample to Theorem 6 (`HLP-th12`): at `Λ = Real.exp (1 / 25)`,
there exists a normalized sense-preserving harmonic mapping `f = h + conj g` on `Metric.ball 0 1`
with `‖deriv h z‖ < Λ` everywhere on `Metric.ball 0 1` that is not injective on
`Metric.ball 0 (1 / Λ)`. -/
theorem exists_not_injOn_sensePreserving_bounded_deriv_h :
    ∃ (Λ : ℝ) (f h g : ℂ → ℂ),
      1 < Λ ∧ IsSensePreservingOn f (ball 0 1) ∧
        AnalyticOnNhd ℂ h (ball 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        f 0 = 0 ∧ h 0 = 0 ∧ g 0 = 0 ∧
        planarWirtingerDeriv f 0 = 1 ∧ planarWirtingerDerivBar f 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ) ∧
        ¬ Set.InjOn f (ball 0 (1 / Λ)) := by
  let a : ℝ := 1 / 25; let Λ : ℝ := Real.exp a
  have hΛ : 1 < Λ := Real.one_lt_exp_iff.mpr (by norm_num [a])
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  let h' : ℂ → ℂ := fun z ↦ (Λ : ℂ) * Complex.exp (-((a : ℂ) * (1 + z) / (1 - z)))
  let g' : ℂ → ℂ := fun z ↦ z * h' z
  have h1sub : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one] at this; linarith [mem_ball_zero_iff.mp hz]
  have hh'_diff : DifferentiableOn ℂ h' (ball 0 1) :=
    (differentiableOn_const _).mul (((((differentiableOn_const _).mul
      ((differentiableOn_const 1).add differentiableOn_id)).div
        ((differentiableOn_const 1).sub differentiableOn_id) h1sub).neg).cexp)
  have hg'_diff : DifferentiableOn ℂ g' (ball 0 1) := differentiableOn_id.mul hh'_diff
  obtain ⟨H, hH⟩ := hh'_diff.isExactOn_ball; obtain ⟨G, hG⟩ := hg'_diff.isExactOn_ball
  let h : ℂ → ℂ := fun z ↦ H z - H 0; let g : ℂ → ℂ := fun z ↦ G z - G 0
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hh_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt h (h' z) z :=
    fun z hz ↦ (hH z hz).sub_const (H 0)
  have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g (g' z) z :=
    fun z hz ↦ (hG z hz).sub_const (G 0)
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ := fun z hz ↦ by
    have hcay : 0 < (((1 : ℂ) + z) / ((1 : ℂ) - z)).re := by
      rw [Complex.div_re, ← add_div]; refine div_pos ?_ (Complex.normSq_pos.mpr (h1sub z hz))
      have hns : z.re * z.re + z.im * z.im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im]; linarith
    have hre_neg : (-((a : ℂ) * (1 + z) / (1 - z))).re < 0 := by
      rw [show (-((a : ℂ) * (1 + z) / (1 - z))) = -((a : ℂ) * ((1 + z) / (1 - z))) by ring,
        neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_lt_zero]
      exact mul_pos (by norm_num [a]) hcay
    rw [(hh_deriv z hz).deriv]; dsimp only [h']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, Complex.norm_exp]
    exact mul_lt_of_lt_one_right hΛ0 (Real.exp_lt_one_iff.mpr hre_neg)
  have hsp : IsSensePreservingOn f (ball 0 1) := by
    rw [isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh_deriv z hz).differentiableAt) (fun z hz ↦ (hg_deriv z hz).differentiableAt)]
    intro z hz; rw [(hh_deriv z hz).deriv, (hg_deriv z hz).deriv]; dsimp only [g']; rw [norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr
      (mul_ne_zero (ofReal_ne_zero.mpr hΛ0.ne') (Complex.exp_ne_zero _)))
      (mem_ball_zero_iff.mp hz)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh'_conj : ∀ z ∈ ball (0 : ℂ) 1, h' (conj z) = conj (h' z) := fun z _ ↦ by
    dsimp [h']; simp only [map_mul, map_div₀, map_add, map_sub, map_neg, map_one, conj_ofReal,
      ← Complex.exp_conj]
  have hconj_h := conj_of_deriv_conj_ball (sub_self (H 0)) hh'_diff hh_deriv hh'_conj
  have hconj_g := conj_of_deriv_conj_ball (sub_self (G 0)) hg'_diff hg_deriv
    (fun z hz ↦ by dsimp [g']; rw [map_mul, hh'_conj z hz])
  have hconj_f : ∀ z ∈ ball (0 : ℂ) 1, f (conj z) = conj (f z) := fun z hz ↦ by
    dsimp [f]; rw [hconj_h z hz, hconj_g z hz, map_add, conj_conj]
  refine ⟨Λ, f, h, g, hΛ, hsp,
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hh_deriv z hz).differentiableAt.differentiableWithinAt) isOpen_ball,
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt) isOpen_ball,
    fun _ _ ↦ rfl, by simp [f, h, g], sub_self _, sub_self _, ?_, ?_, hbound, ?_⟩
  · rw [planarWirtingerDeriv_add_conj (hh_deriv 0 h0).differentiableAt
      (hg_deriv 0 h0).differentiableAt, (hh_deriv 0 h0).deriv]
    simp only [h', add_zero, sub_zero, div_one, mul_one]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    exact Complex.ofReal_eq_one.mpr (by dsimp [Λ]; rw [← Real.exp_add]; simp)
  · rw [planarWirtingerDerivBar_add_conj (hh_deriv 0 h0).differentiableAt
      (hg_deriv 0 h0).differentiableAt, (hg_deriv 0 h0).deriv]; simp [g']
  · intro hinj
    have hinv_sq : (9221 / 10000 : ℝ) < (1 / Λ) ^ 2 := by
      have hexp := Real.exp_bound' (x := 2 * a) (by norm_num [a]) (by norm_num [a]) (n := 3)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp
      rw [show (1 / Λ) ^ 2 = (Real.exp (2 * a))⁻¹ by
        dsimp [Λ]; rw [one_div, inv_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]]
      exact (by norm_num : (9221 / 10000 : ℝ) < (152341 / 140625 : ℝ)⁻¹).trans_le
        (inv_anti₀ (Real.exp_pos _) (hexp.trans (by norm_num [a, Nat.factorial])))
    let γ : ℝ → ℂ := fun t ↦ ((19 / 20 : ℝ) : ℂ) + (t : ℂ) * I
    have hγ_ball_inv : ∀ t ∈ Icc (0 : ℝ) (7 / 50), γ t ∈ ball (0 : ℂ) (1 / Λ) := fun t ht ↦ by
      rw [mem_ball_zero_iff]
      have hns : ‖γ t‖ ^ 2 = (19 / 20 : ℝ) ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [γ]; simp; ring
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
        (by linarith [sq_le_sq' (by linarith [ht.1]) ht.2])
    have hγ_ball1 : ∀ t ∈ Icc (0 : ℝ) (7 / 50), γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦
      ball_subset_ball ((div_le_one hΛ0).mpr hΛ.le) (hγ_ball_inv t ht)
    let φ : ℝ → ℝ := fun t ↦ (f (γ t)).im
    let φ' : ℝ → ℝ := fun t ↦
      Λ * Real.exp (-ceE t) * ((1 / 20 : ℝ) * Real.cos (ceTheta t) - t * Real.sin (ceTheta t))
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) (7 / 50), HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have hγt := hγ_ball1 t ht
      have hγ_d : HasDerivAt γ I t := by simpa [γ] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add ((19 / 20 : ℝ) : ℂ)
      have hsum : HasDerivAt φ ((h' (γ t)).re + -(g' (γ t)).re) t := by
        convert ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
          ((hh_deriv (γ t) hγt).scomp t hγ_d)).add ((Complex.imCLM.comp
          Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
            ((hg_deriv (γ t) hγt).scomp t hγ_d))).congr_deriv ?_ using 1
        · ext s; simp [φ, f, Complex.add_im]
        · simp [Complex.imCLM_apply, smul_eq_mul]
      refine hsum.congr_deriv ?_
      have h1g : 1 - γ t = ((1 / 20 : ℝ) : ℂ) - (t : ℂ) * I :=
        Complex.ext (by simp [γ]; norm_num) (by simp [γ])
      have halg : -((a : ℂ) * (1 + γ t) / (1 - γ t)) =
          ((-ceE t : ℝ) : ℂ) + ((-ceTheta t : ℝ) : ℂ) * I := by
        rw [show -((a : ℂ) * (1 + γ t) / (1 - γ t)) = (-(a : ℂ) * (1 + γ t)) / (1 - γ t) by ring,
          div_eq_iff (h1sub (γ t) hγt), show 1 + γ t = ((39 / 20 : ℝ) : ℂ) + (t : ℂ) * I from
            Complex.ext (by simp [γ]; norm_num) (by simp [γ]), h1g]
        have hden : (1 / 400 : ℝ) + t ^ 2 ≠ 0 := by positivity
        apply Complex.ext
        all_goals
          simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          dsimp [ceE, ceTheta, a]; field_simp [hden]; ring
      have hexp : Complex.exp (-((a : ℂ) * (1 + γ t) / (1 - γ t))) =
          ((Real.exp (-ceE t) * Real.cos (ceTheta t) : ℝ) : ℂ) -
            ((Real.exp (-ceE t) * Real.sin (ceTheta t) : ℝ) : ℂ) * I := by
        rw [halg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
      rw [show (h' (γ t)).re + -(g' (γ t)).re = ((1 - γ t) * h' (γ t)).re by
        dsimp [g']; rw [← sub_eq_add_neg, ← Complex.sub_re]; congr 1; ring]
      dsimp [h', φ']; rw [hexp, h1g]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hφ0 : φ 0 = 0 := by
      have hc := hconj_f (γ 0) (hγ_ball1 0 ⟨le_rfl, by norm_num⟩)
      rw [show conj (γ 0) = γ 0 from
        Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im]; simp [γ])] at hc
      linarith [congrArg Complex.im hc.symm, Complex.conj_im (f (γ 0))]
    have hφ'_cont : Continuous φ' := by
      have hden : ∀ t : ℝ, 1 / 400 + t ^ 2 ≠ 0 := fun t ↦ by positivity
      dsimp [φ', ceE, ceTheta]; fun_prop (disch := exact hden _)
    have hφ_pos : 0 < φ (1 / 25) := by
      have hftc : φ (1 / 25) = ∫ t in (0 : ℝ)..(1 / 25), φ' t := by
        linarith [hφ0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
          rw [uIcc_of_le (by norm_num)] at ht; exact hφ_deriv t ⟨ht.1, ht.2.trans (by norm_num)⟩)
          (hφ'_cont.intervalIntegrable 0 (1 / 25))]
      have hlb : ∀ t ∈ Icc (0 : ℝ) (1 / 25),
          Λ * Real.exp (-39 / 25) * (1 / 500 : ℝ) ≤ φ' t := fun t ht ↦ by
        have hθ_nn : 0 ≤ ceTheta t := by
          dsimp [ceTheta]; exact div_nonneg (by linarith [ht.1]) (by positivity)
        have hθ_ub := ceTheta_le_four_fifths t
        have hcos : (17 / 25 : ℝ) ≤ Real.cos (ceTheta t) := by
          nlinarith [Real.one_sub_sq_div_two_le_cos (x := ceTheta t),
            sq_le_sq' (by linarith) hθ_ub]
        have hsin := mul_le_mul ht.2 ((Real.sin_le hθ_nn).trans hθ_ub)
          (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn
            (hθ_ub.trans (by linarith [Real.two_le_pi]))) (by norm_num)
        have hexp : Real.exp (-39 / 25) ≤ Real.exp (-ceE t) := Real.exp_le_exp.mpr <| by
          linarith [(by norm_num [ceE] : ceE 0 = 39 / 25) ▸ ceE_antitone le_rfl ht.1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hΛ0.le) (by linarith) (by norm_num)
          (mul_nonneg hΛ0.le (Real.exp_pos _).le)
      have hint_ge := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 25)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hφ'_cont.intervalIntegrable 0 (1 / 25)) hlb
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      exact (by positivity : 0 < (1 / 25 : ℝ) * (Λ * Real.exp (-39 / 25) * (1 / 500))).trans_le
        (hint_ge.trans_eq hftc.symm)
    have hφ_neg : φ (7 / 50) < 0 := by
      have hftc : φ (7 / 50) = ∫ t in (0 : ℝ)..(7 / 50), φ' t := by
        linarith [hφ0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
          rw [uIcc_of_le (by norm_num)] at ht; exact hφ_deriv t ht)
          (hφ'_cont.intervalIntegrable 0 (7 / 50))]
      let w : ℝ := 7 / 500; let pt : ℕ → ℝ := fun k ↦ (k : ℝ) * w
      have hsplit : ∑ k ∈ Finset.range 10, ∫ t in pt k..pt (k + 1), φ' t =
          ∫ t in pt 0..pt 10, φ' t := intervalIntegral.sum_integral_adjacent_intervals
        fun k _ ↦ hφ'_cont.intervalIntegrable (pt k) (pt (k + 1))
      rw [show pt 0 = 0 by simp [pt], show pt 10 = 7 / 50 by norm_num [pt, w], ← hftc] at hsplit
      have hterm_le : ∀ k ∈ Finset.range 10,
          ∫ t in pt k..pt (k + 1), φ' t ≤ Λ * (w * ceSubintervalUb (pt k) (pt (k + 1))) := by
        intro k hk
        have hlo_nn : 0 ≤ pt k := by dsimp [pt, w]; positivity
        have hlo_hi : pt k ≤ pt (k + 1) := by dsimp [pt, w]; push_cast; linarith
        have hhi_ub : pt (k + 1) ≤ 7 / 50 := by
          have hk9 : (k : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          dsimp [pt, w]; push_cast; linarith
        have hub : ∀ t ∈ Icc (pt k) (pt (k + 1)),
            φ' t ≤ Λ * ceSubintervalUb (pt k) (pt (k + 1)) := fun t ht ↦ by
          dsimp [φ']; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (ceIntegrand_le_subintervalUb hlo_nn ht.1 ht.2 hhi_ub) hΛ0.le
        have hint := intervalIntegral.integral_mono_on hlo_hi
          (hφ'_cont.intervalIntegrable (pt k) (pt (k + 1)))
          (intervalIntegrable_const (μ := MeasureTheory.volume)) hub
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show pt (k + 1) - pt k = w by dsimp [pt]; push_cast; ring] at hint; linarith
      exact ((Finset.sum_le_sum hterm_le).trans_eq' hsplit).trans_lt (by
        rw [← Finset.mul_sum]; simpa [pt, w] using mul_neg_of_pos_of_neg hΛ0
          ceSubintervalUb_sum_neg)
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 25 : ℝ) ≤ 7 / 50)
      (fun t ht ↦ (hφ_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      ⟨hφ_neg.le, hφ_pos.le⟩
    have hy₀_mem : y₀ ∈ Icc (0 : ℝ) (7 / 50) := ⟨by linarith [hy₀.1], hy₀.2⟩
    let z₁ : ℂ := γ y₀; let z₂ : ℂ := conj z₁
    have hz₁_mem := hγ_ball_inv y₀ hy₀_mem
    have hf_eq : f z₁ = f z₂ := by
      rw [show f z₂ = f (conj z₁) from rfl, hconj_f z₁ (hγ_ball1 y₀ hy₀_mem)]
      exact (Complex.ext (Complex.conj_re _) (by simp [show (f z₁).im = 0 from hy₀_eq])).symm
    have him := congrArg Complex.im
      (hinj hz₁_mem (by simpa [z₂, mem_ball_zero_iff, norm_conj] using hz₁_mem) hf_eq)
    dsimp [z₁, z₂] at him; simp [γ] at him; linarith [hy₀.1]

/-- Direct refutation of Theorem 6 (`HLP-th12`) retaining all standing and local hypotheses
(including `h 0 = 0` and `g 0 = 0`). -/
theorem not_sensePreserving_bounded_deriv_h_landau :
    ¬ ∀ Λ : ℝ, 1 < Λ →
      ∀ f h g : ℂ → ℂ,
        IsSensePreservingOn f (ball 0 1) →
        AnalyticOnNhd ℂ h (ball 0 1) → AnalyticOnNhd ℂ g (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
        f 0 = 0 → h 0 = 0 → g 0 = 0 →
        planarWirtingerDeriv f 0 = 1 → planarWirtingerDerivBar f 0 = 0 →
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ) →
        Set.InjOn f (ball 0 (1 / Λ)) := by
  intro hall
  obtain ⟨Λ, f, h, g, hΛ, hsp, hh, hg, hfg, hf0, hh0, hg0, hdh0, hdg0, hbound, hnot⟩ :=
    exists_not_injOn_sensePreserving_bounded_deriv_h
  exact hnot (hall Λ hΛ f h g hsp hh hg hfg hf0 hh0 hg0 hdh0 hdg0 hbound)

end Counterexample

/-! ### Repaired univalence theorems (`9 / 5 ≤ Λ` and `1 < Λ`) -/

section Repairs

private lemma one_sub_sq_div_two_add_pow_four_sub_pow_six_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y from
    (le_total 0 x).elim (h x) fun hx ↦ by
      simpa [Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring,
        show (-x) ^ 6 = x ^ 6 by ring] using h (-x) (neg_nonneg.mpr hx)
  intro y hy
  let φ : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  let φ' : ℝ → ℝ := fun t ↦ -Real.sin t + t - t ^ 3 / 6 + t ^ 5 / 120
  have hd1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by dsimp [φ']; ring)
  have hd2 : ∀ t : ℝ, HasDerivAt φ' (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦
    ((((Real.hasDerivAt_sin t).neg.add (hasDerivAt_id t)).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv
      (by ring)
  have hφ'_mono : MonotoneOn φ' (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hd2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hd2 t).deriv]; exact sub_nonneg.mpr (cos_le_one_sub_sq_div_two_add_pow_four_div t)
  have h0 : 0 ≤ φ y := by simpa [φ] using (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hd1 t).deriv]
      simpa [φ'] using hφ'_mono le_rfl (interior_subset ht) (interior_subset ht)) le_rfl hy hy
  dsimp [φ] at h0; linarith

private lemma cos_poly6_antitone :
    AntitoneOn (fun x : ℝ ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) (Ici 0) := by
  let p : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
  have hd : ∀ t : ℝ, HasDerivAt p (-t * ((1 - t ^ 2 / 12) ^ 2 + t ^ 4 / 720)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).congr_deriv
      (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hd t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma caratheodory_im_le {F : ℂ → ℂ} (hF : IsNormalizedCaratheodory F)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    |(F z).im| ≤ 2 * r / (1 - r ^ 2) := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr1)
  obtain ⟨_, _, hω_norm, hF_eq⟩ := hF.cayleySchwarzMap_spec
  set w := cayleySchwarzMap F z
  have hw_le : ‖w‖ ≤ r := (hω_norm z hz_ball).trans hz
  have hden_pos : 0 < (1 - w.re) ^ 2 + w.im ^ 2 := by
    have hns := Complex.normSq_pos.mpr
      (isUnit_one_sub_of_norm_lt_one (hw_le.trans_lt hr1)).ne_zero
    rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im] at hns; nlinarith
  have him : (F z).im = 2 * w.im / ((1 - w.re) ^ 2 + w.im ^ 2) := by
    rw [hF_eq z hz_ball, Complex.div_im, Complex.normSq_apply]; simp only [Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re, Complex.sub_im]; ring
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  rw [him, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hden_pos,
    div_le_div_iff₀ hden_pos h1r2]
  have hw_sq : w.re ^ 2 + |w.im| ^ 2 ≤ r ^ 2 := by
    rw [sq_abs, pow_two w.re, pow_two w.im, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg w]) hw_le
  have hid : (1 + r ^ 2) * (2 * r * (r * ((1 - w.re) ^ 2 + w.im ^ 2) - |w.im| * (1 - r ^ 2)) -
      (1 - r ^ 2) * (r ^ 2 - w.re ^ 2 - |w.im| ^ 2)) =
      ((1 + r ^ 2) * w.re - 2 * r ^ 2) ^ 2 +
        ((1 + r ^ 2) * |w.im| - r * (1 - r ^ 2)) ^ 2 := by rw [← sq_abs w.im]; ring
  have hpos_diff : 0 ≤ 2 * r * (r * ((1 - w.re) ^ 2 + w.im ^ 2) - |w.im| * (1 - r ^ 2)) -
      (1 - r ^ 2) * (r ^ 2 - w.re ^ 2 - |w.im| ^ 2) := by
    nlinarith [sq_nonneg ((1 + r ^ 2) * w.re - 2 * r ^ 2),
      sq_nonneg ((1 + r ^ 2) * |w.im| - r * (1 - r ^ 2)), show 0 < 1 + r ^ 2 by positivity]
  have hle : |w.im| * (1 - r ^ 2) ≤ r * ((1 - w.re) ^ 2 + w.im ^ 2) := by
    by_contra hlt; push Not at hlt
    nlinarith [mul_nonneg h1r2.le (by linarith : 0 ≤ r ^ 2 - w.re ^ 2 - |w.im| ^ 2)]
  linarith

private lemma exists_holomorphic_log_on_ball {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hu0 : u 0 = 1) (hune : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z) = u z := by
  obtain ⟨L₀, hL₀⟩ := ((hu.deriv isOpen_ball).div hu hune).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0
  have hL_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv u z / u z) z :=
    fun z hz ↦ (hL₀ z hz).sub_const (L₀ 0)
  let Q : ℂ → ℂ := fun z ↦ u z * Complex.exp (-L z)
  have hQ_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv Q z = 0 := fun z hz ↦ by
    have hq : HasDerivAt Q (deriv u z * Complex.exp (-L z) +
        u z * (Complex.exp (-L z) * -(deriv u z / u z))) z :=
      (hu.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul (hL_deriv z hz).neg.cexp
    rw [hq.deriv]; have hnz := hune z hz; field_simp [hnz]; ring
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 1) := fun z hz ↦
    ((hu.differentiableAt (isOpen_ball.mem_nhds hz)).mul
      ((hL_deriv z hz).differentiableAt.neg.cexp)).differentiableWithinAt
  refine ⟨L, fun z hz ↦ (hL_deriv z hz).differentiableAt.differentiableWithinAt,
    sub_self _, fun z hz ↦ ?_⟩
  have hconst := (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hQ_diff hQ_deriv hz (mem_ball_self one_pos)
  have hq : Q z = 1 := by simpa [Q, L, hu0] using hconst
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp
    (by simpa [Q, Complex.exp_neg, div_eq_mul_inv] using hq)).symm

private lemma injOn_ball_of_im_log_bound {Λ r B : ℝ} (hΛ : 1 < Λ) (hr0 : 0 < r) (hr1 : r < 1)
    (hB : 2 * Real.log Λ * r / (1 - r ^ 2) ≤ B)
    (hrB : r < 1 - B ^ 2 / 2 + B ^ 4 / 24 - B ^ 6 / 720)
    {f h g : ℂ → ℂ} (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ) :
    Set.InjOn f (ball 0 r) := by
  let h₀ : ℂ → ℂ := fun z ↦ h z - h 0; let g₀ : ℂ → ℂ := fun z ↦ g z - g 0
  have hf_eq0 : ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + conj (g₀ z) := fun z hz ↦ by
    have h0 : h 0 + conj (g 0) = 0 := by rw [← hfg 0 (mem_ball_self one_pos), hf0]
    dsimp [h₀, g₀]; rw [map_sub]; linear_combination hfg z hz + h0
  have hdh₀ : ∀ z ∈ ball (0 : ℂ) 1, deriv h₀ z = deriv h z :=
    fun z hz ↦ ((hh z hz).differentiableAt.hasDerivAt.sub_const _).deriv
  have hdg₀ : ∀ z ∈ ball (0 : ℂ) 1, deriv g₀ z = deriv g z :=
    fun z hz ↦ ((hg z hz).differentiableAt.hasDerivAt.sub_const _).deriv
  have hsp_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g₀ z‖ < ‖deriv h₀ z‖ :=
    (isSensePreservingOn_add_conj_iff (fun z hz ↦ (hh z hz).differentiableAt.sub_const _)
      (fun z hz ↦ (hg z hz).differentiableAt.sub_const _)).mp fun z hz ↦ by
      have h_nhds : f =ᶠ[𝓝 z] fun w ↦ h₀ w + conj (g₀ w) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz) hf_eq0
      have hlt := (isSensePreservingOn_iff.mp hf) z hz
      rwa [h_nhds.planarWirtingerDeriv, h_nhds.planarWirtingerDerivBar] at hlt
  have hdh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h₀ z ≠ 0 :=
    fun z hz h0 ↦ not_lt_of_ge (norm_nonneg _) (by simpa [h0] using hsp_norm z hz)
  have hh₀_diff : DifferentiableOn ℂ h₀ (ball 0 1) :=
    hh.differentiableOn.sub (differentiableOn_const _)
  have hg₀_diff : DifferentiableOn ℂ g₀ (ball 0 1) :=
    hg.differentiableOn.sub (differentiableOn_const _)
  let ω : ℂ → ℂ := fun z ↦ deriv g₀ z / deriv h₀ z
  have hω_le : ∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖ := fun z hz ↦
    Complex.norm_le_norm_of_mapsTo_ball
      ((hg₀_diff.deriv isOpen_ball).div (hh₀_diff.deriv isOpen_ball) hdh_ne)
      (fun w hw ↦ by rw [mem_closedBall_zero_iff]; dsimp [ω]; rw [norm_div,
        div_le_one (norm_pos_iff.mpr (hdh_ne w hw))]; exact (hsp_norm w hw).le)
      (by simp [ω, hdg₀ 0 (mem_ball_self one_pos), hg'0]) (mem_ball_zero_iff.mp hz)
  obtain ⟨L, hL_diff, hL0, hL_exp⟩ := exists_holomorphic_log_on_ball
    (hh₀_diff.deriv isOpen_ball) (by rw [hdh₀ 0 (mem_ball_self one_pos), hh'0]) hdh_ne
  let C : ℝ := Real.log Λ; have hC : 0 < C := Real.log_pos hΛ
  let F : ℂ → ℂ := fun z ↦ 1 - L z / (C : ℂ)
  have hF_car : IsNormalizedCaratheodory F := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨(differentiableOn_const 1).sub (hL_diff.div_const _), fun z hz ↦ ?_⟩,
      by simp [F, hL0]⟩
    simp only [F, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, sub_nonneg,
      div_le_one hC]
    refine (Real.exp_lt_exp.mp ?_).le
    rw [Real.exp_log (zero_lt_one.trans hΛ), ← Complex.norm_exp, hL_exp z hz, hdh₀ z hz]
    exact hbound z hz
  have hB_nn : 0 ≤ B :=
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC.le) hr0.le) (by nlinarith)).trans hB
  have hLim_le : ∀ z ∈ ball (0 : ℂ) r, |(L z).im| ≤ B := fun z hz ↦ by
    have hFim := caratheodory_im_le hF_car hr0 hr1 (mem_ball_zero_iff.mp hz).le
    rw [show (F z).im = -(L z).im / C by simp only [F, Complex.sub_im, Complex.one_im,
      Complex.div_ofReal_im, zero_sub, neg_div], abs_div, abs_neg, abs_of_pos hC,
      div_le_iff₀ hC] at hFim
    linarith [show 2 * r / (1 - r ^ 2) * C = 2 * C * r / (1 - r ^ 2) by ring]
  have h_hol_inj : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h₀ z + μ * g₀ z) (ball 0 r) := fun μ hμ ↦ by
    refine (convex_ball (0 : ℂ) r).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ ?_
    rw [one_mul]; have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
    have hH_d : HasDerivAt (fun w ↦ h₀ w + μ * g₀ w) (deriv h₀ z + μ * deriv g₀ z) z :=
      (hh₀_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt.add
        ((hg₀_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt.const_mul μ)
    rw [hH_d.deriv, show deriv h₀ z + μ * deriv g₀ z = deriv h₀ z * (1 + μ * ω z) by
      dsimp [ω]; field_simp [hdh_ne z hz1], ← hL_exp z hz1,
      show Complex.exp (L z) = ((Real.exp (L z).re : ℝ) : ℂ) * Complex.exp ((L z).im * I) by
        conv_lhs => rw [← Complex.re_add_im (L z)]
        rw [Complex.exp_add, Complex.ofReal_exp],
      mul_assoc, RCLike.re_to_complex, Complex.re_ofReal_mul]
    refine mul_pos (Real.exp_pos _) ?_
    set u : ℂ := Complex.exp ((L z).im * I)
    have hre_u : u.re = Real.cos (L z).im := by
      dsimp [u]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [mul_add, mul_one, Complex.add_re, hre_u]
    have hcos_lb : 1 - B ^ 2 / 2 + B ^ 4 / 24 - B ^ 6 / 720 ≤ Real.cos (L z).im :=
      (cos_poly6_antitone (abs_nonneg _) hB_nn (hLim_le z hz)).trans <| by
        simpa [Real.cos_abs] using one_sub_sq_div_two_add_pow_four_sub_pow_six_le_cos |(L z).im|
    have hpert : -(u * (μ * ω z)).re < r := by
      rw [← Complex.neg_re]
      calc (-(u * (μ * ω z))).re ≤ ‖-(u * (μ * ω z))‖ := Complex.re_le_norm _
        _ = ‖ω z‖ := by rw [norm_neg, norm_mul, norm_mul,
            Complex.norm_exp_ofReal_mul_I, hμ, one_mul, one_mul]
        _ ≤ ‖z‖ := hω_le z hz1
        _ < r := mem_ball_zero_iff.mp hz
    linarith
  intro z₁ hz₁ z₂ hz₂ hfeq
  rw [hf_eq0 z₁ (ball_subset_ball hr1.le hz₁), hf_eq0 z₂ (ball_subset_ball hr1.le hz₂)] at hfeq
  by_cases hg_eq : g₀ z₁ = g₀ z₂
  · refine h_hol_inj 1 norm_one hz₁ hz₂ ?_
    dsimp only; rw [one_mul, one_mul]; linear_combination hfeq - congrArg conj hg_eq + hg_eq
  · set w := g₀ z₁ - g₀ z₂; set μ := conj w / w
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hg_eq
    refine h_hol_inj μ (by dsimp [μ]; rw [norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hw0)]) hz₁ hz₂ ?_
    have hsub : h₀ z₁ - h₀ z₂ = -conj w := by dsimp [w]; rw [map_sub]; linear_combination hfeq
    dsimp only; rw [← sub_eq_zero,
      show h₀ z₁ + μ * g₀ z₁ - (h₀ z₂ + μ * g₀ z₂) = (h₀ z₁ - h₀ z₂) + μ * w by dsimp [w]; ring,
      hsub, div_mul_cancel₀ _ hw0, neg_add_cancel]

private lemma two_mul_sub_div_add_lt_log {x : ℝ} (hx : 1 < x) :
    2 * (x - 1) / (x + 1) < Real.log x := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t ∈ Icc (1 : ℝ) x, HasDerivAt ψ ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht; have ht0 : 0 < t := zero_lt_one.trans_le ht.1; have ht1 : 0 < t + 1 := by linarith
    refine ((Real.hasDerivAt_log ht0.ne').sub
      ((((hasDerivAt_id t).sub_const 1).const_mul 2).div
        ((hasDerivAt_id t).add_const 1) ht1.ne')).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht0.ne', ht1.ne']; ring
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc 1 x)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.1.ne'))
        (by have := zero_lt_one.trans ht.1; positivity)) ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  simp only [ψ, Real.log_one, sub_self] at hlt; linarith

private lemma two_mul_mul_log_div_sq_sub_one_antitone :
    AntitoneOn (fun x : ℝ ↦ 2 * x * Real.log x / (x ^ 2 - 1)) (Ici (9 / 5)) := by
  let b : ℝ → ℝ := fun x ↦ 2 * x * Real.log x / (x ^ 2 - 1)
  have hd : ∀ t ∈ Ici (9 / 5 : ℝ),
      HasDerivAt b (2 * ((t ^ 2 - 1) - (t ^ 2 + 1) * Real.log t) / (t ^ 2 - 1) ^ 2) t := by
    intro t ht; have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have hden : t ^ 2 - 1 ≠ 0 := by have := Set.mem_Ici.mp ht; nlinarith
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s * Real.log s) (2 * Real.log t + 2) t := by
      refine (((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
      simp only [id_eq]; field_simp [ht0.ne']
    refine (hnum.div (by simpa using (hasDerivAt_pow 2 t).sub_const 1) hden).congr_deriv ?_
    field_simp [hden]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici (9 / 5))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hd t ht.le).deriv]
  have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.le
  have h1 : t ^ 2 - 1 < (t ^ 2 + 1) * (2 * (t - 1) / (t + 1)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < t + 1)]
    nlinarith [pow_pos (sub_pos.mpr ht1) 3]
  have h2 := h1.trans (mul_lt_mul_of_pos_left (two_mul_sub_div_add_lt_log ht1) (by positivity))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- **Repaired Theorem 6 (Sharp threshold `9 / 5 ≤ Λ`)**: if `9 / 5 ≤ Λ` and `f = h + conj g`
is a normalized sense-preserving harmonic mapping on `Metric.ball 0 1` with `‖deriv h z‖ < Λ`,
then `f` is univalent on `Metric.ball 0 (1 / Λ)`. -/
theorem sensePreserving_bounded_deriv_h_injOn_ge_nine_fifths {Λ : ℝ} (hΛ : 9 / 5 ≤ Λ)
    {f h g : ℂ → ℂ} (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ) :
    Set.InjOn f (ball 0 (1 / Λ)) := by
  have hΛ1 : 1 < Λ := lt_of_lt_of_le (by norm_num) hΛ; have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ1
  let r : ℝ := 1 / Λ; have hr_le : r ≤ 5 / 9 := by dsimp [r]; rw [div_le_iff₀ hΛ0]; linarith
  let S : ℝ := 2 * ((∑ i ∈ Finset.range 4, (2 / 7 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
    (2 / 7 : ℝ) ^ (2 * 4 + 1) / (1 - (2 / 7 : ℝ) ^ 2))
  have hlog95 : Real.log (9 / 5) ≤ S := by
    have hdiv := Real.log_div_le_sum_range_add (x := (2 / 7 : ℝ)) (by norm_num) (by norm_num) 4
    rw [show (1 + (2 / 7 : ℝ)) / (1 - (2 / 7 : ℝ)) = 9 / 5 by norm_num] at hdiv; linarith
  have hB : 2 * Real.log Λ * r / (1 - r ^ 2) ≤ 945 / 1000 := by
    rw [show 2 * Real.log Λ * r / (1 - r ^ 2) = 2 * Λ * Real.log Λ / (Λ ^ 2 - 1) by
      dsimp [r]; field_simp [hΛ0.ne', show Λ ^ 2 - 1 ≠ 0 by nlinarith]]
    refine (two_mul_mul_log_div_sq_sub_one_antitone le_rfl hΛ hΛ).trans ?_
    dsimp only; rw [show 2 * (9 / 5 : ℝ) * Real.log (9 / 5) / ((9 / 5 : ℝ) ^ 2 - 1) =
      (45 / 28 : ℝ) * Real.log (9 / 5) by ring]
    exact (mul_le_mul_of_nonneg_left hlog95 (by norm_num)).trans (by dsimp [S]; simp only
      [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num)
  exact injOn_ball_of_im_log_bound hΛ1 (div_pos one_pos hΛ0) ((div_lt_one hΛ0).mpr hΛ1) hB
    (hr_le.trans_lt (by norm_num)) hf hf0 hh hg hfg hh'0 hg'0 hbound

/-- **Repaired Theorem 6 (Universal radius `1 / (2 * Λ)` for all `1 < Λ`)**: for every `1 < Λ`,
any normalized sense-preserving harmonic mapping `f = h + conj g` on `Metric.ball 0 1` with
`‖deriv h z‖ < Λ` is univalent on `Metric.ball 0 (1 / (2 * Λ))`. -/
theorem sensePreserving_bounded_deriv_h_injOn_half_inv {Λ : ℝ} (hΛ : 1 < Λ)
    {f h g : ℂ → ℂ} (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ < Λ) :
    Set.InjOn f (ball 0 (1 / (2 * Λ))) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ; let r : ℝ := 1 / (2 * Λ)
  have hr_half : r < 1 / 2 := by
    dsimp [r]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlog : Real.log Λ < (Λ ^ 2 - 1) / (2 * Λ) := by
    have hg := log_gt_half_sub_inv (inv_pos.mpr hΛ0) (inv_lt_one_of_one_lt₀ hΛ)
    rw [Real.log_inv, inv_inv] at hg
    linarith [show (Λ ^ 2 - 1) / (2 * Λ) = -((Λ⁻¹ - Λ) / 2) by field_simp [hΛ0.ne']; ring]
  have hB : 2 * Real.log Λ * r / (1 - r ^ 2) ≤ 1 / 2 := by
    rw [show 2 * Real.log Λ * r / (1 - r ^ 2) = 4 * Λ * Real.log Λ / (4 * Λ ^ 2 - 1) by
      dsimp [r]; field_simp [hΛ0.ne', show 4 * Λ ^ 2 - 1 ≠ 0 by nlinarith]; ring]
    have h1 : 4 * Λ * Real.log Λ < 2 * (Λ ^ 2 - 1) := by
      linarith [mul_lt_mul_of_pos_left hlog (by positivity : 0 < 4 * Λ),
        show 4 * Λ * ((Λ ^ 2 - 1) / (2 * Λ)) = 2 * (Λ ^ 2 - 1) by field_simp [hΛ0.ne']; ring]
    rw [div_le_iff₀ (by nlinarith : 0 < 4 * Λ ^ 2 - 1)]; nlinarith
  exact injOn_ball_of_im_log_bound hΛ (div_pos one_pos (by positivity))
    (hr_half.trans (by norm_num)) hB (hr_half.trans (by norm_num)) hf hf0 hh hg hfg
    hh'0 hg'0 hbound

end Repairs

end Papers.arxiv_2404_07666
