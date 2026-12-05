module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_12124.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Method II Rectangular Impulse, Overdamped Divergence, and Gaussian Spike (`arXiv:2402.12124v1`)

Formalization of Section 6 (Eqs. 66–75) and Section 8 (Eqs. 85–86) of Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`):

## Main declarations

- `rectangularStiffness_total_impulse`, `rectangularMicroWork_eq_two_quenches`,
  `rectangularMicroWork_decomp`, `rectangular_G₁_isBigO`, `rectangular_S₁_isBigO`,
  `rectangular_L₁_isBigO`, `rectangularMicroWork_tendsto_deltaMicroWork`: total impulse
  $\int_0^\epsilon (k_\epsilon(t) - k_0)\,dt = a$, two-quench decomposition $W = W_{01} + W_{10}$,
  uniform small-$\epsilon$ asymptotics, and $\epsilon \to 0^+$ convergence
  $W_\epsilon \to W(q_0, v_0)$ (Eqs. 66–75).
- `overdamped_rectangularMicroWork_tendsto_atTop`, `gaussianStiffness_total_impulse`:
  overdamped $|W_\epsilon| \to \infty$ divergence as $\epsilon \to 0^+$ and total impulse
  $\int_{-\infty}^\infty (k_\epsilon(t) - k_0)\,dt = a$ of the Gaussian spike (Eqs. 85–86).

## Source correspondence

- Section 6 (`main.tex` lines 653–751): Eqs. (`protocol2`) [Eq. 66], (`work`) [Eq. 67],
  (`aux12`) [Eq. 68], (`sol2`) [Eq. 70], (`WW1`) [Eq. 72], (`relax_zero`) [Eq. 73], and
  (`WW3`) [Eq. 75].
- Section 8 (`main.tex` lines 896–941): Eq. (`gauss`) [Eq. 86] and overdamped comparison
  (Eq. 85, lines 897–906).

## Formalization Notes

- Eq. (72) (`\label{WW1}`, `main.tex:714-724`) prints
  `-[S_1(\epsilon) q + G_1(\epsilon) v] L_1(\epsilon)` inside the negated second bracket,
  corresponding to `+(S_1 q + G_1 v) L_1` in the cross-term expansion of
  `(q S_1 + v G_1 + L_1)^2`; `rectangularMicroWork_decomp` proves the exact identity with the
  corrected sign `+(S_1 q + G_1 v) L_1`, and `Counterexamples.counterexample_eq72_rectangular_sign`
  refutes the literal printed identity on a genuine carrier.
-/

namespace Papers.arxiv_2402_12124

open Asymptotics Filter MeasureTheory Set Topology

/-! ### Private Smoothness and Interval-Integral Helpers -/

private lemma continuous_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) :
    Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (h x).continuousAt

private lemma relaxation_G₀_hasDerivAt {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (t : ℝ) : HasDerivAt G₀ (R₀ t) t := by
  have hd := (h.hG₀_smooth.differentiable (by decide) t).hasDerivAt; rwa [h.hG₀_deriv t] at hd

private lemma relaxation_S₀_hasDerivAt {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (t : ℝ) : HasDerivAt S₀ (-ω₀ ^ 2 * G₀ t) t := by
  have hd := (h.hS₀_smooth.differentiable (by decide) t).hasDerivAt; rwa [h.hS₀_deriv t] at hd

private lemma relaxation_R₀_hasDerivAt {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (t : ℝ) : HasDerivAt R₀ (deriv R₀ t) t :=
  (h.hR₀_smooth.differentiable one_ne_zero t).hasDerivAt

private lemma relaxation_R₀_deriv_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous (deriv R₀) :=
  (contDiff_one_iff_deriv.mp h.hR₀_smooth).2

private lemma relaxation_G₀_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous G₀ :=
  continuous_of_hasDerivAt (relaxation_G₀_hasDerivAt h)

private lemma relaxation_S₀_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous S₀ :=
  continuous_of_hasDerivAt (relaxation_S₀_hasDerivAt h)

private lemma relaxation_R₀_continuous {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) : Continuous R₀ :=
  continuous_of_hasDerivAt (relaxation_R₀_hasDerivAt h)

private lemma exists_nonneg_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∃ B ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn (s := Icc a b)
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩

private lemma integral_eq_sub_of_hasDerivAt_cont {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (a b : ℝ) :
    ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) (hf'.intervalIntegrable a b)

private lemma abs_intervalIntegral_le {f : ℝ → ℝ} {a b C : ℝ} (hf : ∀ x ∈ uIcc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * |b - a| := by
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
    (a := a) (b := b) (C := C) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hf x (uIoc_subset_uIcc hx)

private lemma abs_intervalIntegral_le_of_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ C) : |∫ x in a..b, f x| ≤ C * (b - a) := by
  have h1 := abs_intervalIntegral_le (a := a) (b := b) fun x hx ↦ hf x (uIcc_of_le hab ▸ hx)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h1


public section

/-! ### Section 6: Method II Rectangular Impulse Protocol Limit (Eqs. 66–75) -/

/-- Total stiffness impulse $\int_0^\epsilon (k_\epsilon(t) - k_0)\,dt = a$ for the piecewise
rectangular protocol of duration $\epsilon > 0$ (Eq. 66 of `arXiv:2402.12124v1`). -/
theorem rectangularStiffness_total_impulse (k₀ a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (0 : ℝ)..ε, (rectangularStiffness k₀ a ε t - k₀) = a := by
  have hcongr : EqOn (fun t : ℝ ↦ rectangularStiffness k₀ a ε t - k₀) (fun _ ↦ a / ε)
      (Ico 0 ε) := by
    intro t ht
    dsimp only
    rw [rectangularStiffness_def, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
    ring
  have heq : ∫ t in (0 : ℝ)..ε, (rectangularStiffness k₀ a ε t - k₀) =
      ∫ _ in (0 : ℝ)..ε, a / ε := by
    calc ∫ t in (0 : ℝ)..ε, (rectangularStiffness k₀ a ε t - k₀)
      _ = ∫ t in Ioc (0 : ℝ) ε, (rectangularStiffness k₀ a ε t - k₀) :=
          intervalIntegral.integral_of_le hε.le
      _ = ∫ t in Ioo (0 : ℝ) ε, (rectangularStiffness k₀ a ε t - k₀) :=
          integral_Ioc_eq_integral_Ioo
      _ = ∫ _ in Ioo (0 : ℝ) ε, a / ε :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hcongr ⟨ht.1.le, ht.2⟩
      _ = ∫ _ in Ioc (0 : ℝ) ε, a / ε := integral_Ioc_eq_integral_Ioo.symm
      _ = ∫ _ in (0 : ℝ)..ε, a / ε := (intervalIntegral.integral_of_le hε.le).symm
  rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hε.ne']

/-- Representation of the rectangular-impulse work $W_\epsilon$ as the sum of two instantaneous
quenches $k_0 \to k_1$ at $t = 0^-$ and $k_1 \to k_0$ at $t = \epsilon$
(Eqs. 67–68 of `arXiv:2402.12124v1`). -/
theorem rectangularMicroWork_eq_two_quenches (p : DeltaProtocolParams) {ε : ℝ} (hε : 0 < ε)
    (hk₁ : 0 < p.k₀ + p.a / ε) (q₀ qEps : ℝ) :
    let q01 : QuenchProtocolParams := ⟨p.toOscillatorParams, p.k₀ + p.a / ε, hk₁⟩
    let q10 : QuenchProtocolParams := ⟨⟨p.m, p.k₀ + p.a / ε, p.T, p.hm, hk₁, p.hT⟩, p.k₀, p.hk₀⟩
    rectangularMicroWork p.a ε q₀ qEps = quenchMicroWork q01 q₀ + quenchMicroWork q10 qEps := by
  intro q01 q10
  rw [rectangularMicroWork_def, quenchMicroWork_def, quenchMicroWork_def]
  dsimp [q01, q10]
  field_simp [hε.ne']; ring

/-- Exact algebraic decomposition of the rectangular-impulse microscopic work into two-quench
and initial-correlation terms (cf. Eq. 72 / `WW1` of `arXiv:2402.12124v1`, correcting the sign
before $(S_1(\epsilon) q_0 + G_1(\epsilon) v_0) L_1(\epsilon)$). -/
theorem rectangularMicroWork_decomp (p : DeltaProtocolParams) (S₁ G₁ L₁ : ℝ → ℝ) (q₀ v₀ ε : ℝ) :
    rectangularMicroWork p.a ε q₀ (q₀ * S₁ ε + v₀ * G₁ ε + L₁ ε) =
      (p.a / (2 * ε)) * ((1 - S₁ ε ^ 2) * q₀ ^ 2 - G₁ ε ^ 2 * v₀ ^ 2 - L₁ ε ^ 2) -
        (p.a / ε) * (S₁ ε * G₁ ε * q₀ * v₀ + (S₁ ε * q₀ + G₁ ε * v₀) * L₁ ε) := by
  rw [rectangularMicroWork_def]; ring

private lemma rectangular_approx_bounds (p : DeltaProtocolParams) (ha : 0 < p.a) {K : ℝ → ℝ}
    {ω₁ : ℝ} {S₁ G₁ R₁ : ℝ → ℝ} (h : RelaxationSystem K ω₁ S₁ G₁ R₁)
    {ε BK : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hBK : 0 ≤ BK)
    (hKbound : ∀ s ∈ Icc (0 : ℝ) 1, |K s| ≤ BK) (hω₁ : ω₁ ^ 2 = (p.k₀ + p.a / ε) / p.m) :
    let Mω := (p.k₀ + p.a) / p.m; let C := Mω + BK; let B := 1 + C * Real.exp C
    |ω₁ ^ 2| * ε ≤ Mω ∧ (∀ t ∈ Icc (0 : ℝ) ε, |G₁ t| ≤ B * ε) ∧
      (∀ t ∈ Icc (0 : ℝ) ε, |G₁ t - t| ≤ C * B * ε ^ 2) := by
  intro Mω C B
  have hk₀ := p.hk₀; have hm := p.hm; have hεne := hε0.ne'
  have hMω : 0 ≤ Mω := by dsimp [Mω]; positivity
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hω_bound : |ω₁ ^ 2| * ε ≤ Mω := by
    rw [hω₁, abs_div, abs_of_pos hm, abs_of_pos (add_pos hk₀ (div_pos ha hε0)),
      div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hm.le
    calc (p.k₀ + p.a / ε) * ε = p.k₀ * ε + p.a := by field_simp
      _ ≤ p.k₀ + p.a := by nlinarith
  have hRc := relaxation_R₀_continuous h; have hR'c := relaxation_R₀_deriv_continuous h
  have hG_int : ∀ t : ℝ, G₁ t = ∫ s in (0 : ℝ)..t, R₁ s := fun t ↦ by
    have h1 := integral_eq_sub_of_hasDerivAt_cont (relaxation_G₀_hasDerivAt h) hRc 0 t
    rw [h.hG₀_zero, sub_zero] at h1; exact h1.symm
  have hR_int : ∀ t : ℝ, R₁ t = 1 + ∫ s in (0 : ℝ)..t, deriv R₁ s := fun t ↦ by
    have h1 := integral_eq_sub_of_hasDerivAt_cont (relaxation_R₀_hasDerivAt h) hR'c 0 t
    rw [h.hR₀_zero] at h1; linarith
  let U : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, |R₁ u|
  have hU_deriv : ∀ t : ℝ, HasDerivAt U |R₁ t| t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right ((continuous_abs.comp hRc).intervalIntegrable 0 t)
      (continuous_abs.comp hRc).aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_abs.comp hRc).continuousAt
  have hU_mono : MonotoneOn U (Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    (continuous_of_hasDerivAt hU_deriv).continuousOn
    (fun t _ ↦ (hU_deriv t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hU_deriv t).deriv]; exact abs_nonneg _)
  have hG_le_U : ∀ s ∈ Icc (0 : ℝ) ε, |G₁ s| ≤ U s := fun s hs ↦ by
    rw [hG_int s]; simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le
      (μ := volume) (f := R₁) (g := fun u ↦ |R₁ u|) hs.1
      (Filter.Eventually.of_forall fun u _ ↦ by simp [Real.norm_eq_abs])
      ((continuous_abs.comp hRc).intervalIntegrable 0 s)
  have hR'_le_U : ∀ s ∈ Icc (0 : ℝ) ε, |deriv R₁ s| ≤ (|ω₁ ^ 2| + BK) * U s := fun s hs ↦ by
    have hv := h.hR₀_volterra s
    have hdeq : deriv R₁ s = -ω₁ ^ 2 * G₁ s - ∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ := by linarith
    have hint_b : |∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ| ≤ BK * U s := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun τ ↦ K (s - τ) * R₁ τ) (g := fun τ ↦ BK * |R₁ τ|) hs.1
        (Filter.Eventually.of_forall fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
            (hKbound _ ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hs.2]⟩) (abs_nonneg _))
        ((continuous_const.mul (continuous_abs.comp hRc)).intervalIntegrable 0 s)
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
    calc |deriv R₁ s| ≤ |-ω₁ ^ 2 * G₁ s| + |∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ| := by
          rw [hdeq]; exact abs_sub _ _
      _ ≤ (|ω₁ ^ 2| + BK) * U s := by
          rw [abs_mul, abs_neg]; have := hG_le_U s hs; nlinarith [abs_nonneg (ω₁ ^ 2)]
  have hU_diff_ineq : ∀ t ∈ Icc (0 : ℝ) ε, |R₁ t| ≤ 1 + C * U t := fun t ht ↦ by
    have h1 := abs_intervalIntegral_le_of_le ht.1 fun s hs' ↦
      (hR'_le_U s ⟨hs'.1, hs'.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (hU_mono ⟨hs'.1, hs'.2.trans ht.2⟩ ht hs'.2) (by positivity))
    have hU_nn : 0 ≤ U t := by have := hU_mono ⟨le_rfl, hε0.le⟩ ht ht.1; simpa [U] using this
    have hcoeff : (|ω₁ ^ 2| + BK) * t ≤ C := by
      have : (|ω₁ ^ 2| + BK) * t ≤ |ω₁ ^ 2| * ε + BK * 1 := by nlinarith [ht.2, abs_nonneg (ω₁ ^ 2)]
      dsimp [C]; linarith
    rw [sub_zero] at h1; rw [hR_int t]
    calc |1 + ∫ s in (0 : ℝ)..t, deriv R₁ s| ≤ 1 + ((|ω₁ ^ 2| + BK) * t) * U t := by
          linarith [abs_add_le (1 : ℝ) (∫ s in (0 : ℝ)..t, deriv R₁ s), (abs_one : |(1 : ℝ)| = 1)]
      _ ≤ 1 + C * U t := by gcongr
  let W : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * U t
  have hW_deriv : ∀ t : ℝ, HasDerivAt W (Real.exp (-C * t) * (|R₁ t| - C * U t)) t := fun t ↦ by
    convert ((by simpa [mul_comm] using ((hasDerivAt_id (x := t)).const_mul (-C)).exp :
      HasDerivAt (fun t ↦ Real.exp (-C * t)) (-C * Real.exp (-C * t)) t).mul (hU_deriv t)) using 1
    ring
  have hW_le : ∀ t ∈ Icc (0 : ℝ) ε, W t ≤ 1 := fun t ht ↦ by
    have hUc := continuous_of_hasDerivAt hU_deriv
    have hWc : Continuous (fun s ↦ Real.exp (-C * s) * (|R₁ s| - C * U s)) := by fun_prop
    have hftc := integral_eq_sub_of_hasDerivAt_cont hW_deriv hWc 0 t
    have hW0 : W 0 = 0 := by simp [W, U]
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-C * s) * (|R₁ s| - C * U s) ≤
        ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 (hWc.intervalIntegrable 0 t) intervalIntegrable_const
        fun s hs ↦ by
          have h1 : |R₁ s| - C * U s ≤ 1 := by linarith [hU_diff_ineq s ⟨hs.1, hs.2.trans ht.2⟩]
          have h2 : Real.exp (-C * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
          nlinarith [Real.exp_pos (-C * s)]
    rw [hW0, sub_zero] at hftc
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint_le; linarith [ht.2]
  have hR_bound : ∀ t ∈ Icc (0 : ℝ) ε, |R₁ t| ≤ B := fun t ht ↦ by
    have hU_nn : 0 ≤ U t := by have := hU_mono ⟨le_rfl, hε0.le⟩ ht ht.1; simpa [U] using this
    have hU_b : U t ≤ Real.exp C := by
      have hW1 := hW_le t ht; dsimp [W] at hW1
      calc U t = Real.exp (C * t) * (Real.exp (-C * t) * U t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp C * 1 := mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hW1
            (mul_nonneg (Real.exp_pos _).le hU_nn) (Real.exp_pos C).le
        _ = Real.exp C := mul_one _
    dsimp [B]; exact (hU_diff_ineq t ht).trans (by gcongr)
  have hG_bound : ∀ t ∈ Icc (0 : ℝ) ε, |G₁ t| ≤ B * ε := fun t ht ↦ by
    have h1 := abs_intervalIntegral_le_of_le ht.1 fun s hs ↦ hR_bound s ⟨hs.1, hs.2.trans ht.2⟩
    rw [← hG_int t, sub_zero] at h1; exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hB_nonneg)
  have hR'_bound : ∀ s ∈ Icc (0 : ℝ) ε, |deriv R₁ s| ≤ C * B := fun s hs ↦ by
    have hv := h.hR₀_volterra s
    have hdeq : deriv R₁ s = -ω₁ ^ 2 * G₁ s - ∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ := by linarith
    have hint_b : |∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ| ≤ BK * B * ε := by
      have h1 := abs_intervalIntegral_le_of_le (C := BK * B) hs.1 fun τ hτ ↦ by
        rw [abs_mul]; exact mul_le_mul (hKbound _ ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hs.2]⟩)
          (hR_bound τ ⟨hτ.1, hτ.2.trans hs.2⟩) (abs_nonneg _) hBK
      rw [sub_zero] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    calc |deriv R₁ s| ≤ |-ω₁ ^ 2 * G₁ s| + |∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ| := by
          rw [hdeq]; exact abs_sub _ _
      _ ≤ Mω * B + BK * B := by
          rw [abs_mul, abs_neg]
          have h1 : |ω₁ ^ 2| * |G₁ s| ≤ Mω * B := by
            calc |ω₁ ^ 2| * |G₁ s| ≤ |ω₁ ^ 2| * (B * ε) := by gcongr; exact hG_bound s hs
              _ = (|ω₁ ^ 2| * ε) * B := by ring
              _ ≤ Mω * B := by gcongr
          have h2 : |∫ τ in (0 : ℝ)..s, K (s - τ) * R₁ τ| ≤ BK * B := by
            nlinarith [hint_b, hε1, show 0 ≤ BK * B by positivity]
          linarith
      _ = C * B := by dsimp [C]; ring
  have hR_diff : ∀ s ∈ Icc (0 : ℝ) ε, |R₁ s - 1| ≤ C * B * ε := fun s hs ↦ by
    have h1 := abs_intervalIntegral_le_of_le hs.1 fun u hu ↦ hR'_bound u ⟨hu.1, hu.2.trans hs.2⟩
    rw [hR_int s]; simp only [add_sub_cancel_left]
    rw [sub_zero] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  refine ⟨hω_bound, hG_bound, fun t ht ↦ ?_⟩
  have hG_eq : G₁ t - t = ∫ s in (0 : ℝ)..t, (R₁ s - 1) := by
    rw [intervalIntegral.integral_sub (hRc.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, ← hG_int t]
  have h1 := abs_intervalIntegral_le_of_le ht.1 fun s hs ↦ hR_diff s ⟨hs.1, hs.2.trans ht.2⟩
  rw [sub_zero] at h1; rw [hG_eq]
  have h2 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ C * B * ε by positivity)
  nlinarith [show C * B * ε * ε = C * B * ε ^ 2 by ring]

/-- Uniform small-$\epsilon$ asymptotic bound $G_1(\epsilon) = \epsilon + \mathcal{O}(\epsilon^2)$
as $\epsilon \to 0^+$ for $a > 0$ (Eq. 74 of `arXiv:2402.12124v1`). -/
theorem rectangular_G₁_isBigO (p : DeltaProtocolParams) (ha : 0 < p.a) {K : ℝ → ℝ} {ω₁ : ℝ → ℝ}
    {S₁ G₁ R₁ : ℝ → ℝ → ℝ} (hK : Continuous K)
    (hsys : ∀ ε ∈ Ioc (0 : ℝ) 1, RelaxationSystem K (ω₁ ε) (S₁ ε) (G₁ ε) (R₁ ε))
    (hω₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ω₁ ε ^ 2 = (p.k₀ + p.a / ε) / p.m) :
    (fun ε ↦ G₁ ε ε - ε) =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨BK, hBK, hKbound⟩ := exists_nonneg_bound_Icc hK 0 1
  set Mω := (p.k₀ + p.a) / p.m; set C := Mω + BK; set B := 1 + C * Real.exp C
  rw [isBigO_iff]; refine ⟨C * B, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  have hεm : ε ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε.1)]
  exact (rectangular_approx_bounds p ha (hsys ε hεm) hε.1 hεm.2 hBK hKbound
    (hω₁ ε hεm)).2.2 ε ⟨hε.1.le, le_rfl⟩

/-- Uniform small-$\epsilon$ asymptotic bound
$S_1(\epsilon) = 1 - \frac{a}{2m}\epsilon + \mathcal{O}(\epsilon^2)$ as $\epsilon \to 0^+$
for $a > 0$ (Eq. 74 of `arXiv:2402.12124v1`). -/
theorem rectangular_S₁_isBigO (p : DeltaProtocolParams) (ha : 0 < p.a) {K : ℝ → ℝ} {ω₁ : ℝ → ℝ}
    {S₁ G₁ R₁ : ℝ → ℝ → ℝ} (hK : Continuous K)
    (hsys : ∀ ε ∈ Ioc (0 : ℝ) 1, RelaxationSystem K (ω₁ ε) (S₁ ε) (G₁ ε) (R₁ ε))
    (hω₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ω₁ ε ^ 2 = (p.k₀ + p.a / ε) / p.m) :
    (fun ε ↦ S₁ ε ε - (1 - (p.a / (2 * p.m)) * ε))
      =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨BK, hBK, hKbound⟩ := exists_nonneg_bound_Icc hK 0 1
  set Mω := (p.k₀ + p.a) / p.m; set C := Mω + BK; set B := 1 + C * Real.exp C
  have hk₀ := p.hk₀; have hm := p.hm
  have hMω : 0 ≤ Mω := by dsimp [Mω]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [isBigO_iff]; refine ⟨p.k₀ / (2 * p.m) + Mω * (C * B), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  have hεm : ε ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hε
  have h := hsys ε hεm; have hGc := relaxation_G₀_continuous h
  have happrox := rectangular_approx_bounds p ha h hε.1 hεm.2 hBK hKbound (hω₁ ε hεm)
  have hS_ftc : S₁ ε ε - 1 = -ω₁ ε ^ 2 * ∫ t in (0 : ℝ)..ε, G₁ ε t := by
    have hftc := integral_eq_sub_of_hasDerivAt_cont (relaxation_S₀_hasDerivAt h) (by fun_prop) 0 ε
    rw [intervalIntegral.integral_const_mul, h.hS₀_zero] at hftc; exact hftc.symm
  have hG_int_split :
      (∫ t in (0 : ℝ)..ε, G₁ ε t) = ε ^ 2 / 2 + ∫ t in (0 : ℝ)..ε, (G₁ ε t - t) := by
    have h1 := intervalIntegral.integral_add (μ := volume)
      (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ G₁ ε t - t)
      ((continuous_id : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 ε)
      ((hGc.sub continuous_id).intervalIntegrable 0 ε)
    have hsum : (fun t : ℝ ↦ t + (G₁ ε t - t)) = G₁ ε := by ext t; ring
    rw [hsum, integral_id, zero_pow two_ne_zero, sub_zero] at h1
    exact h1
  have hS_decomp : S₁ ε ε - (1 - (p.a / (2 * p.m)) * ε) =
      -(p.k₀ / (2 * p.m)) * ε ^ 2 - ω₁ ε ^ 2 * ∫ t in (0 : ℝ)..ε, (G₁ ε t - t) := by
    have h2 : -ω₁ ε ^ 2 * (ε ^ 2 / 2) = -(p.a / (2 * p.m)) * ε - (p.k₀ / (2 * p.m)) * ε ^ 2 := by
      rw [hω₁ ε hεm]; have hmne := hm.ne'; have hεne := hε.1.ne'; field_simp; ring
    rw [hG_int_split] at hS_ftc; linear_combination hS_ftc + h2
  have hint_b : |∫ t in (0 : ℝ)..ε, (G₁ ε t - t)| ≤ C * B * ε ^ 3 := by
    have h1 := abs_intervalIntegral_le_of_le hε.1.le fun t ht ↦ happrox.2.2 t ht
    rw [sub_zero] at h1; linarith [show (C * B * ε ^ 2) * ε = C * B * ε ^ 3 by ring]
  have hrem_bound : |ω₁ ε ^ 2 * ∫ t in (0 : ℝ)..ε, (G₁ ε t - t)| ≤ Mω * (C * B) * ε ^ 2 := by
    rw [abs_mul]
    calc |ω₁ ε ^ 2| * |∫ t in (0 : ℝ)..ε, (G₁ ε t - t)|
        ≤ |ω₁ ε ^ 2| * (C * B * ε ^ 3) := by gcongr
      _ = (|ω₁ ε ^ 2| * ε) * (C * B) * ε ^ 2 := by ring
      _ ≤ Mω * (C * B) * ε ^ 2 := by gcongr; exact happrox.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε.1), hS_decomp]
  calc |-(p.k₀ / (2 * p.m)) * ε ^ 2 - ω₁ ε ^ 2 * ∫ t in (0 : ℝ)..ε, (G₁ ε t - t)|
      ≤ |-(p.k₀ / (2 * p.m)) * ε ^ 2| + |ω₁ ε ^ 2 * ∫ t in (0 : ℝ)..ε, (G₁ ε t - t)| :=
        abs_sub _ _
    _ ≤ (p.k₀ / (2 * p.m) + Mω * (C * B)) * ε ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (div_pos hk₀ (mul_pos two_pos hm)),
          abs_of_pos (sq_pos_of_pos hε.1)]; linarith

/-- Uniform small-$\epsilon$ asymptotic bound
$L_1(\epsilon) = \frac{1}{m}\int_0^\epsilon G_1(\epsilon - \tau)\xi(\tau)\,d\tau =
\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0^+$ for $a > 0$ (Eq. 74 of `arXiv:2402.12124v1`). -/
theorem rectangular_L₁_isBigO (p : DeltaProtocolParams) (ha : 0 < p.a) {K ξ : ℝ → ℝ}
    {ω₁ : ℝ → ℝ} {S₁ G₁ R₁ : ℝ → ℝ → ℝ} (hK : Continuous K) (hξ : Continuous ξ)
    (hsys : ∀ ε ∈ Ioc (0 : ℝ) 1, RelaxationSystem K (ω₁ ε) (S₁ ε) (G₁ ε) (R₁ ε))
    (hω₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ω₁ ε ^ 2 = (p.k₀ + p.a / ε) / p.m) :
    (fun ε ↦ (1 / p.m) * ∫ τ in (0 : ℝ)..ε, G₁ ε (ε - τ) * ξ τ) =O[nhdsWithin 0 (Ioi 0)]
      (fun ε ↦ ε ^ 2) := by
  obtain ⟨BK, hBK, hKbound⟩ := exists_nonneg_bound_Icc hK 0 1
  obtain ⟨Bξ, hBξ, hξbound⟩ := exists_nonneg_bound_Icc hξ 0 1
  set Mω := (p.k₀ + p.a) / p.m; set C := Mω + BK; set B := 1 + C * Real.exp C
  have hk₀ := p.hk₀; have hm := p.hm
  have hMω : 0 ≤ Mω := by dsimp [Mω]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [isBigO_iff]; refine ⟨(1 / p.m) * (B * Bξ), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  have hεm : ε ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hε
  have happrox := rectangular_approx_bounds p ha (hsys ε hεm) hε.1 hεm.2 hBK hKbound (hω₁ ε hεm)
  have hint_b : |∫ τ in (0 : ℝ)..ε, G₁ ε (ε - τ) * ξ τ| ≤ B * Bξ * ε ^ 2 := by
    have h1 := abs_intervalIntegral_le_of_le (f := fun τ ↦ G₁ ε (ε - τ) * ξ τ)
      (C := (B * ε) * Bξ) hε.1.le fun τ hτ ↦ by
      rw [abs_mul]; exact mul_le_mul (happrox.2.1 (ε - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        (hξbound τ ⟨hτ.1, hτ.2.trans hεm.2⟩) (abs_nonneg _) (mul_nonneg hB hε.1.le)
    rw [sub_zero] at h1; linarith [show (B * ε) * Bξ * ε = B * Bξ * ε ^ 2 by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.mpr hm), abs_of_pos (sq_pos_of_pos hε.1)]
  nlinarith [one_div_nonneg.mpr hm.le]

private lemma isBigO_sq_div_tendsto_zero {f : ℝ → ℝ}
    (hf : f =O[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2)) :
    Tendsto (fun ε ↦ f ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ (by simpa using hid.const_mul (max C 0))
  filter_upwards [hC, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hε0]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε0)] at hε
  calc |f ε| / ε ≤ (C * ε ^ 2) / ε := by gcongr
    _ = C * ε := by field_simp
    _ ≤ max C 0 * ε := by gcongr; exact le_max_left C 0

/-- Convergence of the rectangular-impulse microscopic work $W_\epsilon$ to the Dirac-delta
microscopic work $W(q_0, v_0) = \frac{a^2}{2m} q_0^2 - a q_0 v_0$ as $\epsilon \to 0^+$
for $a > 0$ (Eq. 75 / `WW3` of `arXiv:2402.12124v1`). -/
theorem rectangularMicroWork_tendsto_deltaMicroWork (p : DeltaProtocolParams) (ha : 0 < p.a)
    {K ξ : ℝ → ℝ} {ω₁ : ℝ → ℝ} {S₁ G₁ R₁ : ℝ → ℝ → ℝ}
    (hK : Continuous K) (hξ : Continuous ξ)
    (hsys : ∀ ε ∈ Ioc (0 : ℝ) 1, RelaxationSystem K (ω₁ ε) (S₁ ε) (G₁ ε) (R₁ ε))
    (hω₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ω₁ ε ^ 2 = (p.k₀ + p.a / ε) / p.m) (q₀ v₀ : ℝ) :
    Tendsto
      (fun ε ↦ rectangularMicroWork p.a ε q₀
        (q₀ * S₁ ε ε + v₀ * G₁ ε ε + (1 / p.m) * ∫ τ in (0 : ℝ)..ε, G₁ ε (ε - τ) * ξ τ))
      (nhdsWithin 0 (Ioi 0)) (nhds (deltaMicroWork p q₀ v₀)) := by
  let L₁ : ℝ → ℝ := fun ε ↦ (1 / p.m) * ∫ τ in (0 : ℝ)..ε, G₁ ε (ε - τ) * ξ τ
  have hG_o := isBigO_sq_div_tendsto_zero (rectangular_G₁_isBigO p ha hK hsys hω₁)
  have hS_o := isBigO_sq_div_tendsto_zero (rectangular_S₁_isBigO p ha hK hsys hω₁)
  have hL_o : Tendsto (fun ε ↦ L₁ ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    isBigO_sq_div_tendsto_zero (rectangular_L₁_isBigO p ha hK hξ hsys hω₁)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hG_div : Tendsto (fun ε ↦ G₁ ε ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    refine Tendsto.congr' ?_ (by simpa only [zero_add] using hG_o.add_const (1 : ℝ))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); have hεne := hε.ne'; field_simp; ring
  have hG_lim : Tendsto (fun ε ↦ G₁ ε ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa only [mul_zero] using hG_div.mul hid)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using div_mul_cancel₀ _ hε.ne'
  have hS_div : Tendsto (fun ε ↦ (1 - S₁ ε ε) / ε) (nhdsWithin 0 (Ioi 0))
      (nhds (p.a / (2 * p.m))) := by
    refine Tendsto.congr' ?_
      (by simpa only [neg_zero, zero_add] using hS_o.neg.add_const (p.a / (2 * p.m)))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); have hεne := hε.ne'; field_simp; ring
  have hS_lim : Tendsto (fun ε ↦ S₁ ε ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    refine Tendsto.congr' ?_
      (by simpa only [mul_zero, neg_zero, zero_add] using (hS_div.mul hid).neg.add_const (1 : ℝ))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); rw [div_mul_cancel₀ _ hε.ne']; ring
  have hL_lim : Tendsto L₁ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa only [mul_zero] using hL_o.mul hid)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using div_mul_cancel₀ _ hε.ne'
  have h1S2 : Tendsto (fun ε ↦ (1 - S₁ ε ε ^ 2) / ε) (nhdsWithin 0 (Ioi 0)) (nhds (p.a / p.m)) := by
    have h1 := hS_div.mul (hS_lim.const_add (1 : ℝ))
    rw [show (p.a / (2 * p.m)) * (1 + 1) = p.a / p.m by ring] at h1
    exact h1.congr fun ε ↦ by
      rw [show 1 - S₁ ε ε ^ 2 = (1 - S₁ ε ε) * (1 + S₁ ε ε) by ring, mul_div_right_comm]
  have hG2 : Tendsto (fun ε ↦ G₁ ε ε ^ 2 / ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    Tendsto.congr (fun ε ↦ show G₁ ε ε / ε * G₁ ε ε = G₁ ε ε ^ 2 / ε by ring)
      (by simpa only [mul_zero] using hG_div.mul hG_lim)
  have hL2 : Tendsto (fun ε ↦ L₁ ε ^ 2 / ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    Tendsto.congr (fun ε ↦ show L₁ ε / ε * L₁ ε = L₁ ε ^ 2 / ε by ring)
      (by simpa only [mul_zero] using hL_o.mul hL_lim)
  have hSG : Tendsto (fun ε ↦ S₁ ε ε * G₁ ε ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
    Tendsto.congr (fun ε ↦ show S₁ ε ε * (G₁ ε ε / ε) = S₁ ε ε * G₁ ε ε / ε by ring)
      (by simpa only [mul_one] using hS_lim.mul hG_div)
  have hSL : Tendsto (fun ε ↦ (S₁ ε ε * q₀ + G₁ ε ε * v₀) * L₁ ε / ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    Tendsto.congr (fun ε ↦ show (S₁ ε ε * q₀ + G₁ ε ε * v₀) * (L₁ ε / ε) =
        (S₁ ε ε * q₀ + G₁ ε ε * v₀) * L₁ ε / ε by ring)
      (by simpa only [mul_zero] using ((hS_lim.mul_const q₀).add (hG_lim.mul_const v₀)).mul hL_o)
  have hfull := (((h1S2.mul_const (q₀ ^ 2)).sub (hG2.mul_const (v₀ ^ 2))).sub hL2).const_mul
    (p.a / 2) |>.sub (((hSG.mul_const q₀).mul_const v₀).add hSL |>.const_mul p.a)
  rw [show (p.a / 2) * ((p.a / p.m) * q₀ ^ 2 - 0 * v₀ ^ 2 - 0) - p.a * (1 * q₀ * v₀ + 0) =
    deltaMicroWork p q₀ v₀ by rw [deltaMicroWork_def]; ring] at hfull
  refine hfull.congr fun ε ↦ ?_
  rw [rectangularMicroWork_decomp p (fun ε ↦ S₁ ε ε) (fun ε ↦ G₁ ε ε) L₁ q₀ v₀ ε]; ring

/-! ### Section 8: Overdamped Divergence, Gaussian Impulse, and Initial Slip (Eqs. 85–87) -/

/-- The Duhamel trajectory $q_{\mathrm{od}}(t)$ satisfies the overdamped Langevin equation
$\gamma \dot q_{\mathrm{od}}(t) = -\omega_\epsilon^2 q_{\mathrm{od}}(t) + \frac{1}{m}\xi(t)$
for fixed stiffness rate $\omega_\epsilon^2 = (k_0 + a / \epsilon) / m$
(Section 8, Eq. 85 of `arXiv:2402.12124v1`). -/
theorem overdampedRectDisplacement_solves_ode (p : DeltaProtocolParams) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) {ξ : ℝ → ℝ} (hξ : Continuous ξ) (q₀ : ℝ) :
    let ωEpsSq := (p.k₀ + p.a / ε) / p.m
    let qOd : ℝ → ℝ := fun t ↦
      q₀ * Real.exp (-ωEpsSq * t / γ) +
        (1 / (p.m * γ)) * ∫ τ in (0 : ℝ)..t, Real.exp (-ωEpsSq * (t - τ) / γ) * ξ τ
    (∀ t : ℝ, HasDerivAt qOd ((-ωEpsSq / γ) * qOd t + (1 / (p.m * γ)) * ξ t) t) ∧
      (∀ t ∈ Ico (0 : ℝ) ε, γ * deriv qOd t =
        -(rectangularStiffness p.k₀ p.a ε t / p.m) * qOd t + (1 / p.m) * ξ t) ∧
      qOd ε = overdampedRectDisplacement p.m p.k₀ p.a γ ξ q₀ ε := by
  intro ωEpsSq qOd
  have hd : ∀ t : ℝ, HasDerivAt qOd ((-ωEpsSq / γ) * qOd t + (1 / (p.m * γ)) * ξ t) t := by
    intro t
    let g : ℝ → ℝ := fun τ ↦ Real.exp (ωEpsSq * τ / γ) * ξ τ
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hfactor : ∀ u : ℝ,
        (∫ τ in (0 : ℝ)..u, Real.exp (-ωEpsSq * (u - τ) / γ) * ξ τ) =
          Real.exp (-ωEpsSq * u / γ) * ∫ τ in (0 : ℝ)..u, g τ := fun u ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp : ∀ u : ℝ,
        HasDerivAt (fun s ↦ Real.exp (-ωEpsSq * s / γ))
          ((-ωEpsSq / γ) * Real.exp (-ωEpsSq * u / γ)) u := fun u ↦ by
      have he : HasDerivAt (fun s ↦ -ωEpsSq * s / γ) (-ωEpsSq / γ) u := by
        simpa using ((hasDerivAt_id u).const_mul (-ωEpsSq)).div_const γ
      simpa [mul_comm] using he.exp
    have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hprod := ((hexp t).const_mul q₀).add
      (((hexp t).mul hint_deriv).const_mul (1 / (p.m * γ)))
    have hprod' : HasDerivAt qOd
        (q₀ * (-ωEpsSq / γ * Real.exp (-ωEpsSq * t / γ)) +
          1 / (p.m * γ) * ((-ωEpsSq / γ * Real.exp (-ωEpsSq * t / γ) *
            ∫ τ in (0 : ℝ)..t, g τ) + Real.exp (-ωEpsSq * t / γ) * g t)) t := by
      refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      change qOd s = q₀ * Real.exp (-ωEpsSq * s / γ) +
        1 / (p.m * γ) * (Real.exp (-ωEpsSq * s / γ) * ∫ τ in (0 : ℝ)..s, g τ)
      dsimp [qOd]; rw [hfactor s]
    refine hprod'.congr_deriv ?_
    have hcancel : Real.exp (-ωEpsSq * t / γ) * g t = ξ t := by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add]
      have h0 : -ωEpsSq * t / γ + ωEpsSq * t / γ = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    dsimp [qOd]; rw [hfactor t]
    linear_combination (1 / (p.m * γ)) * hcancel
  refine ⟨hd, fun t ht ↦ ?_, (overdampedRectDisplacement_def p.m p.k₀ p.a γ ξ q₀ ε).symm⟩
  have hk_eq : rectangularStiffness p.k₀ p.a ε t = p.k₀ + p.a / ε := by
    rw [rectangularStiffness_def, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  rw [hk_eq, (hd t).deriv]
  have hm := p.hm.ne'; have hγne := hγ.ne'; have hεne := hε.ne'
  dsimp [ωEpsSq]; field_simp

/-- Divergence of $|W_\epsilon|$ as $\epsilon \to 0^+$ under the overdamped Langevin
approximation when $a \ne 0$ and $q_0 \ne 0$ (Section 8, Eq. 85 of `arXiv:2402.12124v1`). -/
theorem overdamped_rectangularMicroWork_tendsto_atTop (p : DeltaProtocolParams)
    (ha : p.a ≠ 0) {q₀ γ : ℝ} (hq₀ : q₀ ≠ 0) (hγ : 0 < γ) {ξ : ℝ → ℝ} (hξ : Continuous ξ) :
    Tendsto
      (fun ε ↦ |rectangularMicroWork p.a ε q₀
        (overdampedRectDisplacement p.m p.k₀ p.a γ ξ q₀ ε)|)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  let qOd : ℝ → ℝ := overdampedRectDisplacement p.m p.k₀ p.a γ ξ q₀
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hexp_lim : Tendsto (fun ε ↦ q₀ * Real.exp (-((p.k₀ + p.a / ε) / p.m) * ε / γ))
      (nhdsWithin 0 (Ioi 0)) (nhds (q₀ * Real.exp (-p.a / (p.m * γ)))) := by
    have h1 : Tendsto (fun ε ↦ -(p.k₀ * ε + p.a) / (p.m * γ))
        (nhdsWithin 0 (Ioi 0)) (nhds (-p.a / (p.m * γ))) := by
      simpa using ((hid.const_mul p.k₀).add_const p.a).neg.div_const (p.m * γ)
    refine ((Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul q₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply]; congr 2
    have hεne := hε.ne'; have hm := p.hm.ne'; have hγne := hγ.ne'; field_simp
  obtain ⟨Bξ, hBξ, hξbound⟩ := exists_nonneg_bound_Icc hξ 0 1
  set Emax := Real.exp ((p.k₀ + |p.a|) / (p.m * γ))
  have hint_lim : Tendsto (fun ε ↦ (1 / (p.m * γ)) *
      ∫ τ in (0 : ℝ)..ε, Real.exp (-((p.k₀ + p.a / ε) / p.m) * (ε - τ) / γ) * ξ τ)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using hid.const_mul ((1 / (p.m * γ)) * (Emax * Bξ)))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    have hεm : ε ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hε
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos p.hm hγ))]
    have hexp_b : ∀ τ ∈ Icc (0 : ℝ) ε,
        Real.exp (-((p.k₀ + p.a / ε) / p.m) * (ε - τ) / γ) ≤ Emax := fun τ hτ ↦ by
      refine Real.exp_le_exp.mpr ?_
      rw [show -((p.k₀ + p.a / ε) / p.m) * (ε - τ) / γ =
          (-(p.k₀ * ε + p.a) / (p.m * γ)) * ((ε - τ) / ε) by
        have hεne := hε.1.ne'; have hm := p.hm.ne'; have hγne := hγ.ne'; field_simp]
      calc (-(p.k₀ * ε + p.a) / (p.m * γ)) * ((ε - τ) / ε)
          ≤ |-(p.k₀ * ε + p.a) / (p.m * γ)| * 1 := mul_le_mul (le_abs_self _)
            ((div_le_one hε.1).mpr (by linarith [hτ.1]))
            (div_nonneg (by linarith [hτ.2]) hε.1.le) (abs_nonneg _)
        _ ≤ (p.k₀ + |p.a|) / (p.m * γ) := by
            rw [mul_one, abs_div, abs_neg, abs_of_pos (mul_pos p.hm hγ)]
            refine div_le_div_of_nonneg_right ?_ (mul_pos p.hm hγ).le
            have : |p.k₀ * ε + p.a| ≤ p.k₀ * ε + |p.a| := by
              simpa [abs_mul, abs_of_pos p.hk₀, abs_of_pos hε.1] using abs_add_le (p.k₀ * ε) p.a
            nlinarith [p.hk₀, hεm.2]
    have hint_b := abs_intervalIntegral_le_of_le
      (f := fun τ ↦ Real.exp (-((p.k₀ + p.a / ε) / p.m) * (ε - τ) / γ) * ξ τ)
      (C := Emax * Bξ) hε.1.le fun τ hτ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hexp_b τ hτ) (hξbound τ ⟨hτ.1, hτ.2.trans hεm.2⟩)
        (abs_nonneg _) (Real.exp_pos _).le
    rw [sub_zero] at hint_b; nlinarith [one_div_nonneg.mpr (mul_pos p.hm hγ).le]
  have hq_lim : Tendsto qOd (nhdsWithin 0 (Ioi 0)) (nhds (q₀ * Real.exp (-p.a / (p.m * γ)))) :=
    Tendsto.congr (fun ε ↦ (overdampedRectDisplacement_def p.m p.k₀ p.a γ ξ q₀ ε).symm)
      (by simpa using hexp_lim.add hint_lim)
  set L := q₀ * Real.exp (-p.a / (p.m * γ))
  have hc_pos : 0 < (|p.a| / 2) * |q₀ ^ 2 - L ^ 2| := by
    have hL_ne : q₀ ^ 2 - L ^ 2 ≠ 0 := by
      have hexp_ne : Real.exp (-p.a / (p.m * γ)) ≠ 1 := by
        rw [ne_eq, Real.exp_eq_one_iff]
        exact div_ne_zero (neg_ne_zero.mpr ha) (mul_pos p.hm hγ).ne'
      have hexp_pos : 0 < Real.exp (-p.a / (p.m * γ)) := Real.exp_pos _
      have h1 : 1 - Real.exp (-p.a / (p.m * γ)) ^ 2 ≠ 0 := fun heq ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (show Real.exp (-p.a / (p.m * γ)) ^ 2 = 1 ^ 2 by linarith) with h1 | h2
        · exact hexp_ne h1
        · linarith
      rw [show q₀ ^ 2 - L ^ 2 = q₀ ^ 2 * (1 - Real.exp (-p.a / (p.m * γ)) ^ 2) by dsimp [L]; ring]
      exact mul_ne_zero (pow_ne_zero 2 hq₀) h1
    exact mul_pos (half_pos (abs_pos.mpr ha)) (abs_pos.mpr hL_ne)
  refine (((tendsto_const_nhds.sub (hq_lim.pow 2)).abs).const_mul (|p.a| / 2)
    |>.pos_mul_atTop hc_pos tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [rectangularMicroWork_def, abs_mul, abs_div, abs_of_pos (mul_pos two_pos hε)]; ring

/-- Total stiffness impulse $\int_{-\infty}^\infty (k_\epsilon(t) - k_0)\,dt = a$ for the
Gaussian spike protocol (Section 8, Eq. 86 of `arXiv:2402.12124v1`). -/
theorem gaussianStiffness_total_impulse (p : DeltaProtocolParams) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, (gaussianStiffness p.k₀ p.a ε t - p.k₀) = p.a := by
  have hfun : (fun t : ℝ ↦ gaussianStiffness p.k₀ p.a ε t - p.k₀) =
      fun t : ℝ ↦ (p.a / (ε * Real.sqrt Real.pi)) * Real.exp (-(1 / ε ^ 2) * t ^ 2) := by
    ext t; rw [gaussianStiffness_def, show -(t / ε) ^ 2 = -(1 / ε ^ 2) * t ^ 2 by ring]; ring
  rw [hfun, integral_const_mul, integral_gaussian (1 / ε ^ 2),
    show Real.pi / (1 / ε ^ 2) = Real.pi * ε ^ 2 by field_simp,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hε.le]
  have hεne := hε.ne'; have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'; field_simp

end

end Papers.arxiv_2402_12124
