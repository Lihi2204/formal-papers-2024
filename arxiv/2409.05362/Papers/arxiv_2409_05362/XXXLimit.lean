module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.DifferenceFunction
public import Papers.arxiv_2409_05362.SingularPoints
public import Papers.arxiv_2409_05362.DifferenceLimits
public import Papers.arxiv_2409_05362.HeightFunctionLimits
public import Papers.arxiv_2409_05362.CollapseAndExtra

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The XXX Limit ($\zeta \to 0^+$), Diverging Infinite Solutions, and Counting Completeness

This module formalizes Sections 8.1–8.3, Section 9.1, and Appendix A (`sec:app_ineq`) of
Imoto and Deguchi (`arXiv:2409.05362v1`):

- Appendix A (`reducedRapidity`, `appA_diff_mem_Ioo`): the reduced rapidity
  $\bar{\lambda} = \lambda / \zeta$ and the bound $\lambda_1 - \lambda_2 \in (-\pi/2, \pi/2)$
  when $J_1 = (N - 1)/2$ and $\lambda_1 > 0$.
- Section 8.1 (`sec8Param`, `mu2_pi_div_four_eq`, `tendsto_sec8Param_zero_right`,
  `erratum_sec8Param_neg`, `heightFn_pi_div_four_eq`,
  `tendsto_generalHeightFn_pi_div_four_zero_right`, `tendsto_heightFn_pi_div_four_zero_right`):
  exact evaluation at $\mu_1 = \pi/4$, asymptotic limit $t \to -2/N < 0$ for even $N \ge 2$
  (refuting $t > 0$ at `arxiv_ver1.tex:1502`), and $\lim_{\zeta \to 0^+} h(\zeta, \pi/4) =
  (N + 1)/2$ for all $N \ge 3$ (both even and odd).
- Section 8.2 (`tan_nat_mul_div_tan_gt`, `sec8_phaseA_gt_of_small_zeta`,
  `singularK_top_lt_pi_div_four`, `generalMu2_top_pos_and_continuous_on_Ico`): continuity and
  positivity of `generalMu2` and `generalHeightFn` (and `heightFn` for even $N$) on
  $[\pi/4, \pi/2)$ for small $\zeta > 0$.
- Section 8.3 (`exists_diverging_logBAE_top_even`, `exists_diverging_logBAE_bot_even`,
  `boundary_diverging_even`, `exists_diverging_logBAE_top_odd`,
  `exists_diverging_logBAE_bot_odd`, `tendsto_reducedRapidity_atTop_of_mem_Ico`,
  `tendsto_reducedRapidity_atBot_of_mem_Ioc`): existence of diverging real Bethe solutions as
  $\zeta \to 0^+$ with $\bar{\lambda}_1 \to \pm\infty$ for even and odd $N$, plus boundary
  divergence $(\pi/2, 0)$.
- Section 9.1 (`xxxLimit_completeness_count_even`, `xxxLimit_completeness_count`,
  `odd_infinite_bqn_count`, `erratum_odd_inf_footnote_arith`): completeness arithmetic and the
  odd-$N$ footnote typo at `arxiv_ver1.tex:1548`.
-/

public section

namespace Papers.arxiv_2409_05362

open Filter
open scoped Topology

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x :=
  Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2

private lemma tan_add_eq_div_tan {a b : ℝ} (ha : Real.cos a ≠ 0) (hb : Real.cos b ≠ 0)
    (hab : Real.cos (a + b) ≠ 0) :
    1 - Real.tan a * Real.tan b ≠ 0 ∧
      Real.tan (a + b) = (Real.tan a + Real.tan b) / (1 - Real.tan a * Real.tan b) := by
  have hcos : Real.cos (a + b) = Real.cos a * Real.cos b * (1 - Real.tan a * Real.tan b) := by
    rw [Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [ha, hb]
  have hden : 1 - Real.tan a * Real.tan b ≠ 0 := fun h0 ↦ hab (by rw [hcos, h0, mul_zero])
  refine ⟨hden, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, hcos, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [ha, hb, hden]

private lemma tan_sub_eq_div_tan {a b : ℝ} (ha : Real.cos a ≠ 0) (hb : Real.cos b ≠ 0)
    (hab : Real.cos (a - b) ≠ 0) :
    1 + Real.tan a * Real.tan b ≠ 0 ∧
      Real.tan (a - b) = (Real.tan a - Real.tan b) / (1 + Real.tan a * Real.tan b) := by
  have hcos : Real.cos (a - b) = Real.cos a * Real.cos b * (1 + Real.tan a * Real.tan b) := by
    rw [Real.cos_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [ha, hb]
  have hden : 1 + Real.tan a * Real.tan b ≠ 0 := fun h0 ↦ hab (by rw [hcos, h0, mul_zero])
  refine ⟨hden, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, hcos, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [ha, hb, hden]

private lemma tendsto_tanh_div_self :
    Tendsto (fun x : ℝ ↦ Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hsinh : Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hexp : HasDerivAt (fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / 2) 1 0 := by
      have h1 := Real.hasDerivAt_exp 0
      have h2 := (Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0 : ℝ)).neg
      simpa using (h1.sub h2).div_const 2
    have hsinh_deriv : HasDerivAt Real.sinh 1 0 :=
      hexp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ Real.sinh_eq x)
    exact (hasDerivAt_iff_tendsto_slope.mp hsinh_deriv).congr fun x ↦ by
      rw [slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
  have hcosh : Tendsto Real.cosh (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cosh_zero] using (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiv := hsinh.div hcosh one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun x ↦ ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Pi.div_apply, div_div, mul_comm]

private lemma tendsto_tan_div_self :
    Tendsto (fun x : ℝ ↦ Real.tan x / x) (𝓝[≠] 0) (𝓝 1) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0))
  rw [Real.cos_zero, one_pow, div_one] at ht
  exact ht.congr fun x ↦ by rw [slope_def_field, Real.tan_zero, sub_zero, sub_zero]

private lemma tendsto_arctan_div_self :
    Tendsto (fun x : ℝ ↦ Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
  have ha := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)
  norm_num at ha
  exact ha.congr fun x ↦ by rw [slope_def_field, Real.arctan_zero, sub_zero, sub_zero]

private lemma tendsto_tanh_nhdsGT_zero :
    Tendsto Real.tanh (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous Real.tanh := by
      rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x by
        funext x; exact Real.tanh_eq_sinh_div_cosh x]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    exact (tanh_mem_Ioo hζ).1

private lemma tendsto_tanh_half_nhdsGT_zero :
    Tendsto (fun ζ : ℝ ↦ Real.tanh (ζ / 2)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hhalf : Tendsto (fun ζ : ℝ ↦ ζ / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ζ : ℝ ↦ ζ / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_id (X := ℝ)).div_const 2 |>.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
      exact half_pos hζ
  exact tendsto_tanh_nhdsGT_zero.comp hhalf

/-! ## Appendix A: Reduced Rapidities and the Difference Bound for $J_1 = (N - 1)/2$ -/

/-- The reduced rapidity $\bar{\lambda} = \lambda / \zeta$ used in the XXX limit $\zeta \to 0^+$
(Section 8.1 / Appendix A). -/
noncomputable def reducedRapidity (ζ l : ℝ) : ℝ :=
  l / ζ

/-- Definitional expansion of `reducedRapidity`. -/
lemma reducedRapidity_def (ζ l : ℝ) : reducedRapidity ζ l = l / ζ := by
  rfl

/-- Relating a rapidity difference to reduced rapidities:
$\lambda_1 - \lambda_2 = (\bar{\lambda}_1 - \bar{\lambda}_2)\zeta$. -/
lemma sub_eq_reducedRapidity_sub_mul {ζ : ℝ} (hζ : ζ ≠ 0) (l₁ l₂ : ℝ) :
    l₁ - l₂ = (reducedRapidity ζ l₁ - reducedRapidity ζ l₂) * ζ := by
  rw [reducedRapidity_def, reducedRapidity_def]
  field_simp [hζ]

/-- Appendix A (`sec:app_ineq`, `arxiv_ver1.tex:2000-2034`): for $N \ge 1$, $\zeta : \mathbb{R}$,
$\lambda_1 \in (0, \pi/2)$, $\lambda_2 \in (-\pi/2, \pi/2)$, and `SatisfiesLogBAE1` with
$J_1 = (N - 1)/2$, the rapidity difference satisfies $\lambda_1 - \lambda_2 \in (-\pi/2, \pi/2)$.
-/
theorem appA_diff_mem_Ioo {N : ℕ} (hN : 0 < N) {ζ l₁ l₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo 0 (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hbae1 : SatisfiesLogBAE1 N ζ (((N : ℝ) - 1) / 2) l₁ l₂) :
    l₁ - l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  refine ⟨by linarith [hl₁.1, hl₂.2], ?_⟩
  by_contra hge
  push Not at hge
  have hlt_pi : l₁ - l₂ < Real.pi := by linarith [hl₁.2, hl₂.1]
  have hgauss : gaussFloor (l₁ - l₂) = 1 := by
    rw [gaussFloor_def, Int.floor_eq_iff]
    have h2pi : 0 < 2 * Real.pi := by positivity
    constructor
    · rw [Int.cast_one, le_div_iff₀ h2pi]
      linarith
    · rw [Int.cast_one, div_lt_iff₀ h2pi]
      linarith [Real.pi_pos]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [satisfiesLogBAE1_iff, hgauss, Int.cast_one, mul_one] at hbae1
  have hA_eq : phaseA N ζ l₁ =
      Real.pi * (((N : ℝ) - 1) / 2) + Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) +
        Real.pi := by
    have hmul := congr_arg (fun t ↦ (N : ℝ) / 2 * t) hbae1
    rw [phaseA_def]
    field_simp [hNne] at hmul ⊢
    linarith
  have harc_lo : -Real.pi / 2 < Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) := by
    rw [neg_div]
    exact Real.neg_pi_div_two_lt_arctan _
  have hA_gt : (N : ℝ) * (Real.pi / 2) < phaseA N ζ l₁ := by linarith
  have hA_lt : phaseA N ζ l₁ < (N : ℝ) * (Real.pi / 2) := by
    rw [phaseA_def]
    exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (Nat.cast_pos.mpr hN)
  linarith

/-! ## Section 8.1: Evaluation and $\zeta \to 0^+$ Limit at $\lambda_1 = \pi/4$ -/

/-- Auxiliary parameter $t(\zeta) := \frac{\tanh\zeta}{\tan(N\arctan(1/\tanh(\zeta/2)))}$ in
Section 8.1 (`eq:lambda_2_lambda_1_pi/4`, `arxiv_ver1.tex:1501`). -/
noncomputable def sec8Param (N : ℕ) (ζ : ℝ) : ℝ :=
  Real.tanh ζ / Real.tan ((N : ℝ) * Real.arctan (1 / Real.tanh (ζ / 2)))

/-- Definitional expansion of `sec8Param`. -/
lemma sec8Param_def (N : ℕ) (ζ : ℝ) :
    sec8Param N ζ = Real.tanh ζ / Real.tan ((N : ℝ) * Real.arctan (1 / Real.tanh (ζ / 2))) := by
  rfl

private lemma phaseA_pi_div_four (N : ℕ) (ζ : ℝ) :
    phaseA N ζ (Real.pi / 4) = (N : ℝ) * Real.arctan (1 / Real.tanh (ζ / 2)) := by
  rw [phaseA_def, Real.tan_pi_div_four, one_div]

private lemma sec8Param_eq_tanh_div_tan_phaseA (N : ℕ) (ζ : ℝ) :
    sec8Param N ζ = Real.tanh ζ / Real.tan (phaseA N ζ (Real.pi / 4)) := by
  rw [sec8Param_def, phaseA_pi_div_four]

/-- Exact formula for $\mu_2(\pi/4)$ in terms of `sec8Param N ζ`
(`eq:lambda_2_lambda_1_pi/4`, `arxiv_ver1.tex:1498-1500`). -/
theorem mu2_pi_div_four_eq {N : ℕ} {ζ : ℝ}
    (hsin : Real.sin (phaseA N ζ (Real.pi / 4)) ≠ 0)
    (hcos : Real.cos (phaseA N ζ (Real.pi / 4)) ≠ 0)
    (htne : sec8Param N ζ ≠ 1) :
    mu2 N ζ (Real.pi / 4) = Real.arctan ((1 + sec8Param N ζ) / (1 - sec8Param N ζ)) := by
  rw [mu2_def, mu2Tan_eq_paperForm hsin hcos, Real.tan_pi_div_four, one_mul,
    ← sec8Param_eq_tanh_div_tan_phaseA]
  have h1t : 1 - sec8Param N ζ ≠ 0 := sub_ne_zero.mpr htne.symm
  congr 1
  field_simp [h1t]
  ring

private lemma arctan_one_div_tanh_half {ζ : ℝ} (hζ : 0 < ζ) :
    Real.arctan (1 / Real.tanh (ζ / 2)) = Real.pi / 2 - Real.arctan (Real.tanh (ζ / 2)) := by
  rw [one_div, Real.arctan_inv_of_pos (tanh_half_mem_Ioo hζ).1]

private lemma tendsto_arctan_tanh_half_nhdsGT_zero :
    Tendsto (fun ζ : ℝ ↦ Real.arctan (Real.tanh (ζ / 2))) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont := Real.continuous_arctan.continuousAt.tendsto.comp
      (tendsto_tanh_half_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
    simpa only [Function.comp_def, Real.arctan_zero] using hcont
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    exact Real.arctan_pos.mpr (tanh_half_mem_Ioo hζ).1

private lemma tendsto_tan_nat_arctan_tanh_half_div_zeta {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun ζ : ℝ ↦
      Real.tan ((N : ℝ) * Real.arctan (Real.tanh (ζ / 2))) / Real.tanh ζ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((N : ℝ) / 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα := tendsto_arctan_tanh_half_nhdsGT_zero
  have hNα : Tendsto (fun ζ : ℝ ↦ (N : ℝ) * Real.arctan (Real.tanh (ζ / 2)))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_const_nhds.mul (hα.mono_right nhdsWithin_le_nhds)),
        by filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
           exact mul_pos hNpos (Real.arctan_pos.mpr (tanh_half_mem_Ioo hζ).1)⟩
  have h1 : Tendsto (fun ζ : ℝ ↦
      Real.tan ((N : ℝ) * Real.arctan (Real.tanh (ζ / 2))) /
        ((N : ℝ) * Real.arctan (Real.tanh (ζ / 2)))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tan_div_self.comp (hNα.mono_right (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
  have h2 : Tendsto (fun ζ : ℝ ↦
      Real.arctan (Real.tanh (ζ / 2)) / Real.tanh (ζ / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_arctan_div_self.comp
      (tendsto_tanh_half_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
  have h3 : Tendsto (fun ζ : ℝ ↦ Real.tanh (ζ / 2) / (ζ / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hhalf : Tendsto (fun ζ : ℝ ↦ ζ / 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ζ : ℝ ↦ ζ / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (continuous_id (X := ℝ)).div_const 2 |>.tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
        exact (half_pos hζ).ne'
    exact tendsto_tanh_div_self.comp hhalf
  have h4 : Tendsto (fun ζ : ℝ ↦ Real.tanh ζ / ζ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tanh_div_self.comp (tendsto_id.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
  have hprod := (tendsto_const_nhds (x := (N : ℝ) / 2)).mul
    (((h1.mul h2).mul h3).div h4 one_ne_zero)
  rw [one_mul, one_mul, div_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
  have hζne : ζ ≠ 0 := hζ.ne'
  have hth2 : Real.tanh (ζ / 2) ≠ 0 := (tanh_half_mem_Ioo hζ).1.ne'
  have hth : Real.tanh ζ ≠ 0 := (tanh_mem_Ioo hζ).1.ne'
  have hαne : Real.arctan (Real.tanh (ζ / 2)) ≠ 0 :=
    (Real.arctan_pos.mpr (tanh_half_mem_Ioo hζ).1).ne'
  simp only [Pi.div_apply]
  field_simp [hNpos.ne', hζne, hth2, hth, hαne]

/-- For even $N \ge 2$, $\lim_{\zeta \to 0^+} \mathrm{sec8Param}(N, \zeta) = -2/N$. -/
theorem tendsto_sec8Param_zero_right {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    Tendsto (sec8Param N) (𝓝[>] 0) (𝓝 (-2 / (N : ℝ))) := by
  rcases hNeven with ⟨r, rfl⟩
  have hNpos : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + r)
  have hinv := (tendsto_tan_nat_arctan_tanh_half_div_zeta (N := r + r) (by omega)).inv₀
    (div_ne_zero hNpos.ne' two_ne_zero)
  have hneg := hinv.neg
  have hval : -(((r + r : ℕ) : ℝ) / 2)⁻¹ = -2 / ((r + r : ℕ) : ℝ) := by
    field_simp [hNpos.ne']
  rw [hval] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
  have hth : Real.tanh ζ ≠ 0 := (tanh_mem_Ioo hζ).1.ne'
  rw [sec8Param_def, arctan_one_div_tanh_half hζ]
  set α := Real.arctan (Real.tanh (ζ / 2))
  have hEq : ((r + r : ℕ) : ℝ) * (Real.pi / 2 - α) =
      -((r + r : ℕ) : ℝ) * α + (r : ℝ) * Real.pi := by
    push_cast
    ring
  rw [hEq, Real.tan_add_nat_mul_pi, show -((r + r : ℕ) : ℝ) * α = -(((r + r : ℕ) : ℝ) * α) by
    ring, Real.tan_neg]
  field_simp [hth]

/-- Erratum to `arxiv_ver1.tex:1502`: for even $N \ge 2$, `sec8Param N ζ < 0` for all
sufficiently small $\zeta > 0$, contradicting the paper's claim $t > 0$. -/
theorem erratum_sec8Param_neg {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    ∀ᶠ ζ in 𝓝[>] 0, sec8Param N ζ < 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact (tendsto_sec8Param_zero_right hN hNeven)
    (Iio_mem_nhds (div_neg_of_neg_of_pos (by norm_num) hNpos))

/-- Exact height-function evaluation at $\mu_1 = \pi/4$ (`arxiv_ver1.tex:1504-1505`). -/
theorem heightFn_pi_div_four_eq {N : ℕ} {ζ : ℝ}
    (hsin : Real.sin (phaseA N ζ (Real.pi / 4)) ≠ 0)
    (hcos : Real.cos (phaseA N ζ (Real.pi / 4)) ≠ 0)
    (ht_lo : -1 < sec8Param N ζ) (ht_hi : sec8Param N ζ < 1) :
    heightFn N ζ (Real.pi / 4) =
      (N : ℝ) / Real.pi * Real.arctan (((1 + sec8Param N ζ) / (1 - sec8Param N ζ)) /
          Real.tanh (ζ / 2)) -
        1 / Real.pi * Real.arctan (sec8Param N ζ / Real.tanh ζ) := by
  set t := sec8Param N ζ
  have ht_ne : t ≠ 1 := ht_hi.ne
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_hi
  have h1pt_pos : 0 < 1 + t := by linarith
  have hmu2_eq : mu2 N ζ (Real.pi / 4) = Real.arctan ((1 + t) / (1 - t)) :=
    mu2_pi_div_four_eq hsin hcos ht_ne
  have hmu2_pos : 0 < mu2 N ζ (Real.pi / 4) := by
    rw [hmu2_eq]
    exact Real.arctan_pos.mpr (div_pos h1pt_pos h1t_pos)
  have hmu2_lt : mu2 N ζ (Real.pi / 4) < Real.pi / 2 := (mu2_mem_Ioo N ζ (Real.pi / 4)).2
  have hcos_mu2 : Real.cos (mu2 N ζ (Real.pi / 4)) ≠ 0 :=
    (cos_pos_Ioo (by linarith [Real.pi_pos, hmu2_pos]) hmu2_lt).ne'
  have hcos_pi4 : Real.cos (Real.pi / 4) ≠ 0 :=
    (cos_pos_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hdiff_in : mu2 N ζ (Real.pi / 4) - Real.pi / 4 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hmu2_pos], by linarith [Real.pi_pos, hmu2_lt]⟩
  have hcos_diff : Real.cos (mu2 N ζ (Real.pi / 4) - Real.pi / 4) ≠ 0 :=
    (cos_pos_Ioo hdiff_in.1 hdiff_in.2).ne'
  have htan_mu2 : Real.tan (mu2 N ζ (Real.pi / 4)) = (1 + t) / (1 - t) := by
    rw [hmu2_eq, Real.tan_arctan]
  have htan_diff : Real.tan (mu2 N ζ (Real.pi / 4) - Real.pi / 4) = t := by
    rw [(tan_sub_eq_div_tan hcos_mu2 hcos_pi4 hcos_diff).2, htan_mu2, Real.tan_pi_div_four,
      mul_one]
    field_simp [h1t_pos.ne']
    ring
  rw [heightFn_def, htan_mu2, htan_diff, gaussFloor_eq_zero hdiff_in.1 hdiff_in.2,
    Int.cast_zero, sub_zero]

/-- As $\zeta \to 0^+$, `generalHeightFn N ζ (((N : ℝ) - 1) / 2) (Real.pi / 4)` converges to
$(N + 1) / 2$ for ALL $N \ge 3$ (both even and odd). -/
theorem tendsto_generalHeightFn_pi_div_four_zero_right {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun ζ ↦ generalHeightFn N ζ (((N : ℝ) - 1) / 2) (Real.pi / 4))
      (𝓝[>] 0) (𝓝 (((N : ℝ) + 1) / 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  set gm : ℝ → ℝ := fun ζ ↦ generalMu2 N ζ (((N : ℝ) - 1) / 2) (Real.pi / 4)
  set α : ℝ → ℝ := fun ζ ↦ Real.arctan (Real.tanh (ζ / 2))
  have hratio := tendsto_tan_nat_arctan_tanh_half_div_zeta (N := N) (by omega)
  have hNα_lim : Tendsto (fun ζ : ℝ ↦ (N : ℝ) * α ζ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := (N : ℝ))).mul
      (tendsto_arctan_tanh_half_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
    simpa [α] using h0
  have hNα_nhds : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < (N : ℝ) * α ζ ∧ (N : ℝ) * α ζ < Real.pi / 2 := by
    filter_upwards [self_mem_nhdsWithin, hNα_lim (Iio_mem_nhds Real.pi_div_two_pos)] with ζ hζ hlt
    exact ⟨mul_pos hNpos (Real.arctan_pos.mpr (tanh_half_mem_Ioo hζ).1), hlt⟩
  have hgm_arg_lim : Tendsto (fun ζ : ℝ ↦
      (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ - 1) /
        (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ + 1))
      (𝓝[>] 0) (𝓝 (((N : ℝ) / 2 - 1) / ((N : ℝ) / 2 + 1))) :=
    (hratio.sub tendsto_const_nhds).div (hratio.add tendsto_const_nhds) (by linarith)
  have hgm_arg_eq : ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      (Real.tan (Real.pi / 4) *
          Real.cos (phaseA N ζ (Real.pi / 4) - Real.pi * (((N : ℝ) - 1) / 2)) -
        Real.tanh ζ *
          Real.sin (phaseA N ζ (Real.pi / 4) - Real.pi * (((N : ℝ) - 1) / 2))) /
      (Real.cos (phaseA N ζ (Real.pi / 4) - Real.pi * (((N : ℝ) - 1) / 2)) +
        Real.tan (Real.pi / 4) * Real.tanh ζ *
          Real.sin (phaseA N ζ (Real.pi / 4) - Real.pi * (((N : ℝ) - 1) / 2))) =
      (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ - 1) /
        (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ + 1) := by
    filter_upwards [self_mem_nhdsWithin, hNα_nhds] with ζ hζ hNα
    have hθ : phaseA N ζ (Real.pi / 4) - Real.pi * (((N : ℝ) - 1) / 2) =
        Real.pi / 2 - (N : ℝ) * α ζ := by
      rw [phaseA_pi_div_four, arctan_one_div_tanh_half hζ]
      dsimp only [α]
      ring
    have hcos_Nα : Real.cos ((N : ℝ) * α ζ) ≠ 0 :=
      (cos_pos_Ioo (by linarith [Real.pi_pos, hNα.1]) hNα.2).ne'
    have hth : Real.tanh ζ ≠ 0 := (tanh_mem_Ioo hζ).1.ne'
    rw [hθ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.tan_pi_div_four, one_mul,
      one_mul, Real.tan_eq_sin_div_cos]
    field_simp [hcos_Nα, hth]
  have hgm_tan_lim : Tendsto (fun ζ ↦ Real.tan (gm ζ)) (𝓝[>] 0)
      (𝓝 (((N : ℝ) / 2 - 1) / ((N : ℝ) / 2 + 1))) := by
    refine (hgm_arg_lim.congr' (hgm_arg_eq.mono fun _ h ↦ h.symm)).congr fun ζ ↦ ?_
    dsimp only [gm]
    rw [generalMu2_def, Real.tan_arctan]
  have hgm_lim : Tendsto gm (𝓝[>] 0) (𝓝 (Real.arctan (((N : ℝ) / 2 - 1) / ((N : ℝ) / 2 + 1)))) :=
    (Real.continuous_arctan.continuousAt.tendsto.comp
      (hgm_arg_lim.congr' (hgm_arg_eq.mono fun _ h ↦ h.symm))).congr fun ζ ↦
        (generalMu2_def _ _ _ _).symm
  have hgm_lim_pos : 0 < ((N : ℝ) / 2 - 1) / ((N : ℝ) / 2 + 1) := by
    exact div_pos (by linarith) (by linarith)
  have hgm_nhds : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), gm ζ ∈ Set.Ioo 0 (Real.pi / 2) := by
    have harc_pos : 0 < Real.arctan (((N : ℝ) / 2 - 1) / ((N : ℝ) / 2 + 1)) :=
      Real.arctan_pos.mpr hgm_lim_pos
    have harc_lt : Real.arctan (((N : ℝ) / 2 - 1) / ((N : ℝ) / 2 + 1)) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    exact hgm_lim (Ioo_mem_nhds harc_pos harc_lt)
  have htan_gm_div : Tendsto (fun ζ ↦ Real.tan (gm ζ) / Real.tanh (ζ / 2)) (𝓝[>] 0) atTop := by
    have hmul := hgm_tan_lim.pos_mul_atTop hgm_lim_pos
      tendsto_tanh_half_nhdsGT_zero.inv_tendsto_nhdsGT_zero
    exact hmul.congr fun ζ ↦ (div_eq_mul_inv _ _).symm
  have hlead_lim : Tendsto (fun ζ ↦ (N : ℝ) / Real.pi *
      Real.arctan (Real.tan (gm ζ) / Real.tanh (ζ / 2))) (𝓝[>] 0) (𝓝 ((N : ℝ) / 2)) := by
    have h := (tendsto_const_nhds (x := (N : ℝ) / Real.pi)).mul
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan_gm_div)
    rwa [show (N : ℝ) / Real.pi * (Real.pi / 2) = (N : ℝ) / 2 by
      field_simp [Real.pi_ne_zero]] at h
  have hNα_gt : Tendsto (fun ζ : ℝ ↦ Real.tan ((N : ℝ) * α ζ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 := ((Real.continuousAt_tan.mpr (by simp)).tendsto).comp hNα_lim
      simpa only [Function.comp_def, Real.tan_zero] using h0
    · filter_upwards [hNα_nhds] with ζ hNα
      exact tan_pos_Ioo hNα.1 hNα.2
  have htail_arg_bot : Tendsto (fun ζ ↦ Real.tan (gm ζ - Real.pi / 4) / Real.tanh ζ)
      (𝓝[>] 0) atBot := by
    have hbot := tendsto_neg_atTop_atBot.comp (hNα_gt.inv_tendsto_nhdsGT_zero)
    refine hbot.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hNα_nhds, hgm_nhds, hgm_arg_eq] with
      ζ hζ hNα hgm heq
    have hcos_gm : Real.cos (gm ζ) ≠ 0 :=
      (cos_pos_Ioo (by linarith [Real.pi_pos, hgm.1]) hgm.2).ne'
    have hcos_pi4 : Real.cos (Real.pi / 4) ≠ 0 :=
      (cos_pos_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    have hcos_diff : Real.cos (gm ζ - Real.pi / 4) ≠ 0 :=
      (cos_pos_Ioo (by linarith [Real.pi_pos, hgm.1]) (by linarith [Real.pi_pos, hgm.2])).ne'
    have htan_gm_eq : Real.tan (gm ζ) =
        (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ - 1) /
          (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ + 1) := by
      dsimp only [gm]
      rw [generalMu2_def, Real.tan_arctan]
      exact heq
    have htan_Nα_pos : 0 < Real.tan ((N : ℝ) * α ζ) := tan_pos_Ioo hNα.1 hNα.2
    have hth : Real.tanh ζ ≠ 0 := (tanh_mem_Ioo hζ).1.ne'
    have htth : Real.tan ((N : ℝ) * α ζ) + Real.tanh ζ ≠ 0 :=
      (add_pos htan_Nα_pos (tanh_mem_Ioo hζ).1).ne'
    have h1u : 1 + (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ - 1) /
          (Real.tan ((N : ℝ) * α ζ) / Real.tanh ζ + 1) =
        2 * Real.tan ((N : ℝ) * α ζ) / (Real.tan ((N : ℝ) * α ζ) + Real.tanh ζ) := by
      field_simp [hth, htth]
      ring
    rw [(tan_sub_eq_div_tan hcos_gm hcos_pi4 hcos_diff).2, htan_gm_eq, Real.tan_pi_div_four,
      mul_one, h1u]
    dsimp only [Function.comp_apply, Pi.inv_apply]
    field_simp [htan_Nα_pos.ne', hth, htth]
    ring
  have htail_lim : Tendsto (fun ζ ↦ 1 / Real.pi *
      Real.arctan (Real.tan (gm ζ - Real.pi / 4) / Real.tanh ζ)) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
    have h := (tendsto_const_nhds (x := 1 / Real.pi)).mul
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp htail_arg_bot)
    rwa [show 1 / Real.pi * -(Real.pi / 2) = (-1 / 2 : ℝ) by field_simp [Real.pi_ne_zero]] at h
  have hsub := (hlead_lim.sub htail_lim).sub_const (0 : ℝ)
  rw [show (N : ℝ) / 2 - (-1 / 2) - 0 = ((N : ℝ) + 1) / 2 by ring] at hsub
  refine hsub.congr' ?_
  filter_upwards [hgm_nhds] with ζ hgm
  rw [generalHeightFn_def, gaussFloor_eq_zero (by linarith [Real.pi_pos, hgm.1])
    (by linarith [Real.pi_pos, hgm.2]), Int.cast_zero]

/-- For even $N \ge 4$, $\lim_{\zeta \to 0^+} h(\zeta, \pi/4) = (N + 1) / 2$. -/
theorem tendsto_heightFn_pi_div_four_zero_right {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    Tendsto (fun ζ ↦ heightFn N ζ (Real.pi / 4)) (𝓝[>] 0) (𝓝 (((N : ℝ) + 1) / 2)) :=
  (tendsto_generalHeightFn_pi_div_four_zero_right (by omega)).congr fun ζ ↦
    generalHeightFn_eq_heightFn hNeven ((isValidBQN_iff _ _).mpr ⟨0, by simp⟩)

/-- For all $N \ge 3$ and sufficiently small $\zeta > 0$,
$(N - 1)/2 < h((N - 1)/2; \zeta, \pi/4)$. -/
theorem half_sub_one_lt_generalHeightFn_pi_div_four {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ ζ in 𝓝[>] 0, ((N : ℝ) - 1) / 2 < generalHeightFn N ζ (((N : ℝ) - 1) / 2) (Real.pi / 4) :=
  (tendsto_generalHeightFn_pi_div_four_zero_right hN)
    (Ioi_mem_nhds (by linarith : ((N : ℝ) - 1) / 2 < ((N : ℝ) + 1) / 2))

/-- For even $N \ge 4$ and sufficiently small $\zeta > 0$, $(N - 1)/2 < h(\zeta, \pi/4)$
(`eq:h_limit_pi4`, `arxiv_ver1.tex:1509`). -/
theorem half_sub_one_lt_heightFn_pi_div_four {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    ∀ᶠ ζ in 𝓝[>] 0, ((N : ℝ) - 1) / 2 < heightFn N ζ (Real.pi / 4) :=
  (tendsto_heightFn_pi_div_four_zero_right hN hNeven)
    (Ioi_mem_nhds (by linarith : ((N : ℝ) - 1) / 2 < ((N : ℝ) + 1) / 2))

/-! ## Section 8.2: Continuity and Bounds on $[\pi/4, \pi/2)$ for Small $\zeta > 0$ -/

/-- For $N \ge 2$ and $0 < x$ with $Nx < \pi/2$, $\tan(Nx) / \tan x > N$. -/
theorem tan_nat_mul_div_tan_gt {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx0 : 0 < x)
    (hxN : (N : ℝ) * x < Real.pi / 2) :
    (N : ℝ) < Real.tan ((N : ℝ) * x) / Real.tan x := by
  have hx_pi2 : x < Real.pi / 2 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have htanx_pos : 0 < Real.tan x := tan_pos_Ioo hx0 hx_pi2
  rw [lt_div_iff₀ htanx_pos]
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hN with h2 | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      have h2x_lt : 2 * x < Real.pi / 2 := by simpa using hxN
      have hx_lt_pi4 : x < Real.pi / 4 := by linarith
      have htan_lt1 : Real.tan x < 1 := by
        rw [← Real.tan_pi_div_four]
        exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hx_pi2⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx_lt_pi4
      have hcos_x : Real.cos x ≠ 0 := (cos_pos_Ioo (by linarith [Real.pi_pos]) hx_pi2).ne'
      have hcos_2x : Real.cos (x + x) ≠ 0 :=
        (cos_pos_Ioo (by linarith [Real.pi_pos]) (by linarith)).ne'
      obtain ⟨hden_ne, htan_2x⟩ := tan_add_eq_div_tan hcos_x hcos_x hcos_2x
      have hden_lt : 1 - Real.tan x * Real.tan x < 1 := by nlinarith
      have hden_pos : 0 < 1 - Real.tan x * Real.tan x := by nlinarith
      rw [show ((1 + 1 : ℕ) : ℝ) * x = x + x by ring, htan_2x,
        show ((1 + 1 : ℕ) : ℝ) * Real.tan x = (Real.tan x + Real.tan x) / 1 by ring]
      exact div_lt_div_of_pos_left (by linarith) hden_pos hden_lt
    · have hk2 : 2 ≤ k := by omega
      have hkx_lt : (k : ℝ) * x < Real.pi / 2 := by
        push_cast at hxN
        linarith
      have ih' := ih hk2 hkx_lt
      have hkx_pos : 0 < (k : ℝ) * x := mul_pos (by exact_mod_cast (by omega : 0 < k)) hx0
      have htankx_pos : 0 < Real.tan ((k : ℝ) * x) := tan_pos_Ioo hkx_pos hkx_lt
      have hcos_kx : Real.cos ((k : ℝ) * x) ≠ 0 :=
        (cos_pos_Ioo (by linarith [Real.pi_pos]) hkx_lt).ne'
      have hcos_x : Real.cos x ≠ 0 := (cos_pos_Ioo (by linarith [Real.pi_pos]) hx_pi2).ne'
      have hk1x_eq : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      have hcos_k1x : Real.cos ((k : ℝ) * x + x) ≠ 0 := by
        rw [← hk1x_eq]
        exact (cos_pos_Ioo (by linarith [Real.pi_pos, hkx_pos]) hxN).ne'
      obtain ⟨hden_ne, htan_sum⟩ := tan_add_eq_div_tan hcos_kx hcos_x hcos_k1x
      have hcos_k1_pos : 0 < Real.cos ((k : ℝ) * x + x) := by
        rw [← hk1x_eq]
        exact cos_pos_Ioo (by linarith [Real.pi_pos, hkx_pos]) hxN
      have hden_pos : 0 < 1 - Real.tan ((k : ℝ) * x) * Real.tan x := by
        have hcos_mul : 0 < Real.cos ((k : ℝ) * x) * Real.cos x :=
          mul_pos (cos_pos_Ioo (by linarith [Real.pi_pos]) hkx_lt)
            (cos_pos_Ioo (by linarith [Real.pi_pos]) hx_pi2)
        have hcos_eq : Real.cos ((k : ℝ) * x + x) =
            Real.cos ((k : ℝ) * x) * Real.cos x * (1 - Real.tan ((k : ℝ) * x) * Real.tan x) := by
          rw [Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
          field_simp [hcos_kx, hcos_x]
        rw [hcos_eq] at hcos_k1_pos
        exact (mul_pos_iff_of_pos_left hcos_mul).mp hcos_k1_pos
      have hden_lt : 1 - Real.tan ((k : ℝ) * x) * Real.tan x < 1 := by
        nlinarith [mul_pos htankx_pos htanx_pos]
      rw [hk1x_eq, htan_sum]
      calc ((k + 1 : ℕ) : ℝ) * Real.tan x
          = ((k : ℝ) * Real.tan x + Real.tan x) / 1 := by push_cast; ring
        _ < (Real.tan ((k : ℝ) * x) + Real.tan x) / 1 := by
            exact div_lt_div_of_pos_right (by linarith) zero_lt_one
        _ < (Real.tan ((k : ℝ) * x) + Real.tan x) /
              (1 - Real.tan ((k : ℝ) * x) * Real.tan x) :=
            div_lt_div_of_pos_left (by linarith) hden_pos hden_lt

/-- For $N \ge 2$ and sufficiently small $\zeta > 0$,
$\pi \frac{N - 1}{2} < A(N, \zeta, \pi/4)$ (`arxiv_ver1.tex:1524-1526`). -/
theorem sec8_phaseA_gt_of_small_zeta {N : ℕ} (hN : 2 ≤ N) :
    ∀ᶠ ζ in 𝓝[>] 0, Real.pi * (((N : ℝ) - 1) / 2) < phaseA N ζ (Real.pi / 4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlim : Tendsto (fun ζ : ℝ ↦ (N : ℝ) * Real.arctan (Real.tanh (ζ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (N : ℝ))).mul
      (tendsto_arctan_tanh_half_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hlim (Iio_mem_nhds Real.pi_div_two_pos)] with ζ hζ hlt
  simp only [Set.mem_preimage, Set.mem_Iio] at hlt
  rw [phaseA_pi_div_four, arctan_one_div_tanh_half hζ,
    show (N : ℝ) * (Real.pi / 2 - Real.arctan (Real.tanh (ζ / 2))) =
      Real.pi * (((N : ℝ) - 1) / 2) + (Real.pi / 2 - (N : ℝ) * Real.arctan (Real.tanh (ζ / 2)))
      by ring]
  linarith

/-- For even $N \ge 4$, whenever $\zeta > 0$ satisfies
$\pi \frac{N - 1}{2} < A(N, \zeta, \pi/4)$, the top singular point satisfies
$K^{(N-1)/2} < \pi/4$. -/
theorem singularK_top_lt_pi_div_four {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) (hA : Real.pi * (((N : ℝ) - 1) / 2) < phaseA N ζ (Real.pi / 4)) :
    singularK N ζ (((N : ℝ) - 1) / 2) < Real.pi / 4 := by
  rcases hNeven with ⟨r, rfl⟩
  set J₁ : ℝ := (((r + r : ℕ) : ℝ) - 1) / 2
  set m : ℤ := (r : ℤ) - 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hJ_eq : (m : ℝ) + 1 / 2 = J₁ := by dsimp [m, J₁]; push_cast; ring
  have hspec := hJ_eq ▸ singularK_spec (by omega : 2 ≤ r + r) hζ hm1 (le_of_eq hJ_eq)
  have hNpos : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by positivity
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have hJ_pos : 0 < J₁ := by dsimp [J₁]; push_cast; linarith
  have hθ_lo : 0 < Real.pi * J₁ / ((r + r : ℕ) : ℝ) := by positivity
  have hθ_hi : Real.pi * J₁ / ((r + r : ℕ) : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]
    dsimp [J₁]
    nlinarith [Real.pi_pos]
  set μ₀ : ℝ := Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / ((r + r : ℕ) : ℝ)))
  have hA_μ₀ : phaseA (r + r) ζ μ₀ = Real.pi * J₁ := by
    dsimp [μ₀]
    rw [phaseA_arctan_tanh_mul_tan hζ (by linarith [Real.pi_pos, hθ_lo]) hθ_hi]
    field_simp [hNpos.ne']
  have hμ₀_lt : μ₀ < Real.pi / 4 := by
    by_contra hle
    push Not at hle
    have hmono := (strictMonoOn_phaseA (by omega : 0 < r + r) hζ).monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hle
    linarith
  exact lt_trans hspec.1.2 hμ₀_lt

/-- Section 8.2 (`sec:The_continuity_of_J_{2}(lamb_{1})`, `arxiv_ver1.tex:1512-1530`):
for all $N \ge 2$ and $\zeta > 0$ satisfying $\pi \frac{N - 1}{2} < A(N, \zeta, \pi/4)$, on
$[\pi/4, \pi/2)$ we have `generalMu2 ∈ (0, π/2)`, positive denominator, `gaussFloor = 0`, and
continuity of `generalHeightFn`. -/
theorem generalMu2_top_pos_and_continuous_on_Ico {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hA : Real.pi * (((N : ℝ) - 1) / 2) < phaseA N ζ (Real.pi / 4)) :
    (∀ μ₁ ∈ Set.Ico (Real.pi / 4) (Real.pi / 2),
        0 < generalMu2 N ζ (((N : ℝ) - 1) / 2) μ₁ ∧
        generalMu2 N ζ (((N : ℝ) - 1) / 2) μ₁ < Real.pi / 2 ∧
        0 < Real.cos (phaseA N ζ μ₁ - Real.pi * (((N : ℝ) - 1) / 2)) +
          Real.tan μ₁ * Real.tanh ζ *
            Real.sin (phaseA N ζ μ₁ - Real.pi * (((N : ℝ) - 1) / 2)) ∧
        gaussFloor (generalMu2 N ζ (((N : ℝ) - 1) / 2) μ₁ - μ₁) = 0) ∧
      ContinuousOn (generalHeightFn N ζ (((N : ℝ) - 1) / 2))
        (Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have htz := tanh_mem_Ioo hζ
  have htz1 : 0 < Real.tanh ζ := htz.1
  have htz2 := tanh_half_mem_Ioo hζ
  set J₁ : ℝ := (((N : ℕ) : ℝ) - 1) / 2
  set θ : ℝ → ℝ := fun μ₁ ↦ phaseA N ζ μ₁ - Real.pi * J₁
  set den : ℝ → ℝ := fun μ₁ ↦ Real.cos (θ μ₁) + Real.tan μ₁ * Real.tanh ζ * Real.sin (θ μ₁)
  set num : ℝ → ℝ := fun μ₁ ↦ Real.tan μ₁ * Real.cos (θ μ₁) - Real.tanh ζ * Real.sin (θ μ₁)
  have hθ_mem : ∀ μ₁ ∈ Set.Ico (Real.pi / 4) (Real.pi / 2),
      0 < θ μ₁ ∧ θ μ₁ < Real.pi / 2 := by
    intro μ₁ hμ
    have hμ_in : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hμ.1], hμ.2⟩
    have hpi4_in : Real.pi / 4 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hAle : phaseA N ζ (Real.pi / 4) ≤ phaseA N ζ μ₁ :=
      (strictMonoOn_phaseA hNpos hζ).monotoneOn hpi4_in hμ_in hμ.1
    have hA_lt : phaseA N ζ μ₁ < (N : ℝ) * (Real.pi / 2) := by
      rw [phaseA_def]
      exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) hNreal
    refine ⟨by dsimp [θ]; linarith, ?_⟩
    dsimp [θ, J₁]
    linarith
  have hbounds : ∀ μ₁ ∈ Set.Ico (Real.pi / 4) (Real.pi / 2),
      0 < generalMu2 N ζ J₁ μ₁ ∧ generalMu2 N ζ J₁ μ₁ < Real.pi / 2 ∧
        0 < den μ₁ ∧ gaussFloor (generalMu2 N ζ J₁ μ₁ - μ₁) = 0 := by
    intro μ₁ hμ
    obtain ⟨hθ_lo, hθ_hi⟩ := hθ_mem μ₁ hμ
    have hμ_pos : 0 < μ₁ := lt_of_lt_of_le (by positivity) hμ.1
    have htanμ_pos : 0 < Real.tan μ₁ := tan_pos_Ioo hμ_pos hμ.2
    have hcosθ_pos : 0 < Real.cos (θ μ₁) := cos_pos_Ioo (by linarith [Real.pi_pos]) hθ_hi
    have hsinθ_pos : 0 < Real.sin (θ μ₁) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_lo (by linarith [Real.pi_pos])
    have hden_pos : 0 < den μ₁ := by
      dsimp [den]
      positivity
    set α := Real.arctan (Real.tan μ₁ / Real.tanh (ζ / 2))
    set β := Real.pi / 2 - α
    have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos htanμ_pos htz2.1)
    have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hβ_pos : 0 < β := sub_pos.mpr hα_lt
    have hθ_eq : θ μ₁ = Real.pi / 2 - (N : ℝ) * β := by
      dsimp [θ, β, α, J₁]
      rw [phaseA_def]
      ring
    have hNβ_lo : 0 < (N : ℝ) * β := mul_pos hNreal hβ_pos
    have hNβ_hi : (N : ℝ) * β < Real.pi / 2 := by linarith
    have htan_gt : (N : ℝ) < Real.tan ((N : ℝ) * β) / Real.tan β :=
      tan_nat_mul_div_tan_gt hN hβ_pos hNβ_hi
    have hβ_lt_pi2 : β < Real.pi / 2 := by dsimp [β]; linarith
    have htanβ_pos : 0 < Real.tan β := tan_pos_Ioo hβ_pos hβ_lt_pi2
    have htanNβ_pos : 0 < Real.tan ((N : ℝ) * β) := tan_pos_Ioo hNβ_lo hNβ_hi
    have htan_lt2 : 2 / (1 + Real.tanh (ζ / 2) ^ 2) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos htz2.1]
    have htan_cmp : 2 / (1 + Real.tanh (ζ / 2) ^ 2) < Real.tan ((N : ℝ) * β) / Real.tan β := by
      linarith
    have htanμ_eq : Real.tan μ₁ = Real.tanh (ζ / 2) / Real.tan β := by
      rw [show β = Real.pi / 2 - α from rfl, Real.tan_pi_div_two_sub,
        show Real.tan α = Real.tan μ₁ / Real.tanh (ζ / 2) from Real.tan_arctan _]
      field_simp [htz2.1.ne']
    have htanθ_eq : Real.tan (θ μ₁) = (Real.tan ((N : ℝ) * β))⁻¹ := by
      rw [hθ_eq, Real.tan_pi_div_two_sub]
    have hnum_pos : 0 < num μ₁ := by
      have hdiv_lt : Real.tanh ζ * (Real.sin (θ μ₁) / Real.cos (θ μ₁)) < Real.tan μ₁ := by
        rw [← Real.tan_eq_sin_div_cos, htanθ_eq, tanh_eq_two_tanh_half ζ, htanμ_eq]
        rw [div_lt_div_iff₀ (by positivity) htanβ_pos] at htan_cmp
        have h1t2 : 0 < 1 + Real.tanh (ζ / 2) ^ 2 := by positivity
        rw [← div_eq_mul_inv, div_div, div_lt_div_iff₀ (mul_pos h1t2 htanNβ_pos) htanβ_pos]
        nlinarith [htz2.1]
      rw [← mul_div_assoc] at hdiv_lt
      have hmul_lt := (div_lt_iff₀ hcosθ_pos).mp hdiv_lt
      dsimp [num]
      linarith
    have hgm_pos : 0 < generalMu2 N ζ J₁ μ₁ := by
      rw [generalMu2_def]
      exact Real.arctan_pos.mpr (div_pos hnum_pos hden_pos)
    have hgm_lt : generalMu2 N ζ J₁ μ₁ < Real.pi / 2 := by
      rw [generalMu2_def]
      exact Real.arctan_lt_pi_div_two _
    have hgauss : gaussFloor (generalMu2 N ζ J₁ μ₁ - μ₁) = 0 :=
      gaussFloor_eq_zero (by linarith [Real.pi_pos, hgm_pos, hμ.2])
        (by linarith [Real.pi_pos, hgm_lt, hμ.1])
    exact ⟨hgm_pos, hgm_lt, hden_pos, hgauss⟩
  refine ⟨hbounds, ?_⟩
  have hsub_Ioo : Set.Ico (Real.pi / 4) (Real.pi / 2) ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    fun _ hx ↦ ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hcont_phaseA : ContinuousOn (phaseA N ζ) (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    (continuousOn_phaseA hζ).mono hsub_Ioo
  have hcont_θ : ContinuousOn θ (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    hcont_phaseA.sub continuousOn_const
  have hcont_tan : ContinuousOn Real.tan (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    Real.continuousOn_tan.mono fun μ₁ hμ ↦
      (cos_pos_Ioo (hsub_Ioo hμ).1 (hsub_Ioo hμ).2).ne'
  have hcont_num : ContinuousOn num (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    (hcont_tan.mul (Real.continuous_cos.comp_continuousOn hcont_θ)).sub
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hcont_θ))
  have hcont_den : ContinuousOn den (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    (Real.continuous_cos.comp_continuousOn hcont_θ).add
      ((hcont_tan.mul continuousOn_const).mul (Real.continuous_sin.comp_continuousOn hcont_θ))
  have hcont_gm : ContinuousOn (generalMu2 N ζ J₁) (Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
    have hfn : generalMu2 N ζ J₁ = fun μ₁ ↦ Real.arctan (num μ₁ / den μ₁) := by
      funext μ₁
      exact generalMu2_def N ζ J₁ μ₁
    rw [hfn]
    exact Real.continuous_arctan.comp_continuousOn
      (hcont_num.div hcont_den fun μ₁ hμ ↦ (hbounds μ₁ hμ).2.2.1.ne')
  have hcont_tan_gm : ContinuousOn (fun μ₁ ↦ Real.tan (generalMu2 N ζ J₁ μ₁))
      (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    Real.continuousOn_tan.comp hcont_gm fun μ₁ hμ ↦
      (cos_pos_Ioo (by linarith [Real.pi_pos, (hbounds μ₁ hμ).1]) (hbounds μ₁ hμ).2.1).ne'
  have hcont_tan_diff : ContinuousOn (fun μ₁ ↦ Real.tan (generalMu2 N ζ J₁ μ₁ - μ₁))
      (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    Real.continuousOn_tan.comp (hcont_gm.sub continuousOn_id) fun μ₁ hμ ↦
      (cos_pos_Ioo (by linarith [Real.pi_pos, (hbounds μ₁ hμ).1, hμ.2])
        (by linarith [Real.pi_pos, (hbounds μ₁ hμ).2.1, hμ.1])).ne'
  have hcont_expr : ContinuousOn (fun μ₁ ↦
      (N : ℝ) / Real.pi * Real.arctan (Real.tan (generalMu2 N ζ J₁ μ₁) / Real.tanh (ζ / 2)) -
        1 / Real.pi * Real.arctan (Real.tan (generalMu2 N ζ J₁ μ₁ - μ₁) / Real.tanh ζ))
      (Set.Ico (Real.pi / 4) (Real.pi / 2)) :=
    (continuousOn_const.mul
      (Real.continuous_arctan.comp_continuousOn (hcont_tan_gm.div_const _))).sub
      (continuousOn_const.mul
        (Real.continuous_arctan.comp_continuousOn (hcont_tan_diff.div_const _)))
  refine hcont_expr.congr fun μ₁ hμ ↦ ?_
  rw [generalHeightFn_def, (hbounds μ₁ hμ).2.2.2, Int.cast_zero, sub_zero]

/-- For even $N \ge 4$ and $\zeta > 0$ with $\pi\frac{N-1}{2} < A(N, \zeta, \pi/4)$,
`heightFn N ζ` is continuous on $[\pi/4, \pi/2)$. -/
theorem continuousOn_heightFn_top_Ico {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) (hA : Real.pi * (((N : ℝ) - 1) / 2) < phaseA N ζ (Real.pi / 4)) :
    ContinuousOn (heightFn N ζ) (Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
  have hcont := (generalMu2_top_pos_and_continuous_on_Ico (by omega : 2 ≤ N) hζ hA).2
  have hvalid : IsValidBQN N (((N : ℝ) - 1) / 2) := (isValidBQN_iff _ _).mpr ⟨0, by simp⟩
  exact hcont.congr fun μ₁ _ ↦ (generalHeightFn_eq_heightFn hNeven hvalid).symm

/-! ## Section 8.3: Divergence of Infinite Bethe Solutions in the XXX Limit -/

private lemma exists_diverging_logBAE_top_general {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ J₂ : ℝ, IsValidBQN N J₂ → 1 ≤ J₂ → J₂ ≤ ((N : ℝ) - 1) / 2 →
      ∃ l₁ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2), ∃ l₂ ∈ Set.Ioo 0 (Real.pi / 2),
        SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) J₂ l₁ l₂ ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
        Real.pi / (4 * ζ) < reducedRapidity ζ l₁ := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  filter_upwards [self_mem_nhdsWithin, sec8_phaseA_gt_of_small_zeta (by omega : 2 ≤ N),
    half_sub_one_lt_generalHeightFn_pi_div_four hN] with ζ (hζ : 0 < ζ) hA hpi4
  intro J₂ hJ₂ hJ₂_lo hJ₂_hi
  obtain ⟨hbounds, hcont⟩ := generalMu2_top_pos_and_continuous_on_Ico (by omega : 2 ≤ N) hζ hA
  have hlim_pi2 := tendsto_generalHeightFn_pi_div_two_left (by omega : 2 ≤ N) hζ
  have h1 : ∀ᶠ b in 𝓝[<] (Real.pi / 2),
      generalHeightFn N ζ (((N : ℝ) - 1) / 2) b < 1 :=
    hlim_pi2 (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have h2 : ∀ᶠ b in 𝓝[<] (Real.pi / 2), b ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) :=
    Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2)
  obtain ⟨b, hb_lt, hb_mem⟩ := (h1.and h2).exists
  have hcont_Icc : ContinuousOn (generalHeightFn N ζ (((N : ℝ) - 1) / 2))
      (Set.Icc (Real.pi / 4) b) :=
    hcont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩
  have hJ₂_in : J₂ ∈ Set.Ioo (generalHeightFn N ζ (((N : ℝ) - 1) / 2) b)
      (generalHeightFn N ζ (((N : ℝ) - 1) / 2) (Real.pi / 4)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨l₁, hl₁_sub, hl₁_eq⟩ := intermediate_value_Ioo' hb_mem.1.le hcont_Icc hJ₂_in
  have hl₁_Ioo : l₁ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) :=
    ⟨hl₁_sub.1, lt_trans hl₁_sub.2 hb_mem.2⟩
  have hl₁_Ico : l₁ ∈ Set.Ico (Real.pi / 4) (Real.pi / 2) := ⟨hl₁_Ioo.1.le, hl₁_Ioo.2⟩
  have hl₁_in : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hl₁_Ioo.1], hl₁_Ioo.2⟩
  set l₂ : ℝ := generalMu2 N ζ (((N : ℝ) - 1) / 2) l₁
  obtain ⟨hl₂_pos, hl₂_lt, hden_pos, _⟩ := hbounds l₁ hl₁_Ico
  have hl₂_in : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hl₂_pos], hl₂_lt⟩
  have hdiff_in : l₁ - l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hl₁_Ioo.1, hl₂_lt], by linarith [hl₁_Ioo.2, hl₂_pos]⟩
  have hcd : Real.cos (l₁ - l₂) ≠ 0 := (cos_pos_Ioo hdiff_in.1 hdiff_in.2).ne'
  have hc1 : Real.cos l₁ ≠ 0 := (cos_pos_Ioo hl₁_in.1 hl₁_in.2).ne'
  have hc2 : Real.cos l₂ ≠ 0 := (cos_pos_Ioo hl₂_in.1 hl₂_in.2).ne'
  have hgauss12 : gaussFloor (l₁ - l₂) = 0 := gaussFloor_eq_zero hdiff_in.1 hdiff_in.2
  have hθ_lo : -Real.pi / 2 < phaseA N ζ l₁ - Real.pi * (((N : ℝ) - 1) / 2) -
      Real.pi * (gaussFloor (l₁ - l₂) : ℝ) := by
    rw [hgauss12, Int.cast_zero, mul_zero, sub_zero]
    have hAle := (strictMonoOn_phaseA hNpos hζ).monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hl₁_in hl₁_Ioo.1.le
    linarith [Real.pi_pos]
  have hθ_hi : phaseA N ζ l₁ - Real.pi * (((N : ℝ) - 1) / 2) -
      Real.pi * (gaussFloor (l₁ - l₂) : ℝ) < Real.pi / 2 := by
    rw [hgauss12, Int.cast_zero, mul_zero, sub_zero, phaseA_def]
    have harc := mul_lt_mul_of_pos_left
      (Real.arctan_lt_pi_div_two (Real.tan l₁ / Real.tanh (ζ / 2))) hNreal
    linarith
  have hbae1 : SatisfiesLogBAE1 N ζ (((N : ℝ) - 1) / 2) l₁ l₂ :=
    (satisfiesLogBAE1_iff_generalMu2 hNpos hζ hl₁_in hl₂_in hcd hden_pos.ne').mpr
      ⟨rfl, hθ_lo, hθ_hi⟩
  have hbae2 : SatisfiesLogBAE2 N ζ J₂ l₁ l₂ := by
    rw [satisfiesLogBAE2_iff]
    rw [generalHeightFn_def] at hl₁_eq
    change (N : ℝ) / Real.pi * Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2)) -
        1 / Real.pi * Real.arctan (Real.tan (l₂ - l₁) / Real.tanh ζ) -
        (gaussFloor (l₂ - l₁) : ℝ) = J₂ at hl₁_eq
    have hmul := congr_arg (fun t ↦ 2 * Real.pi / N * t) hl₁_eq
    field_simp [hNne, Real.pi_ne_zero] at hmul ⊢
    linarith
  have hbae : SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) J₂ l₁ l₂ :=
    (satisfiesLogBAE_iff _ _ _ _ _ _).mpr ⟨hbae1, hbae2⟩
  have hvalid1 : IsValidBQN N (((N : ℝ) - 1) / 2) := (isValidBQN_iff _ _).mpr ⟨0, by simp⟩
  have hmult : SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) :=
    satisfiesMultBAE_of_satisfiesLogBAE hNpos hζ hvalid1 hJ₂ hc1 hc2 hcd hbae
  have hrap : Real.pi / (4 * ζ) < reducedRapidity ζ l₁ := by
    rw [reducedRapidity_def, div_lt_div_iff₀ (by positivity) hζ]
    nlinarith [hl₁_Ioo.1]
  exact ⟨l₁, hl₁_Ioo, l₂, ⟨hl₂_pos, hl₂_lt⟩, hbae, hmult, hrap⟩

private lemma isValidBQN_neg_of_isValidBQN {N : ℕ} {J : ℝ} (hJ : IsValidBQN N J) :
    IsValidBQN N (-J) := by
  rw [isValidBQN_iff] at hJ ⊢
  rcases hJ with ⟨k, rfl⟩
  refine ⟨-k - ((N : ℤ) - 1), ?_⟩
  push_cast
  ring

private lemma exists_diverging_logBAE_bot_general {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ J₂ : ℝ, IsValidBQN N J₂ → -(((N : ℝ) - 1) / 2) ≤ J₂ → J₂ ≤ -1 →
      ∃ l₁ ∈ Set.Ioo (-Real.pi / 2) (-Real.pi / 4), ∃ l₂ ∈ Set.Ioo (-Real.pi / 2) 0,
        SatisfiesLogBAE N ζ (-(((N : ℝ) - 1) / 2)) J₂ l₁ l₂ ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
        reducedRapidity ζ l₁ < -Real.pi / (4 * ζ) := by
  have hNpos : 0 < N := by omega
  filter_upwards [self_mem_nhdsWithin, exists_diverging_logBAE_top_general hN]
    with ζ (hζ : 0 < ζ) htop
  intro J₂ hJ₂ hJ₂_lo hJ₂_hi
  obtain ⟨l₁, hl₁, l₂, hl₂, hbae, _, hrap⟩ :=
    htop (-J₂) (isValidBQN_neg_of_isValidBQN hJ₂) (by linarith) (by linarith)
  have hdiff_in : l₁ - l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hl₁.1, hl₂.2], by linarith [hl₁.2, hl₂.1]⟩
  have hdiff_ne : ∀ k : ℤ, (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ) := by
    intro k hk
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h0 : 0 < (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) :=
      div_pos (by linarith [hdiff_in.1]) h2pi
    have h1 : (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) < 1 := by
      rw [div_lt_one h2pi]
      linarith [hdiff_in.2]
    rw [hk] at h0 h1
    have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
    have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hbae_neg : SatisfiesLogBAE N ζ (-(((N : ℝ) - 1) / 2)) J₂ (-l₁) (-l₂) := by
    simpa only [neg_neg] using satisfiesLogBAE_neg hdiff_ne hbae
  have hvalid1 : IsValidBQN N (-(((N : ℝ) - 1) / 2)) :=
    isValidBQN_neg_of_isValidBQN ((isValidBQN_iff _ _).mpr ⟨0, by simp⟩)
  have hc1 : Real.cos (-l₁) ≠ 0 := by
    rw [Real.cos_neg]
    exact (cos_pos_Ioo (by linarith [Real.pi_pos, hl₁.1]) hl₁.2).ne'
  have hc2 : Real.cos (-l₂) ≠ 0 := by
    rw [Real.cos_neg]
    exact (cos_pos_Ioo (by linarith [Real.pi_pos, hl₂.1]) hl₂.2).ne'
  have hcd : Real.cos (-l₁ - -l₂) ≠ 0 := by
    rw [show -l₁ - -l₂ = -(l₁ - l₂) by ring, Real.cos_neg]
    exact (cos_pos_Ioo hdiff_in.1 hdiff_in.2).ne'
  have hmult_neg : SatisfiesMultBAE N ζ ((-l₁ : ℝ) : ℂ) ((-l₂ : ℝ) : ℂ) :=
    satisfiesMultBAE_of_satisfiesLogBAE hNpos hζ hvalid1 hJ₂ hc1 hc2 hcd hbae_neg
  have hrap_neg : reducedRapidity ζ (-l₁) < -Real.pi / (4 * ζ) := by
    rw [reducedRapidity_def] at hrap ⊢
    linarith [show -l₁ / ζ = -(l₁ / ζ) by ring,
      show -Real.pi / (4 * ζ) = -(Real.pi / (4 * ζ)) by ring]
  exact ⟨-l₁, ⟨by linarith [hl₁.2], by linarith [hl₁.1]⟩, -l₂,
    ⟨by linarith [hl₂.2], by linarith [hl₂.1]⟩, hbae_neg, hmult_neg, hrap_neg⟩

/-- Section 8.3 (even $N \ge 4$, positive $J_2$): for sufficiently small $\zeta > 0$, every
valid half-integer $J_2 = m + 1/2 \in [3/2, (N - 1)/2]$ has a diverging Bethe solution with
$\lambda_1 \in (\pi/4, \pi/2)$, $\lambda_2 \in (0, \pi/2)$, and
$\bar{\lambda}_1 > \pi / (4\zeta)$. -/
theorem exists_diverging_logBAE_top_even {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ m : ℤ, 1 ≤ m → (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 →
      ∃ l₁ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2), ∃ l₂ ∈ Set.Ioo 0 (Real.pi / 2),
        SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) ((m : ℝ) + 1 / 2) l₁ l₂ ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
        Real.pi / (4 * ζ) < reducedRapidity ζ l₁ := by
  filter_upwards [exists_diverging_logBAE_top_general (by omega : 3 ≤ N)] with ζ htop
  intro m hm_lo hm_hi
  have hvalid : IsValidBQN N ((m : ℝ) + 1 / 2) :=
    (isValidBQN_even_iff hNeven _).mpr ⟨m, rfl⟩
  have hm_real : (1 : ℝ) ≤ (m : ℝ) + 1 / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm_lo
    linarith
  exact htop ((m : ℝ) + 1 / 2) hvalid hm_real hm_hi

/-- Section 8.3 (even $N \ge 4$, negative $J_2$): for sufficiently small $\zeta > 0$, every
valid half-integer $J_2 = -(m + 1/2) \in [-(N - 1)/2, -3/2]$ has a diverging Bethe solution with
$\lambda_1 \in (-\pi/2, -\pi/4)$, $\lambda_2 \in (-\pi/2, 0)$, and
$\bar{\lambda}_1 < -\pi / (4\zeta)$. -/
theorem exists_diverging_logBAE_bot_even {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ m : ℤ, -(((N : ℝ) - 1) / 2) ≤ -((m : ℝ) + 1 / 2) → 1 ≤ m →
      ∃ l₁ ∈ Set.Ioo (-Real.pi / 2) (-Real.pi / 4), ∃ l₂ ∈ Set.Ioo (-Real.pi / 2) 0,
        SatisfiesLogBAE N ζ (-(((N : ℝ) - 1) / 2)) (-((m : ℝ) + 1 / 2)) l₁ l₂ ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
        reducedRapidity ζ l₁ < -Real.pi / (4 * ζ) := by
  filter_upwards [exists_diverging_logBAE_bot_general (by omega : 3 ≤ N)] with ζ hbot
  intro m hm_lo hm_hi
  have hvalid : IsValidBQN N (-((m : ℝ) + 1 / 2)) :=
    (isValidBQN_even_iff hNeven _).mpr ⟨-m - 1, by push_cast; ring⟩
  have hm_real : -((m : ℝ) + 1 / 2) ≤ -1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm_hi
    linarith
  exact hbot (-((m : ℝ) + 1 / 2)) hvalid hm_lo hm_real

/-- For any choice function $\lambda_1(\zeta)$ satisfying $\lambda_1(\zeta) \ge \pi/4$ for
small $\zeta > 0$, the reduced rapidity $\bar{\lambda}_1(\zeta) = \lambda_1(\zeta)/\zeta$
diverges to $+\infty$ as $\zeta \to 0^+$. -/
theorem tendsto_reducedRapidity_atTop_of_mem_Ico {lam₁ : ℝ → ℝ}
    (h : ∀ᶠ ζ in 𝓝[>] 0, Real.pi / 4 ≤ lam₁ ζ) :
    Tendsto (fun ζ ↦ reducedRapidity ζ (lam₁ ζ)) (𝓝[>] 0) atTop := by
  have hpi4 : Tendsto (fun ζ : ℝ ↦ (Real.pi / 4) * ζ⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < Real.pi / 4)
  refine tendsto_atTop_mono' _ ?_ hpi4
  filter_upwards [self_mem_nhdsWithin, h] with ζ (hζ : 0 < ζ) hlam
  rw [reducedRapidity_def, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hlam hζ.le

/-- For any choice function $\lambda_1(\zeta)$ satisfying $\lambda_1(\zeta) \le -\pi/4$ for
small $\zeta > 0$, the reduced rapidity $\bar{\lambda}_1(\zeta) = \lambda_1(\zeta)/\zeta$
diverges to $-\infty$ as $\zeta \to 0^+$. -/
theorem tendsto_reducedRapidity_atBot_of_mem_Ioc {lam₁ : ℝ → ℝ}
    (h : ∀ᶠ ζ in 𝓝[>] 0, lam₁ ζ ≤ -Real.pi / 4) :
    Tendsto (fun ζ ↦ reducedRapidity ζ (lam₁ ζ)) (𝓝[>] 0) atBot := by
  have hpi4 : Tendsto (fun ζ : ℝ ↦ -((Real.pi / 4) * ζ⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < Real.pi / 4))
  refine tendsto_atBot_mono' _ ?_ hpi4
  filter_upwards [self_mem_nhdsWithin, h] with ζ (hζ : 0 < ζ) hlam
  rw [reducedRapidity_def, ← div_eq_mul_inv, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith : lam₁ ζ ≤ -(Real.pi / 4)) hζ.le

/-- Boundary diverging behavior at the $((N - 1)/2, 1/2)$ pair for even $N \ge 4$: no interior
`SatisfiesLogBAE` solution exists in $(-\pi/2, \pi/2)^2$, whereas $(\pi/2, 0)$ solves
`SatisfiesMultBAE` for all $\zeta > 0$ with reduced rapidity $\pi/(2\zeta) \to +\infty$. -/
theorem boundary_diverging_even {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    (∀ ζ > 0, ∀ l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        ∀ l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), Real.cos (l₁ - l₂) ≠ 0 →
        ¬ SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) (1 / 2) l₁ l₂) ∧
      (∀ ζ > 0, SatisfiesMultBAE N ζ ((Real.pi / 2 : ℝ) : ℂ) (0 : ℂ)) ∧
      Tendsto (fun ζ ↦ reducedRapidity ζ (Real.pi / 2)) (𝓝[>] 0) atTop := by
  refine ⟨?_, ?_, ?_⟩
  · intro ζ hζ l₁ hl₁ l₂ hl₂ hcd
    exact no_interior_logBAE_boundary_pair hN hNeven hζ (Or.inl ⟨rfl, Or.inl rfl⟩) hl₁ hl₂ hcd
  · intro ζ hζ
    exact boundarySol_satisfiesMultBAE hNeven hζ.ne'
  · exact tendsto_reducedRapidity_atTop_of_mem_Ico
      (Eventually.of_forall fun _ ↦ by linarith [Real.pi_pos])

/-- Section 8.3 (odd $N \ge 3$, positive $J_2$): for sufficiently small $\zeta > 0$, every
integer $1 \le J_2 \le (N - 1)/2$ has a diverging Bethe solution with
$\lambda_1 \in (\pi/4, \pi/2)$, $\lambda_2 \in (0, \pi/2)$, and
$\bar{\lambda}_1 > \pi / (4\zeta)$. -/
theorem exists_diverging_logBAE_top_odd {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ J₂ : ℤ, 1 ≤ J₂ → (J₂ : ℝ) ≤ ((N : ℝ) - 1) / 2 →
      ∃ l₁ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2), ∃ l₂ ∈ Set.Ioo 0 (Real.pi / 2),
        SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) (J₂ : ℝ) l₁ l₂ ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
        Real.pi / (4 * ζ) < reducedRapidity ζ l₁ := by
  filter_upwards [exists_diverging_logBAE_top_general hN] with ζ htop
  intro J₂ hlo hhi
  have hvalid : IsValidBQN N (J₂ : ℝ) := (isValidBQN_odd_iff hNodd _).mpr ⟨J₂, rfl⟩
  exact htop (J₂ : ℝ) hvalid (by exact_mod_cast hlo) hhi

/-- Section 8.3 (odd $N \ge 3$, negative $J_2$): for sufficiently small $\zeta > 0$, every
integer $-(N - 1)/2 \le J_2 \le -1$ has a diverging Bethe solution with
$\lambda_1 \in (-\pi/2, -\pi/4)$, $\lambda_2 \in (-\pi/2, 0)$, and
$\bar{\lambda}_1 < -\pi / (4\zeta)$. -/
theorem exists_diverging_logBAE_bot_odd {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ J₂ : ℤ, -(((N : ℝ) - 1) / 2) ≤ (J₂ : ℝ) → J₂ ≤ -1 →
      ∃ l₁ ∈ Set.Ioo (-Real.pi / 2) (-Real.pi / 4), ∃ l₂ ∈ Set.Ioo (-Real.pi / 2) 0,
        SatisfiesLogBAE N ζ (-(((N : ℝ) - 1) / 2)) (J₂ : ℝ) l₁ l₂ ∧
        SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) ∧
        reducedRapidity ζ l₁ < -Real.pi / (4 * ζ) := by
  filter_upwards [exists_diverging_logBAE_bot_general hN] with ζ hbot
  intro J₂ hlo hhi
  have hvalid : IsValidBQN N (J₂ : ℝ) := (isValidBQN_odd_iff hNodd _).mpr ⟨J₂, rfl⟩
  exact hbot (J₂ : ℝ) hvalid hlo (by exact_mod_cast hhi)

/-! ## Section 9.1: Completeness Counting in the XXX Limit -/

/-- Even-$N$ infinite-solution count: $\frac{N}{2} + \frac{N}{2} = \binom{N}{1}$
(`arxiv_ver1.tex:1577`). -/
lemma even_half_add_half {N : ℕ} (hNeven : Even N) :
    N / 2 + N / 2 = N.choose 1 := by
  rcases hNeven with ⟨r, rfl⟩
  rw [Nat.choose_one_right]
  omega

/-- Section 9.1 completeness arithmetic for even $N \ge 4$ (`arxiv_ver1.tex:1577-1582`):
$\frac{N}{2} + \frac{N}{2} = \binom{N}{1}$ and
$\bigl(\binom{N}{2} - \binom{N}{1}\bigr) + \bigl(\frac{N}{2} + \frac{N}{2}\bigr) = \binom{N}{2}$.
-/
theorem xxxLimit_completeness_count_even {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    N / 2 + N / 2 = N.choose 1 ∧
      (N.choose 2 - N.choose 1) + (N / 2 + N / 2) = N.choose 2 := by
  have hsum : N / 2 + N / 2 = N.choose 1 := even_half_add_half hNeven
  refine ⟨hsum, ?_⟩
  rw [hsum, Nat.choose_one_right, Nat.choose_two_right]
  have hle : N ≤ N * (N - 1) / 2 := by
    have hmul : 2 * N ≤ N * (N - 1) := by
      rcases N with _ | _ | _ | _ | k
      · omega
      · omega
      · omega
      · omega
      · have hk : k + 1 + 1 + 1 + 1 - 1 = k + 3 := by omega
        rw [hk]
        nlinarith
    exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)
  omega

/-- General completeness counting identity for all $N \ge 3$ (`arxiv_ver1.tex:1582`):
$\bigl(\binom{N}{2} - \binom{N}{1}\bigr) + \binom{N}{1} = \binom{N}{2}$. -/
theorem xxxLimit_completeness_count {N : ℕ} (hN : 3 ≤ N) :
    (N.choose 2 - N.choose 1) + N.choose 1 = N.choose 2 := by
  rw [Nat.choose_one_right, Nat.choose_two_right]
  have hle : N ≤ N * (N - 1) / 2 := by
    have hmul : 2 * N ≤ N * (N - 1) := by
      rcases N with _ | _ | _ | k
      · omega
      · omega
      · omega
      · have hk : k + 1 + 1 + 1 - 1 = k + 2 := by omega
        rw [hk]
        nlinarith
    exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)
  omega

/-- Erratum to Section 8.3 footnote (`arxiv_ver1.tex:1548`) and Section 9.2 eq. `(92)`
(`arxiv_ver1.tex:1735`): for every odd $N \ge 3$, the claimed Bethe quantum number pair
$(\pm(N - 1)/2, 0)$ has neither a boundary multiplicative BAE solution at $(\pm\pi/2, 0)$
(since $(-1)^N = -1 \ne 1$) nor an interior real `SatisfiesLogBAE` solution in
$(-\pi/2, \pi/2)^2$ with $\cos(\lambda_1 - \lambda_2) \ne 0$. -/
theorem erratum_odd_top_zero_no_sol {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    (∀ ζ : ℝ, ζ ≠ 0 → ¬ SatisfiesMultBAE N ζ ((Real.pi / 2 : ℝ) : ℂ) (0 : ℂ)) ∧
      (∀ ζ : ℝ, ζ ≠ 0 → ¬ SatisfiesMultBAE N ζ ((-(Real.pi / 2) : ℝ) : ℂ) (0 : ℂ)) ∧
      (∀ ζ : ℝ, 0 < ζ → ∀ l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        ∀ l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), Real.cos (l₁ - l₂) ≠ 0 →
        ¬ SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) 0 l₁ l₂) ∧
      (∀ ζ : ℝ, 0 < ζ → ∀ l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        ∀ l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), Real.cos (l₁ - l₂) ≠ 0 →
        ¬ SatisfiesLogBAE N ζ (-(((N : ℝ) - 1) / 2)) 0 l₁ l₂) := by
  have hsinh_ne : ∀ {r : ℝ}, r ≠ 0 → Real.sinh r ≠ 0 := fun {r} hr ↦ by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hpos : 0 < Real.sinh (-r) := by
        rw [Real.sinh_eq]
        linarith [Real.one_lt_exp_iff.mpr (neg_pos.mpr hlt),
          Real.exp_lt_one_iff.mpr (show -(-r) < 0 by linarith)]
      rw [Real.sinh_neg] at hpos; linarith
    · rw [Real.sinh_eq]
      linarith [Real.one_lt_exp_iff.mpr hgt, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt)]
  have hcos_ne : ∀ r : ℝ, Complex.cos (Complex.I * (r : ℂ)) ≠ 0 := fun r ↦ by
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne'
  have hsin_pi2 : ∀ z : ℂ, Complex.sin (((Real.pi / 2 : ℝ) : ℂ) + z) = Complex.cos z := fun z ↦ by
    rw [add_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sin_add_pi_div_two]
  have hsin_pi2_sub : ∀ z : ℂ, Complex.sin (((Real.pi / 2 : ℝ) : ℂ) - z) = Complex.cos z :=
    fun z ↦ by
      rw [sub_eq_add_neg, add_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.sin_add_pi_div_two, Complex.cos_neg]
  have hsin_Iz_ne : ∀ {ζ : ℝ}, ζ ≠ 0 → Complex.sin (Complex.I * (ζ / 2 : ℂ)) ≠ 0 := by
    intro ζ hζ
    rw [show Complex.I * (ζ / 2 : ℂ) = ((ζ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (hsinh_ne (div_ne_zero hζ two_ne_zero))
  have hmult_pos : ∀ ζ : ℝ, ζ ≠ 0 →
      ¬ SatisfiesMultBAE N ζ ((Real.pi / 2 : ℝ) : ℂ) (0 : ℂ) := by
    intro ζ hζ h
    have h2 := ((satisfiesMultBAE_iff _ _ _ _).mp h).2
    simp only [zero_add, zero_sub] at h2
    have hL : Complex.sin (-(Complex.I * (ζ / 2 : ℂ))) = -Complex.sin (Complex.I * (ζ / 2 : ℂ)) :=
      Complex.sin_neg _
    have hR1 : Complex.sin (-((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (ζ : ℂ)) =
        -Complex.cos (Complex.I * (ζ : ℂ)) := by
      rw [show -((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (ζ : ℂ) =
          -(((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (ζ : ℂ)) by ring, Complex.sin_neg, hsin_pi2_sub]
    have hR2 : Complex.sin (-((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (ζ : ℂ)) =
        -Complex.cos (Complex.I * (ζ : ℂ)) := by
      rw [show -((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (ζ : ℂ) =
          -(((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (ζ : ℂ)) by ring, Complex.sin_neg, hsin_pi2]
    rw [hL, div_neg, div_self (hsin_Iz_ne hζ), hR1, hR2, neg_div_neg_eq, div_self (hcos_ne ζ),
      hNodd.neg_one_pow] at h2
    norm_num at h2
  have hmult_neg : ∀ ζ : ℝ, ζ ≠ 0 →
      ¬ SatisfiesMultBAE N ζ ((-(Real.pi / 2) : ℝ) : ℂ) (0 : ℂ) := by
    intro ζ hζ h
    have h2 := ((satisfiesMultBAE_iff _ _ _ _).mp h).2
    simp only [zero_add, zero_sub, Complex.ofReal_neg, neg_neg] at h2
    have hL : Complex.sin (-(Complex.I * (ζ / 2 : ℂ))) = -Complex.sin (Complex.I * (ζ / 2 : ℂ)) :=
      Complex.sin_neg _
    rw [hL, div_neg, div_self (hsin_Iz_ne hζ), hsin_pi2, hsin_pi2_sub, div_self (hcos_ne ζ),
      hNodd.neg_one_pow] at h2
    norm_num at h2
  have hlog_pos : ∀ ζ : ℝ, 0 < ζ → ∀ l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      ∀ l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), Real.cos (l₁ - l₂) ≠ 0 →
      ¬ SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) 0 l₁ l₂ := by
    intro ζ hζ l₁ hl₁ l₂ hl₂ hcd hbae
    have hNpos : 0 < N := by omega
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hNne : (N : ℝ) ≠ 0 := hNreal.ne'
    have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    have ht := tanh_half_mem_Ioo hζ
    have htz := tanh_mem_Ioo hζ
    set a := Real.arctan (Real.tan l₁ / Real.tanh (ζ / 2))
    set b := Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2))
    set c := Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)
    obtain ⟨hbae1, hbae2⟩ := (satisfiesLogBAE_iff _ _ _ _ _ _).mp hbae
    have h1 : (N : ℝ) * a =
        Real.pi * (((N : ℝ) - 1) / 2) + c + Real.pi * (gaussFloor (l₁ - l₂) : ℝ) := by
      have hb1 := (satisfiesLogBAE1_iff _ _ _ _ _).mp hbae1
      have hm := congr_arg (fun x ↦ (N : ℝ) / 2 * x) hb1
      field_simp [hNne] at hm ⊢; linarith
    have h2 : (N : ℝ) * b = -c + Real.pi * (gaussFloor (l₂ - l₁) : ℝ) := by
      have hb2 := (satisfiesLogBAE2_iff _ _ _ _ _).mp hbae2
      rw [show l₂ - l₁ = -(l₁ - l₂) by ring, Real.tan_neg, neg_div, Real.arctan_neg, mul_zero,
        zero_add] at hb2
      have hm := congr_arg (fun x ↦ (N : ℝ) / 2 * x) hb2
      field_simp [hNne] at hm ⊢
      rw [show l₂ - l₁ = -(l₁ - l₂) by ring]
      linarith
    by_cases hl₁0 : l₁ ≤ 0
    · have ha_le : a ≤ 0 := by
        dsimp [a]
        have htan : Real.tan l₁ ≤ 0 := by
          rcases eq_or_lt_of_le hl₁0 with rfl | hlt
          · simp
          · have hp := tan_pos_Ioo (neg_pos.mpr hlt) (by linarith [hl₁.1])
            rw [Real.tan_neg] at hp; linarith
        simpa [Real.arctan_zero] using
          Real.arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg htan ht.1.le)
      have hNa_le : (N : ℝ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNreal.le ha_le
      by_cases hd : l₁ - l₂ < -Real.pi / 2
      · have hgf : gaussFloor (l₁ - l₂) = -1 :=
          gaussFloor_eq_neg_one (by linarith [hl₁.1, hl₂.2, Real.pi_pos]) hd
        have htan_pos : 0 < Real.tan (l₁ - l₂) := by
          rw [← Real.tan_add_pi]
          exact tan_pos_Ioo (by linarith [hl₁.1, hl₂.2]) (by linarith)
        have hc_pos : 0 < c := Real.arctan_pos.mpr (div_pos htan_pos htz.1)
        rw [hgf, Int.cast_neg, Int.cast_one, mul_neg_one] at h1
        nlinarith [Real.pi_pos]
      · push Not at hd
        have hd_gt : -Real.pi / 2 < l₁ - l₂ := lt_of_le_of_ne hd fun heq ↦
          hcd (by rw [← heq, neg_div, Real.cos_neg, Real.cos_pi_div_two])
        have hgf_nonneg : (0 : ℤ) ≤ gaussFloor (l₁ - l₂) := by
          rw [gaussFloor_def, Int.floor_nonneg]
          exact div_nonneg (by linarith) (by positivity)
        have hgf_real : (0 : ℝ) ≤ (gaussFloor (l₁ - l₂) : ℝ) := by exact_mod_cast hgf_nonneg
        have hc_lo : -Real.pi / 2 < c := by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _
        nlinarith [Real.pi_pos]
    · push Not at hl₁0
      have hdiff_in := appA_diff_mem_Ioo hNpos ⟨hl₁0, hl₁.2⟩ hl₂ hbae1
      have hgf1 : gaussFloor (l₁ - l₂) = 0 := gaussFloor_eq_zero hdiff_in.1 hdiff_in.2
      have hgf2 : gaussFloor (l₂ - l₁) = 0 :=
        gaussFloor_eq_zero (by linarith [hdiff_in.2]) (by linarith [hdiff_in.1])
      rw [hgf1, Int.cast_zero, mul_zero, add_zero] at h1
      rw [hgf2, Int.cast_zero, mul_zero, add_zero] at h2
      by_cases hl₂0 : 0 ≤ l₂
      · have hb_nonneg : 0 ≤ b := by
          dsimp [b]
          rcases eq_or_lt_of_le hl₂0 with rfl | hlt
          · simp
          · exact (Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hlt hl₂.2) ht.1)).le
        have hc_le : c ≤ 0 := by nlinarith
        have htan_le : Real.tan (l₁ - l₂) ≤ 0 := by
          by_contra hpos; push Not at hpos
          linarith [Real.arctan_pos.mpr (div_pos hpos htz.1)]
        have hl1_le_l2 : l₁ ≤ l₂ := by
          by_contra hlt; push Not at hlt
          linarith [tan_pos_Ioo (sub_pos.mpr hlt) hdiff_in.2]
        have hl2_pos : 0 < l₂ := lt_of_lt_of_le hl₁0 hl1_le_l2
        have htan_lt : Real.tan (l₂ - l₁) < Real.tan l₂ :=
          Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hl1_le_l2], by linarith [hdiff_in.1]⟩
            ⟨by linarith [Real.pi_pos, hl2_pos], hl₂.2⟩ (by linarith)
        have htan_nonneg : 0 ≤ Real.tan (l₂ - l₁) := by
          rcases eq_or_lt_of_le hl1_le_l2 with rfl | hlt
          · simp
          · exact (tan_pos_Ioo (sub_pos.mpr hlt) (by linarith [hdiff_in.1])).le
        have htz_gt : Real.tanh (ζ / 2) < Real.tanh ζ := by
          rw [tanh_eq_two_tanh_half ζ, lt_div_iff₀ (by positivity)]
          nlinarith [ht.1, ht.2]
        have hdiv_lt : Real.tan (l₂ - l₁) / Real.tanh ζ < Real.tan l₂ / Real.tanh (ζ / 2) := by
          calc Real.tan (l₂ - l₁) / Real.tanh ζ
              ≤ Real.tan (l₂ - l₁) / Real.tanh (ζ / 2) :=
                div_le_div_of_nonneg_left htan_nonneg ht.1 htz_gt.le
            _ < Real.tan l₂ / Real.tanh (ζ / 2) :=
                div_lt_div_of_pos_right htan_lt ht.1
        have hNb_lt : (N : ℝ) * b < b := by
          have hnegc : -c = Real.arctan (Real.tan (l₂ - l₁) / Real.tanh ζ) := by
            dsimp [c]; rw [← Real.arctan_neg, ← neg_div, ← Real.tan_neg]; congr 2; ring
          rw [h2, hnegc]
          exact Real.arctan_strictMono hdiv_lt
        have hb_pos : 0 < b := Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hl2_pos hl₂.2) ht.1)
        nlinarith
      · push Not at hl₂0
        have ha_pos : 0 < a := Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hl₁0 hl₁.2) ht.1)
        have ha_lt : a < Real.pi / 2 := Real.arctan_lt_pi_div_two _
        have hb_neg : b < 0 := by
          dsimp [b]
          have htp := tan_pos_Ioo (neg_pos.mpr hl₂0) (by linarith [hl₂.1])
          rw [Real.tan_neg] at htp
          simpa [Real.arctan_zero] using
            Real.arctan_strictMono (div_neg_of_neg_of_pos (by linarith) ht.1)
        set β := Real.pi / 2 - a
        have hβ_pos : 0 < β := sub_pos.mpr ha_lt
        have hNβ_eq : (N : ℝ) * β = Real.pi / 2 + (N : ℝ) * b := by
          dsimp [β]; linarith
        have hNβ_lt : (N : ℝ) * β < Real.pi / 2 := by nlinarith
        have hgt := tan_nat_mul_div_tan_gt (by omega : 2 ≤ N) hβ_pos hNβ_lt
        have htanβ : Real.tan β = Real.tanh (ζ / 2) / Real.tan l₁ := by
          rw [show β = Real.pi / 2 - a from rfl, Real.tan_pi_div_two_sub,
            show Real.tan a = Real.tan l₁ / Real.tanh (ζ / 2) from Real.tan_arctan _, inv_div]
        have htanNβ : Real.tan ((N : ℝ) * β) = Real.tanh ζ / Real.tan (l₁ - l₂) := by
          rw [show (N : ℝ) * β = Real.pi / 2 - c by linarith, Real.tan_pi_div_two_sub,
            show Real.tan c = Real.tan (l₁ - l₂) / Real.tanh ζ from Real.tan_arctan _, inv_div]
        have htan1_pos : 0 < Real.tan l₁ := tan_pos_Ioo hl₁0 hl₁.2
        have htan12_pos : 0 < Real.tan (l₁ - l₂) := tan_pos_Ioo (by linarith) hdiff_in.2
        have htan_lt : Real.tan l₁ < Real.tan (l₁ - l₂) :=
          Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hl₁0], hl₁.2⟩
            ⟨by linarith [Real.pi_pos, hl₁0, hl₂0], hdiff_in.2⟩ (by linarith)
        have hratio_eq : Real.tan ((N : ℝ) * β) / Real.tan β =
            (Real.tanh ζ / Real.tanh (ζ / 2)) * (Real.tan l₁ / Real.tan (l₁ - l₂)) := by
          rw [htanNβ, htanβ]; field_simp [ht.1.ne', htan1_pos.ne', htan12_pos.ne']
        have ht_rat : Real.tanh ζ / Real.tanh (ζ / 2) < 2 := by
          rw [tanh_eq_two_tanh_half ζ, div_div,
            div_lt_iff₀ (mul_pos (by positivity : 0 < 1 + Real.tanh (ζ / 2) ^ 2) ht.1)]
          nlinarith [ht.1, sq_pos_of_pos ht.1]
        have htan_rat : Real.tan l₁ / Real.tan (l₁ - l₂) < 1 :=
          (div_lt_one htan12_pos).mpr htan_lt
        have hprod_lt : Real.tan ((N : ℝ) * β) / Real.tan β < 2 := by
          rw [hratio_eq]
          nlinarith [div_pos htz.1 ht.1, div_pos htan1_pos htan12_pos]
        linarith
  refine ⟨hmult_pos, hmult_neg, hlog_pos, ?_⟩
  intro ζ hζ l₁ hl₁ l₂ hl₂ hcd hbae
  have hdiff_ne : ∀ k : ℤ, (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ) := by
    intro k hk
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hkeq := (div_eq_iff h2pi.ne').mp hk
    have hk1 : (-1 : ℤ) < 2 * k := by
      exact_mod_cast (by nlinarith [hl₁.1, hl₂.2, Real.pi_pos, hkeq] : (-1 : ℝ) < 2 * (k : ℝ))
    have hk2 : 2 * k < (3 : ℤ) := by
      exact_mod_cast (by nlinarith [hl₁.2, hl₂.1, Real.pi_pos, hkeq] : 2 * (k : ℝ) < 3)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hkeq
      exact hcd (by rw [show l₁ - l₂ = -Real.pi / 2 by linarith, neg_div,
        Real.cos_neg, Real.cos_pi_div_two])
    · simp only [Int.cast_one, one_mul] at hkeq
      exact hcd (by rw [show l₁ - l₂ = Real.pi / 2 by linarith, Real.cos_pi_div_two])
  have hneg := satisfiesLogBAE_neg hdiff_ne hbae
  rw [neg_neg, neg_zero] at hneg
  exact hlog_pos ζ hζ (-l₁) ⟨by linarith [hl₁.2], by linarith [hl₁.1]⟩
    (-l₂) ⟨by linarith [hl₂.2], by linarith [hl₂.1]⟩
    (by rwa [show -l₁ - -l₂ = -(l₁ - l₂) by ring, Real.cos_neg]) hneg

/-- Section 9.1 / 9.2 repaired odd-$N$ infinite-solution count: $(N - 1)/2$ positive real
diverging roots ($1 \le J_2 \le (N - 1)/2$, `exists_diverging_logBAE_top_odd`), $(N - 1)/2$
negative real diverging roots ($-(N - 1)/2 \le J_2 \le -1$, `exists_diverging_logBAE_bot_odd`),
plus $1$ boundary complex diverging root $(\pi/2 + i y, \pi/2 - i y)$ (`exists_boundaryComplexSol`)
totaling $N = \binom{N}{1}$, replacing the invalid $(\pm(N - 1)/2, 0)$ entry refuted by
`erratum_odd_top_zero_no_sol`. -/
theorem odd_infinite_bqn_count {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    (N - 1) / 2 + (N - 1) / 2 + 1 = N := by
  rcases hNodd with ⟨r, rfl⟩
  omega

/-- Erratum to the footnote at `arxiv_ver1.tex:1548`: the printed formula
$(\frac{N-1}{2} + 1) + (\frac{N-1}{2} - 1) - 1$ evaluates to $N - 2 \ne N$ for every odd $N \ge 3$
(e.g. $1 \ne 3$ at $N = 3$). -/
theorem erratum_odd_inf_footnote_arith {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    ((N - 1) / 2 + 1) + ((N - 1) / 2 - 1) - 1 = N - 2 ∧
      ((N - 1) / 2 + 1) + ((N - 1) / 2 - 1) - 1 ≠ N := by
  rcases hNodd with ⟨r, rfl⟩
  have hr : 1 ≤ r := by omega
  omega

end Papers.arxiv_2409_05362
