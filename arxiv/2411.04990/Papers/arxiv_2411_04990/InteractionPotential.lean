module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v2),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Interaction Potential Estimates and Inner Product Lemma

Analytic properties of the 2D causal-attention interaction potential
$h(x) = e^{\beta(\cos x - 1)} \sin x$ (`interactionH`) and its derivative $g(x) = h'(x)$
(`interactionG`), quantitative comparisons between Rényi separation scales and cluster radii, and
the elementary unit-sphere inner-product lemma of Karagodin, Polyanskiy, and Rigollet
(`arXiv:2411.04990v2`).

## Main declarations

- `Papers.«arxiv-2411.04990».interactionH_periodic`,
  `Papers.«arxiv-2411.04990».interactionG_periodic`,
  `Papers.«arxiv-2411.04990».interactionH_neg`,
  `Papers.«arxiv-2411.04990».interactionG_neg`,
  `Papers.«arxiv-2411.04990».interactionH_nonneg_of_mem_Icc`: periodicity, parity, and
  nonnegativity on $[0, \pi]$.
- `Papers.«arxiv-2411.04990».tauStar`, `Papers.«arxiv-2411.04990».cos_tauStar`,
  `Papers.«arxiv-2411.04990».tauStar_mem_Ioo`,
  `Papers.«arxiv-2411.04990».strictMonoOn_interactionH_Icc_tauStar`,
  `Papers.«arxiv-2411.04990».strictAntiOn_interactionH_Icc_tauStar_pi`: unique interior maximizer
  $\tau_\beta^* \in (0, \pi / 2)$, monotonicity on $[0, \tau_\beta^*]$ and $[\tau_\beta^*, \pi]$,
  and $(\beta + 1/2)^{-1/2} < \tau_\beta^* < \beta^{-1/2}$ for $\beta \ge 1$.
- `Papers.«arxiv-2411.04990».interactionH_lt_of_pos`,
  `Papers.«arxiv-2411.04990».lemma_interaction_lower_of_mem_Ioc`,
  `Papers.«arxiv-2411.04990».interactionG_gt_of_lt`,
  `Papers.«arxiv-2411.04990».interactionG_gt_neg_of_mem_Ioc_pi_div_two`,
  `Papers.«arxiv-2411.04990».interactionG_gt_neg_of_one_le`: exponential-polynomial bounds on
  $h$ and $g$, plus compiling counterexamples for the unrestricted source statements.
- `Papers.«arxiv-2411.04990».lem_interaction`,
  `Papers.«arxiv-2411.04990».lem_interaction_eq_bound`: sufficient scale conditions for the
  frozen-center clustering inequalities, with compiling counterexamples for omitted hypotheses.
- `Papers.«arxiv-2411.04990».inner_mul_inner_le_of_abs_inner_le`,
  `Papers.«arxiv-2411.04990».inner_mul_inner_eq_iff`: Cauchy–Schwarz inner-product inequality and
  exact equality characterization.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v2`):
- Appendix A.2, Lemma 4 (lines 888–975): interaction potential properties.
- Appendix A.2, Lemma 5 (lines 1018–1070) and Section 5.2,
  Remark 2 (lines 781–794): explicit parameter regime bounds.
- Appendix B.2, Lemma 6 (lines 1206–1225): spherical inner-product inequality.

## Formalization notes

- In Lemma 4 item 4 (line 903), the lower bound
  $e^{-\beta x^2/2}(x - x^3/6) < h(x)$ is stated for all $x > 0$, but fails past $\pi$ (e.g.
  $\beta = 1, x = 3\pi/2$ in `lemma_interaction_item4_counterexample`). The repaired statement
  `lemma_interaction_lower_of_mem_Ioc` restricts to $x \in (0, \pi]$.
- In Lemma 4 item 5 (line 911), the lower bound
  $-e^{-\beta x^2/2 + \beta x^4/24}\beta x^2 < g(x)$ is stated for all $x > 0$, but fails for
  small $\beta$ past $\pi/2$ (e.g. $\beta = 1/100, x = \pi$ in
  `lemma_interaction_item5_counterexample`). The repaired statements restrict either to
  $x \in (0, \pi/2]$ (`interactionG_gt_neg_of_mem_Ioc_pi_div_two`) or to $\beta \ge 1$
  (`interactionG_gt_neg_of_one_le`).
- In Lemma 5 (lines 1018–1029), the hypotheses $0 < \varepsilon$ and
  $\varepsilon \le 1/10$ are omitted from the statement even though used in the proof (and the
  derivative $f'(r)$ on line 1067 has a sign error on the leading term, though $f(r) < 0$ remains
  true). Counterexamples `lem_interaction_counterexample_neg_eps` and
  `lem_interaction_counterexample_large_eps` exhibit the omitted assumptions; `lem_interaction`
  and `lem_interaction_eq_bound` formalize the repaired statement.
-/

public section

namespace Papers.arxiv_2411_04990

open Real Set
open scoped InnerProductSpace

/-! ### Elementary Trigonometric Taylor Helpers -/

section TrigHelpers

private lemma cos_lt_taylor4_of_pos {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv (t : ℝ) : deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
  have h0 : f 0 < f x := hmono (by simp) hx.le hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  linarith [show f x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x from rfl]

private lemma cos_lt_taylor4 {x : ℝ} (hx : x ≠ 0) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases hx.lt_or_gt with hxlt | hxgt
  · have h := cos_lt_taylor4_of_pos (neg_pos.mpr hxlt)
    rwa [Real.cos_neg, show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring] at h
  · exact cos_lt_taylor4_of_pos hxgt

private lemma exp_neg_half_le_two_thirds : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
  calc
    (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    _ = 2 / 3 := by norm_num

end TrigHelpers

/-! ### Periodicity, Parity, and Sign of the Interaction Potential -/

section PeriodicityAndSign

/-- The interaction potential vanishes at `0`. -/
theorem interactionH_zero (β : ℝ) : interactionH β 0 = 0 := by
  simp [interactionH_apply]

/-- The interaction potential vanishes at `π`. -/
theorem interactionH_pi (β : ℝ) : interactionH β Real.pi = 0 := by
  simp [interactionH_apply]

/-- The derivative `interactionG β` evaluates to `1` at `0`. -/
theorem interactionG_zero (β : ℝ) : interactionG β 0 = 1 := by
  simp [interactionG_eq]

/-- `interactionH β` is `2π`-periodic. -/
theorem interactionH_periodic (β : ℝ) : Function.Periodic (interactionH β) (2 * Real.pi) := by
  intro x
  simp [interactionH_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `interactionG β` is `2π`-periodic. -/
theorem interactionG_periodic (β : ℝ) : Function.Periodic (interactionG β) (2 * Real.pi) := by
  intro x
  simp [interactionG_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `interactionH β` is odd. -/
theorem interactionH_neg (β x : ℝ) : interactionH β (-x) = -interactionH β x := by
  simp [interactionH_apply, Real.cos_neg, Real.sin_neg]

/-- `interactionG β` is even. -/
theorem interactionG_neg (β x : ℝ) : interactionG β (-x) = interactionG β x := by
  simp [interactionG_eq, Real.cos_neg, Real.sin_neg]

/-- `interactionH β` is nonnegative on `[0, π]`. -/
theorem interactionH_nonneg_of_mem_Icc (β x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    0 ≤ interactionH β x := by
  rw [interactionH_apply]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hx)

/-- `interactionH β` is strictly positive on `(0, π)`. -/
theorem interactionH_pos_of_mem_Ioo (β x : ℝ) (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < interactionH β x := by
  rw [interactionH_apply]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hx)

end PeriodicityAndSign

/-! ### Unique Maximizer `tauStar` and Monotonicity of `h` -/

section MaximizerAndMonotonicity

/-- Unique maximizer $\tau_\beta^* = \arccos\left(\frac{2\beta}{1 + \sqrt{4\beta^2 + 1}}\right)$
(equivalently $\arccos\left(\frac{-1 + \sqrt{4\beta^2 + 1}}{2\beta}\right)$ for $\beta \ne 0$) of
the interaction potential $h(x)$ on $[0, \pi]$. -/
noncomputable def tauStar (β : ℝ) : ℝ :=
  Real.arccos ((2 * β) / (1 + Real.sqrt (4 * β ^ 2 + 1)))

/-- Definitional unfolding of `tauStar`. -/
theorem tauStar_def (β : ℝ) :
    tauStar β = Real.arccos ((2 * β) / (1 + Real.sqrt (4 * β ^ 2 + 1))) := by
  rfl

private lemma rational_arg_eq_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    (2 * β) / (1 + Real.sqrt (4 * β ^ 2 + 1)) = (-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β) := by
  have hden : 0 < 1 + Real.sqrt (4 * β ^ 2 + 1) := by positivity
  have hsq : Real.sqrt (4 * β ^ 2 + 1) ^ 2 = 4 * β ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [div_eq_div_iff hden.ne' (mul_ne_zero two_ne_zero hβ)]
  nlinarith [hsq]

/-- Equivalence with the paper's un-rationalized formula for `β ≠ 0`. -/
theorem tauStar_eq_arccos_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    tauStar β = Real.arccos ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) := by
  rw [tauStar_def, rational_arg_eq_of_ne_zero hβ]

private lemma tauStar_arg_mem_Ioo (β : ℝ) :
    (2 * β) / (1 + Real.sqrt (4 * β ^ 2 + 1)) ∈ Set.Ioo (-1) 1 := by
  have hden : 0 < 1 + Real.sqrt (4 * β ^ 2 + 1) := by positivity
  have hsqrt_gt : |2 * β| < Real.sqrt (4 * β ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hlo : -1 * (1 + Real.sqrt (4 * β ^ 2 + 1)) < 2 * β := by linarith [neg_abs_le (2 * β)]
  have hhi : 2 * β < 1 + Real.sqrt (4 * β ^ 2 + 1) := by linarith [le_abs_self (2 * β)]
  exact ⟨(lt_div_iff₀ hden).mpr hlo, (div_lt_one hden).mpr hhi⟩

/-- Rationalized cosine formula $\cos \tau_\beta^* = \frac{2\beta}{1 + \sqrt{4\beta^2 + 1}}$. -/
theorem cos_tauStar_rational (β : ℝ) :
    Real.cos (tauStar β) = (2 * β) / (1 + Real.sqrt (4 * β ^ 2 + 1)) := by
  have hmem := tauStar_arg_mem_Ioo β
  rw [tauStar_def]
  exact Real.cos_arccos hmem.1.le hmem.2.le

/-- Cosine formula $\cos \tau_\beta^* = \frac{-1 + \sqrt{4\beta^2 + 1}}{2\beta}$ for `β ≠ 0`. -/
theorem cos_tauStar {β : ℝ} (hβ : β ≠ 0) :
    Real.cos (tauStar β) = (-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β) := by
  rw [cos_tauStar_rational, rational_arg_eq_of_ne_zero hβ]

/-- For every `β`, `tauStar β` lies in `(0, π)`. -/
theorem tauStar_mem_Ioo_zero_pi (β : ℝ) : tauStar β ∈ Set.Ioo 0 Real.pi := by
  have hmem := tauStar_arg_mem_Ioo β
  rw [tauStar_def]
  exact ⟨Real.arccos_pos.mpr hmem.2, Real.arccos_lt_pi.mpr hmem.1⟩

/-- For `0 < β`, `tauStar β` lies in `(0, π / 2)`. -/
theorem tauStar_mem_Ioo {β : ℝ} (hβ : 0 < β) : tauStar β ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hden : 0 < 1 + Real.sqrt (4 * β ^ 2 + 1) := by positivity
  have harg_pos : 0 < (2 * β) / (1 + Real.sqrt (4 * β ^ 2 + 1)) := div_pos (by linarith) hden
  have hmem := tauStar_arg_mem_Ioo β
  rw [tauStar_def]
  exact ⟨Real.arccos_pos.mpr hmem.2, Real.arccos_lt_pi_div_two.mpr harg_pos⟩

private lemma quad_cos_pos_of_lt_tauStar {β x : ℝ} (hx : x ∈ Set.Ico 0 (tauStar β)) :
    0 < β * Real.cos x ^ 2 + Real.cos x - β := by
  have htau := tauStar_mem_Ioo_zero_pi β
  have hx_pi : x ∈ Set.Icc 0 Real.pi := ⟨hx.1, hx.2.le.trans htau.2.le⟩
  have htau_pi : tauStar β ∈ Set.Icc 0 Real.pi := ⟨htau.1.le, htau.2.le⟩
  have hcos_lt : Real.cos (tauStar β) < Real.cos x :=
    Real.strictAntiOn_cos hx_pi htau_pi hx.2
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · rw [cos_tauStar hβ.ne] at hcos_lt
    have hlin : 2 * β * Real.cos x + 1 < Real.sqrt (4 * β ^ 2 + 1) := by
      have hmul := mul_lt_mul_of_neg_left hcos_lt (show 2 * β < 0 by linarith)
      have hcancel : 2 * β * ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) =
          -1 + Real.sqrt (4 * β ^ 2 + 1) := by
        field_simp [hβ.ne]
      linarith
    have hlow : -Real.sqrt (4 * β ^ 2 + 1) < 2 * β * Real.cos x + 1 := by
      have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
      have h1 : 2 * β + 1 ≤ 2 * β * Real.cos x + 1 := by nlinarith
      have h2 : (2 * β + 1) ^ 2 < 4 * β ^ 2 + 1 := by nlinarith
      have h3 : -(2 * β + 1) < Real.sqrt (4 * β ^ 2 + 1) := by
        rcases le_or_gt (-(2 * β + 1)) 0 with hle | hgt
        · exact hle.trans_lt (Real.sqrt_pos.mpr (by positivity))
        · exact (Real.lt_sqrt_of_sq_lt (by nlinarith))
      linarith
    have hsq : (2 * β * Real.cos x + 1) ^ 2 < 4 * β ^ 2 + 1 := by
      have habs : |2 * β * Real.cos x + 1| < Real.sqrt (4 * β ^ 2 + 1) :=
        abs_lt.mpr ⟨hlow, hlin⟩
      have hsq' := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
      rwa [Real.sq_sqrt (by positivity)] at hsq'
    have hprod : 4 * β * (β * Real.cos x ^ 2 + Real.cos x - β) < 0 := by linarith
    exact pos_of_mul_neg_right hprod (by linarith)
  · rw [cos_tauStar_rational] at hcos_lt
    simp only [mul_zero, zero_mul, zero_div, zero_add, sub_zero] at hcos_lt ⊢
    exact hcos_lt
  · rw [cos_tauStar hβ.ne'] at hcos_lt
    have hlin : Real.sqrt (4 * β ^ 2 + 1) < 2 * β * Real.cos x + 1 := by
      have hmul := mul_lt_mul_of_pos_left hcos_lt (show 0 < 2 * β by linarith)
      have hcancel : 2 * β * ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) =
          -1 + Real.sqrt (4 * β ^ 2 + 1) := by
        field_simp [hβ.ne']
      linarith
    have hpos_sqrt : 0 ≤ Real.sqrt (4 * β ^ 2 + 1) := Real.sqrt_nonneg _
    have hsq : 4 * β ^ 2 + 1 < (2 * β * Real.cos x + 1) ^ 2 := by
      calc
        4 * β ^ 2 + 1 = (Real.sqrt (4 * β ^ 2 + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (2 * β * Real.cos x + 1) ^ 2 := pow_lt_pow_left₀ hlin hpos_sqrt (by norm_num)
    have hprod : 0 < 4 * β * (β * Real.cos x ^ 2 + Real.cos x - β) := by linarith
    exact pos_of_mul_pos_right hprod (by linarith)

private lemma quad_cos_neg_of_tauStar_lt {β x : ℝ} (hx : x ∈ Set.Ioc (tauStar β) Real.pi) :
    β * Real.cos x ^ 2 + Real.cos x - β < 0 := by
  have htau := tauStar_mem_Ioo_zero_pi β
  have hx_pi : x ∈ Set.Icc 0 Real.pi := ⟨htau.1.le.trans hx.1.le, hx.2⟩
  have htau_pi : tauStar β ∈ Set.Icc 0 Real.pi := ⟨htau.1.le, htau.2.le⟩
  have hcos_lt : Real.cos x < Real.cos (tauStar β) :=
    Real.strictAntiOn_cos htau_pi hx_pi hx.1
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · rw [cos_tauStar hβ.ne] at hcos_lt
    have hlin : Real.sqrt (4 * β ^ 2 + 1) < 2 * β * Real.cos x + 1 := by
      have hmul := mul_lt_mul_of_neg_left hcos_lt (show 2 * β < 0 by linarith)
      have hcancel : 2 * β * ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) =
          -1 + Real.sqrt (4 * β ^ 2 + 1) := by
        field_simp [hβ.ne]
      linarith
    have hpos_sqrt : 0 ≤ Real.sqrt (4 * β ^ 2 + 1) := Real.sqrt_nonneg _
    have hsq : 4 * β ^ 2 + 1 < (2 * β * Real.cos x + 1) ^ 2 := by
      calc
        4 * β ^ 2 + 1 = (Real.sqrt (4 * β ^ 2 + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (2 * β * Real.cos x + 1) ^ 2 := pow_lt_pow_left₀ hlin hpos_sqrt (by norm_num)
    have hprod : 0 < 4 * β * (β * Real.cos x ^ 2 + Real.cos x - β) := by linarith
    exact neg_of_mul_pos_right hprod (by linarith)
  · rw [cos_tauStar_rational] at hcos_lt
    simp only [mul_zero, zero_mul, zero_div, zero_add, sub_zero] at hcos_lt ⊢
    exact hcos_lt
  · rw [cos_tauStar hβ.ne'] at hcos_lt
    have hlin : 2 * β * Real.cos x + 1 < Real.sqrt (4 * β ^ 2 + 1) := by
      have hmul := mul_lt_mul_of_pos_left hcos_lt (show 0 < 2 * β by linarith)
      have hcancel : 2 * β * ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) =
          -1 + Real.sqrt (4 * β ^ 2 + 1) := by
        field_simp [hβ.ne']
      linarith
    have hlow : -Real.sqrt (4 * β ^ 2 + 1) < 2 * β * Real.cos x + 1 := by
      have hcos_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
      have h1 : 1 - 2 * β ≤ 2 * β * Real.cos x + 1 := by nlinarith
      have h2 : 2 * β - 1 < Real.sqrt (4 * β ^ 2 + 1) := by
        rcases le_or_gt (2 * β - 1) 0 with hle | hgt
        · exact hle.trans_lt (Real.sqrt_pos.mpr (by positivity))
        · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
      linarith
    have hsq : (2 * β * Real.cos x + 1) ^ 2 < 4 * β ^ 2 + 1 := by
      have habs : |2 * β * Real.cos x + 1| < Real.sqrt (4 * β ^ 2 + 1) :=
        abs_lt.mpr ⟨hlow, hlin⟩
      have hsq' := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
      rwa [Real.sq_sqrt (by positivity)] at hsq'
    have hprod : 4 * β * (β * Real.cos x ^ 2 + Real.cos x - β) < 0 := by linarith
    exact neg_of_mul_neg_right hprod (by linarith)

/-- `interactionG β` is strictly positive on `[0, tauStar β)`. -/
theorem interactionG_pos_of_Ico_tauStar {β x : ℝ} (hx : x ∈ Set.Ico 0 (tauStar β)) :
    0 < interactionG β x := by
  rw [interactionG_eq_cos]
  exact mul_pos (Real.exp_pos _) (quad_cos_pos_of_lt_tauStar hx)

/-- `interactionG β` is strictly positive on `(0, tauStar β)`. -/
theorem interactionG_pos_of_Ioo_tauStar {β x : ℝ} (hx : x ∈ Set.Ioo 0 (tauStar β)) :
    0 < interactionG β x :=
  interactionG_pos_of_Ico_tauStar ⟨hx.1.le, hx.2⟩

/-- `interactionG β` is strictly negative on `(tauStar β, π]`. -/
theorem interactionG_neg_of_Ioc_tauStar_pi {β x : ℝ} (hx : x ∈ Set.Ioc (tauStar β) Real.pi) :
    interactionG β x < 0 := by
  rw [interactionG_eq_cos]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (quad_cos_neg_of_tauStar_lt hx)

/-- `interactionG β` is strictly negative on `(tauStar β, π)`. -/
theorem interactionG_neg_of_Ioo_tauStar_pi {β x : ℝ} (hx : x ∈ Set.Ioo (tauStar β) Real.pi) :
    interactionG β x < 0 :=
  interactionG_neg_of_Ioc_tauStar_pi ⟨hx.1, hx.2.le⟩

/-- `interactionH β` is strictly increasing on `[0, tauStar β]`. -/
theorem strictMonoOn_interactionH_Icc_tauStar (β : ℝ) :
    StrictMonoOn (interactionH β) (Set.Icc 0 (tauStar β)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (tauStar β)) ?_ ?_
  · refine Continuous.continuousOn ?_
    have hcont : Continuous (fun x ↦ Real.exp (β * (Real.cos x - 1)) * Real.sin x) := by fun_prop
    simpa only [funext (interactionH_apply β)] using hcont
  · intro x hx
    rw [interior_Icc] at hx
    rw [← interactionG_def]
    exact interactionG_pos_of_Ioo_tauStar hx

/-- `interactionH β` is strictly decreasing on `[tauStar β, π]`. -/
theorem strictAntiOn_interactionH_Icc_tauStar_pi (β : ℝ) :
    StrictAntiOn (interactionH β) (Set.Icc (tauStar β) Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (tauStar β) Real.pi) ?_ ?_
  · refine Continuous.continuousOn ?_
    have hcont : Continuous (fun x ↦ Real.exp (β * (Real.cos x - 1)) * Real.sin x) := by fun_prop
    simpa only [funext (interactionH_apply β)] using hcont
  · intro x hx
    rw [interior_Icc] at hx
    rw [← interactionG_def]
    exact interactionG_neg_of_Ioo_tauStar_pi hx

/-- For `0 < β`, `(Real.sqrt (β + 1 / 2))⁻¹ < tauStar β`. -/
theorem inv_sqrt_add_half_lt_tauStar_of_pos {β : ℝ} (hβ : 0 < β) :
    (Real.sqrt (β + 1 / 2))⁻¹ < tauStar β := by
  set x : ℝ := (Real.sqrt (β + 1 / 2))⁻¹
  have hsqrt_pos : 0 < Real.sqrt (β + 1 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hx_pos : 0 < x := inv_pos.mpr hsqrt_pos
  have hx_sq : x ^ 2 = (β + 1 / 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hx_lt_pi_div_two : x < Real.pi / 2 := by
    have hsq_lt : x ^ 2 < 2 := by
      rw [hx_sq, inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    have hpi : 2 < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
    exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg Real.pi_pos.le (by norm_num)) (hsq_lt.trans hpi)
  have hx_pi : x ∈ Set.Icc 0 Real.pi := ⟨hx_pos.le, by linarith [Real.pi_pos]⟩
  have hcos_gt : 1 - x ^ 2 / 2 < Real.cos x := Real.one_sub_sq_div_two_lt_cos hx_pos.ne'
  have hsin_lt : Real.sin x ^ 2 < x ^ 2 := Real.sin_sq_lt_sq hx_pos.ne'
  have hbx : (β + 1 / 2) * x ^ 2 = 1 := by
    rw [hx_sq, mul_inv_cancel₀ (by linarith)]
  have hg_pos : 0 < interactionG β x := by
    rw [interactionG_eq]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 : β * Real.sin x ^ 2 < β * x ^ 2 := mul_lt_mul_of_pos_left hsin_lt hβ
    linarith
  have hcos_tau_lt : Real.cos (tauStar β) < Real.cos x := by
    have hquad_pos : 0 < β * Real.cos x ^ 2 + Real.cos x - β := by
      have hg_cos := interactionG_eq_cos β x
      rw [hg_cos] at hg_pos
      exact pos_of_mul_pos_right hg_pos (Real.exp_pos _).le
    have h2b_pos : 0 < 2 * β * Real.cos x + 1 := by
      have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt_pi_div_two⟩
      positivity
    have hsq : 4 * β ^ 2 + 1 < (2 * β * Real.cos x + 1) ^ 2 := by
      have hprod : 0 < 4 * β * (β * Real.cos x ^ 2 + Real.cos x - β) :=
        mul_pos (by linarith) hquad_pos
      linarith
    have hsqrt_lt : Real.sqrt (4 * β ^ 2 + 1) < 2 * β * Real.cos x + 1 :=
      (Real.sqrt_lt' h2b_pos).mpr hsq
    rw [cos_tauStar hβ.ne', div_lt_iff₀ (by linarith)]
    linarith
  have htau := tauStar_mem_Ioo_zero_pi β
  have htau_pi : tauStar β ∈ Set.Icc 0 Real.pi := ⟨htau.1.le, htau.2.le⟩
  by_contra hle
  push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn htau_pi hx_pi hle
  linarith

/-- For `1 ≤ β`, `(Real.sqrt (β + 1 / 2))⁻¹ < tauStar β`. -/
theorem inv_sqrt_add_half_lt_tauStar {β : ℝ} (hβ : 1 ≤ β) :
    (Real.sqrt (β + 1 / 2))⁻¹ < tauStar β :=
  inv_sqrt_add_half_lt_tauStar_of_pos (zero_lt_one.trans_le hβ)

/-- For `1 ≤ β`, `(β + 1 / 2) ^ (-1 / 2 : ℝ) < tauStar β`. -/
theorem rpow_neg_half_add_half_lt_tauStar {β : ℝ} (hβ : 1 ≤ β) :
    (β + 1 / 2) ^ (-1 / 2 : ℝ) < tauStar β := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith),
    ← Real.sqrt_eq_rpow]
  exact inv_sqrt_add_half_lt_tauStar hβ

/-- For `1 ≤ β`, `tauStar β < (Real.sqrt β)⁻¹`. -/
theorem tauStar_lt_inv_sqrt {β : ℝ} (hβ : 1 ≤ β) :
    tauStar β < (Real.sqrt β)⁻¹ := by
  set z : ℝ := (Real.sqrt β)⁻¹
  have hz_pos : 0 < z := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hz_le_one : z ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr (Real.one_le_sqrt.mpr hβ)
  have hz_pi : z ∈ Set.Icc 0 Real.pi :=
    ⟨hz_pos.le, hz_le_one.trans (by linarith [Real.pi_gt_three])⟩
  have htau := tauStar_mem_Ioo_zero_pi β
  have htau_pi : tauStar β ∈ Set.Icc 0 Real.pi := ⟨htau.1.le, htau.2.le⟩
  have hz_sq : z ^ 2 = β⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hz_four : z ^ 4 = (β ^ 2)⁻¹ := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (β⁻¹) ^ 2 := by rw [hz_sq]
      _ = (β ^ 2)⁻¹ := by rw [← inv_pow]
  have hcos_z : Real.cos z < 1 - z ^ 2 / 2 + z ^ 4 / 24 := cos_lt_taylor4 hz_pos.ne'
  have hcos_lt : Real.cos z < Real.cos (tauStar β) := by
    rw [cos_tauStar (by linarith)]
    have hpoly : 2 * β * (1 - z ^ 2 / 2 + z ^ 4 / 24) = 2 * β - 1 + (12 * β)⁻¹ := by
      rw [hz_sq, hz_four]
      field_simp [show β ≠ 0 by linarith]
      ring
    have hsq_lt : (2 * β + (12 * β)⁻¹) ^ 2 < 4 * β ^ 2 + 1 := by
      have hsimp : (2 * β + (12 * β)⁻¹) ^ 2 = 4 * β ^ 2 + 1 / 3 + (144 * β ^ 2)⁻¹ := by
        field_simp [show β ≠ 0 by linarith]
        ring
      rw [hsimp]
      have hinv : (144 * β ^ 2)⁻¹ ≤ (144 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by nlinarith)
      linarith
    have hlt_sqrt : 2 * β + (12 * β)⁻¹ < Real.sqrt (4 * β ^ 2 + 1) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    have hmul : 2 * β * Real.cos z < -1 + Real.sqrt (4 * β ^ 2 + 1) := by
      have h1 := mul_lt_mul_of_pos_left hcos_z (show 0 < 2 * β by linarith)
      linarith
    rwa [lt_div_iff₀ (by linarith), mul_comm (Real.cos z) (2 * β)]
  by_contra hle
  push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn hz_pi htau_pi hle
  linarith

/-- For `1 ≤ β`, `tauStar β < β ^ (-1 / 2 : ℝ)`. -/
theorem tauStar_lt_rpow_neg_half {β : ℝ} (hβ : 1 ≤ β) :
    tauStar β < β ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith),
    ← Real.sqrt_eq_rpow]
  exact tauStar_lt_inv_sqrt hβ

end MaximizerAndMonotonicity

/-! ### Exponential-Polynomial Bounds on `h` and `g` and Erratum Witnesses -/

section BoundsAndErrata

/-- Upper bound $h(x) < e^{-\beta x^2/2 + \beta x^4/24} x$ for $\beta \ge 0$ and $x > 0$. -/
theorem interactionH_lt_of_pos {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    interactionH β x < Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * x := by
  rw [interactionH_apply]
  have hcos : Real.cos x - 1 < -x ^ 2 / 2 + x ^ 4 / 24 := by
    linarith [cos_lt_taylor4 hx.ne']
  have hexp_le : Real.exp (β * (Real.cos x - 1)) ≤
      Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsin_lt : Real.sin x < x := Real.sin_lt hx
  have h1 : Real.exp (β * (Real.cos x - 1)) * Real.sin x <
      Real.exp (β * (Real.cos x - 1)) * x :=
    mul_lt_mul_of_pos_left hsin_lt (Real.exp_pos _)
  have h2 : Real.exp (β * (Real.cos x - 1)) * x ≤
      Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * x :=
    mul_le_mul_of_nonneg_right hexp_le hx.le
  exact h1.trans_le h2

/-- Repaired lower bound $e^{-\beta x^2/2}(x - x^3/6) < h(x)$ for $\beta \ge 0$ and
$x \in (0, \pi]$. -/
theorem lemma_interaction_lower_of_mem_Ioc {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Ioc 0 Real.pi) :
    Real.exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) < interactionH β x := by
  rw [interactionH_apply]
  rcases le_or_gt (x - x ^ 3 / 6) 0 with hpoly | hpoly
  · have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩
    have hprod_nonneg : 0 ≤ Real.exp (β * (Real.cos x - 1)) * Real.sin x :=
      mul_nonneg (Real.exp_pos _).le hsin
    rcases hpoly.eq_or_lt with hzero | hneg
    · have hx_lt_pi : x < Real.pi := by
        by_contra hpi
        have hxeq : x = Real.pi := le_antisymm hx.2 (not_lt.mp hpi)
        subst hxeq
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hpi3 : 6 * Real.pi < Real.pi ^ 3 := by nlinarith [Real.pi_gt_three]
        linarith
      have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx.1, hx_lt_pi⟩
      have hpos : 0 < Real.exp (β * (Real.cos x - 1)) * Real.sin x :=
        mul_pos (Real.exp_pos _) hsin_pos
      linarith [show Real.exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) = 0 by rw [hzero, mul_zero]]
    · have hneg' : Real.exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
      exact hneg'.trans_le hprod_nonneg
  · have hsin : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx.1
    have hcos : 1 - x ^ 2 / 2 < Real.cos x := Real.one_sub_sq_div_two_lt_cos hx.1.ne'
    have hexp_le : Real.exp (-β * x ^ 2 / 2) ≤ Real.exp (β * (Real.cos x - 1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h1 : Real.exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) <
        Real.exp (-β * x ^ 2 / 2) * Real.sin x :=
      mul_lt_mul_of_pos_left hsin (Real.exp_pos _)
    have h2 : Real.exp (-β * x ^ 2 / 2) * Real.sin x ≤
        Real.exp (β * (Real.cos x - 1)) * Real.sin x :=
      mul_le_mul_of_nonneg_right hexp_le (Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩)
    exact h1.trans_le h2

/-- Erratum witness showing that at `β = 1` and `x = 3 * π / 2`, the unrestricted lower bound
`exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) < interactionH β x` fails. -/
theorem lemma_interaction_item4_counterexample :
    let β : ℝ := 1
    let x : ℝ := 3 * Real.pi / 2
    0 < β ∧ 0 < x ∧ interactionH β x < Real.exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) := by
  dsimp only
  refine ⟨by norm_num, by positivity, ?_⟩
  rw [interactionH_apply]
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hcos, hsin]
  have hlhs : Real.exp (1 * (0 - 1)) * (-1) < -1 / 3 := by
    have hexp : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
      linarith [Real.exp_neg_one_gt_d9]
    linarith [show (1 : ℝ) * (0 - 1) = -1 by ring]
  have hx_gt : (9 / 2 : ℝ) < 3 * Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hx_lt : 3 * Real.pi / 2 < 5 := by linarith [Real.pi_lt_d2]
  have hexp_lt : Real.exp (-(1 : ℝ) * (3 * Real.pi / 2) ^ 2 / 2) < Real.exp (-10 : ℝ) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hexp10 : Real.exp (-10 : ℝ) < (1 / 1024 : ℝ) := by
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hpow : (1024 : ℝ) < Real.exp 10 := by
      calc
        (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
        _ = Real.exp (10 * 1) := (Real.exp_nat_mul 1 10).symm
        _ = Real.exp 10 := by ring_nf
    rw [show (-10 : ℝ) = -(10 : ℝ) by ring, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hpow)
  have hx_sq_gt : (81 / 4 : ℝ) < (3 * Real.pi / 2) ^ 2 := by nlinarith
  have hx_sq_lt : (3 * Real.pi / 2) ^ 2 < 25 := by nlinarith
  have hpoly_neg : 3 * Real.pi / 2 - (3 * Real.pi / 2) ^ 3 / 6 < 0 := by nlinarith
  have hpoly_gt : -(21 : ℝ) < 3 * Real.pi / 2 - (3 * Real.pi / 2) ^ 3 / 6 := by nlinarith
  have hrhs : -(21 / 1024 : ℝ) <
      Real.exp (-(1 : ℝ) * (3 * Real.pi / 2) ^ 2 / 2) *
        (3 * Real.pi / 2 - (3 * Real.pi / 2) ^ 3 / 6) := by
    have hexp_pos : 0 < Real.exp (-(1 : ℝ) * (3 * Real.pi / 2) ^ 2 / 2) := Real.exp_pos _
    have hbound : Real.exp (-(1 : ℝ) * (3 * Real.pi / 2) ^ 2 / 2) < 1 / 1024 :=
      hexp_lt.trans hexp10
    nlinarith
  linarith

/-- Negation of the unrestricted positive-`x` lower bound on `interactionH`. -/
theorem lemma_interaction_item4_not_forall :
    ¬ ∀ β x : ℝ, 0 < β → 0 < x →
      Real.exp (-β * x ^ 2 / 2) * (x - x ^ 3 / 6) < interactionH β x := by
  intro h
  obtain ⟨hβ, hx, hce⟩ := lemma_interaction_item4_counterexample
  exact lt_asymm hce (h 1 (3 * Real.pi / 2) hβ hx)

/-- First lower bound $e^{-\beta x^2/2}(1 - x^2/2 - \beta x^2) < g(x)$ for $\beta > 0$ and
$0 < x < (\beta + 1/2)^{-1/2}$. -/
theorem interactionG_gt_of_lt {β x : ℝ} (hβ : 0 < β) (hx_pos : 0 < x)
    (hx_lt : x < (β + 1 / 2) ^ (-1 / 2 : ℝ)) :
    Real.exp (-β * x ^ 2 / 2) * (1 - x ^ 2 / 2 - β * x ^ 2) < interactionG β x := by
  rw [interactionG_eq]
  have hx_inv_sqrt : x < (Real.sqrt (β + 1 / 2))⁻¹ := by
    rwa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith),
      ← Real.sqrt_eq_rpow] at hx_lt
  have hsq_lt : x ^ 2 < (β + 1 / 2)⁻¹ := by
    calc
      x ^ 2 < ((Real.sqrt (β + 1 / 2))⁻¹) ^ 2 :=
        pow_lt_pow_left₀ hx_inv_sqrt hx_pos.le (by norm_num)
      _ = (β + 1 / 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hpoly_pos : 0 < 1 - x ^ 2 / 2 - β * x ^ 2 := by
    have hmul : (β + 1 / 2) * x ^ 2 < 1 := by
      rwa [← lt_div_iff₀' (by linarith), one_div]
    linarith
  have hcos : 1 - x ^ 2 / 2 < Real.cos x := Real.one_sub_sq_div_two_lt_cos hx_pos.ne'
  have hsin : Real.sin x ^ 2 < x ^ 2 := Real.sin_sq_lt_sq hx_pos.ne'
  have hfactor : 1 - x ^ 2 / 2 - β * x ^ 2 < Real.cos x - β * Real.sin x ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hsin hβ
    linarith
  have hexp_lt : Real.exp (-β * x ^ 2 / 2) < Real.exp (β * (Real.cos x - 1)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  calc
    Real.exp (-β * x ^ 2 / 2) * (1 - x ^ 2 / 2 - β * x ^ 2)
        < Real.exp (-β * x ^ 2 / 2) * (Real.cos x - β * Real.sin x ^ 2) :=
      mul_lt_mul_of_pos_left hfactor (Real.exp_pos _)
    _ < Real.exp (β * (Real.cos x - 1)) * (Real.cos x - β * Real.sin x ^ 2) :=
      mul_lt_mul_of_pos_right hexp_lt (hpoly_pos.trans hfactor)

/-- Repaired second lower bound on $g(x)$ for $\beta > 0$ and $x \in (0, \pi / 2]$. -/
theorem interactionG_gt_neg_of_mem_Ioc_pi_div_two {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Ioc 0 (Real.pi / 2)) :
    -Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 < interactionG β x := by
  rw [interactionG_eq]
  have hcos_nonneg : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hsin : Real.sin x ^ 2 < x ^ 2 := Real.sin_sq_lt_sq hx.1.ne'
  rcases le_or_gt 0 (Real.cos x - β * Real.sin x ^ 2) with hnonneg | hneg
  · have hrhs_nonneg :
        0 ≤ Real.exp (β * (Real.cos x - 1)) * (Real.cos x - β * Real.sin x ^ 2) :=
      mul_nonneg (Real.exp_pos _).le hnonneg
    have hlhs_neg : -Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 < 0 := by
      have hxsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx.1
      have hpos : 0 < Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 := by positivity
      linarith
    exact hlhs_neg.trans_le hrhs_nonneg
  · have hpos_diff : 0 < β * Real.sin x ^ 2 - Real.cos x := by linarith
    have hdiff_lt : β * Real.sin x ^ 2 - Real.cos x < β * x ^ 2 := by
      have h1 : β * Real.sin x ^ 2 < β * x ^ 2 := mul_lt_mul_of_pos_left hsin hβ
      linarith
    have hcos_lt : Real.cos x - 1 < -x ^ 2 / 2 + x ^ 4 / 24 := by
      linarith [cos_lt_taylor4 hx.1.ne']
    have hexp_lt : Real.exp (β * (Real.cos x - 1)) <
        Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    have hprod : Real.exp (β * (Real.cos x - 1)) * (β * Real.sin x ^ 2 - Real.cos x) <
        Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * (β * x ^ 2) :=
      mul_lt_mul'' hexp_lt hdiff_lt (Real.exp_pos _).le hpos_diff.le
    linarith

/-- Repaired second lower bound on $g(x)$ for $\beta \ge 1$ and all $x > 0$. -/
theorem interactionG_gt_neg_of_one_le {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 < x) :
    -Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 < interactionG β x := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  rcases le_or_gt x (Real.pi / 2) with hx_le | hx_gt
  · exact interactionG_gt_neg_of_mem_Ioc_pi_div_two hβ_pos ⟨hx, hx_le⟩
  · rw [interactionG_eq]
    rcases le_or_gt 0 (Real.cos x - β * Real.sin x ^ 2) with hnonneg | hneg
    · have hrhs_nonneg :
          0 ≤ Real.exp (β * (Real.cos x - 1)) * (Real.cos x - β * Real.sin x ^ 2) :=
        mul_nonneg (Real.exp_pos _).le hnonneg
      have hlhs_neg : -Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 < 0 := by
        have hxsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx
        have hpos : 0 < Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 := by positivity
        linarith
      exact hlhs_neg.trans_le hrhs_nonneg
    · have hpos_diff : 0 < β * Real.sin x ^ 2 - Real.cos x := by linarith
      have hdiff_le : β * Real.sin x ^ 2 - Real.cos x ≤ β + 1 := by
        have hsin_le : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
        have hcos_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
        nlinarith
      have hx_gt32 : (3 / 2 : ℝ) < x := by linarith [Real.pi_gt_three]
      have hx_sq_gt : (9 / 4 : ℝ) < x ^ 2 := by nlinarith
      have hbeta_lt : β + 1 < β * x ^ 2 := by nlinarith
      have hdiff_lt : β * Real.sin x ^ 2 - Real.cos x < β * x ^ 2 := hdiff_le.trans_lt hbeta_lt
      have hcos_lt : Real.cos x - 1 < -x ^ 2 / 2 + x ^ 4 / 24 := by
        linarith [cos_lt_taylor4 hx.ne']
      have hexp_lt : Real.exp (β * (Real.cos x - 1)) <
          Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) := by
        apply Real.exp_lt_exp.mpr
        nlinarith
      have hprod : Real.exp (β * (Real.cos x - 1)) * (β * Real.sin x ^ 2 - Real.cos x) <
          Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * (β * x ^ 2) :=
        mul_lt_mul'' hexp_lt hdiff_lt (Real.exp_pos _).le hpos_diff.le
      linarith

/-- Erratum witness showing that at `β = 1 / 100` and `x = π`, the unrestricted lower bound on
`interactionG` fails. -/
theorem lemma_interaction_item5_counterexample :
    let β : ℝ := 1 / 100
    let x : ℝ := Real.pi
    0 < β ∧ 0 < x ∧
      interactionG β x < -Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 := by
  dsimp only
  refine ⟨by norm_num, Real.pi_pos, ?_⟩
  rw [interactionG_eq, Real.cos_pi, Real.sin_pi]
  have hexp_lb : (49 / 50 : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * (-1 - 1)) := by
    linarith [Real.add_one_le_exp (-1 / 50 : ℝ)]
  have hlhs : Real.exp ((1 / 100 : ℝ) * (-1 - 1)) * (-1 - 1 / 100 * 0 ^ 2) ≤ -(49 / 50 : ℝ) := by
    linarith
  have hpi_sq_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hexp_ub : Real.exp (-(1 / 100 : ℝ) * Real.pi ^ 2 / 2 + (1 / 100 : ℝ) * Real.pi ^ 4 / 24) <
      (2 : ℝ) := by
    have hexp_arg : -(1 / 100 : ℝ) * Real.pi ^ 2 / 2 + (1 / 100 : ℝ) * Real.pi ^ 4 / 24 <
        (1 / 2 : ℝ) := by
      have hsq : Real.pi ^ 4 < 256 := by nlinarith [sq_nonneg Real.pi]
      nlinarith [sq_nonneg Real.pi]
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        calc
          (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp (2 * (1 / 2 : ℝ)) := by
            rw [← Real.exp_nat_mul]
            norm_num
          _ = Real.exp 1 := by ring_nf
          _ < 3 := Real.exp_one_lt_three
          _ < 2 ^ 2 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    exact (Real.exp_lt_exp.mpr hexp_arg).trans hexp_half
  have hrhs : -(8 / 25 : ℝ) <
      -Real.exp (-(1 / 100 : ℝ) * Real.pi ^ 2 / 2 + (1 / 100 : ℝ) * Real.pi ^ 4 / 24) *
        (1 / 100) * Real.pi ^ 2 := by
    have hexp_pos :
        0 < Real.exp (-(1 / 100 : ℝ) * Real.pi ^ 2 / 2 + (1 / 100 : ℝ) * Real.pi ^ 4 / 24) :=
      Real.exp_pos _
    have hpisq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hprod :
        Real.exp (-(1 / 100 : ℝ) * Real.pi ^ 2 / 2 + (1 / 100 : ℝ) * Real.pi ^ 4 / 24) *
          ((1 / 100 : ℝ) * Real.pi ^ 2) < 2 * ((1 / 100 : ℝ) * 16) :=
      mul_lt_mul'' hexp_ub (by linarith) hexp_pos.le (by positivity)
    linarith
  linarith

/-- Negation of the unrestricted positive-`β`, positive-`x` lower bound on `interactionG`. -/
theorem lemma_interaction_item5_not_forall :
    ¬ ∀ β x : ℝ, 0 < β → 0 < x →
      -Real.exp (-β * x ^ 2 / 2 + β * x ^ 4 / 24) * β * x ^ 2 < interactionG β x := by
  intro h
  obtain ⟨hβ, hx, hce⟩ := lemma_interaction_item5_counterexample
  exact lt_asymm hce (h (1 / 100) Real.pi hβ hx)

end BoundsAndErrata

/-! ### Explicit Parameter Bounds for Frozen-Center Clustering -/

section ParameterRegime

private lemma rpow_neg_half_mul_self_pos {β : ℝ} (hβ : 0 < β) :
    0 < β ^ (-1 / 2 : ℝ) ∧ (β ^ (-1 / 2 : ℝ)) ^ 2 = β⁻¹ := by
  have hrpow : β ^ (-1 / 2 : ℝ) = (Real.sqrt β)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ.le, ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_⟩
  · rw [hrpow]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hβ)
  · rw [hrpow, inv_pow, Real.sq_sqrt hβ.le]

private lemma exp_first_ratio_le {r ε β : ℝ} (hr : (9 / 2 : ℝ) ≤ r) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 10) (hβ : r ^ 2 / 2 ≤ β) :
    Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β) + ε ^ 2 / 2) ≤ 1 - ε ^ 2 / (6 * β) := by
  have hβ_ge_ten : (81 / 8 : ℝ) ≤ β := by
    have : (9 / 2 : ℝ) ^ 2 / 2 ≤ r ^ 2 / 2 := by nlinarith
    linarith
  have hβ_pos : 0 < β := by linarith
  have hinv_le : β⁻¹ ≤ 2 / r ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hβ_pos]
    have hmul := mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ 2 / r ^ 2)
    have hsimp : r ^ 2 / 2 * (2 / r ^ 2) = 1 := by field_simp [show r ≠ 0 by linarith]
    linarith
  have hquart : r ^ 4 / (24 * β) ≤ r ^ 2 / 12 := by
    rw [show r ^ 4 / (24 * β) = (r ^ 4 / 24) * β⁻¹ by ring]
    calc
      r ^ 4 / 24 * β⁻¹ ≤ r ^ 4 / 24 * (2 / r ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = r ^ 2 / 12 := by field_simp [show r ≠ 0 by linarith]; ring
  have hr2_ge : (81 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
  have hε2_le : ε ^ 2 ≤ 1 / 100 := by nlinarith
  have harg : -r ^ 2 / 8 + r ^ 4 / (24 * β) + ε ^ 2 / 2 ≤ -1 / 2 := by linarith
  have hexp1 : Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β) + ε ^ 2 / 2) ≤
      Real.exp (-1 / 2 : ℝ) := Real.exp_le_exp.mpr harg
  have h6b : (6 * β)⁻¹ ≤ 1 / 60 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hbound : ε ^ 2 / (6 * β) ≤ (1 / 100 : ℝ) * (1 / 60) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hε2_le h6b (by positivity) (by norm_num)
  have hpoly1 : (2 / 3 : ℝ) ≤ 1 - ε ^ 2 / (6 * β) := by linarith
  exact hexp1.trans exp_neg_half_le_two_thirds |>.trans hpoly1

private lemma exp_second_ratio_le {r ε β : ℝ} (hr : (9 / 2 : ℝ) ≤ r) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 10) (hβ : r ^ 2 / 2 ≤ β) :
    Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2) *
        ((r + 1) ^ 2 / r) ≤ 4 := by
  have hβ_ge_ten : (81 / 8 : ℝ) ≤ β := by
    have : (9 / 2 : ℝ) ^ 2 / 2 ≤ r ^ 2 / 2 := by nlinarith
    linarith
  have hβ_pos : 0 < β := by linarith
  have hinv_le : β⁻¹ ≤ 2 / r ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hβ_pos]
    have hmul := mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ 2 / r ^ 2)
    have hsimp : r ^ 2 / 2 * (2 / r ^ 2) = 1 := by field_simp [show r ≠ 0 by linarith]
    linarith
  have hquart : (r + 1) ^ 4 / (24 * β) ≤ (r + 1) ^ 4 / (12 * r ^ 2) := by
    rw [show (r + 1) ^ 4 / (24 * β) = (r + 1) ^ 4 / 24 * β⁻¹ by ring]
    calc
      (r + 1) ^ 4 / 24 * β⁻¹ ≤ (r + 1) ^ 4 / 24 * (2 / r ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (r + 1) ^ 4 / (12 * r ^ 2) := by field_simp [show r ≠ 0 by linarith]; ring
  have hε2_le : ε ^ 2 / 2 ≤ 1 / 200 := by nlinarith
  have hpoly : 3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (12 * r ^ 2) + 1 / 200 ≤
      -r / 2 := by
    have hpos_r2 : 0 < 24 * r ^ 2 := by positivity
    rw [← sub_nonpos]
    have heq : 3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (12 * r ^ 2) + 1 / 200 -
        (-r / 2) =
        -(r ^ 4 + 4 * r ^ 3 - (3 / 25 : ℝ) * r ^ 2 - 8 * r - 2) / (24 * r ^ 2) := by
      field_simp [show r ≠ 0 by linarith]
      ring
    rw [heq]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpos_r2.le
    have hr2 : (81 / 4 : ℝ) ≤ r ^ 2 := by nlinarith only [hr]
    have hterm1 : (0 : ℝ) ≤ r ^ 2 * (r ^ 2 - 3 / 25) := mul_nonneg (sq_nonneg r) (by linarith)
    have hterm2 : (0 : ℝ) ≤ r * (r ^ 2 - 2) := mul_nonneg (by linarith) (by linarith)
    have hterm2_lb : (81 : ℝ) ≤ r * (r ^ 2 - 2) := by
      have h1 : (9 / 2 : ℝ) * (73 / 4) ≤ r * (r ^ 2 - 2) :=
        mul_le_mul hr (by linarith) (by norm_num) (by linarith)
      linarith
    have hexpand : r ^ 4 + 4 * r ^ 3 - (3 / 25 : ℝ) * r ^ 2 - 8 * r - 2 =
        r ^ 2 * (r ^ 2 - 3 / 25) + 4 * (r * (r ^ 2 - 2)) - 2 := by ring
    linarith
  have harg : 3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2 ≤ -r / 2 :=
    by linarith
  have hexp_inv : Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 +
      (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2) ≤ (1 + r / 2)⁻¹ := by
    have h1 := Real.exp_le_exp.mpr harg
    have h2 : Real.exp (-r / 2) ≤ (1 + r / 2)⁻¹ := by
      rw [show -r / 2 = -(r / 2) by ring, Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (r / 2)])
    exact h1.trans h2
  have hrat_le : (1 + r / 2)⁻¹ * ((r + 1) ^ 2 / r) ≤ 4 := by
    have hden_pos : 0 < (1 + r / 2) * r := by positivity
    calc
      (1 + r / 2)⁻¹ * ((r + 1) ^ 2 / r) = (r + 1) ^ 2 / ((1 + r / 2) * r) := by
        field_simp [show r ≠ 0 by linarith, show 1 + r / 2 ≠ 0 by linarith]
      _ ≤ 4 := by
        rw [div_le_iff₀ hden_pos]
        nlinarith only [hr]
  exact (mul_le_mul_of_nonneg_right hexp_inv (by positivity)).trans hrat_le

private lemma lem_interaction_max_bound {c ε β : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hc : 5.5 + 2 * ε ≤ c) (hβ : (c - 1 - 2 * ε) ^ 2 / 2 ≤ β) :
    (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)) ∧
    -((ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8)) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)) := by
  set r : ℝ := c - 1 - 2 * ε
  have hr_ge : (9 / 2 : ℝ) ≤ r := by dsimp [r]; linarith
  have hc1_eq : c - 1 = r + 2 * ε := by dsimp [r]; ring
  have hc2_eq : c - 2 * ε = r + 1 := by dsimp [r]; ring
  have hβ_ge_ten : (81 / 8 : ℝ) ≤ β := by
    have : (9 / 2 : ℝ) ^ 2 / 2 ≤ r ^ 2 / 2 := by nlinarith only [hr_ge]
    linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_one : 1 ≤ β := by linarith
  obtain ⟨hb_pos, hb_sq⟩ := rpow_neg_half_mul_self_pos hβ_pos
  have hfrac_lt : ε / (c - 1) < ε / r := by
    rw [hc1_eq]
    exact div_lt_div_of_pos_left hε_pos (by linarith) (by linarith)
  have hcomb2 : ε / (c - 1) * r < ε := by
    have := mul_lt_mul_of_pos_right hfrac_lt (show 0 < r by linarith)
    have hrr : ε / r * r = ε := by field_simp [show r ≠ 0 by linarith]
    linarith
  have hr_scale_pos : 0 < r * β ^ (-1 / 2 : ℝ) := mul_pos (by linarith) hb_pos
  have hε_scale_pos : 0 < ε * β ^ (-1 / 2 : ℝ) := mul_pos hε_pos hb_pos
  have hr1_scale_pos : 0 < (r + 1) * β ^ (-1 / 2 : ℝ) := mul_pos (by linarith) hb_pos
  have hε_scale_lt_pi : ε * β ^ (-1 / 2 : ℝ) < Real.pi := by
    have h1 : β ^ (-1 / 2 : ℝ) < 1 := by
      have hsq : (β ^ (-1 / 2 : ℝ)) ^ 2 < 1 ^ 2 := by
        rw [hb_sq, one_pow]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
    have h2 : ε * β ^ (-1 / 2 : ℝ) < 1 / 10 := by nlinarith only [hε_pos, hε_le, h1]
    linarith [Real.pi_gt_three]
  have hε_sq : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε_pos, hε_le]
  have hε_scale_lt_add_half : ε * β ^ (-1 / 2 : ℝ) < (β + 1 / 2) ^ (-1 / 2 : ℝ) := by
    have hsq : (ε * β ^ (-1 / 2 : ℝ)) ^ 2 < ((β + 1 / 2) ^ (-1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, hb_sq, (rpow_neg_half_mul_self_pos (by linarith : 0 < β + 1 / 2)).2]
      have hratio : ε ^ 2 * β⁻¹ * (β + 1 / 2) ≤ (1 / 100 : ℝ) * (1 + 1 / 20) := by
        have hb1 : β⁻¹ * (β + 1 / 2) = 1 + (2 * β)⁻¹ := by
          field_simp [hβ_pos.ne']
        have hb2 : (2 * β)⁻¹ ≤ 1 / 20 := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          linarith
        calc
          ε ^ 2 * β⁻¹ * (β + 1 / 2) = ε ^ 2 * (β⁻¹ * (β + 1 / 2)) := by ring
          _ = ε ^ 2 * (1 + (2 * β)⁻¹) := by rw [hb1]
          _ ≤ (1 / 100 : ℝ) * (1 + 1 / 20) := by gcongr
      have hprod_lt : ε ^ 2 * β⁻¹ * (β + 1 / 2) < 1 := by linarith
      have hdiv : ε ^ 2 * β⁻¹ < 1 / (β + 1 / 2) :=
        (lt_div_iff₀ (by linarith : 0 < β + 1 / 2)).mpr hprod_lt
      simpa only [one_div] using hdiv
    exact lt_of_pow_lt_pow_left₀ 2
      ((rpow_neg_half_mul_self_pos (by linarith : 0 < β + 1 / 2)).1.le) hsq
  have h_upper := interactionH_lt_of_pos hβ_pos.le hr_scale_pos
  have h_lower := lemma_interaction_lower_of_mem_Ioc hβ_pos.le
    ⟨hε_scale_pos, hε_scale_lt_pi.le⟩
  have h_g_upper := interactionG_gt_neg_of_one_le hβ_one hr1_scale_pos
  have h_g_lower := interactionG_gt_of_lt hβ_pos hε_scale_pos hε_scale_lt_add_half
  have hratio := exp_first_ratio_le hr_ge hε_pos hε_le hβ
  have hrat2 := exp_second_ratio_le hr_ge hε_pos hε_le hβ
  have h1 : (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
      interactionH β (r * β ^ (-1 / 2 : ℝ)) < interactionH β (ε * β ^ (-1 / 2 : ℝ)) := by
    have hcoeff_pos : 0 < (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) := by
      have : 0 < c - 1 := by linarith
      positivity
    have hexp_simp : -β * (r * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 + β * (r * β ^ (-1 / 2 : ℝ)) ^ 4 / 24 =
        -r ^ 2 / 2 + r ^ 4 / (24 * β) := by
      have h4 : (r * β ^ (-1 / 2 : ℝ)) ^ 4 = r ^ 4 * (β ^ 2)⁻¹ := by
        calc
          (r * β ^ (-1 / 2 : ℝ)) ^ 4 = r ^ 4 * ((β ^ (-1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = r ^ 4 * (β⁻¹) ^ 2 := by rw [hb_sq]
          _ = r ^ 4 * (β ^ 2)⁻¹ := by rw [← inv_pow]
      have h2 : (r * β ^ (-1 / 2 : ℝ)) ^ 2 = r ^ 2 * β⁻¹ := by rw [mul_pow, hb_sq]
      rw [h2, h4]
      field_simp [hβ_pos.ne']
    have hlow_simp : Real.exp (-β * (ε * β ^ (-1 / 2 : ℝ)) ^ 2 / 2) *
        (ε * β ^ (-1 / 2 : ℝ) - (ε * β ^ (-1 / 2 : ℝ)) ^ 3 / 6) =
        Real.exp (-ε ^ 2 / 2) * (ε * β ^ (-1 / 2 : ℝ)) * (1 - ε ^ 2 / (6 * β)) := by
      have h2 : (ε * β ^ (-1 / 2 : ℝ)) ^ 2 = ε ^ 2 * β⁻¹ := by rw [mul_pow, hb_sq]
      have h3 : (ε * β ^ (-1 / 2 : ℝ)) ^ 3 = ε ^ 3 * β⁻¹ * β ^ (-1 / 2 : ℝ) := by
        calc
          (ε * β ^ (-1 / 2 : ℝ)) ^ 3 = ε ^ 3 * (β ^ (-1 / 2 : ℝ)) ^ 2 * β ^ (-1 / 2 : ℝ) := by
            ring
          _ = ε ^ 3 * β⁻¹ * β ^ (-1 / 2 : ℝ) := by rw [hb_sq]
      rw [h2, h3]
      field_simp [hβ_pos.ne']
    have hexp_comb1 : Real.exp (3 * r ^ 2 / 8) * Real.exp (-r ^ 2 / 2 + r ^ 4 / (24 * β)) =
        Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_comb2 : Real.exp (-ε ^ 2 / 2) *
        Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β) + ε ^ 2 / 2) =
        Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) * interactionH β (r * β ^ (-1 / 2 : ℝ))
          < (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
              (Real.exp (-β * (r * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 +
                β * (r * β ^ (-1 / 2 : ℝ)) ^ 4 / 24) * (r * β ^ (-1 / 2 : ℝ))) :=
        mul_lt_mul_of_pos_left h_upper hcoeff_pos
      _ = (ε / (c - 1) * r) * (Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β)) * β ^ (-1 / 2 : ℝ)) := by
        rw [hexp_simp, ← hexp_comb1]
        ring
      _ < ε * (Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β)) * β ^ (-1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_right hcomb2 (by positivity)
      _ = Real.exp (-ε ^ 2 / 2) * (ε * β ^ (-1 / 2 : ℝ)) *
            Real.exp (-r ^ 2 / 8 + r ^ 4 / (24 * β) + ε ^ 2 / 2) := by
        rw [← hexp_comb2]
        ring
      _ ≤ Real.exp (-ε ^ 2 / 2) * (ε * β ^ (-1 / 2 : ℝ)) * (1 - ε ^ 2 / (6 * β)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Real.exp (-β * (ε * β ^ (-1 / 2 : ℝ)) ^ 2 / 2) *
            (ε * β ^ (-1 / 2 : ℝ) - (ε * β ^ (-1 / 2 : ℝ)) ^ 3 / 6) := hlow_simp.symm
      _ < interactionH β (ε * β ^ (-1 / 2 : ℝ)) := h_lower
  have h2 : -((ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8)) *
      interactionG β ((r + 1) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)) := by
    have hcoeff_pos : 0 < (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) := by
      have : 0 < c - 1 := by linarith
      positivity
    have h_neg_g_lt : -interactionG β ((r + 1) * β ^ (-1 / 2 : ℝ)) <
        Real.exp (-β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 +
          β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 4 / 24) *
          β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2 := by
      linarith
    have hexp_simp : -β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 +
        β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 4 / 24 =
        -(r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β) := by
      have h2' : ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2 = (r + 1) ^ 2 * β⁻¹ := by rw [mul_pow, hb_sq]
      have h4' : ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 4 = (r + 1) ^ 4 * (β ^ 2)⁻¹ := by
        calc
          ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 4 =
              (r + 1) ^ 4 * ((β ^ (-1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = (r + 1) ^ 4 * (β⁻¹) ^ 2 := by rw [hb_sq]
          _ = (r + 1) ^ 4 * (β ^ 2)⁻¹ := by rw [← inv_pow]
      rw [h2', h4']
      field_simp [hβ_pos.ne']
    have hfac_simp : β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2 = (r + 1) ^ 2 := by
      rw [mul_pow, hb_sq]
      field_simp [hβ_pos.ne']
    have hlow_g_simp : Real.exp (-β * (ε * β ^ (-1 / 2 : ℝ)) ^ 2 / 2) *
        (1 - (ε * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 - β * (ε * β ^ (-1 / 2 : ℝ)) ^ 2) =
        Real.exp (-ε ^ 2 / 2) * (1 - ε ^ 2 / (2 * β) - ε ^ 2) := by
      have h2' : (ε * β ^ (-1 / 2 : ℝ)) ^ 2 = ε ^ 2 * β⁻¹ := by rw [mul_pow, hb_sq]
      rw [h2']
      field_simp [hβ_pos.ne']
    have hlow_factor : 4 * ε < 1 - ε ^ 2 / (2 * β) - ε ^ 2 := by
      have h2b : (2 * β)⁻¹ ≤ 1 / 20 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      have hbound : ε ^ 2 / (2 * β) ≤ (1 / 100 : ℝ) * (1 / 20) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hε_sq h2b (by positivity) (by norm_num)
      linarith
    have hexp_eq : Real.exp (3 * r ^ 2 / 8) * Real.exp (-(r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β)) =
        Real.exp (-ε ^ 2 / 2) * Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 +
          (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have halg : (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
        (Real.exp (-(r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β)) * (r + 1) ^ 2) =
        (ε / (c - 1) * r) * Real.exp (-ε ^ 2 / 2) *
          (Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 +
            (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2) * ((r + 1) ^ 2 / r)) := by
      calc
        (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
            (Real.exp (-(r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β)) * (r + 1) ^ 2)
            = ((ε / (c - 1) * r) * ((r + 1) ^ 2 / r)) *
                (Real.exp (3 * r ^ 2 / 8) *
                  Real.exp (-(r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β))) := by
              field_simp [show r ≠ 0 by linarith]
        _ = ((ε / (c - 1) * r) * ((r + 1) ^ 2 / r)) *
              (Real.exp (-ε ^ 2 / 2) * Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 +
                (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2)) := by rw [hexp_eq]
        _ = _ := by ring
    calc
      -((ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8)) *
          interactionG β ((r + 1) * β ^ (-1 / 2 : ℝ))
          = (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
              (-interactionG β ((r + 1) * β ^ (-1 / 2 : ℝ))) := by ring
      _ < (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
            (Real.exp (-β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 +
              β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 4 / 24) *
              β * ((r + 1) * β ^ (-1 / 2 : ℝ)) ^ 2) :=
        mul_lt_mul_of_pos_left h_neg_g_lt hcoeff_pos
      _ = (ε / (c - 1)) * Real.exp (3 * r ^ 2 / 8) *
            (Real.exp (-(r + 1) ^ 2 / 2 + (r + 1) ^ 4 / (24 * β)) * (r + 1) ^ 2) := by
        rw [mul_assoc _ β, hexp_simp, hfac_simp]
      _ = (ε / (c - 1) * r) * Real.exp (-ε ^ 2 / 2) *
            (Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 +
              (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2) * ((r + 1) ^ 2 / r)) := halg
      _ < ε * Real.exp (-ε ^ 2 / 2) *
            (Real.exp (3 * r ^ 2 / 8 - (r + 1) ^ 2 / 2 +
              (r + 1) ^ 4 / (24 * β) + ε ^ 2 / 2) * ((r + 1) ^ 2 / r)) := by
        have hmul1 : (ε / (c - 1) * r) * Real.exp (-ε ^ 2 / 2) < ε * Real.exp (-ε ^ 2 / 2) :=
          mul_lt_mul_of_pos_right hcomb2 (Real.exp_pos _)
        exact mul_lt_mul_of_pos_right hmul1 (by positivity)
      _ ≤ ε * Real.exp (-ε ^ 2 / 2) * 4 :=
        mul_le_mul_of_nonneg_left hrat2 (by positivity)
      _ = Real.exp (-ε ^ 2 / 2) * (4 * ε) := by ring
      _ < Real.exp (-ε ^ 2 / 2) * (1 - ε ^ 2 / (2 * β) - ε ^ 2) :=
        mul_lt_mul_of_pos_left hlow_factor (Real.exp_pos _)
      _ = Real.exp (-β * (ε * β ^ (-1 / 2 : ℝ)) ^ 2 / 2) *
            (1 - (ε * β ^ (-1 / 2 : ℝ)) ^ 2 / 2 - β * (ε * β ^ (-1 / 2 : ℝ)) ^ 2) :=
        hlow_g_simp.symm
      _ < interactionG β (ε * β ^ (-1 / 2 : ℝ)) := h_g_lower
  rw [← hc2_eq] at h2
  exact ⟨h1, h2⟩

/-- Explicit sufficient parameter bounds (with nonstrict upper bound on `N`) for the
frozen-center interaction-potential inequalities. Holds for all `N : ℝ` satisfying the bound. -/
theorem lem_interaction_eq_bound {N c ε β : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hc : 5.5 + 2 * ε ≤ c) (hβ : (c - 1 - 2 * ε) ^ 2 / 2 ≤ β)
    (hN_le : N ≤ (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8)) :
    N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)) ∧
    -N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)) := by
  have hr_ge : (9 / 2 : ℝ) ≤ c - 1 - 2 * ε := by linarith
  have hβ_ge_ten : (81 / 8 : ℝ) ≤ β := by
    have : (9 / 2 : ℝ) ^ 2 / 2 ≤ (c - 1 - 2 * ε) ^ 2 / 2 := by nlinarith
    linarith
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hb_pos, hb_sq⟩ := rpow_neg_half_mul_self_pos hβ_pos
  have hr_scale_pos : 0 < (c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ) := mul_pos (by linarith) hb_pos
  have hr_scale_lt_pi : (c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ) < Real.pi := by
    have hsq : ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) ^ 2 ≤ 2 := by
      rw [mul_pow, hb_sq, ← div_eq_mul_inv, div_le_iff₀ hβ_pos]
      linarith
    have hpi_sq : 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    exact lt_of_pow_lt_pow_left₀ 2 Real.pi_pos.le (hsq.trans_lt hpi_sq)
  have hh_pos : 0 < interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) :=
    interactionH_pos_of_mem_Ioo β _ ⟨hr_scale_pos, hr_scale_lt_pi⟩
  have htau_lt : tauStar β < (c - 2 * ε) * β ^ (-1 / 2 : ℝ) := by
    have htau_b := tauStar_lt_rpow_neg_half (by linarith : 1 ≤ β)
    have h1 : β ^ (-1 / 2 : ℝ) < (c - 2 * ε) * β ^ (-1 / 2 : ℝ) := by
      have : (11 / 2 : ℝ) ≤ c - 2 * ε := by linarith
      nlinarith
    exact htau_b.trans h1
  have hr1_scale_lt_pi : (c - 2 * ε) * β ^ (-1 / 2 : ℝ) < Real.pi := by
    have hsq : ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) ^ 2 ≤ 2 * ((11 / 9 : ℝ) ^ 2) := by
      rw [mul_pow, hb_sq, ← div_eq_mul_inv, div_le_iff₀ hβ_pos]
      have hdiv : c - 2 * ε ≤ (11 / 9 : ℝ) * (c - 1 - 2 * ε) := by linarith
      have hsq1 : (c - 2 * ε) ^ 2 ≤ (11 / 9 : ℝ) ^ 2 * (c - 1 - 2 * ε) ^ 2 := by nlinarith
      linarith
    have hpi_sq : 2 * ((11 / 9 : ℝ) ^ 2) < Real.pi ^ 2 := by
      have : (2 : ℝ) * ((11 / 9 : ℝ) ^ 2) < 9 := by norm_num
      nlinarith [Real.pi_gt_three]
    exact lt_of_pow_lt_pow_left₀ 2 Real.pi_pos.le (hsq.trans_lt hpi_sq)
  have hg_neg : interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) < 0 :=
    interactionG_neg_of_Ioo_tauStar_pi ⟨htau_lt, hr1_scale_lt_pi⟩
  obtain ⟨hmax1, hmax2⟩ := lem_interaction_max_bound hε_pos hε_le hc hβ
  refine ⟨?_, ?_⟩
  · calc
      N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ))
          ≤ (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) *
              interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hN_le hh_pos.le
      _ < interactionH β (ε * β ^ (-1 / 2 : ℝ)) := hmax1
  · calc
      -N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ))
          = N * (-interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ))) := by ring
      _ ≤ (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) *
            (-interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hN_le (by linarith)
      _ = -((ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8)) *
            interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) := by ring
      _ < interactionG β (ε * β ^ (-1 / 2 : ℝ)) := hmax2

/-- Explicit sufficient parameter bounds for the two frozen-center interaction-potential
inequalities (valid for all `N : ℝ` satisfying the upper bound). -/
theorem lem_interaction {N c ε β : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hc : 5.5 + 2 * ε ≤ c) (hβ : (c - 1 - 2 * ε) ^ 2 / 2 ≤ β)
    (hN_lt : N < Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) * (ε / (c - 1))) :
    N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)) ∧
    -N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)) :=
  lem_interaction_eq_bound hε_pos hε_le hc hβ (by linarith)

/-- Erratum witness showing necessity of `0 < ε`: at `c = -1 / 2, ε = -3, β = 20, N = 1`,
the three unguarded scale inequalities and `0 < N` hold while the `interactionH` bound fails. -/
theorem lem_interaction_counterexample_neg_eps :
    let c : ℝ := -1 / 2
    let ε : ℝ := -3
    let β : ℝ := 20
    let N : ℝ := 1
    0 < N ∧
    5.5 + 2 * ε ≤ c ∧
    (c - 1 - 2 * ε) ^ 2 / 2 ≤ β ∧
    N < Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) * (ε / (c - 1)) ∧
    ¬ (N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ))) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hexp_gt : (1 : ℝ) < Real.exp (3 * ((-1 / 2 : ℝ) - 1 - 2 * (-3)) ^ 2 / 8) := by
      rw [Real.one_lt_exp_iff]
      norm_num
    have hfrac : ((-3 : ℝ) / ((-1 / 2 : ℝ) - 1)) = 2 := by norm_num
    rw [hfrac]
    linarith
  · push Not
    have h20_pos : (0 : ℝ) < 20 := by norm_num
    obtain ⟨hb_pos, hb_sq⟩ := rpow_neg_half_mul_self_pos h20_pos
    have hb_inv_lt : (20 : ℝ) ^ (-1 / 2 : ℝ) < 1 / 4 := by
      have hsq : ((20 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        rw [hb_sq]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have h1 : ((-1 / 2 : ℝ) - 1 - 2 * (-3)) * (20 : ℝ) ^ (-1 / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      linarith [Real.pi_gt_three]
    have h2 : (3 : ℝ) * (20 : ℝ) ^ (-1 / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      linarith [Real.pi_gt_three]
    have hpos1 := interactionH_pos_of_mem_Ioo 20 _ h1
    have hpos2 := interactionH_pos_of_mem_Ioo 20 _ h2
    have heq : (-3 : ℝ) * (20 : ℝ) ^ (-1 / 2 : ℝ) = -(3 * (20 : ℝ) ^ (-1 / 2 : ℝ)) := by ring
    rw [heq, interactionH_neg, one_mul]
    linarith

/-- Erratum witness showing necessity of `ε ≤ 1 / 10`: at `c = 38, ε = 16, β = 16, N = 1`,
the three unguarded scale inequalities as well as `0 < N` and `0 < ε` hold while the
`interactionH` bound fails. -/
theorem lem_interaction_counterexample_large_eps :
    let c : ℝ := 38
    let ε : ℝ := 16
    let β : ℝ := 16
    let N : ℝ := 1
    0 < N ∧ 0 < ε ∧
    5.5 + 2 * ε ≤ c ∧
    (c - 1 - 2 * ε) ^ 2 / 2 ≤ β ∧
    N < Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) * (ε / (c - 1)) ∧
    ¬ (N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ))) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hexp_gt : (8 : ℝ) < Real.exp (3 * ((38 : ℝ) - 1 - 2 * 16) ^ 2 / 8) := by
      have harg : (3 : ℝ) < 3 * ((38 : ℝ) - 1 - 2 * 16) ^ 2 / 8 := by norm_num
      have h8 : (8 : ℝ) < Real.exp 3 := by
        have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
          _ = Real.exp (3 * 1) := (Real.exp_nat_mul 1 3).symm
          _ = Real.exp 3 := by ring_nf
      exact h8.trans (Real.exp_lt_exp.mpr harg)
    have hfrac : ((16 : ℝ) / (38 - 1)) = 16 / 37 := by norm_num
    rw [hfrac]
    linarith
  · push Not
    have hb_eq : (16 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 4 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hb_eq]
    have hnorm1 : ((38 : ℝ) - 1 - 2 * 16) * (1 / 4 : ℝ) = 5 / 4 := by norm_num
    have hnorm2 : (16 : ℝ) * (1 / 4 : ℝ) = 4 := by norm_num
    rw [hnorm1, hnorm2, one_mul]
    have hpos : 0 < interactionH 16 (5 / 4) :=
      interactionH_pos_of_mem_Ioo 16 (5 / 4) ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    have hneg : interactionH 16 4 < 0 := by
      rw [interactionH_apply]
      have hsin_eq : Real.sin 4 = -Real.sin (4 - Real.pi) := by
        have := Real.sin_add_pi (4 - Real.pi)
        ring_nf at this ⊢
        linarith
      have hsin_pos : 0 < Real.sin (4 - Real.pi) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_gt_three]⟩
      have hsin_neg : Real.sin 4 < 0 := by linarith
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg
    linarith

end ParameterRegime

/-! ### Inner Product Inequality on the Unit Sphere -/

section InnerProductLemma

/-- Cauchy–Schwarz inner-product inequality on the unit sphere: if $\|x\| = \|y\| = 1$ and
$|\langle y, z \rangle| \le \langle x, z \rangle$, then
$\langle x, y \rangle \langle y, z \rangle \le \langle x, z \rangle$. -/
theorem inner_mul_inner_le_of_abs_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hyz : |⟪y, z⟫_ℝ| ≤ ⟪x, z⟫_ℝ) :
    ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ := by
  have hcs : |⟪x, y⟫_ℝ| ≤ 1 := by
    calc
      |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ = 1 := by rw [hx, hy, mul_one]
  calc
    ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ ≤ |⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ| := le_abs_self _
    _ = |⟪x, y⟫_ℝ| * |⟪y, z⟫_ℝ| := abs_mul _ _
    _ ≤ 1 * |⟪y, z⟫_ℝ| := mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
    _ = |⟪y, z⟫_ℝ| := one_mul _
    _ ≤ ⟪x, z⟫_ℝ := hyz

/-- Exact equality characterization for the unit-sphere inner-product inequality:
$\langle x, y \rangle \langle y, z \rangle = \langle x, z \rangle$ if and only if either
$\langle x, z \rangle = 0$, or $|\langle y, z \rangle| = \langle x, z \rangle$ and
$\langle x, y \rangle = \mathrm{sign}(\langle y, z \rangle)$. -/
theorem inner_mul_inner_eq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hyz : |⟪y, z⟫_ℝ| ≤ ⟪x, z⟫_ℝ) :
    ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ = ⟪x, z⟫_ℝ ↔
      ⟪x, z⟫_ℝ = 0 ∨ (|⟪y, z⟫_ℝ| = ⟪x, z⟫_ℝ ∧ ⟪x, y⟫_ℝ = Real.sign ⟪y, z⟫_ℝ) := by
  constructor
  · intro heq
    by_cases hxz0 : ⟪x, z⟫_ℝ = 0
    · exact Or.inl hxz0
    · right
      have hyz_ne0 : ⟪y, z⟫_ℝ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at heq
        exact hxz0 heq.symm
      have hcs : |⟪x, y⟫_ℝ| ≤ 1 := by
        calc
          |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
          _ = 1 := by rw [hx, hy, mul_one]
      have hchain1 : ⟪x, z⟫_ℝ ≤ |⟪x, y⟫_ℝ| * |⟪y, z⟫_ℝ| := by
        calc
          ⟪x, z⟫_ℝ = ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ := heq.symm
          _ ≤ |⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ| := le_abs_self _
          _ = |⟪x, y⟫_ℝ| * |⟪y, z⟫_ℝ| := abs_mul _ _
      have hchain2 : |⟪x, y⟫_ℝ| * |⟪y, z⟫_ℝ| ≤ |⟪y, z⟫_ℝ| := by
        calc
          |⟪x, y⟫_ℝ| * |⟪y, z⟫_ℝ| ≤ 1 * |⟪y, z⟫_ℝ| :=
            mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
          _ = |⟪y, z⟫_ℝ| := one_mul _
      have habs_eq : |⟪y, z⟫_ℝ| = ⟪x, z⟫_ℝ := le_antisymm hyz (hchain1.trans hchain2)
      refine ⟨habs_eq, ?_⟩
      have hmul_eq : ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ = |⟪y, z⟫_ℝ| := by rw [heq, habs_eq]
      rcases lt_or_gt_of_ne hyz_ne0 with hneg | hpos
      · rw [Real.sign_of_neg hneg]
        rw [abs_of_neg hneg] at hmul_eq
        have : ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ = (-1) * ⟪y, z⟫_ℝ := by linarith
        exact mul_right_cancel₀ hyz_ne0 this
      · rw [Real.sign_of_pos hpos]
        rw [abs_of_pos hpos] at hmul_eq
        have : ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ = 1 * ⟪y, z⟫_ℝ := by linarith
        exact mul_right_cancel₀ hyz_ne0 this
  · rintro (hxz0 | ⟨habs_eq, hsign_eq⟩)
    · have hyz_abs0 : |⟪y, z⟫_ℝ| = 0 :=
        le_antisymm (hyz.trans hxz0.le) (abs_nonneg _)
      have hyz0 : ⟪y, z⟫_ℝ = 0 := abs_eq_zero.mp hyz_abs0
      rw [hyz0, mul_zero, hxz0]
    · rw [hsign_eq, ← habs_eq]
      rcases lt_trichotomy ⟪y, z⟫_ℝ 0 with hneg | h0 | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
        ring
      · rw [h0, Real.sign_zero, abs_zero, mul_zero]
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

end InnerProductLemma

end Papers.arxiv_2411_04990
