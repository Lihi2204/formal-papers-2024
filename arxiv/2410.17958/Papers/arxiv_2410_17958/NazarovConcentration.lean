module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.Nazarov

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.McDiarmid.Independent

/-!
# Section 3 (Part 2): Expected Volume and Concentration of Nazarov's Unique Flaps

This module formalizes Lemmas 9 and 10 of Section 3 (`sections/nazarov.tex:183-315`) of
`arXiv:2410.17958`:

* **Lemma 9 (`lemma:unique-expected-volume-lb-adaptive`, `nazarov.tex:183-192`)**:
  `nazarovDefaultN`, `prob_mem_nazarovUniqueUnion_lb_on_shell`,
  `expected_vol_nazarovUniqueUnion_lb`, and `unique_expected_volume_lb_adaptive`.
* **McDiarmid's Inequality recall (`nazarov.tex:262-277`) & Lemma 10 (`lemma:concentration`,
  `nazarov.tex:239-243`)**: `mcdiarmid_lower_tail` and `nazarovUniqueUnion_concentration`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Lemma 9 (`lemma:unique-expected-volume-lb-adaptive`, `nazarov.tex:183-192`) -/

/-- Canonical integer parameter $N := \lceil 2^{\sqrt{n}} \rceil$ (`nazarov.tex:109, 184, 240`). -/
@[expose]
noncomputable def nazarovDefaultN (n : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ √(n : ℝ)⌉₊

theorem nazarovDefaultN_eq_ceil (n : ℕ) :
    nazarovDefaultN n = ⌈(2 : ℝ) ^ √(n : ℝ)⌉₊ :=
  rfl

private theorem tendsto_two_rpow_sqrt_and_neg :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ √(n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) atTop (𝓝 0) := by
  have htend_2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ √(n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨htend_2, ?_⟩
  have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ) ^ √(n : ℝ))⁻¹ :=
    funext fun n ↦ Real.rpow_neg two_pos.le _
  rw [heq]
  exact tendsto_inv_atTop_zero.comp htend_2

private theorem one_sub_ge_exp_neg_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : (1 + 2 * u)⁻¹ ≤ 1 - u := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have h2 : Real.exp (-2 * u) ≤ (1 + 2 * u)⁻¹ := by
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by linarith)]
    linarith [Real.add_one_le_exp (2 * u)]
  exact h2.trans h1

/-- Pointwise lower bound on $\Pr_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}[x \in \bigsqcup_i
\boldsymbol{U}_i]$ across the outer shell $n - 144\sqrt{n} \le \|x\|^2 \le n$
(used both in Lemma 9 and directly at `eq:make-me-constant` in Section 4). -/
theorem prob_mem_nazarovUniqueUnion_lb_on_shell {n N : ℕ} (hn : 90000 ≤ n) {c₁ : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_lb : (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁)
    (hN_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ)) (hcN : 72 * c₁ ≤ (N : ℝ))
    {x : Euc n} (hx_lb : (n : ℝ) - 144 * √(n : ℝ) ≤ ‖x‖ ^ 2) (hx_ub : ‖x‖ ^ 2 ≤ (n : ℝ)) :
    (3 / 8 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁) ≤
      (nazarovDraw n N).real {g | x ∈ nazarovUniqueUnion (nazarovRadius n N c₁) g} := by
  set r := nazarovRadius n N c₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsn_ge300 : (300 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr_pos : 0 < r := nazarovRadius_pos hn1 hc₁_pos (by linarith)
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hr_sq_ub := nazarovRadius_sq_le_six_mul_sqrt hn hc₁_pos hc₁_lb hN_ub hcN
  have hx_pos_sq : (n : ℝ) / 2 ≤ ‖x‖ ^ 2 := by
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sq, mul_zero] at hx_pos_sq; linarith
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hball : ‖x‖ ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hx_ub
  have hz2 : 2 < r / √(n : ℝ) := two_lt_nazarovRadius_div_sqrt hn1 hc₁_pos hcN
  have hzx_ge : r / √(n : ℝ) ≤ r / ‖x‖ := div_le_div_of_nonneg_left hr_pos.le hnx_pos hball
  have hlow_x := gaussian_tail_lower (r := r / ‖x‖) (by linarith)
  have hub_n := gaussian_tail_le_mills (r := r / √(n : ℝ)) (by linarith)
  rw [stdPhi_nazarovRadius hn1 hc₁_pos (by linarith),
    show 1 - (1 - c₁ / (N : ℝ)) = c₁ / (N : ℝ) by ring] at hub_n
  have hcoef_x : (3 / 8) * (√(n : ℝ) / r) ≤ 1 / (r / ‖x‖) - 1 / (r / ‖x‖) ^ 3 := by
    have hpos_z : 0 < r / ‖x‖ := by linarith
    have h4 : 4 < (r / ‖x‖) ^ 2 := by nlinarith
    have hinv_sq : (r / ‖x‖)⁻¹ ^ 2 < 1 / 4 := by
      rw [inv_pow, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
        inv_lt_inv₀ (sq_pos_of_pos hpos_z) (by norm_num)]
      exact h4
    have h1 : (3 / 4) * (1 / (r / ‖x‖)) ≤ 1 / (r / ‖x‖) - 1 / (r / ‖x‖) ^ 3 := by
      have : 1 / (r / ‖x‖) - 1 / (r / ‖x‖) ^ 3 = (r / ‖x‖)⁻¹ * (1 - (r / ‖x‖)⁻¹ ^ 2) := by
        field_simp
      rw [this, one_div]; nlinarith [inv_pos.2 hpos_z]
    have hnx_ge_half : √(n : ℝ) / 2 ≤ ‖x‖ := by
      rw [div_le_iff₀ two_pos]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
        (by rw [Real.sq_sqrt hn_pos.le]; linarith)
    have h2 : (3 / 8) * (√(n : ℝ) / r) ≤ (3 / 4) * (1 / (r / ‖x‖)) := by
      rw [one_div_div]
      have hdiv := div_le_div_of_nonneg_right hnx_ge_half hr_pos.le
      have hrew : (3 / 8) * (√(n : ℝ) / r) = (3 / 4) * ((√(n : ℝ) / 2) / r) := by ring
      linarith
    exact h2.trans h1
  have hexp_gap : -(r / √(n : ℝ)) ^ 2 / 2 - 2000 ≤ -(r / ‖x‖) ^ 2 / 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le]
    have he1 : -(r ^ 2 / (n : ℝ)) / 2 = -(r ^ 2 / (2 * (n : ℝ))) := by ring
    have he2 : -(r ^ 2 / ‖x‖ ^ 2) / 2 = -(r ^ 2 / (2 * ‖x‖ ^ 2)) := by ring
    rw [he1, he2]
    suffices hdiff : r ^ 2 / (2 * ‖x‖ ^ 2) - r ^ 2 / (2 * (n : ℝ)) ≤ 2000 by linarith
    have hsub : r ^ 2 / (2 * ‖x‖ ^ 2) - r ^ 2 / (2 * (n : ℝ)) =
        r ^ 2 * ((n : ℝ) - ‖x‖ ^ 2) / (2 * (n : ℝ) * ‖x‖ ^ 2) := by field_simp
    rw [hsub, div_le_iff₀ (by positivity)]
    have hnum := mul_le_mul hr_sq_ub (by linarith : (n : ℝ) - ‖x‖ ^ 2 ≤ 144 * √(n : ℝ))
      (by linarith) (by positivity)
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc r ^ 2 * ((n : ℝ) - ‖x‖ ^ 2)
        ≤ 864 * (n : ℝ) * (√(n : ℝ) * √(n : ℝ)) := by linarith
      _ = 864 * (n : ℝ) ^ 2 := by rw [hsn2]; ring
      _ ≤ 2000 * (2 * (n : ℝ) * ((n : ℝ) / 2)) := by nlinarith
      _ ≤ 2000 * (2 * (n : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pos_sq (by positivity))
            (by norm_num)
  have htail_ratio : (3 / 8) * Real.exp (-2000) * (c₁ / (N : ℝ)) ≤ 1 - stdPhi (r / ‖x‖) := by
    calc (3 / 8) * Real.exp (-2000) * (c₁ / (N : ℝ))
        ≤ (3 / 8) * Real.exp (-2000) *
            ((√(2 * π))⁻¹ * (1 / (r / √(n : ℝ))) * Real.exp (-(r / √(n : ℝ)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hub_n (by positivity)
      _ = 1 / √(2 * π) * ((3 / 8) * (√(n : ℝ) / r)) *
            Real.exp (-(r / √(n : ℝ)) ^ 2 / 2 - 2000) := by
          rw [one_div_div, sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 1 / √(2 * π) * (1 / (r / ‖x‖) - 1 / (r / ‖x‖) ^ 3) *
            Real.exp (-(r / ‖x‖) ^ 2 / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcoef_x (by positivity))
            (Real.exp_le_exp.2 hexp_gap) (Real.exp_pos _).le ?_
          exact mul_nonneg (by positivity)
            ((mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) hr_pos.le)).trans hcoef_x)
      _ ≤ 1 - stdPhi (r / ‖x‖) := hlow_x
  have hphi_pow : Real.exp (-2 * c₁) ≤ stdPhi (r / ‖x‖) ^ (N - 1) := by
    have hp_ge : 1 - c₁ / (N : ℝ) ≤ stdPhi (r / ‖x‖) := by
      rw [← stdPhi_nazarovRadius hn1 hc₁_pos (by linarith)]
      exact (monotone_cdf _) hzx_ge
    have hu0 : 0 ≤ c₁ / (N : ℝ) := div_nonneg hc₁_pos.le hN_pos.le
    have hu1 : c₁ / (N : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hN_pos two_pos]; linarith
    calc Real.exp (-2 * c₁)
        ≤ Real.exp (-2 * (c₁ / (N : ℝ)) * ((N - 1 : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_left
            (show ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sub_le N 1)
            (show 0 ≤ 2 * (c₁ / (N : ℝ)) by positivity)
          have hcanc : 2 * (c₁ / (N : ℝ)) * (N : ℝ) = 2 * c₁ := by field_simp
          linarith
      _ = (Real.exp (-2 * (c₁ / (N : ℝ)))) ^ (N - 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - c₁ / (N : ℝ)) ^ (N - 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp_neg_two hu0 hu1) (N - 1)
      _ ≤ stdPhi (r / ‖x‖) ^ (N - 1) := pow_le_pow_left₀ (by linarith) hp_ge (N - 1)
  rw [prob_mem_nazarovUniqueUnion hx0 r]
  simp only [hball, ↓reduceIte]
  calc (3 / 8 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁)
      = (N : ℝ) * (((3 / 8) * Real.exp (-2000) * (c₁ / (N : ℝ))) * Real.exp (-2 * c₁)) := by
        field_simp
    _ ≤ (N : ℝ) * ((1 - stdPhi (r / ‖x‖)) * stdPhi (r / ‖x‖) ^ (N - 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul htail_ratio hphi_pow (Real.exp_pos _).le
            ((mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
              (div_nonneg hc₁_pos.le hN_pos.le)).trans htail_ratio)) hN_pos.le

/-- Uniform lower bound on $\mathbb{E}[\mathrm{Vol}(\bigsqcup_{i=1}^N \boldsymbol{U}_i)]$. -/
theorem expected_vol_nazarovUniqueUnion_lb {n N : ℕ} (hn : 90000 ≤ n) {c₁ : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_lb : (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁)
    (hN_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ)) (hcN : 72 * c₁ ≤ (N : ℝ)) :
    (1 / 40000 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁) ≤
      ∫ g, gaussianVol (nazarovUniqueUnion (nazarovRadius n N c₁) g) ∂nazarovDraw n N := by
  set r := nazarovRadius n N c₁
  have hn1 : 1 ≤ n := by omega
  rw [integral_gaussianVol_eq (measurableSet_uncurry_nazarovUniqueUnion n N r)]
  let Shell : Set (Euc n) := {x | (n : ℝ) - 144 * √(n : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (n : ℝ)}
  have hShellm : MeasurableSet Shell :=
    (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
  have hShell_prob : (1 / 10368 : ℝ) ≤ (gaussianMeasure n).real Shell := by
    have hlaw : (gaussianMeasure n).map (fun x : Euc n ↦ ‖x‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
        finrank_euclideanSpace_fin]
    have hpre : Shell = (fun x : Euc n ↦ ‖x‖ ^ 2) ⁻¹'
        {y : ℝ | (n : ℝ) - 144 * √(n : ℝ) ≤ y ∧ y ≤ (n : ℝ)} := rfl
    have hSm : MeasurableSet {y : ℝ | (n : ℝ) - 144 * √(n : ℝ) ≤ y ∧ y ≤ (n : ℝ)} :=
      (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)
    rw [hpre, ← map_measureReal_apply (measurable_norm.pow_const 2) hSm, hlaw]
    exact chiSquared_lower_window_prob_ge hn1
  set K : ℝ := (3 / 8 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁)
  have hK_pos : 0 < K := by positivity
  have hmono : ∫ x, Shell.indicator (fun _ ↦ K) x ∂gaussianMeasure n ≤
      ∫ x, (nazarovDraw n N).real {g | x ∈ nazarovUniqueUnion r g} ∂gaussianMeasure n := by
    refine integral_mono ((integrable_const K).indicator hShellm)
      (integrable_prob_of_uncurry (measurableSet_uncurry_nazarovUniqueUnion n N r)) fun x ↦ ?_
    by_cases hx : x ∈ Shell
    · rw [indicator_of_mem hx]
      exact prob_mem_nazarovUniqueUnion_lb_on_shell hn hc₁_pos hc₁_lb hN_ub hcN hx.1 hx.2
    · rw [indicator_of_notMem hx]
      exact measureReal_nonneg
  have hind_val : ∫ x, Shell.indicator (fun _ ↦ K) x ∂gaussianMeasure n =
      K * (gaussianMeasure n).real Shell := by
    have heq : Shell.indicator (fun _ ↦ K) = fun x ↦ K * Shell.indicator 1 x :=
      funext fun x ↦ by by_cases hx : x ∈ Shell <;> simp [hx]
    rw [heq, integral_const_mul, integral_indicator_one hShellm]
  rw [hind_val] at hmono
  calc (1 / 40000 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁)
      ≤ K * (1 / 10368) := by
        have hpos_prod : 0 ≤ Real.exp (-2000) * c₁ * Real.exp (-2 * c₁) := by positivity
        dsimp [K]
        linarith [mul_le_mul_of_nonneg_right
          (by norm_num : (1 / 40000 : ℝ) ≤ (3 / 8) * (1 / 10368)) hpos_prod]
    _ ≤ K * (gaussianMeasure n).real Shell := mul_le_mul_of_nonneg_left hShell_prob hK_pos.le
    _ ≤ _ := hmono

/-- **Lemma 9 (`lemma:unique-expected-volume-lb-adaptive`, `nazarov.tex:183-192`)**:
there exists an absolute constant $c_0 > 0$ such that for every constant $0 < c_1 \le 0.9$, for
all sufficiently large $n$ and $N = \lceil 2^{\sqrt{n}} \rceil$,
$\mathbb{E}_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}\!\left[\mathrm{Vol}\!\left(\bigsqcup_{i=1}^N
\boldsymbol{U}_i\right)\right] \ge c_0 \cdot c_1$. -/
theorem unique_expected_volume_lb_adaptive :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 9 / 10 →
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        c₀ * c₁ ≤
          ∫ g, gaussianVol
            (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g)
            ∂nazarovDraw n (nazarovDefaultN n) := by
  refine ⟨(1 / 40000 : ℝ) * Real.exp (-2000) * Real.exp (-9 / 5), by positivity,
    fun c₁ hc₁_pos hc₁_ub ↦ ?_⟩
  obtain ⟨htend_2, htend_inv⟩ := tendsto_two_rpow_sqrt_and_neg
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (htend_inv.eventually (gt_mem_nhds hc₁_pos))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (htend_2.eventually (eventually_ge_atTop (72 * c₁)))
  refine ⟨max 90000 (max n₁ n₂), fun n hn ↦ ?_⟩
  have hn_9 : 90000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (nazarovDefaultN n : ℝ) := Nat.le_ceil _
  have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) := Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
  have hceil_ub : (nazarovDefaultN n : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
    dsimp [nazarovDefaultN]
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ √(n : ℝ))).le]
  have hlb := expected_vol_nazarovUniqueUnion_lb hn_9 hc₁_pos (hn₁ n hn_1).le
    hceil_ub ((hn₂ n hn_2).trans hceil_lb)
  have hexp_mono : Real.exp (-9 / 5) ≤ Real.exp (-2 * c₁) := Real.exp_le_exp.2 (by linarith)
  calc (1 / 40000 : ℝ) * Real.exp (-2000) * Real.exp (-9 / 5) * c₁
      = (1 / 40000 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-9 / 5) := by ring
    _ ≤ (1 / 40000 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁) :=
        mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    _ ≤ _ := hlb

/-! ### McDiarmid's Inequality (`nazarov.tex:262-277`) & Lemma 10 (`lemma:concentration`) -/

/-- **McDiarmid's Inequality recall (`nazarov.tex:262-277`)**:
for independent random variables $X_1, \dots, X_S$ on $(\mathcal{X}, P)$ and measurable
$G : \Omega^S \to \mathbb{R}$ with coordinate bounded differences $|G(x) - G(x')| \le c_i$, for
every $\tau > 0$,
$\Pr[G(X_1, \dots, X_S) < \mathbb{E}[G(X)] -
  \tau] < \exp\left(-\frac{\tau^2}{\sum_i c_i^2}\right)$. -/
theorem mcdiarmid_lower_tail {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {S : ℕ}
    {P : Measure α} {X : Fin S → α → Ω} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {G : (Fin S → Ω) → ℝ} (hGm : Measurable G)
    (c : Fin S → ℝ≥0)
    (hbd : ∀ (i : Fin S) (x x' : Fin S → Ω), (∀ l, l ≠ i → x l = x' l) → |G x - G x'| ≤ c i)
    {τ : ℝ} (hτ : 0 < τ) :
    P.real {ω | G (fun i ↦ X i ω) < (∫ ω', G (fun i ↦ X i ω') ∂P) - τ} <
      Real.exp (-τ ^ 2 / ∑ i : Fin S, (c i : ℝ) ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i : ℝ)) with hsum0 | hsum_pos
  · have hconst : ∀ ω : α, G (fun i ↦ X i ω) = ∫ ω', G (fun i ↦ X i ω') ∂P := fun ω ↦
      P.eq_integral_of_bounded_differences_of_sum_sq_eq_zero (fun a i ↦ X i a) G
        (fun i ↦ (c i : ℝ)) hbd hsum0.symm (fun i ↦ X i ω)
    have hemp : {ω : α | G (fun i ↦ X i ω) < (∫ ω', G (fun i ↦ X i ω') ∂P) - τ} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, hconst ω, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith
    rw [hemp, measureReal_empty, ← hsum0, div_zero, Real.exp_zero]
    exact zero_lt_one
  · have hneg_bd : ∀ (i : Fin S) (x x' : Fin S → Ω),
        (∀ l, l ≠ i → x l = x' l) → |(-G x) - (-G x')| ≤ c i := fun i x x' h ↦ by
      rw [neg_sub_neg, abs_sub_comm]; exact hbd i x x' h
    have htail := hindep.measureReal_sub_integral_ge_le_of_bounded_differences hX
      (fun x ↦ -G x) hGm.neg c hneg_bd hτ.le
    rw [integral_neg] at htail
    have hsub : {ω : α | G (fun i ↦ X i ω) < (∫ ω', G (fun i ↦ X i ω') ∂P) - τ} ⊆
        {ω : α | τ ≤ (-G fun i ↦ X i ω) - -∫ ω', G (fun i ↦ X i ω') ∂P} := fun ω hω ↦ by
      change G (fun i ↦ X i ω) < _ at hω; change τ ≤ _; linarith
    refine (measureReal_mono hsub).trans_lt (htail.trans_lt (Real.exp_lt_exp.2 ?_))
    rw [div_lt_div_iff_of_pos_right hsum_pos]
    nlinarith

/-- Clamped vector on the radius-$(\sqrt{n} + 10 n^{1/4})$ ball used for McDiarmid bounded
differences on Nazarov flaps. -/
@[expose]
noncomputable def clampShellVec (n : ℕ) (v : Euc n) : Euc n :=
  if ‖v‖ ≤ √(n : ℝ) + 10 * √(√(n : ℝ)) then v else 0

theorem clampShellVec_eq_self {n : ℕ} {v : Euc n} (hv : ‖v‖ ≤ √(n : ℝ) + 10 * √(√(n : ℝ))) :
    clampShellVec n v = v := by
  simp [clampShellVec, hv]

theorem measurable_clampShellVec (n : ℕ) : Measurable (clampShellVec n) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

theorem norm_clampShellVec_le (n : ℕ) (v : Euc n) :
    ‖clampShellVec n v‖ ≤ √(n : ℝ) + 10 * √(√(n : ℝ)) := by
  dsimp [clampShellVec]
  split_ifs with h
  · exact h
  · simp only [norm_zero]; positivity

theorem gaussianVol_nazarovFlap_le {n : ℕ} {r B : ℝ} (hr : 0 < r) (_hB : 0 < B)
    {v : Euc n} (hv : ‖v‖ ≤ B) :
    gaussianVol (nazarovFlap r v) ≤ 1 - stdPhi (r / B) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have hemp : nazarovFlap r (0 : Euc n) = ∅ := by
      ext x; simp [mem_nazarovFlap_iff, hr.le]
    rw [hemp, gaussianVol_eq_measureReal, measureReal_empty]
    exact sub_nonneg.2 (cdf_le_one _ _)
  · have hsub : nazarovFlap r v ⊆ {x : Euc n | v ∉ nazarovHalfspace r x} := fun x hx ↦ by
      change ¬ ⟪v, x⟫ ≤ r
      rw [real_inner_comm]
      exact hx.2
    refine (gaussianVol_mono hsub).trans ?_
    rw [gaussianVol_eq_measureReal, prob_notMem_nazarovHalfspace hv0 r]
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hphi := (monotone_cdf (gaussianReal 0 1)) (div_le_div_of_nonneg_left hr.le hnv hv)
    linarith

private theorem abs_gaussianVol_uniqueUnion_sub_le {n N : ℕ} (r : ℝ) (i : Fin N)
    (g g' : Fin N → Euc n) (hagree : ∀ l, l ≠ i → g l = g' l) :
    |gaussianVol (nazarovUniqueUnion r g) - gaussianVol (nazarovUniqueUnion r g')| ≤
      gaussianVol (nazarovFlap r (g i)) + gaussianVol (nazarovFlap r (g' i)) := by
  have hexAgree : ∀ x : Euc n, x ∉ nazarovFlap r (g i) → x ∉ nazarovFlap r (g' i) →
      (x ∈ nazarovUniqueUnion r g ↔ x ∈ nazarovUniqueUnion r g') := by
    intro x hni hni'
    have hflap_eq : ∀ l : Fin N, x ∈ nazarovFlap r (g l) ↔ x ∈ nazarovFlap r (g' l) := fun l ↦ by
      by_cases hli : l = i
      · subst hli; simp [hni, hni']
      · rw [hagree l hli]
    simp only [mem_nazarovUniqueUnion_iff, mem_nazarovUniqueFlap_iff]
    exact exists_congr fun k ↦ and_congr (hflap_eq k)
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦ not_congr (hflap_eq j))
  have hsub1 : nazarovUniqueUnion r g ⊆
      nazarovUniqueUnion r g' ∪ (nazarovFlap r (g i) ∪ nazarovFlap r (g' i)) := fun x hx ↦ by
    by_cases h : x ∈ nazarovFlap r (g i) ∪ nazarovFlap r (g' i)
    · exact Or.inr h
    · rw [Set.mem_union, not_or] at h
      exact Or.inl ((hexAgree x h.1 h.2).1 hx)
  have hsub2 : nazarovUniqueUnion r g' ⊆
      nazarovUniqueUnion r g ∪ (nazarovFlap r (g i) ∪ nazarovFlap r (g' i)) := fun x hx ↦ by
    by_cases h : x ∈ nazarovFlap r (g i) ∪ nazarovFlap r (g' i)
    · exact Or.inr h
    · rw [Set.mem_union, not_or] at h
      exact Or.inl ((hexAgree x h.1 h.2).2 hx)
  have hb1 : gaussianVol (nazarovUniqueUnion r g) ≤
      gaussianVol (nazarovUniqueUnion r g') +
        (gaussianVol (nazarovFlap r (g i)) + gaussianVol (nazarovFlap r (g' i))) :=
    (gaussianVol_mono hsub1).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  have hb2 : gaussianVol (nazarovUniqueUnion r g') ≤
      gaussianVol (nazarovUniqueUnion r g) +
        (gaussianVol (nazarovFlap r (g i)) + gaussianVol (nazarovFlap r (g' i))) :=
    (gaussianVol_mono hsub2).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem nazarovRadius_shell_tail_eventually {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      1 - stdPhi (nazarovRadius n (nazarovDefaultN n) c₁ /
        (√(n : ℝ) + 10 * √(√(n : ℝ)))) ≤ (2 : ℝ) ^ (-3 * √(n : ℝ) / 4) := by
  obtain ⟨htend_2, htend_inv⟩ := tendsto_two_rpow_sqrt_and_neg
  have hev_c1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁ :=
    htend_inv.eventually (ge_mem_nhds hc₁)
  have hev_72 : ∀ᶠ n : ℕ in atTop, 72 * c₁ ≤ (2 : ℝ) ^ √(n : ℝ) :=
    htend_2.eventually (eventually_ge_atTop (72 * c₁))
  have hlogr : Tendsto (fun n : ℕ ↦
      Real.log (nazarovRadius n (nazarovDefaultN n) c₁) / √(n : ℝ)) atTop (𝓝 0) := by
    have hln_div_sn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
      have hsn := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero' ?_ ?_ (by
        simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsn)).const_mul 4)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
        have h4 := Real.add_one_le_exp (√(√(n : ℝ)))
        have hsq1 := mul_self_le_mul_self (Real.sqrt_nonneg _)
          (by linarith [Real.sqrt_nonneg √(n : ℝ)] : √(√(n : ℝ)) ≤ Real.exp (√(√(n : ℝ))))
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), ← Real.exp_add, ← two_mul] at hsq1
        have hsq2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq1
        rw [Real.mul_self_sqrt hn_pos.le, ← Real.exp_add,
          show 2 * √(√(n : ℝ)) + 2 * √(√(n : ℝ)) = 4 * √(√(n : ℝ)) by ring] at hsq2
        have hlog_le := Real.log_le_log hn_pos hsq2
        rw [Real.log_exp] at hlog_le
        calc Real.log (n : ℝ) / √(n : ℝ) ≤ (4 * √(√(n : ℝ))) / √(n : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hsn_pos.le
          _ = 4 * (√(√(n : ℝ)))⁻¹ := by
              have hsq4 : √(√(n : ℝ)) * √(√(n : ℝ)) = √(n : ℝ) :=
                Real.mul_self_sqrt hsn_pos.le
              have hsn4_ne : √(√(n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hsn_pos).ne'
              field_simp
              linarith [hsq4]
    have hconst_sn : Tendsto (fun n : ℕ ↦ Real.log 6 / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum_sn : Tendsto (fun n : ℕ ↦ Real.log 6 / √(n : ℝ) +
        2 * (Real.log (n : ℝ) / √(n : ℝ))) atTop (𝓝 0) := by
      simpa using hconst_sn.add (hln_div_sn.const_mul 2)
    refine squeeze_zero' ?_ ?_ hsum_sn
    · filter_upwards [eventually_ge_atTop (90000 : ℕ), hev_c1, hev_72] with n hn _ h72
      have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (nazarovDefaultN n : ℝ) := Nat.le_ceil _
      have hz2 := two_lt_nazarovRadius_div_sqrt (by omega : 1 ≤ n) hc₁ (h72.trans hceil_lb)
      have hsn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
      have hr_gt1 : 1 ≤ nazarovRadius n (nazarovDefaultN n) c₁ := by
        have hsn_pos : 0 < √(n : ℝ) := by positivity
        have := mul_lt_mul_of_pos_right hz2 hsn_pos
        rw [div_mul_cancel₀ _ hsn_pos.ne'] at this; nlinarith
      exact div_nonneg (Real.log_nonneg hr_gt1) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop (90000 : ℕ), hev_c1, hev_72] with n hn hc1 h72
      set N := nazarovDefaultN n
      have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
      have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) :=
        Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
      have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
        dsimp [N, nazarovDefaultN]
        linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ √(n : ℝ))).le]
      have hr_pos : 0 < nazarovRadius n N c₁ :=
        nazarovRadius_pos (by omega : 1 ≤ n) hc₁ (by linarith [h72.trans hceil_lb])
      have hr_sq := nazarovRadius_sq_le_six_mul_sqrt hn hc₁ hc1 hceil_ub (h72.trans hceil_lb)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hsn_le_n : √(n : ℝ) ≤ n := by
        rw [Real.sqrt_le_iff]
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact ⟨hn_pos.le, by nlinarith⟩
      have hr_le : nazarovRadius n N c₁ ≤ 6 * (n : ℝ) ^ 2 := by
        refine (sq_le_sq₀ hr_pos.le (by positivity)).1 ?_
        have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        calc nazarovRadius n N c₁ ^ 2
            ≤ 6 * (n : ℝ) * √(n : ℝ) := hr_sq
          _ ≤ 6 * (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hsn_le_n (by positivity)
          _ = 6 * (n : ℝ) ^ 2 := by ring
          _ ≤ (6 * (n : ℝ) ^ 2) * (6 * (n : ℝ) ^ 2) := by
              have : 1 ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
              nlinarith
          _ = (6 * (n : ℝ) ^ 2) ^ 2 := (sq _).symm
      have hlog_r := Real.log_le_log hr_pos hr_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_r
      have := div_le_div_of_nonneg_right hlog_r (Real.sqrt_nonneg (n : ℝ))
      linarith [show (Real.log 6 + ↑(2 : ℕ) * Real.log (n : ℝ)) / √(n : ℝ) =
        Real.log 6 / √(n : ℝ) + 2 * (Real.log (n : ℝ) / √(n : ℝ)) by push_cast; ring]
  have hconst_c1 : Tendsto (fun n : ℕ ↦ |Real.log ((3 / 4) / c₁)| / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1600000000 : ℕ), hev_c1, hev_72,
    hlogr.eventually (gt_mem_nhds (by positivity : 0 < (1 / 16) * Real.log 2)),
    hconst_c1.eventually (gt_mem_nhds (by positivity : 0 < (1 / 16) * Real.log 2))]
    with n hn hc1 h72 hlr hlc
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_ge : (40000 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (1600000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsn4_ge : (200 : ℝ) ≤ √(√(n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hlow := nazarovRadius_sq_lower hn1 hc₁ (h72.trans hceil_lb)
  have hsqrt_ge1 : 1 ≤ √((n : ℝ) / (2 * π)) := by
    rw [Real.one_le_sqrt, one_le_div (by positivity)]
    have : (1600000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.pi_lt_d2]
  have harg_ge : ((3 / 4) / c₁) * (2 : ℝ) ^ √(n : ℝ) ≤
      (3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) := by
    calc ((3 / 4) / c₁) * (2 : ℝ) ^ √(n : ℝ)
        ≤ ((3 / 4) / c₁) * (N : ℝ) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hceil_lb (by positivity)
      _ ≤ ((3 / 4) * ((N : ℝ) / c₁)) * √((n : ℝ) / (2 * π)) := by
          rw [show (3 / 4) / c₁ * (N : ℝ) = (3 / 4) * ((N : ℝ) / c₁) by ring]
          exact mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
  have hlog_lb : Real.log ((3 / 4) / c₁) + √(n : ℝ) * Real.log 2 ≤
      Real.log ((3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) := by
    have := Real.log_le_log (by positivity) harg_ge
    rwa [Real.log_mul (by positivity) (by positivity),
      Real.rpow_def_of_pos two_pos, Real.log_exp, mul_comm (Real.log 2)] at this
  have hr2_lb : (7 / 8) * √(n : ℝ) * Real.log 2 ≤ r ^ 2 / (2 * (n : ℝ)) := by
    have h1 : Real.log r < (1 / 16) * Real.log 2 * √(n : ℝ) :=
      (div_lt_iff₀ (by positivity)).1 hlr
    have h2 : |Real.log ((3 / 4) / c₁)| < (1 / 16) * Real.log 2 * √(n : ℝ) :=
      (div_lt_iff₀ (by positivity)).1 hlc
    linarith [neg_abs_le (Real.log ((3 / 4) / c₁))]
  set B : ℝ := √(n : ℝ) + 10 * √(√(n : ℝ))
  have hB_pos : 0 < B := by positivity
  have hB_sq : B ^ 2 ≤ (7 / 6) * (n : ℝ) := by
    have h10 : 10 * √(√(n : ℝ)) ≤ (1 / 20) * √(n : ℝ) := by
      have hsq4 : √(√(n : ℝ)) * √(√(n : ℝ)) = √(n : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith
    have hB_le : B ≤ (21 / 20) * √(n : ℝ) := by dsimp [B]; linarith
    have hsq := mul_self_le_mul_self hB_pos.le hB_le
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc B ^ 2 = B * B := sq B
      _ ≤ (21 / 20 * √(n : ℝ)) * (21 / 20 * √(n : ℝ)) := hsq
      _ = (441 / 400) * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ ≤ (7 / 6) * (n : ℝ) := by rw [hsn2]; nlinarith
  have hz_ge1 : 1 ≤ r / B := by
    rw [one_le_div hB_pos]
    have h1 : B ^ 2 ≤ r ^ 2 := by
      have hln2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le two_pos]
        have h := Real.exp_one_lt_d9
        have hsq := Real.exp_add (1 / 2) (1 / 2)
        by_contra hnot
        push Not at hnot
        have := mul_lt_mul'' hnot hnot two_pos.le two_pos.le
        rw [← hsq, add_halves] at this
        linarith
      have hr2_ge : (7 / 4) * √(n : ℝ) * Real.log 2 * (n : ℝ) ≤ r ^ 2 := by
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).1 hr2_lb
        linarith
      have hprod_ge : (7 / 6 : ℝ) ≤ (7 / 4) * √(n : ℝ) * Real.log 2 := by nlinarith
      nlinarith
    exact (sq_le_sq₀ hB_pos.le
      (nazarovRadius_pos hn1 hc₁ (by linarith [h72.trans hceil_lb])).le).1 h1
  have hmills := gaussian_tail_le_mills (r := r / B) (by linarith)
  have hcoef_le1 : (√(2 * π))⁻¹ * (1 / (r / B)) ≤ 1 := by
    have hpi : 1 ≤ √(2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_d2])
    calc (√(2 * π))⁻¹ * (1 / (r / B))
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hpi)
          (div_le_one_of_le₀ hz_ge1 (by positivity)) (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hexp_bound : -(r / B) ^ 2 / 2 ≤ -(3 / 4) * √(n : ℝ) * Real.log 2 := by
    have h3 : ((7 / 8) * √(n : ℝ) * Real.log 2) * (2 * (n : ℝ)) ≤ r ^ 2 :=
      (le_div_iff₀ (by positivity)).1 hr2_lb
    have h4 : ((3 / 4) * √(n : ℝ) * Real.log 2) * (2 * B ^ 2) ≤ r ^ 2 := by
      calc ((3 / 4) * √(n : ℝ) * Real.log 2) * (2 * B ^ 2)
          ≤ ((3 / 4) * √(n : ℝ) * Real.log 2) * (2 * ((7 / 6) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((7 / 8) * √(n : ℝ) * Real.log 2) * (2 * (n : ℝ)) := by ring
        _ ≤ r ^ 2 := h3
    have h5 : (3 / 4) * √(n : ℝ) * Real.log 2 ≤ (r / B) ^ 2 / 2 := by
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      simpa [mul_comm (B ^ 2) 2] using h4
    linarith
  calc 1 - stdPhi (r / B)
      ≤ 1 * Real.exp (-(r / B) ^ 2 / 2) :=
        hmills.trans (mul_le_mul_of_nonneg_right hcoef_le1 (Real.exp_pos _).le)
    _ ≤ Real.exp (-(3 / 4) * √(n : ℝ) * Real.log 2) := by
        rw [one_mul]; exact Real.exp_le_exp.2 hexp_bound
    _ = (2 : ℝ) ^ (-3 * √(n : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos two_pos]; congr 1; ring

/-- **Lemma 10 (`lemma:concentration`, `nazarov.tex:239-243`)**:
for $N = \lceil 2^{\sqrt{n}} \rceil$ and any constant $c_1 > 0$, with probability $1 - o(1)$ over
$\boldsymbol{B} \sim \mathrm{Naz}(r, N)$ we have
$\mathrm{Vol}\!\left(\bigsqcup_{i \in [N]} \boldsymbol{U}_i\right) \ge 0.9 \cdot
\mathbb{E}_{\boldsymbol{B} \sim \mathrm{Naz}(r, N)}\!\left[\mathrm{Vol}\!\left(\bigsqcup_{i \in [N]}
\boldsymbol{U}_i\right)\right]$. -/
theorem nazarovUniqueUnion_concentration {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun n : ℕ ↦
      (nazarovDraw n (nazarovDefaultN n)).real
        {g | (9 / 10 : ℝ) *
          (∫ g', gaussianVol
            (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g')
            ∂nazarovDraw n (nazarovDefaultN n)) ≤
          gaussianVol (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g)})
      atTop (𝓝 1) := by
  suffices hfail : Tendsto (fun n : ℕ ↦
      (nazarovDraw n (nazarovDefaultN n)).real
        {g | gaussianVol (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g) <
          (9 / 10 : ℝ) *
            (∫ g', gaussianVol
              (nazarovUniqueUnion (nazarovRadius n (nazarovDefaultN n) c₁) g')
              ∂nazarovDraw n (nazarovDefaultN n))})
      atTop (𝓝 0) by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    set r := nazarovRadius n (nazarovDefaultN n) c₁
    set μ := ∫ g', gaussianVol (nazarovUniqueUnion r g') ∂nazarovDraw n (nazarovDefaultN n)
    have hm : MeasurableSet {g | (9 / 10 : ℝ) * μ ≤ gaussianVol (nazarovUniqueUnion r g)} :=
      measurableSet_le measurable_const
        (measurable_gaussianVol_nazarovUniqueUnion n (nazarovDefaultN n) r)
    have hcompl : {g : Fin (nazarovDefaultN n) → Euc n |
        gaussianVol (nazarovUniqueUnion r g) < (9 / 10 : ℝ) * μ} =
        ({g : Fin (nazarovDefaultN n) → Euc n |
          (9 / 10 : ℝ) * μ ≤ gaussianVol (nazarovUniqueUnion r g)})ᶜ := by
      ext g; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub hm]; ring
  obtain ⟨htend_2, htend_inv⟩ := tendsto_two_rpow_sqrt_and_neg
  set μ_lb : ℝ := (1 / 40000 : ℝ) * Real.exp (-2000) * c₁ * Real.exp (-2 * c₁)
  have hμ_lb_pos : 0 < μ_lb := by positivity
  have hexp8_zero : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-8 * √(n : ℝ))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun n : ℕ ↦ -8 * √(n : ℝ)) atTop atBot :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_neg
        (by norm_num : (-8 : ℝ) < 0) tendsto_const_nhds).congr fun x ↦ by
          dsimp only [Function.comp_apply]; ring
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul 2
  have hexp_mcd_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-((μ_lb / 20) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2))) atTop (𝓝 0) := by
    have ht_rpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (√(n : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
    have hneg_lt : -((μ_lb / 20) ^ 2 / 8) < 0 := neg_lt_zero.2 (by positivity)
    have hbot : Tendsto (fun n : ℕ ↦ -((μ_lb / 20) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2))
        atTop atBot :=
      (ht_rpow.atTop_mul_neg hneg_lt tendsto_const_nhds).congr fun _ ↦ by ring
    exact Real.tendsto_exp_atBot.comp hbot
  have hsum_zero : Tendsto (fun n : ℕ ↦
      2 * Real.exp (-8 * √(n : ℝ)) +
        Real.exp (-((μ_lb / 20) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2))) atTop (𝓝 0) := by
    simpa using hexp8_zero.add hexp_mcd_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  have hev_c1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-√(n : ℝ)) ≤ c₁ :=
    htend_inv.eventually (ge_mem_nhds hc₁)
  have hev_72 : ∀ᶠ n : ℕ in atTop, 72 * c₁ ≤ (2 : ℝ) ^ √(n : ℝ) :=
    htend_2.eventually (eventually_ge_atTop (72 * c₁))
  have hev_exp8 : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-8 * √(n : ℝ)) ≤ μ_lb / 20 :=
    hexp8_zero.eventually (ge_mem_nhds (by positivity : 0 < μ_lb / 20))
  have hev_r_tail := nazarovRadius_shell_tail_eventually hc₁
  filter_upwards [eventually_ge_atTop (90000 : ℕ), hev_c1, hev_72, hev_exp8, hev_r_tail]
    with n hn hc1 h72 hexp8 hrtail
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  set B : ℝ := √(n : ℝ) + 10 * √(√(n : ℝ))
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) := Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
  have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
    dsimp [N, nazarovDefaultN]
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ √(n : ℝ))).le]
  have hr_pos : 0 < r := nazarovRadius_pos hn1 hc₁ (by linarith [h72.trans hceil_lb])
  set μ := ∫ g', gaussianVol (nazarovUniqueUnion r g') ∂nazarovDraw n N
  have hμ_ge : μ_lb ≤ μ :=
    expected_vol_nazarovUniqueUnion_lb hn hc₁ hc1 hceil_ub (h72.trans hceil_lb)
  let Bad : Set (Fin N → Euc n) := ⋃ i ∈ (univ : Finset (Fin N)), {g | B < ‖g i‖}
  have hBadm : MeasurableSet Bad :=
    Finset.measurableSet_biUnion _ fun i _ ↦
      measurableSet_lt measurable_const (measurable_norm.comp (measurable_pi_apply i))
  have hBad_prob : (nazarovDraw n N).real Bad ≤ 2 * Real.exp (-8 * √(n : ℝ)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hi_prob : ∀ i : Fin N, (nazarovDraw n N).real {g | B < ‖g i‖} ≤
        Real.exp (-9 * √(n : ℝ)) := fun i ↦ by
      have hproj : (nazarovDraw n N).real {g | B < ‖g i‖} =
          (gaussianMeasure n).real {v : Euc n | B < ‖v‖} := by
        have hpre : {g : Fin N → Euc n | B < ‖g i‖} = (fun g ↦ g i) ⁻¹' {v | B < ‖v‖} := rfl
        rw [nazarovDraw_eq_pi, hpre,
          ← (measurePreserving_eval (fun _ : Fin N ↦ gaussianMeasure n) i).measureReal_preimage
            (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet]
      rw [hproj]
      set t : ℝ := 9 * √(n : ℝ)
      have ht_pos : 0 < t := by positivity
      have hsub : {v : Euc n | B < ‖v‖} ⊆
          {v : Euc n | 2 * √((n : ℝ) * t) + 2 * t ≤ ‖v‖ ^ 2 - (n : ℝ)} := fun v hv ↦ by
        have hB_pos : 0 < B := by positivity
        have hsq : B ^ 2 < ‖v‖ ^ 2 := by rw [sq, sq]; exact mul_self_lt_mul_self hB_pos.le hv
        have hB2 : B ^ 2 = (n : ℝ) + 20 * √(n : ℝ) * √(√(n : ℝ)) + 100 * √(n : ℝ) := by
          dsimp [B]
          have h1 : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have h2 : √(√(n : ℝ)) ^ 2 = √(n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
          nlinarith
        have hnt : √((n : ℝ) * t) = 3 * √(n : ℝ) * √(√(n : ℝ)) := by
          dsimp [t]
          rw [show (n : ℝ) * (9 * √(n : ℝ)) = (3 * √(n : ℝ)) ^ 2 * √(n : ℝ) by
            rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        change 2 * √((n : ℝ) * t) + 2 * t ≤ ‖v‖ ^ 2 - (n : ℝ)
        rw [hnt]
        dsimp [t]
        nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg √(n : ℝ)]
      refine (measureReal_mono hsub).trans ?_
      have hlaw : (gaussianMeasure n).map (fun v : Euc n ↦ ‖v‖ ^ 2) =
          TauCeti.Probability.chiSquaredMeasure n := by
        rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
          finrank_euclideanSpace_fin]
      have hpre2 : {v : Euc n | 2 * √((n : ℝ) * t) + 2 * t ≤ ‖v‖ ^ 2 - (n : ℝ)} =
          (fun v : Euc n ↦ ‖v‖ ^ 2) ⁻¹'
            {y : ℝ | 2 * √((n : ℝ) * t) + 2 * t ≤ y - (n : ℝ)} := rfl
      rw [hpre2, ← map_measureReal_apply (by fun_prop)
        (measurableSet_le measurable_const (by fun_prop)), hlaw]
      simpa [t] using chiSquared_upper_tail hn1 ht_pos
    have hsum_le : ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real {g | B < ‖g i‖} ≤
        (N : ℝ) * Real.exp (-9 * √(n : ℝ)) := by
      calc ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real {g | B < ‖g i‖}
          ≤ ∑ _ ∈ (univ : Finset (Fin N)), Real.exp (-9 * √(n : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hi_prob i
        _ = (N : ℝ) * Real.exp (-9 * √(n : ℝ)) := by simp [nsmul_eq_mul]
    have hN_exp : (N : ℝ) ≤ 2 * Real.exp √(n : ℝ) := by
      have hln2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp two_pos]
        linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
      have hrpow : (2 : ℝ) ^ √(n : ℝ) ≤ Real.exp √(n : ℝ) := by
        rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hln2.le
      linarith
    calc ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real {g | B < ‖g i‖}
        ≤ (2 * Real.exp √(n : ℝ)) * Real.exp (-9 * √(n : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hN_exp (Real.exp_pos _).le)
      _ = 2 * Real.exp (-8 * √(n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let G : (Fin N → Euc n) → ℝ :=
    fun g ↦ gaussianVol (nazarovUniqueUnion r (fun i ↦ clampShellVec n (g i)))
  have hGm : Measurable G :=
    (measurable_gaussianVol_nazarovUniqueUnion n N r).comp
      (Measurable.of_eval fun i ↦ (measurable_clampShellVec n).comp (measurable_pi_apply i))
  set osc : ℝ := 2 * (1 - stdPhi (r / B))
  have hosc_nonneg : 0 ≤ osc := mul_nonneg two_pos.le (sub_nonneg.2 (cdf_le_one _ _))
  let oscNN : ℝ≥0 := ⟨osc, hosc_nonneg⟩
  have hoscNN : (oscNN : ℝ) = osc := rfl
  let c_vec : Fin N → ℝ≥0 := fun _ ↦ oscNN
  have hG_bd : ∀ (i : Fin N) (x x' : Fin N → Euc n),
      (∀ l, l ≠ i → x l = x' l) → |G x - G x'| ≤ c_vec i := by
    intro i x x' hagree
    change |gaussianVol (nazarovUniqueUnion r (fun k ↦ clampShellVec n (x k))) -
      gaussianVol (nazarovUniqueUnion r (fun k ↦ clampShellVec n (x' k)))| ≤ osc
    have h1 := abs_gaussianVol_uniqueUnion_sub_le r i
      (fun k ↦ clampShellVec n (x k)) (fun k ↦ clampShellVec n (x' k))
      (fun l hl ↦ by rw [hagree l hl])
    have hv1 := gaussianVol_nazarovFlap_le hr_pos (by positivity : 0 < B)
      (norm_clampShellVec_le n (x i))
    have hv2 := gaussianVol_nazarovFlap_le hr_pos (by positivity : 0 < B)
      (norm_clampShellVec_le n (x' i))
    dsimp [osc]
    linarith
  have hG_agree : ∀ g ∉ Bad, G g = gaussianVol (nazarovUniqueUnion r g) := by
    intro g hg
    have hclamp : (fun i ↦ clampShellVec n (g i)) = g := by
      funext i
      have hle : ‖g i‖ ≤ B := by
        by_contra hgt
        exact hg (mem_biUnion (mem_univ i) (not_le.1 hgt))
      dsimp only [B] at hle
      simp only [clampShellVec, hle, ↓reduceIte]
    simp [G, hclamp]
  have hmean_diff : μ - (nazarovDraw n N).real Bad ≤ ∫ g, G g ∂nazarovDraw n N := by
    have hintG : Integrable G (nazarovDraw n N) :=
      Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]
        exact gaussianVol_le_one _)
    have hintU : Integrable (fun g ↦ gaussianVol (nazarovUniqueUnion r g)) (nazarovDraw n N) :=
      Integrable.of_bound (measurable_gaussianVol_nazarovUniqueUnion n N r).aestronglyMeasurable
        1 (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]
          exact gaussianVol_le_one _)
    have hpt : ∀ g, gaussianVol (nazarovUniqueUnion r g) - Bad.indicator 1 g ≤ G g := fun g ↦ by
      by_cases hg : g ∈ Bad
      · rw [indicator_of_mem hg, Pi.one_apply]
        linarith [show gaussianVol (nazarovUniqueUnion r g) ≤ 1 from measureReal_le_one,
          show 0 ≤ G g from measureReal_nonneg]
      · rw [indicator_of_notMem hg, sub_zero, hG_agree g hg]
    have hmono := integral_mono
      (f := fun g ↦ gaussianVol (nazarovUniqueUnion r g) - Bad.indicator (fun _ ↦ (1 : ℝ)) g)
      (hintU.sub ((integrable_const 1).indicator hBadm)) hintG hpt
    have hsub_i := integral_sub (f := fun g ↦ gaussianVol (nazarovUniqueUnion r g))
      (g := Bad.indicator (fun _ ↦ (1 : ℝ))) hintU ((integrable_const 1).indicator hBadm)
    have hind1 : Bad.indicator (fun _ : Fin N → Euc n ↦ (1 : ℝ)) = Bad.indicator 1 := rfl
    rw [hsub_i, hind1, integral_indicator_one hBadm] at hmono
    exact hmono
  have hmean_ge : (19 / 20 : ℝ) * μ ≤ ∫ g, G g ∂nazarovDraw n N := by
    have hbad_le : (nazarovDraw n N).real Bad ≤ μ / 20 :=
      (hBad_prob.trans hexp8).trans (div_le_div_of_nonneg_right hμ_ge (by norm_num))
    linarith
  have hτ_pos : 0 < μ / 20 := by linarith
  have hindep : iIndepFun (fun (i : Fin N) (g : Fin N → Euc n) ↦ g i) (nazarovDraw n N) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmcd := (mcdiarmid_lower_tail hindep (fun i ↦ (measurable_pi_apply i).aemeasurable)
    hGm c_vec hG_bd hτ_pos).le
  have hsub_fail : {g | gaussianVol (nazarovUniqueUnion r g) < (9 / 10 : ℝ) * μ} ⊆
      Bad ∪ {g | G g < (∫ g', G g' ∂nazarovDraw n N) - μ / 20} := fun g hg ↦ by
    by_cases hbad : g ∈ Bad
    · exact Or.inl hbad
    · right
      change G g < _
      rw [hG_agree g hbad]
      change gaussianVol (nazarovUniqueUnion r g) < _ at hg
      linarith
  have hc_coe : ∀ i : Fin N, (c_vec i : ℝ) = osc := fun _ ↦ rfl
  have hsum_c_eq : ∑ i : Fin N, (c_vec i : ℝ) ^ 2 = (N : ℝ) * osc ^ 2 := by
    simp_rw [hc_coe]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_c_ub : ∑ i : Fin N, (c_vec i : ℝ) ^ 2 ≤ 8 * (2 : ℝ) ^ (-√(n : ℝ) / 2) := by
    have hosc_ub : osc ≤ 2 * (2 : ℝ) ^ (-3 * √(n : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hrtail two_pos.le
    calc ∑ i : Fin N, (c_vec i : ℝ) ^ 2
        = (N : ℝ) * osc ^ 2 := hsum_c_eq
      _ ≤ (2 * (2 : ℝ) ^ √(n : ℝ)) * (2 * (2 : ℝ) ^ (-3 * √(n : ℝ) / 4)) ^ 2 :=
          mul_le_mul hceil_ub (pow_le_pow_left₀ hosc_nonneg hosc_ub 2) (sq_nonneg _) (by positivity)
      _ = 8 * ((2 : ℝ) ^ √(n : ℝ) * ((2 : ℝ) ^ (-3 * √(n : ℝ) / 4)) ^ 2) := by ring
      _ = 8 * (2 : ℝ) ^ (-√(n : ℝ) / 2) := by
          rw [sq, ← mul_assoc ((2 : ℝ) ^ √(n : ℝ)), ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos]
          congr 2; ring
  have hexp_mcd_le : Real.exp (-(μ / 20) ^ 2 / ∑ i : Fin N, (c_vec i : ℝ) ^ 2) ≤
      Real.exp (-((μ_lb / 20) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2)) := by
    have hN1 : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hceil_lb
      linarith
    have hlt1 : stdPhi (r / B) < 1 :=
      cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (r / B)
    have hosc_pos : 0 < osc := by dsimp [osc]; linarith
    have hs_pos : 0 < ∑ i : Fin N, (c_vec i : ℝ) ^ 2 := by
      rw [hsum_c_eq]
      exact mul_pos (Nat.cast_pos.2 hN1) (sq_pos_of_pos hosc_pos)
    apply Real.exp_le_exp.2
    have hτ_sq : (μ_lb / 20) ^ 2 ≤ (μ / 20) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hμ_ge (by norm_num)) 2
    have h1 : (μ_lb / 20) ^ 2 / (8 * (2 : ℝ) ^ (-√(n : ℝ) / 2)) ≤
        (μ / 20) ^ 2 / ∑ i : Fin N, (c_vec i : ℝ) ^ 2 :=
      div_le_div₀ (sq_nonneg _) hτ_sq hs_pos hsum_c_ub
    have h2 : (μ_lb / 20) ^ 2 / (8 * (2 : ℝ) ^ (-√(n : ℝ) / 2)) =
        ((μ_lb / 20) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
      congr 2; ring
    rw [neg_div, neg_mul]
    linarith
  calc (nazarovDraw n N).real {g | gaussianVol (nazarovUniqueUnion r g) < (9 / 10 : ℝ) * μ}
      ≤ (nazarovDraw n N).real (Bad ∪ {g | G g < (∫ g', G g' ∂nazarovDraw n N) - μ / 20}) :=
        measureReal_mono hsub_fail
    _ ≤ (nazarovDraw n N).real Bad +
          (nazarovDraw n N).real {g | G g < (∫ g', G g' ∂nazarovDraw n N) - μ / 20} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-8 * √(n : ℝ)) +
          Real.exp (-((μ_lb / 20) ^ 2 / 8) * (2 : ℝ) ^ (√(n : ℝ) / 2)) :=
        add_le_add hBad_prob (hmcd.trans hexp_mcd_le)

end Papers.arxiv_2410_17958
