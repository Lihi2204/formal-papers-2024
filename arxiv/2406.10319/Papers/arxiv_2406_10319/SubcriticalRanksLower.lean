module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.PartialMatchingBounds
import Papers.arxiv_2406_10319.RankGenerating
import Papers.arxiv_2406_10319.RankTailBounds
import Papers.arxiv_2406_10319.SubcriticalMatchingSize
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subcritical Matching-Size Window and Lower Total-Rank Bound (Theorem 4 (i))

Formalizes the subcritical partial-matching size window `subcriticalWindow` and Theorem 4 Part (i)
(`arXiv:2406.10319`, Section 1.4, lines 700–830): `subcriticalWindow`, its uniform window
estimates, `minTotalRankLeft_subcritical_lowerTail`, and
`HasConstrainedModelLaw.minTotalRankLeft_subcritical_lowerTail`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Elementary Asymptotic Helpers -/

private lemma tendsto_mul_p_atTop {c : ℝ} (hc0 : 0 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
  refine (Tendsto.const_mul_atTop hc0 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n _ hpn
  dsimp only [Function.comp_def]; rw [hpn]; field_simp [(by positivity : (n : ℝ) ≠ 0)]

private lemma log_gt_two_of_ge_eight {n : ℕ} (hn : 8 ≤ n) : 2 < Real.log n := by
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2)
    (by nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1, he2, hnr])

private lemma sqrt_mul_p_eq {c r : ℝ} (hc0 : 0 < c) {n : ℕ} (hn : 8 ≤ n)
    (hpn : r = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Real.sqrt ((n : ℝ) * r) = Real.sqrt c * Real.log n := by
  rw [show (n : ℝ) * r = c * (Real.log n) ^ 2 by
      rw [hpn]; field_simp [(by positivity : (n : ℝ) ≠ 0)],
    Real.sqrt_mul hc0.le, Real.sqrt_sq (by linarith only [log_gt_two_of_ge_eight hn])]

/-! ### 2. Subcritical Matching-Size Window and Uniform Bounds -/

/-- Subcritical matching-size window `S(n)` of integers `ℓ ≤ n` satisfying
`n - 3 log(np) / p < ℓ < n - n^{1 - √c} / log^2 n`. -/
noncomputable def subcriticalWindow (c : ℝ) (p : ℕ → unitInterval) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun ℓ : ℕ ↦
    (n : ℝ) - 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) < (ℓ : ℝ) ∧
    (ℓ : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2

/-- Unapplied definitional expansion of `subcriticalWindow`. -/
theorem subcriticalWindow_def (c : ℝ) (p : ℕ → unitInterval) (n : ℕ) :
    subcriticalWindow c p n = (Finset.range (n + 1)).filter fun ℓ : ℕ ↦
      (n : ℝ) - 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) < (ℓ : ℝ) ∧
      (ℓ : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 := by rfl

/-- Membership characterization for `subcriticalWindow`. -/
@[simp, grind =]
theorem mem_subcriticalWindow_iff (c : ℝ) (p : ℕ → unitInterval) (n ℓ : ℕ) :
    ℓ ∈ subcriticalWindow c p n ↔
      ℓ ≤ n ∧ (n : ℝ) - 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) < (ℓ : ℝ) ∧
      (ℓ : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 := by
  rw [subcriticalWindow_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Every element of `subcriticalWindow c p n` is at most `n`. -/
theorem subcriticalWindow_le (c : ℝ) (p : ℕ → unitInterval) {n ℓ : ℕ}
    (hℓ : ℓ ∈ subcriticalWindow c p n) : ℓ ≤ n :=
  (mem_subcriticalWindow_iff c p n ℓ).mp hℓ |>.1

/-- In the subcritical regime `0 < c < 1` with `p(n) = c log^2 n / n`, `partialStableSize` lies
in `subcriticalWindow c p n` with high probability. -/
theorem prob_not_mem_subcriticalWindow_tendsto_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ∉ subcriticalWindow c p n}) atTop (𝓝 0) := by
  have hlow := partialStableSize_lowerTail_superPoly (γ := 3) (by norm_num)
    (tendsto_mul_p_atTop hc0 hp) 0
  simp only [Real.rpow_zero, one_mul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hlow.add (partialStableSize_upperTail_tendsto_zero hc0.le hc1
      (hp.mono fun _ h ↦ h.le))) (fun _ ↦ measureReal_nonneg) fun n ↦
    (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, mem_subcriticalWindow_iff, not_and, not_lt] at hz
  exact (le_or_gt (partialStableSize (Function.curry z.1) _ _ : ℝ) _).elim Or.inl fun h1 ↦
    Or.inr (hz (partialStableSize_le (Function.curry z.1) _ _) h1)

/-- Uniform squared binomial upper bound on `subcriticalWindow`: for `0 < c < 1` and
`p(n) = c log^2 n / n`, eventually every `ℓ ∈ subcriticalWindow c p n` satisfies
`(n.choose ℓ : ℝ)^2 ≤ exp (2 (n - ℓ) (√(np) + 2 log log n + 1))`. -/
theorem choose_sq_le_exp_subcriticalWindow {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ ∈ subcriticalWindow c p n,
      (n.choose ℓ : ℝ) ^ 2 ≤ Real.exp (2 * ((n - ℓ : ℕ) : ℝ) *
        (Real.sqrt ((n : ℝ) * (p n : ℝ)) + 2 * Real.log (Real.log n) + 1)) := by
  filter_upwards [eventually_ge_atTop 8, hp] with n hn8 hpn ℓ hℓS
  obtain ⟨hℓn, _, hℓ_ub⟩ := (mem_subcriticalWindow_iff c p n ℓ).mp hℓS
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
  set j := n - ℓ
  have hj_lb : (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 < (j : ℝ) := by
    linarith only [hℓ_ub, (Nat.cast_sub hℓn : (j : ℝ) = n - ℓ)]
  have hj_pos : (0 : ℝ) < j := lt_trans (by positivity) hj_lb
  have hch_le : (n.choose ℓ : ℝ) ^ 2 ≤ Real.exp (2 * j * Real.log (Real.exp 1 * n / j)) := by
    rw [← Nat.choose_symm hℓn]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (choose_le_exp_mul_log (by exact_mod_cast hj_pos) (Nat.sub_le n ℓ)) 2).trans_eq ?_
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hdiv_le : Real.exp 1 * n / j ≤ Real.exp 1 * (n : ℝ) ^ Real.sqrt c * (Real.log n) ^ 2 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hj_lb.le).trans_eq ?_
    have hrpow : (n : ℝ) / (n : ℝ) ^ (1 - Real.sqrt c) = (n : ℝ) ^ Real.sqrt c := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn_pos]; congr 1; ring
    rw [div_div_eq_mul_div, show Real.exp 1 * (n : ℝ) * (Real.log n) ^ 2 /
      (n : ℝ) ^ (1 - Real.sqrt c) = Real.exp 1 * ((n : ℝ) / (n : ℝ) ^ (1 - Real.sqrt c)) *
        (Real.log n) ^ 2 by ring, hrpow]
  have h1 := Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hn_pos) hj_pos) hdiv_le
  rw [Real.log_mul (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hn_pos _)).ne'
      (pow_ne_zero 2 hlog_pos.ne'), Real.log_mul (Real.exp_pos 1).ne'
      (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_exp, Real.log_rpow hn_pos, Real.log_pow] at h1
  rw [sqrt_mul_p_eq hc0 hn8 hpn]; push_cast at h1
  exact hch_le.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)))

/-- Uniform asymptotic bounds on `ℓ ∈ subcriticalWindow c p n` for any `δ > 0`. -/
theorem subcriticalWindow_uniform_bounds {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (0 < (p n : ℝ) ∧ 4 ≤ n ∧ Real.sqrt ((n : ℝ) * (p n : ℝ)) = Real.sqrt c * Real.log n) ∧
      ∀ ℓ ∈ subcriticalWindow c p n,
        4 ≤ ℓ ∧ (n : ℝ) / 2 ≤ (ℓ : ℝ) ∧ (1 - δ) * (n : ℝ) ≤ (ℓ : ℝ) ∧ 1 ≤ n - ℓ ∧
        (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 < ((n - ℓ : ℕ) : ℝ) ∧
        ((n - ℓ : ℕ) : ℝ) ≤ δ * (n : ℝ) ∧
        (p n : ℝ) * ((n - ℓ : ℕ) : ℝ) ≤ δ * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by
  have hp_top := tendsto_mul_p_atTop hc0 hp
  have hlog_sqrt : Tendsto (fun n : ℕ ↦
      3 * Real.log ((n : ℝ) * (p n : ℝ)) / Real.sqrt ((n : ℝ) * (p n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ).tendsto_div_nhds_zero.comp hp_top).const_mul 3).congr' (Eventually.of_forall fun n ↦ by
        dsimp only [Function.comp_def]; rw [Real.sqrt_eq_rpow]; ring)
  filter_upwards [eventually_ge_atTop 8, hp, hp_top.eventually_ge_atTop 1,
    (partialStableSize_unmatched_littleO 3 hp_top).eventually_le_const
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ),
    hlog_sqrt.eventually_le_const hδ] with n hn8 hpn hnp1 hdef_bd hsqrt_bd
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
  have hp_pos : 0 < (p n : ℝ) := by rw [hpn]; positivity
  refine ⟨⟨hp_pos, by omega, sqrt_mul_p_eq hc0 hn8 hpn⟩, fun ℓ hℓS ↦ ?_⟩
  obtain ⟨hℓn, hℓ_lb, hℓ_ub⟩ := (mem_subcriticalWindow_iff c p n ℓ).mp hℓS
  set j := n - ℓ; have hj_eq : (j : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓn
  have hj_gt : (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 < (j : ℝ) := by
    linarith only [hℓ_ub, hj_eq]
  have hj_pos : (0 : ℝ) < j := lt_trans (by positivity) hj_gt
  have hj_lt : (j : ℝ) < 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) := by
    linarith only [hℓ_lb, hj_eq]
  have hj_min : (j : ℝ) ≤ min (1 / 2 : ℝ) δ * n :=
    hj_lt.le.trans ((div_le_iff₀ hn_pos).mp hdef_bd)
  have hj_δ : (j : ℝ) ≤ δ * n :=
    hj_min.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
  have hℓ_half : (n : ℝ) / 2 ≤ ℓ := by
    linarith only [hj_eq,
      hj_min.trans (mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) δ) hn_pos.le)]
  have hn8_r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  exact ⟨by exact_mod_cast (show (4 : ℝ) ≤ ℓ by linarith only [hℓ_half, hn8_r]),
    hℓ_half, by linarith only [hj_eq, hj_δ], by exact_mod_cast hj_pos, hj_gt, hj_δ,
    ((mul_le_mul_of_nonneg_left hj_lt.le hp_pos.le).trans_eq (mul_div_cancel₀ _
      hp_pos.ne')).trans ((div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hnp1]))).mp hsqrt_bd)⟩

/-! ### 3. Deterministic Per-Size Integral Bound (Theorem 4 Part (i)) -/

private theorem lowerTail_term_le {n ℓ k : ℕ} (hn : 4 ≤ n) (_hℓ4 : 4 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hkℓ : ℓ ≤ k) (_hjn : 1 ≤ n - ℓ) (p : unitInterval) (hp_pos : 0 < (p : ℝ))
    (hu₀_lt : (k : ℝ) / (ℓ : ℝ) < (p : ℝ) * (ℓ : ℝ))
    (hmono_bd : ((k : ℝ) / (ℓ : ℝ)) * ((k : ℝ) / (ℓ : ℝ) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ)) ≤
      (p : ℝ) * ((ℓ - 1 : ℕ) : ℝ))
    (hkn : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * Real.log n) :
    (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
      ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          (∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
            (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤
      (n.choose ℓ : ℝ) ^ 2 * (Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 3 *
        Real.exp (-((n - ℓ : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ) +
          ((ℓ - 1 : ℕ) : ℝ) * (p : ℝ) / ((k : ℝ) / (ℓ : ℝ) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ)))) := by
  let j := n - ℓ; let p₀ : ℝ := p; let u₀ : ℝ := (k : ℝ) / ℓ
  have ⟨hℓ1, hn2, hk1⟩ : 1 ≤ ℓ ∧ 2 ≤ n ∧ 1 ≤ k := by omega
  have ⟨hℓ_pos, hn_pos, hk_pos⟩ : (0 : ℝ) < ℓ ∧ (0 : ℝ) < n ∧ (0 : ℝ) < k :=
    ⟨by positivity, by positivity, by positivity⟩
  have hp₀_pos : 0 < p₀ := hp_pos; have hu₀_pos : 0 < u₀ := div_pos hk_pos hℓ_pos
  have hj_eq : (j : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓn
  let B₁ (u : ℝ) := Real.exp 2 * Real.exp (-(j : ℝ) * u) * (kernelF (u + p₀ * j)) ^ ℓ
  let B₂ (u : ℝ) := Real.exp 2 * (kernelF (u₀ + p₀ * j)) ^ ℓ * u₀ ^ ((ℓ : ℤ) - k) *
    Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / ℓ) * u ^ (k - ℓ) * Real.exp (-((n : ℝ) - 1) * u)
  let gTail (u : ℝ) := if u ≤ u₀ then B₁ u else B₂ u
  let Cube : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  let Iy (x : Fin ℓ → ℝ) := ∫ y in Cube,
    (∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ p₀ x y).coeff (m - ℓ)) *
      (∏ i : Fin ℓ, (1 - p₀ * x i) ^ (n - ℓ)) * (∏ j : Fin ℓ, (1 - p₀ * y j) ^ (n - ℓ))
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB1_cont : Continuous B₁ :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      ((continuous_kernelF.comp (continuous_id.add continuous_const)).pow ℓ)
  have hB2_cont : Continuous B₂ := by dsimp only [B₂]; fun_prop
  have hgTail_meas : Measurable gTail :=
    Measurable.ite measurableSet_Iic hB1_cont.measurable hB2_cont.measurable
  have hB1_nn (u : ℝ) : 0 ≤ B₁ u := mul_nonneg (by positivity) (pow_nonneg (kernelF_pos _).le _)
  have hB2_nn {u : ℝ} (hu : 0 ≤ u) : 0 ≤ B₂ u := by
    have := kernelF_pos (u₀ + p₀ * j); dsimp only [B₂]; positivity
  have hgTail_nn (u : ℝ) : 0 ≤ gTail u := by
    dsimp only [gTail]; split_ifs with h
    exacts [hB1_nn u, hB2_nn (lt_trans hu₀_pos (not_le.mp h)).le]
  have hgTail_le_sum {u : ℝ} (hu : 0 ≤ u) : gTail u ≤ B₁ u + B₂ u := by
    dsimp only [gTail]; split_ifs <;> [linarith only [hB2_nn hu]; linarith only [hB1_nn u]]
  have hpt : ∀ x ∈ Cube, Iy x ≤ gTail (p₀ * ∑ i : Fin ℓ, x i) := fun x hx ↦ by
    set u : ℝ := p₀ * ∑ i : Fin ℓ, x i; dsimp only [gTail]; split_ifs with hu
    · refine (rankTail_lower_inner_y_le hℓn hkℓ p hp_pos hx zero_lt_one le_rfl).trans_eq ?_
      dsimp only [B₁, j, u, p₀]; rw [hj_eq, one_zpow, mul_one, one_mul]
      congr 2 <;> [congr 1; congr 1] <;> ring
    · have hu_pos : 0 < u := hu₀_pos.trans (not_le.mp hu)
      refine (rankTail_lower_inner_y_le hℓn hkℓ p hp_pos hx (div_pos hu₀_pos hu_pos)
        ((div_le_one hu_pos).mpr (not_le.mp hu).le)).trans_eq ?_
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg, neg_sub, ← Nat.cast_sub hkℓ, zpow_natCast,
        show -((n : ℝ) - 1 - u₀ / u * ((ℓ : ℝ) - 1)) * p * ∑ i, x i =
          (k : ℝ) * ((ℓ : ℝ) - 1) / ℓ + -((n : ℝ) - 1) * u by
            rw [mul_assoc, show (p : ℝ) * ∑ i, x i = u from rfl]
            dsimp only [u₀]; field_simp [hu_pos.ne', hℓ_pos.ne']; ring, Real.exp_add,
        show (p : ℝ) * (u₀ / u) * ∑ i, x i + (p : ℝ) * ((n - ℓ : ℕ) : ℝ) =
          u₀ + p * ((n - ℓ : ℕ) : ℝ) by
            rw [show (p : ℝ) * (u₀ / u) * ∑ i, x i = (u₀ / u) * u by dsimp only [u]; ring,
              div_mul_cancel₀ _ hu_pos.ne']]
      dsimp only [B₂, j, p₀]; ring
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (ℓ - 1) * gTail u) (Set.Ioo 0 (p₀ * ℓ)) := by
    refine (((continuous_id.pow (ℓ - 1)).mul (hB1_cont.add
        hB2_cont)).continuousOn.integrableOn_Icc.mono Ioo_subset_Icc_self le_rfl).mono'
      ((measurable_id.pow_const (ℓ - 1)).mul hgTail_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (hgTail_nn u))]
    exact mul_le_mul_of_nonneg_left (hgTail_le_sum hu.1.le) (pow_nonneg hu.1.le _)
  have hint_cube_rhs : IntegrableOn (fun x : Fin ℓ → ℝ ↦ gTail (p₀ * ∑ i, x i)) Cube := by
    have hsum_cont : Continuous fun x : Fin ℓ → ℝ ↦ ∑ i, x i := by fun_prop
    have hdom_c : Continuous fun x : Fin ℓ → ℝ ↦ B₁ (p₀ * ∑ i, x i) + B₂ (p₀ * ∑ i, x i) :=
      (hB1_cont.comp (continuous_const.mul hsum_cont)).add
        (hB2_cont.comp (continuous_const.mul hsum_cont))
    refine (hdom_c.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono' (hgTail_meas.comp
      (measurable_const.mul hsum_cont.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x hx
    rw [Real.norm_of_nonneg (hgTail_nn _)]
    exact hgTail_le_sum (mul_nonneg p.2.1 (Finset.sum_nonneg fun i _ ↦ (hx i trivial).1))
  have hx_int_le : ∫ x in Cube, Iy x ≤ ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) *
      ∫ u in Set.Ioo 0 (p₀ * ℓ), u ^ (ℓ - 1) * gTail u :=
    (setIntegral_mono_on (integrableOn_rankTail_lower_cube ℓ k n p₀) hint_cube_rhs
      hmeasCube hpt).trans ((integral_cube_comp_sum_le (f := fun s ↦ gTail (p₀ * s)) hℓ1
      (hgTail_meas.comp (measurable_const.mul measurable_id)) (fun s ↦ hgTail_nn _)
      (integrableOn_Ioo_scale_mul_left hℓ1 hp_pos hint_u)).trans_eq
      (by rw [integral_Ioo_scale_mul_left hℓ1 hp_pos hint_u]; ring))
  have hi₁ : IntegrableOn (fun u ↦ u ^ (ℓ - 1) * gTail u) (Set.Ioc 0 u₀) :=
    hint_u.mono_set fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_lt hu₀_lt⟩
  have hsplit_int : ∫ u in Set.Ioo 0 (p₀ * ℓ), u ^ (ℓ - 1) * gTail u =
      (∫ u in Set.Ioc 0 u₀, u ^ (ℓ - 1) * B₁ u) +
      (∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * B₂ u) := by
    have hdisj : Disjoint (Set.Ioc 0 u₀) (Set.Ioo u₀ (p₀ * ℓ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
    rw [show Set.Ioo 0 (p₀ * ℓ) = Set.Ioc 0 u₀ ∪ Set.Ioo u₀ (p₀ * ℓ) by
          ext u; exact ⟨fun h ↦ (le_or_gt u u₀).imp (fun h1 ↦ ⟨h.1, h1⟩) (fun h1 ↦ ⟨h1, h.2⟩),
            fun h ↦ h.elim (fun a ↦ ⟨a.1, a.2.trans_lt hu₀_lt⟩)
              (fun a ↦ ⟨hu₀_pos.trans a.1, a.2⟩)⟩,
        setIntegral_union hdisj measurableSet_Ioo hi₁
          (hint_u.mono_set fun _ h ↦ ⟨hu₀_pos.trans h.1, h.2⟩)]
    exact congrArg₂ (· + ·)
      (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by dsimp only [gTail]; simp [hu.2])
      (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [gTail]; simp [not_le.mpr hu.1])
  let E : ℝ := (k : ℝ) / n + ((ℓ - 1 : ℕ) : ℝ) * p₀ / (u₀ + p₀ * j)
  have hI₁_le : ∫ u in Set.Ioc 0 u₀, u ^ (ℓ - 1) * B₁ u ≤
      Real.exp 2 * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E) := by
    have hpt1 : ∀ u ∈ Set.Ioc 0 u₀, u ^ (ℓ - 1) * B₁ u ≤ Real.exp 2 * psiKernel ℓ j p₀ u₀ := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      have hupj : 0 < u + p₀ * j :=
        add_pos_of_pos_of_nonneg hu_pos (mul_nonneg hp₀_pos.le (Nat.cast_nonneg j))
      have hpow : u ^ (ℓ - 1) * (kernelF (u + p₀ * j)) ^ ℓ ≤ (u / (u + p₀ * j)) ^ (ℓ - 1) := by
        have := kernelF_pos (u + p₀ * j)
        nth_rw 2 [show ℓ = (ℓ - 1) + 1 by omega]; rw [pow_succ, ← mul_assoc, ← mul_pow]
        refine (mul_le_of_le_one_right (by positivity) (kernelF_le_one hupj.le)).trans ?_
        rw [div_eq_mul_one_div]; gcongr; rw [kernelF_of_ne_zero hupj.ne']
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u + p₀ * j))]) hupj.le
      refine (show u ^ (ℓ - 1) * B₁ u = Real.exp 2 * (Real.exp (-((j : ℝ) * u)) *
          (u ^ (ℓ - 1) * (kernelF (u + p₀ * j)) ^ ℓ)) by
          dsimp only [B₁]; rw [neg_mul]; ring).le.trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans (psiKernel_apply ℓ j p₀ u ▸
          psiKernel_monoOn p.2.1 hu₀_pos hmono_bd hu ⟨hu₀_pos, le_rfl⟩ hu.2))
        (Real.exp_pos 2).le)
    have hmono := setIntegral_mono_on (hi₁.congr_fun (fun u hu ↦ by
      dsimp only [gTail]; simp [hu.2]) measurableSet_Ioc)
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hpt1
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hu₀_pos.le, sub_zero, smul_eq_mul] at hmono
    have hu₀_le_n2 : u₀ ≤ (n : ℝ) ^ 2 := hu₀_lt.le.trans (by nlinarith only [p.2.2,
      (Nat.cast_le.mpr hℓn : (ℓ : ℝ) ≤ n),
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n), hℓ_pos])
    have hpsi_at : psiKernel ℓ j p₀ u₀ ≤ Real.exp (-(j : ℝ) * E) :=
      (psiKernel_at_le p.2.1 hu₀_pos).trans (Real.exp_le_exp.mpr (by
        have hkn_le := div_le_div_of_nonneg_left hk_pos.le hℓ_pos (Nat.cast_le.mpr hℓn)
        dsimp only [E]; nlinarith only [hkn_le, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact hmono.trans ((mul_le_mul hu₀_le_n2 (mul_le_mul_of_nonneg_left hpsi_at
      (Real.exp_pos 2).le) (mul_nonneg (Real.exp_pos 2).le (psiKernel_nonneg p.2.1 hu₀_pos.le))
      (sq_nonneg _)).trans_eq (by ring))
  have hI₂_le : ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * B₂ u ≤
      2 * Real.exp 3 * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E) := by
    have heq_B2 : ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * B₂ u = Real.exp 2 *
        (((kernelF (u₀ + p₀ * j)) ^ ℓ * u₀ ^ ((ℓ : ℤ) - k) *
          Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / ℓ)) *
          ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_; dsimp only [B₂]
      rw [show k - 1 = (ℓ - 1) + (k - ℓ) by omega, pow_add]; ring
    have h1e_le : (1 - Real.exp (-(u₀ + p₀ * j))) ^ ℓ ≤ 1 := pow_le_one₀
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      (by linarith [Real.exp_pos (-(u₀ + p₀ * j))])
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
    have hratio_le : ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k ≤
        (n : ℝ) ^ 2 * Real.exp (-((j : ℝ) * ((k : ℝ) / n))) := by
      have hexp1 : ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k ≤ Real.exp ((k : ℝ) / ((n : ℝ) - 1)) *
          Real.exp (-((j : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)))) :=
        (pow_le_pow_left₀ (by positivity) ((show (ℓ : ℝ) / ((n : ℝ) - 1) =
          1 - ((j : ℝ) - 1) / ((n : ℝ) - 1) by rw [hj_eq]; field_simp [hn1_pos.ne']; ring) ▸
          Real.one_sub_le_exp_neg _) k).trans_eq
          (by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
      exact hexp1.trans (mul_le_mul ((Real.exp_le_exp.mpr hkn).trans_eq (by
        rw [show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]))
        (Real.exp_le_exp.mpr (by
          have hkn_le := div_le_div_of_nonneg_left hk_pos.le hn1_pos (by linarith only [hn_pos])
          linarith only [mul_le_mul_of_nonneg_left hkn_le (Nat.cast_nonneg j)]))
        (Real.exp_pos _).le (by positivity))
    have hupj_le : (1 + p₀ * j / u₀) ^ (-(ℓ : ℤ)) ≤
        Real.exp (-((j : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * p₀ / (u₀ + p₀ * j)))) := by
      have hupj : 0 < u₀ + p₀ * j := by positivity
      rw [zpow_neg, zpow_natCast, ← inv_pow, show (1 + p₀ * j / u₀)⁻¹ =
        1 - p₀ * j / (u₀ + p₀ * j) by field_simp [hu₀_pos.ne', hupj.ne']; ring]
      refine (pow_le_pow_left₀ (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith only [hu₀_pos])
        hupj.le)) (Real.one_sub_le_exp_neg _) ℓ).trans ?_
      rw [← Real.exp_nat_mul, mul_neg]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [show (j : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * p₀ / (u₀ + p₀ * j)) =
        ((ℓ - 1 : ℕ) : ℝ) * (p₀ * j / (u₀ + p₀ * j)) by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le ℓ 1) (by positivity)
    have hgam := mul_le_mul_of_nonneg_left (rankTail_gamma_piece_le (j := j) (p := p₀)
      (a := u₀) (b := p₀ * ℓ) hℓ1 hkℓ hn2 rfl p.2.1 hu₀_pos.le) (Real.exp_pos 2).le
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      h1e_le (by positivity : 0 ≤ 2 * Real.exp 1)) hratio_le (by positivity) (by positivity))
      hupj_le (by positivity) (by positivity)) (Real.exp_pos 2).le
    refine (heq_B2.le.trans (hgam.trans hstep)).trans_eq ?_; dsimp only [E]
    rw [mul_one, show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add, neg_mul, mul_add, neg_add,
      Real.exp_add]; ring
  have hfac_eq : (ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹) = ℓ := by
    rw [← Nat.mul_factorial_pred (by omega : ℓ ≠ 0), Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
  have hp_pow : p₀ ^ ℓ * p₀ ^ (-(ℓ : ℤ)) = 1 := by
    rw [← zpow_natCast p₀ ℓ, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero]
  have hint_nn : 0 ≤ ∫ x in Cube, Iy x := setIntegral_nonneg hmeasCube fun x hx ↦
    setIntegral_nonneg hmeasCube fun y hy ↦ mul_nonneg (mul_nonneg (Finset.sum_nonneg fun m _ ↦
      coeff_rankGenPoly_nonneg p.2 (fun i ↦ hx i trivial) (fun j ↦ hy j trivial) (m - ℓ))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sub_nonneg.mpr (by
        nlinarith [p.2.1, p.2.2, (hx i trivial).1, (hx i trivial).2])) _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (sub_nonneg.mpr (by
        nlinarith [p.2.1, p.2.2, (hy j trivial).1, (hy j trivial).2])) _)
  have hpre : (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ * (1 - p₀) ^ (j ^ 2) ≤
      (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ :=
    mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
  have hint_comb : ∫ x in Cube, Iy x ≤ ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) *
      ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E)) :=
    hx_int_le.trans (mul_le_mul_of_nonneg_left
      (by rw [hsplit_int]; linarith only [hI₁_le, hI₂_le]) (by positivity))
  refine (mul_le_mul hpre hint_comb hint_nn (by positivity)).trans ?_
  rw [show (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ * (((ℓ - 1).factorial : ℝ)⁻¹ *
        p₀ ^ (-(ℓ : ℤ)) * ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 *
          Real.exp (-(j : ℝ) * E))) = (n.choose ℓ : ℝ) ^ 2 *
      ((ℓ.factorial : ℝ) * ((ℓ - 1).factorial : ℝ)⁻¹) * (p₀ ^ ℓ * p₀ ^ (-(ℓ : ℤ))) *
      ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E)) by ring,
    hfac_eq, hp_pow, mul_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hℓn) (by positivity)) (by positivity)).trans_eq (by ring)

/-! ### 4. Theorem 4 Part (i): Lower Tail of `minTotalRankLeft` -/

private lemma exists_subcritical_delta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ((1 - ε) / (1 - δ)) * ((1 - ε) / (1 - δ) + δ) < 1 - 2 * δ ∧
      ε ^ 2 / (2 * (1 - ε)) <
        (1 - ε - δ) + (1 - 2 * δ) / ((1 - ε) / (1 - δ) + δ) - 2 := by
  let f (t : ℝ) := (1 - ε - t) + (1 - 2 * t) / ((1 - ε) / (1 - t) + t) - 2
  let g (t : ℝ) := (1 - 2 * t) - ((1 - ε) / (1 - t)) * ((1 - ε) / (1 - t) + t)
  have hf_cont : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := linarith only [hε0, hε1])
  have hg_cont : ContinuousAt g 0 := by dsimp only [g]; fun_prop (disch := linarith only [hε0, hε1])
  have hf0 : ε ^ 2 / (2 * (1 - ε)) < f 0 := by
    rw [show f 0 = ε ^ 2 / (1 - ε) by dsimp only [f]; field_simp [(sub_pos.mpr hε1).ne']; ring]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hε0) (sub_pos.mpr hε1) (by linarith only [hε1])
  have hg0 : 0 < g 0 := by
    rw [show g 0 = ε * (2 - ε) by dsimp only [g]; ring]; nlinarith only [hε0, hε1]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ((hf_cont.tendsto.eventually
    (lt_mem_nhds hf0)).and ((hg_cont.tendsto.eventually (lt_mem_nhds hg0)).and
      (continuousAt_id.tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))
  have h := hr (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith)
  exact ⟨r / 2, half_pos hr_pos, h.2.2, by dsimp only [g] at h; linarith only [h.2.1], h.1⟩

private lemma tendsto_nat_pow_four_mul_exp_subcritical {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * Real.exp (-(a * (n : ℝ) ^ r / Real.log n)))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (r / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (half_pos hr)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 / r) a ha).comp
      ((tendsto_rpow_atTop (half_pos hr)).comp tendsto_natCast_atTop_atTop))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2, hdiv.eventually_le_const one_pos] with n hn2 hlog_le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow_le : (n : ℝ) ^ (r / 2) ≤ (n : ℝ) ^ r / Real.log n := (le_div_iff₀ hlog_pos).mpr
    ((mul_le_mul_of_nonneg_left (by simpa only [one_mul] using
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlog_le) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hn_pos]; congr 1; ring))
  dsimp only [Function.comp_def]
  rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ (r / 2)) ^ (8 / r) by
    rw [← Real.rpow_mul hn_pos.le, show r / 2 * (8 / r) = ((4 : ℕ) : ℝ) by
      rw [Nat.cast_ofNat]; field_simp [hr.ne']; norm_num, Real.rpow_natCast]]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hpow_le ha.le,
    show a * (n : ℝ) ^ r / Real.log n = a * ((n : ℝ) ^ r / Real.log n) by ring]

/-- Lower-tail bound for `minTotalRankLeft` in the subcritical regime `p(n) = c log^2 n / n`
with `0 < c < 1`: for every `0 < ε < 1`,
`P(Q_n^{(-)} ≤ ⌊(1 - ε) √(p n^3)⌋) → 0`. -/
theorem minTotalRankLeft_subcritical_lowerTail {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ≤
          Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_half, hδ_mono, hδ_gap⟩ := exists_subcritical_delta hε0 hε1
  have h1mδ_pos : 0 < 1 - δ := by linarith only [hδ_half]
  let κ := ε ^ 2 / (4 * (1 - ε)); let C₀ := 2 * (Real.exp 2 + 2 * Real.exp 3)
  have hκ_pos : 0 < κ := by have : 0 < 1 - ε := sub_pos.mpr hε1; positivity
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_mul_p_atTop hc0 hp)
  have hloglog_le : ∀ᶠ n : ℕ in atTop,
      4 * Real.log (Real.log n) + 2 ≤ κ * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsum : Tendsto (fun n : ℕ ↦
        4 * (Real.log (Real.log n) / Real.log n) + 2 / Real.log n) atTop (𝓝 0) := by
      simpa using ((((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
        hlog_top).congr fun _ ↦ by simp [Real.rpow_one]).const_mul 4).add
          (tendsto_const_nhds.div_atTop hlog_top)
    filter_upwards [eventually_ge_atTop 8, hp,
      hsum.eventually_le_const (mul_pos hκ_pos (Real.sqrt_pos.mpr hc0))] with n hn8 hpn hbd
    have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
    rw [sqrt_mul_p_eq hc0 hn8 hpn]
    linarith only [mul_le_mul_of_nonneg_right hbd hlog_pos.le, show (4 * (Real.log (Real.log n) /
      Real.log n) + 2 / Real.log n) * Real.log n = 4 * Real.log (Real.log n) + 2 by
        field_simp [hlog_pos.ne']]
  have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsqrt_c_le1 : Real.sqrt c ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc1.le
  have h1m_c_pos : 0 < 1 - Real.sqrt c :=
    sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hc0.le hc1)
  let decay (n : ℕ) := Real.exp (-(κ * Real.sqrt c * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n))
  let tailTerm (n : ℕ) := (constrainedModelLaw n (p n)).real {z : ModelSpace n |
    partialStableSize (Function.curry z.1) (Function.curry z.2.1)
      (Function.curry z.2.2) ∉ subcriticalWindow c p n} + C₀ * (n : ℝ) ^ 4 * decay n
  let Ev (n : ℕ) : Set (ModelSpace n) := {z | minTotalRankLeft (Function.curry z.1)
    (Function.curry z.2.1) (Function.curry z.2.2) ≤
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}
  have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ (constrainedModelLaw n (p n)).real (Ev n) ∧
      (constrainedModelLaw n (p n)).real (Ev n) ≤ tailTerm n := by
    filter_upwards [eventually_ge_atTop 8, subcriticalWindow_uniform_bounds hc0 hc1 hp hδ_pos,
      choose_sq_le_exp_subcriticalWindow hc0 hc1 hp, hsqrt_top.eventually_ge_atTop 5,
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0)).eventually_le_const hδ_pos, hloglog_le]
      with n hn8 ⟨⟨hp_pos, hn4, hsqrt_np⟩, hwin⟩ hch_win hR5 hn_inv hll_le
    refine ⟨measureReal_nonneg, ?_⟩
    set k := Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))
    set R := Real.sqrt ((n : ℝ) * (p n : ℝ))
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
    have hR_pos : 0 < R := by linarith only [hR5]
    have hnp_eq_R2 : (n : ℝ) * (p n : ℝ) = R ^ 2 :=
      (Real.sq_sqrt (mul_nonneg hn_pos.le (p n).2.1)).symm
    have hsqrt_p3 : Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3) = (n : ℝ) * R := by
      rw [show (p n : ℝ) * (n : ℝ) ^ 3 = ((n : ℝ) * (p n : ℝ)) * (n : ℝ) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hn_pos.le (p n).2.1), Real.sqrt_sq hn_pos.le, mul_comm]
    have hk_ub : (k : ℝ) ≤ (1 - ε) * (n : ℝ) * R := (Nat.floor_le (by
      have : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le; positivity)).trans_eq (by rw [hsqrt_p3]; ring)
    have h1_le_δn : 1 ≤ δ * (n : ℝ) := by
      simpa only [one_div_mul_cancel hn_pos.ne'] using mul_le_mul_of_nonneg_right hn_inv hn_pos.le
    have hkn_lb : (1 - ε - δ) * R < (k : ℝ) / n := by
      have h1 : (1 - ε) * ((n : ℝ) * R) - 1 < (k : ℝ) :=
        hsqrt_p3 ▸ sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      exact (lt_div_iff₀ hn_pos).mpr (by nlinarith only [h1, h1_le_δn, hR5])
    have hkn_ub : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * Real.log n := by
      have hR_le_log : R ≤ Real.log n := hsqrt_np ▸ mul_le_of_le_one_left hlog_pos.le hsqrt_c_le1
      have hn8_r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
      refine (div_le_div₀ (by have : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le; positivity) hk_ub
        (by positivity : 0 < (n : ℝ) / 2) (by linarith only [hn8_r] : (n : ℝ) / 2 ≤ n - 1)).trans ?_
      rw [show (1 - ε) * (n : ℝ) * R / ((n : ℝ) / 2) = 2 * (1 - ε) * R by field_simp [hn_pos.ne']]
      nlinarith only [hε0, hR_pos, hR_le_log]
    let S := subcriticalWindow c p n
    let term (ℓ : ℕ) := if ℓ ≤ k then
      (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * (p n : ℝ) ^ ℓ * (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) *
        ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
            (∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ (p n : ℝ) x y).coeff (m - ℓ)) *
              (∏ i : Fin ℓ, (1 - (p n : ℝ) * x i) ^ (n - ℓ)) *
              (∏ j : Fin ℓ, (1 - (p n : ℝ) * y j) ^ (n - ℓ))
      else 0
    have hprob_le :=
      prob_minTotalRankLeft_le_bound (p n) k S fun _ hℓS ↦ subcriticalWindow_le c p hℓS
    have hterm_uni : ∀ ℓ ∈ S, term ℓ ≤ (Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 3 * decay n := by
      intro ℓ hℓS; dsimp only [term]; split_ifs with hkℓ
      · have hℓn := subcriticalWindow_le c p hℓS
        obtain ⟨hℓ4, _, hℓ_δ, hj1, hj_gt, _, hpj_le⟩ := hwin ℓ hℓS
        have hℓ_pos : (0 : ℝ) < ℓ := by positivity
        have hu₀_ub : (k : ℝ) / ℓ ≤ ((1 - ε) / (1 - δ)) * R :=
          (div_le_div₀ (by have : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le; positivity) hk_ub
            (by positivity) hℓ_δ).trans_eq (by field_simp [hn_pos.ne'])
        have hu₀_lt : (k : ℝ) / ℓ < (p n : ℝ) * ℓ := by
          have hrat2 : (1 - ε) / (1 - δ) ≤ 2 :=
            (div_le_iff₀ (by linarith only [hδ_half])).mpr (by linarith only [hε0, hδ_half])
          have h2R : (k : ℝ) / ℓ ≤ 2 * R :=
            hu₀_ub.trans (mul_le_mul_of_nonneg_right hrat2 hR_pos.le)
          nlinarith only [h2R, hR5, hδ_half, hℓ_δ, hnp_eq_R2, hp_pos]
        have hℓ_sub_lb : (1 - 2 * δ) * n ≤ ((ℓ - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]; linarith only [hℓ_δ, h1_le_δn]
        have hmono_bd : ((k : ℝ) / ℓ) * ((k : ℝ) / ℓ + (p n : ℝ) * ((n - ℓ : ℕ) : ℝ)) ≤
            (p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ) :=
          ((mul_le_mul hu₀_ub (add_le_add hu₀_ub hpj_le) (by positivity) (by positivity)).trans_eq
            (by ring)).trans ((mul_le_mul_of_nonneg_right hδ_mono.le (sq_nonneg R)).trans
            (le_trans (le_of_eq (by rw [← hnp_eq_R2]; ring))
              (mul_le_mul_of_nonneg_left hℓ_sub_lb hp_pos.le)))
        let E : ℝ := (k : ℝ) / n + ((ℓ - 1 : ℕ) : ℝ) * (p n : ℝ) /
          ((k : ℝ) / ℓ + (p n : ℝ) * ((n - ℓ : ℕ) : ℝ))
        have hdet := lowerTail_term_le hn4 hℓ4 hℓn hkℓ hj1 (p n) hp_pos hu₀_lt hmono_bd hkn_ub
        have hE_lb : (2 + 2 * κ) * R ≤ E := by
          have hfrac_lb : ((1 - 2 * δ) / ((1 - ε) / (1 - δ) + δ)) * R ≤
              ((ℓ - 1 : ℕ) : ℝ) * (p n : ℝ) / ((k : ℝ) / ℓ + (p n : ℝ) * ((n - ℓ : ℕ) : ℝ)) := by
            rw [show ((1 - 2 * δ) / ((1 - ε) / (1 - δ) + δ)) * R =
              ((p n : ℝ) * ((1 - 2 * δ) * n)) / (((1 - ε) / (1 - δ) + δ) * R) by
              rw [show (p n : ℝ) * ((1 - 2 * δ) * n) = (1 - 2 * δ) * R ^ 2 by
                rw [← hnp_eq_R2]; ring]; field_simp [hR_pos.ne']]
            exact div_le_div₀ (by positivity)
              (by linarith only [mul_le_mul_of_nonneg_left hℓ_sub_lb hp_pos.le])
              (by have : 1 ≤ k := (by omega : 1 ≤ ℓ).trans hkℓ; positivity)
              (by linarith only [hu₀_ub, hpj_le])
          have hlin := mul_le_mul_of_nonneg_right (by
            have h2κ : 2 * κ = ε ^ 2 / (2 * (1 - ε)) := by
              dsimp only [κ]; field_simp [(sub_pos.mpr hε1).ne']; ring
            linarith only [hδ_gap, h2κ] :
            2 + 2 * κ ≤ (1 - ε - δ) + (1 - 2 * δ) / ((1 - ε) / (1 - δ) + δ)) hR_pos.le
          rw [add_mul] at hlin; dsimp only [E]; linarith only [hkn_lb, hfrac_lb, hlin]
        have hexp_comb : (n.choose ℓ : ℝ) ^ 2 * Real.exp (-((n - ℓ : ℕ) : ℝ) * E) ≤ decay n := by
          have hj_nn : (0 : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
          have h1 : (n.choose ℓ : ℝ) ^ 2 * Real.exp (-((n - ℓ : ℕ) : ℝ) * E) ≤
              Real.exp (-((n - ℓ : ℕ) : ℝ) * (κ * R)) := by
            refine (mul_le_mul (hch_win ℓ hℓS) (Real.exp_le_exp.mpr (by
              simp_rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left hE_lb hj_nn)))
              (Real.exp_pos _).le (by positivity)).trans ?_
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            linarith only [mul_le_mul_of_nonneg_left hll_le hj_nn,
              show 2 * ((n - ℓ : ℕ) : ℝ) * (R + 2 * Real.log (Real.log n) + 1) +
                -((n - ℓ : ℕ) : ℝ) * ((2 + 2 * κ) * R) = -((n - ℓ : ℕ) : ℝ) * (2 * κ * R) +
                ((n - ℓ : ℕ) : ℝ) * (4 * Real.log (Real.log n) + 2) by ring]
          dsimp only [decay]; refine h1.trans (Real.exp_le_exp.mpr ?_)
          have heq2 : (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 * (κ * R) =
              κ * Real.sqrt c * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n := by
            rw [hsqrt_np]; field_simp [hlog_pos.ne']
          linarith only [mul_le_mul_of_nonneg_right hj_gt.le (by positivity : 0 ≤ κ * R), heq2]
        exact hdet.trans (le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_left hexp_comb (by positivity)))
      · positivity
    have hsum_le : ∑ ℓ ∈ S, term ℓ ≤ C₀ * (n : ℝ) ^ 4 * decay n := by
      have hSc : (S.card : ℝ) ≤ 2 * n := by
        exact_mod_cast (show S.card ≤ 2 * n by
          dsimp only [S]; rw [subcriticalWindow_def]
          exact ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))).trans
            (by omega))
      exact ((Finset.sum_le_sum hterm_uni).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hSc (by positivity)).trans_eq (by dsimp only [C₀]; ring))
    exact hprob_le.trans (add_le_add_right hsum_le _)
  have htail_tend : Tendsto tailTerm atTop (𝓝 0) := by
    dsimp only [tailTerm, decay]
    simpa only [add_zero, mul_zero, mul_assoc] using
      (prob_not_mem_subcriticalWindow_tendsto_zero hc0 hc1 hp).add
        ((tendsto_nat_pow_four_mul_exp_subcritical (mul_pos hκ_pos hsqrt_c_pos)
          h1m_c_pos).const_mul C₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Transfer of `minTotalRankLeft_subcritical_lowerTail` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.minTotalRankLeft_subcritical_lowerTail {c ε : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
        (fun i j ↦ A n i j ω) ≤
          Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 0) :=
  (Papers.arxiv_2406_10319.minTotalRankLeft_subcritical_lowerTail hc0 hc1 hε0 hε1
    hp).congr fun n ↦ ((hmodel n).measureReal_minTotalRankLeft_eq
      {m : ℕ | m ≤ Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}).symm

end Papers.arxiv_2406_10319
