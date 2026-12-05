module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales-Ponce, "Linear Search for an Escaping Target with
   Unknown Speed", arXiv:2404.14300, https://arxiv.org/abs/2404.14300. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_14300.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Known-Distance Lower Bound and Zigzag Dominance

This module formalizes Section 2.1 of
J. Coleman, D. Ivanov, E. Kranakis, D. Krizanc, and O. Morales-Ponce,
*Linear Search for an Escaping Target with Unknown Speed* (`arXiv:2404.14300`).

## Main results

- `ZigzagStrategy.competitiveRatio_ge_of_mem_Ioc`: Lemma 1 (`lem:no_speed:lower:cru`),
  for any round `i ≥ 0` and `u ∈ (u_i, u_{i+2}]`, `CR_A(u) ≥ 1 + (2 / d) * s_{i+1}`.
- `ZigzagStrategy.d_mul_prod_evas_le_cumDist`: Lemma 3 (`lem:no_speed:lower:li_uprod`),
  `s_i ≥ d * ∏_{n=0}^i u_n` for all `i ≥ 0`.
- `not_eventually_sum_le_mul`: Lemma 4 (`lem:no_speed:lower:k_condition`), no sequence `z`
  with `z_0, z_1 ≥ 0` and `z_i > 0` (`i ≥ 2`) can satisfy `∑_{n=0}^{i+1} z_n ≤ h * z_i`
  for all sufficiently large `i` when `h < 4`.
- `exists_zigzag_le_competitiveRatio`: unconditional proof of the zigzag dominance reduction
  stated on `main.tex:241`: for any successful general strategy `A` (Definition 1) for known
  starting distance `d > 0`, there exists a `ZigzagStrategy` `Z` with `Z.d = d` and
  `CR_Z(u, d) ≤ CR_A(u, d)` for all `u ≥ 1`.
- `not_isBigO_competitiveRatio_zigzag` and `not_isBigO_competitiveRatio`: Theorem 1
  (`thm:no_speed:lower`), no successful strategy `A` can satisfy `CR_A(u) ∈ O(u^{4 - ε})`
  for any `ε > 0`.
-/

public section

namespace Papers.arxiv_2404_14300

open Filter Topology
open scoped NNReal

/-! ### Lemmas 1, 3, and 4 -/

namespace ZigzagStrategy

/-- **Lemma 1** (`lem:no_speed:lower:cru`, `main.tex:257-281`): for any zigzag strategy,
any round `i ≥ 0`, and any `u ∈ (u_i, u_{i+2}]`,
`1 + (2 / d) * s_{i+1} ≤ CR_A(u)` (where `cumDist (i + 2) = s_{i+1}`). -/
theorem competitiveRatio_ge_of_mem_Ioc (Z : ZigzagStrategy) (i : ℕ) {u : ℝ}
    (hlo : Z.evas i < u) (hhi : u ≤ Z.evas (i + 2)) :
    1 + 2 / Z.d * Z.cumDist (i + 2) ≤ competitiveRatio Z.toStrategy u Z.d := by
  have hu : 1 ≤ u := le_trans (Z.one_le_evas i) (le_of_lt hlo)
  let σ : Fin 2 := ⟨i % 2, Nat.mod_lt i (by omega)⟩
  have hside := Z.competitiveRatioSide_eq σ hu
  rw [Z.catchRound_eq_add_two i hlo hhi] at hside
  rw [← hside]
  exact competitiveRatioSide_le_competitiveRatio Z.toStrategy σ u Z.d

/-- **Lemma 3** (`lem:no_speed:lower:li_uprod`, `main.tex:306-321`): for any zigzag strategy
and all `i ≥ 0`, `d * ∏_{n=0}^i u_n ≤ s_i` (here `cumDist (i + 1) = s_i`). -/
theorem d_mul_prod_evas_le_cumDist (Z : ZigzagStrategy) (i : ℕ) :
    Z.d * ∏ n ∈ Finset.range (i + 1), Z.evas n ≤ Z.cumDist (i + 1) := by
  induction i with
  | zero =>
    rw [Finset.prod_range_one, Z.cumDist_one, mul_comm]
  | succ i ih =>
    rw [Finset.prod_range_succ, Z.cumDist_succ]
    have hu : 1 ≤ Z.evas (i + 1) := Z.one_le_evas (i + 1)
    have hd : 0 < Z.d := Z.d_pos
    have hs : 0 ≤ Z.cumDist (i + 1) := Z.cumDist_nonneg (i + 1)
    have hstep : Z.evas (i + 1) * Z.cumDist (i + 1) ≤
        Z.evas (i + 1) * Z.d + (2 * Z.evas (i + 1) - 1) * Z.cumDist (i + 1) := by
      nlinarith
    have hmul : Z.d * (∏ n ∈ Finset.range (i + 1), Z.evas n) * Z.evas (i + 1) ≤
        Z.evas (i + 1) * Z.cumDist (i + 1) := by
      have := mul_le_mul_of_nonneg_left ih (le_of_lt (Z.evas_pos (i + 1)))
      linarith
    linarith

end ZigzagStrategy

/-- **Lemma 4** (`lem:no_speed:lower:k_condition`, `main.tex:365-401`):
for any sequence `(z_i)_{i=0}^∞` with `z_0, z_1 ≥ 0` and `z_i > 0` for all `i ≥ 2`, and any
`h < 4`, there is no index `m` such that `∑_{n=0}^{i+1} z_n ≤ h * z_i` for all `i ≥ m`. -/
theorem not_eventually_sum_le_mul {z : ℕ → ℝ} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1)
    (hz_pos : ∀ i ≥ 2, 0 < z i) {h : ℝ} (hh : h < 4) (m : ℕ) :
    ¬ ∀ i ≥ m, ∑ n ∈ Finset.range (i + 2), z n ≤ h * z i := by
  intro hcond
  have hz_nn : ∀ n, 0 ≤ z n := by
    intro n
    rcases n with _ | _ | n
    · exact hz0
    · exact hz1
    · exact le_of_lt (hz_pos (n + 2) (by omega))
  set M : ℕ := max m 2
  have hM_m : m ≤ M := le_max_left _ _
  have hM_2 : 2 ≤ M := le_max_right _ _
  have hh_pos : 0 < h := by
    by_contra hle
    push Not at hle
    have h1 := hcond M hM_m
    have hsum_ge : z M ≤ ∑ n ∈ Finset.range (M + 2), z n :=
      Finset.single_le_sum (fun n _ ↦ hz_nn n) (Finset.mem_range.mpr (by omega))
    have hpos : 0 < z M := hz_pos M hM_2
    nlinarith
  let y : ℕ → ℝ := fun i ↦ (2 : ℝ)⁻¹ ^ i * ∑ n ∈ Finset.range (i + 1), z n
  have hy_pos : ∀ i ≥ 2, 0 < y i := by
    intro i hi
    refine mul_pos (pow_pos (by norm_num) i) ?_
    have hmem : 2 ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (hz_pos 2 le_rfl)
      (Finset.single_le_sum (fun n _ ↦ hz_nn n) hmem)
  let γ : ℝ := (4 - h) / h
  have hγ_pos : 0 < γ := div_pos (by linarith) hh_pos
  have hconcav : ∀ i ≥ M, y (i + 2) - 2 * y (i + 1) + y i ≤ -γ * y (i + 2) := by
    intro i hi
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 2) := pow_pos (by norm_num) _
    suffices hmul : (2 : ℝ) ^ (i + 2) * (y (i + 2) - 2 * y (i + 1) + y i) ≤
        (2 : ℝ) ^ (i + 2) * (-γ * y (i + 2)) by
      exact le_of_mul_le_mul_left hmul hpow_pos
    have h2inv : ∀ n : ℕ, (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := fun n ↦ by
      rw [← mul_pow]; norm_num
    have hy0 : (2 : ℝ) ^ (i + 2) * y i = 4 * ∑ n ∈ Finset.range (i + 1), z n := by
      dsimp only [y]
      have hfactor : (2 : ℝ) ^ (i + 2) * ((2 : ℝ)⁻¹ ^ i * ∑ n ∈ Finset.range (i + 1), z n) =
          (2 : ℝ) ^ 2 * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * ∑ n ∈ Finset.range (i + 1), z n := by
        rw [pow_add]; ring
      rw [hfactor, h2inv i]
      norm_num
    have hy1 : (2 : ℝ) ^ (i + 2) * y (i + 1) = 2 * ∑ n ∈ Finset.range (i + 2), z n := by
      dsimp only [y]
      have hfactor : (2 : ℝ) ^ (i + 2) *
            ((2 : ℝ)⁻¹ ^ (i + 1) * ∑ n ∈ Finset.range (i + 2), z n) =
          2 * ((2 : ℝ) ^ (i + 1) * (2 : ℝ)⁻¹ ^ (i + 1)) * ∑ n ∈ Finset.range (i + 2), z n := by
        rw [show i + 2 = (i + 1) + 1 from rfl, pow_succ]; ring
      rw [hfactor, h2inv (i + 1), mul_one]
    have hy2 : (2 : ℝ) ^ (i + 2) * y (i + 2) = ∑ n ∈ Finset.range (i + 3), z n := by
      dsimp only [y]
      rw [← mul_assoc, h2inv (i + 2), one_mul]
    have hlhs : (2 : ℝ) ^ (i + 2) * (y (i + 2) - 2 * y (i + 1) + y i) =
        ∑ n ∈ Finset.range (i + 3), z n - 4 * ∑ n ∈ Finset.range (i + 2), z n +
          4 * ∑ n ∈ Finset.range (i + 1), z n := by
      have : (2 : ℝ) ^ (i + 2) * (y (i + 2) - 2 * y (i + 1) + y i) =
          (2 : ℝ) ^ (i + 2) * y (i + 2) - 2 * ((2 : ℝ) ^ (i + 2) * y (i + 1)) +
            (2 : ℝ) ^ (i + 2) * y i := by ring
      rw [this, hy0, hy1, hy2]
      ring
    have hrhs : (2 : ℝ) ^ (i + 2) * (-γ * y (i + 2)) =
        -γ * ∑ n ∈ Finset.range (i + 3), z n := by
      have : (2 : ℝ) ^ (i + 2) * (-γ * y (i + 2)) = -γ * ((2 : ℝ) ^ (i + 2) * y (i + 2)) := by
        ring
      rw [this, hy2]
    rw [hlhs, hrhs]
    have hsplit : ∑ n ∈ Finset.range (i + 2), z n =
        ∑ n ∈ Finset.range (i + 1), z n + z (i + 1) := Finset.sum_range_succ z (i + 1)
    rw [hsplit]
    have hrec : ∑ n ∈ Finset.range (i + 3), z n ≤ h * z (i + 1) := hcond (i + 1) (by omega)
    have h1γ : 1 + γ = 4 / h := by
      dsimp only [γ]
      field_simp [ne_of_gt hh_pos]
      ring
    have hbound : (1 + γ) * ∑ n ∈ Finset.range (i + 3), z n ≤ 4 * z (i + 1) := by
      rw [h1γ]
      have hdiv : (4 / h) * ∑ n ∈ Finset.range (i + 3), z n ≤ (4 / h) * (h * z (i + 1)) :=
        mul_le_mul_of_nonneg_left hrec (le_of_lt (div_pos (by norm_num) hh_pos))
      have hcancel : (4 / h) * (h * z (i + 1)) = 4 * z (i + 1) := by
        field_simp [ne_of_gt hh_pos]
      linarith
    linarith
  let δ : ℕ → ℝ := fun i ↦ y (i + 1) - y i
  have hδ_step : ∀ i ≥ M, δ (i + 1) - δ i ≤ -γ * y (i + 2) := by
    intro i hi
    have hc := hconcav i hi
    dsimp only [δ]
    linarith
  have hδ_anti : ∀ k ≥ M, ∀ j ≥ k, δ j ≤ δ k := by
    intro k hk j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hδ_step (k + n) (by omega)
      have h2 := hy_pos (k + n + 2) (by omega)
      have h3 : δ (k + n + 1) ≤ δ (k + n) := by nlinarith
      rw [← Nat.add_assoc]
      exact le_trans h3 (ih (by omega))
  have hδ_nonneg : ∀ k ≥ M, 0 ≤ δ k := by
    intro k hk
    by_contra hneg
    push Not at hneg
    have hlin : ∀ n : ℕ, y (k + n) ≤ y k + (n : ℝ) * δ k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : y (k + n + 1) - y (k + n) ≤ δ k := hδ_anti k hk (k + n) (by omega)
        rw [← Nat.add_assoc]
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (y k / (-δ k))
    have hmul : y k < (n : ℝ) * (-δ k) := (div_lt_iff₀ (by linarith)).mp hn
    have hy_lt : y (k + n) < 0 := by linarith [hlin n]
    have hy_gt : 0 < y (k + n) := hy_pos (k + n) (by omega)
    linarith
  have hy_ge_M : ∀ n : ℕ, y M ≤ y (M + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : 0 ≤ y (M + n + 1) - y (M + n) := hδ_nonneg (M + n) (by omega)
      rw [← Nat.add_assoc]
      linarith
  have hδ_drop : ∀ n : ℕ, δ (M + n) ≤ δ M - (n : ℝ) * (γ * y M) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hδ_step (M + n) (by omega)
      have h2 : y M ≤ y (M + (n + 2)) := hy_ge_M (n + 2)
      have h3 : M + n + 2 = M + (n + 2) := by omega
      rw [h3] at h1
      rw [← Nat.add_assoc]
      push_cast
      nlinarith
  have hγyM_pos : 0 < γ * y M := mul_pos hγ_pos (hy_pos M hM_2)
  obtain ⟨n, hn⟩ := exists_nat_gt (δ M / (γ * y M))
  have hmul : δ M < (n : ℝ) * (γ * y M) := (div_lt_iff₀ hγyM_pos).mp hn
  have hlt : δ (M + n) < 0 := by linarith [hδ_drop n]
  exact not_lt_of_ge (hδ_nonneg (M + n) (by omega)) hlt

/-! ### Theorem 1 for Zigzag Strategies -/

private theorem logb_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.logb 2 (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := ne_of_gt (hf a (Finset.mem_insert_self a s))
    have hprod_pos : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.logb_mul hfa (ne_of_gt hprod_pos), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 1** (`thm:no_speed:lower`, `main.tex:243-410`) for zigzag strategies:
no zigzag strategy `Z` can satisfy `CR_Z(u) ∈ O(u^{4 - ε})` for any `ε > 0`. -/
theorem not_isBigO_competitiveRatio_zigzag (Z : ZigzagStrategy) {ε : ℝ} (hε : 0 < ε) :
    ¬ (fun u : ℝ ↦ competitiveRatio Z.toStrategy u Z.d) =O[atTop]
        (fun u : ℝ ↦ u ^ (4 - ε)) := by
  intro hBigO
  rw [Asymptotics.isBigO_iff'] at hBigO
  rcases hBigO with ⟨a, ha_pos, hev⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨c₁, hc₁⟩
  set k : ℝ := max (4 - ε) 1
  have hk_ge_one : 1 ≤ k := le_max_right _ _
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge_one
  have hk_lt_four : k < 4 := max_lt (by linarith) (by norm_num)
  have hCR_le : ∀ u ≥ max c₁ 1, competitiveRatio Z.toStrategy u Z.d ≤ a * u ^ k := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
    have huc : c₁ ≤ u := le_trans (le_max_left _ _) hu
    have h1 := hc₁ u huc
    have hCR_pos : 0 ≤ competitiveRatio Z.toStrategy u Z.d :=
      le_trans zero_le_one
        (one_le_competitiveRatio hu1 Z.d_pos (Z.toStrategy_isSuccessfulForDist.catches 0 hu1))
    have hrpow_pos : 0 ≤ u ^ (4 - ε) :=
      le_of_lt (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hu1) _)
    rw [Real.norm_of_nonneg hCR_pos, Real.norm_of_nonneg hrpow_pos] at h1
    have hmono : u ^ (4 - ε) ≤ u ^ k := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hmono (le_of_lt ha_pos))
  let w : ℕ → ℝ := fun i ↦ Real.logb 2 (Z.evas i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    Real.logb_nonneg one_lt_two (Z.one_le_evas i)
  have hw_pos : ∀ i ≥ 2, 0 < w i := by
    intro i hi
    have hlt : 1 < Z.evas i := by
      have h1 : 1 ≤ Z.evas (i - 2) := Z.one_le_evas (i - 2)
      have h2 := Z.evas_lt_add_two (i - 2)
      have h3 : i - 2 + 2 = i := by omega
      rw [h3] at h2
      linarith
    exact Real.logb_pos one_lt_two hlt
  have hw_tendsto : Tendsto w atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp Z.tendsto_evas
  set k₂ : ℝ := (k + 4) / 2
  have hk_lt_k₂ : k < k₂ := by dsimp only [k₂]; linarith
  have hk₂_lt_four : k₂ < 4 := by dsimp only [k₂]; linarith
  obtain ⟨m₁, hm₁⟩ := (tendsto_atTop_atTop.mp Z.tendsto_evas) (max c₁ 1)
  obtain ⟨m₂, hm₂⟩ := (tendsto_atTop_atTop.mp hw_tendsto) (Real.logb 2 a / (k₂ - k))
  set m : ℕ := max m₁ m₂
  refine not_eventually_sum_le_mul (hw_nn 0) (hw_nn 1) hw_pos hk₂_lt_four m ?_
  intro i hi
  let α : ℝ := min (Z.evas (i + 2) / Z.evas i) ((2 : ℝ) ^ (1 / k))
  let uStar : ℝ := α * Z.evas i
  have hui_pos : 0 < Z.evas i := Z.evas_pos i
  have hratio_gt : 1 < Z.evas (i + 2) / Z.evas i :=
    (one_lt_div hui_pos).mpr (Z.evas_lt_add_two i)
  have hroot_gt : 1 < (2 : ℝ) ^ (1 / k) :=
    Real.one_lt_rpow one_lt_two (one_div_pos.mpr hk_pos)
  have hα_gt : 1 < α := lt_min hratio_gt hroot_gt
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt
  have huStar_gt : Z.evas i < uStar := by
    dsimp only [uStar]; nlinarith
  have huStar_le : uStar ≤ Z.evas (i + 2) := by
    have h1 : α ≤ Z.evas (i + 2) / Z.evas i := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hui_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hui_pos)] at h2
  have huStar_pow : uStar ^ k ≤ 2 * (Z.evas i) ^ k := by
    dsimp only [uStar]
    rw [Real.mul_rpow (le_of_lt hα_pos) (le_of_lt hui_pos)]
    have hαk : α ^ k ≤ 2 := by
      have h1 : α ^ k ≤ ((2 : ℝ) ^ (1 / k)) ^ k :=
        Real.rpow_le_rpow (le_of_lt hα_pos) (min_le_right _ _) (le_of_lt hk_pos)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hk_pos),
        Real.rpow_one] at h1
      exact h1
    exact mul_le_mul_of_nonneg_right hαk (le_of_lt (Real.rpow_pos_of_pos hui_pos k))
  have hchain : 2 * ∏ n ∈ Finset.range (i + 2), Z.evas n ≤ 2 * a * (Z.evas i) ^ k := by
    have hprod_le : 2 * ∏ n ∈ Finset.range (i + 2), Z.evas n ≤
        1 + 2 / Z.d * Z.cumDist (i + 2) := by
      have hL3 := Z.d_mul_prod_evas_le_cumDist (i + 1)
      have hdiv : 2 / Z.d * (Z.d * ∏ n ∈ Finset.range (i + 2), Z.evas n) ≤
          2 / Z.d * Z.cumDist (i + 2) :=
        mul_le_mul_of_nonneg_left hL3 (le_of_lt (div_pos two_pos Z.d_pos))
      have hcancel : 2 / Z.d * (Z.d * ∏ n ∈ Finset.range (i + 2), Z.evas n) =
          2 * ∏ n ∈ Finset.range (i + 2), Z.evas n := by
        field_simp [ne_of_gt Z.d_pos]
      linarith
    have hL1 : 1 + 2 / Z.d * Z.cumDist (i + 2) ≤ competitiveRatio Z.toStrategy uStar Z.d :=
      Z.competitiveRatio_ge_of_mem_Ioc i huStar_gt huStar_le
    have hBig : competitiveRatio Z.toStrategy uStar Z.d ≤ a * uStar ^ k :=
      hCR_le uStar (le_trans (hm₁ i (le_trans (le_max_left _ _) hi)) (le_of_lt huStar_gt))
    have hScale : a * uStar ^ k ≤ 2 * a * (Z.evas i) ^ k := by
      have := mul_le_mul_of_nonneg_left huStar_pow (le_of_lt ha_pos)
      linarith
    linarith
  have hprod_le_ak : ∏ n ∈ Finset.range (i + 2), Z.evas n ≤ a * (Z.evas i) ^ k := by linarith
  have hprod_pos : 0 < ∏ n ∈ Finset.range (i + 2), Z.evas n :=
    Finset.prod_pos fun n _ ↦ Z.evas_pos n
  have hlog : Real.logb 2 (∏ n ∈ Finset.range (i + 2), Z.evas n) ≤
      Real.logb 2 (a * (Z.evas i) ^ k) :=
    Real.logb_le_logb_of_le one_lt_two hprod_pos hprod_le_ak
  rw [logb_prod_pos _ _ (fun n _ ↦ Z.evas_pos n),
    Real.logb_mul (ne_of_gt ha_pos) (ne_of_gt (Real.rpow_pos_of_pos hui_pos k)),
    Real.logb_rpow_eq_mul_logb_of_pos hui_pos] at hlog
  have hw_big : Real.logb 2 a / (k₂ - k) ≤ w i := hm₂ i (le_trans (le_max_right _ _) hi)
  have hlog_a : Real.logb 2 a ≤ w i * (k₂ - k) :=
    (div_le_iff₀ (show 0 < k₂ - k by linarith)).mp hw_big
  dsimp only [w] at hlog_a ⊢
  linarith

/-! ### Zigzag Dominance for Arbitrary Successful Strategies (`main.tex:241`) -/

/-- Instantaneous maximum evasiveness reached on side `σ` at time `t`:
`m_σ(t) = t / (t - (-1)^σ A(t) + d)`. -/
private noncomputable def reachEvas (A : Strategy) (d : ℝ) (σ : Fin 2) (t : ℝ≥0) : ℝ :=
  (t : ℝ) / ((t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d)

private theorem reachEvas_denom_ge (A : Strategy) (d : ℝ) (σ : Fin 2) (t : ℝ≥0) :
    d ≤ (t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d := by
  have hsign : (-1 : ℝ) ^ (σ : ℕ) * A t ≤ |A t| := by
    fin_cases σ
    · simpa using le_abs_self (A t)
    · simpa using neg_le_abs (A t)
  linarith [A.abs_le_time t]

private theorem continuous_reachEvas (A : Strategy) {d : ℝ} (hd : 0 < d) (σ : Fin 2) :
    Continuous (reachEvas A d σ) := by
  unfold reachEvas
  refine Continuous.div NNReal.continuous_coe ?_ ?_
  · exact (NNReal.continuous_coe.sub (continuous_const.mul A.continuous)).add continuous_const
  · intro t
    exact ne_of_gt (lt_of_lt_of_le hd (reachEvas_denom_ge A d σ t))

private theorem le_reachEvas_iff (A : Strategy) {d : ℝ} (hd : 0 < d) (σ : Fin 2)
    (t : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    u ≤ reachEvas A d σ t ↔ d + (1 - 1 / u) * (t : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t := by
  have hden : 0 < (t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d :=
    lt_of_lt_of_le hd (reachEvas_denom_ge A d σ t)
  unfold reachEvas
  rw [le_div_iff₀ hden]
  have h1 : d + (1 - 1 / u) * (t : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t ↔
      ((t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d) ≤ (t : ℝ) / u := by
    have hsub : (1 - 1 / u) * (t : ℝ) = (t : ℝ) - (t : ℝ) / u := by ring
    constructor <;> intro h <;> linarith
  rw [h1, le_div_iff₀ hu, mul_comm]

private theorem one_le_reachEvas_iff (A : Strategy) {d : ℝ} (hd : 0 < d) (σ : Fin 2)
    (t : ℝ≥0) :
    1 ≤ reachEvas A d σ t ↔ d ≤ (-1 : ℝ) ^ (σ : ℕ) * A t := by
  rw [le_reachEvas_iff A hd σ t zero_lt_one]
  norm_num

private theorem reachEvas_eq_iff (A : Strategy) {d : ℝ} (hd : 0 < d) (σ : Fin 2)
    (t : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    reachEvas A d σ t = u ↔ (-1 : ℝ) ^ (σ : ℕ) * A t = d + (1 - 1 / u) * (t : ℝ) := by
  have hden : 0 < (t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d :=
    lt_of_lt_of_le hd (reachEvas_denom_ge A d σ t)
  unfold reachEvas
  rw [div_eq_iff (ne_of_gt hden)]
  have hsub : (1 - 1 / u) * (t : ℝ) = (t : ℝ) - (t : ℝ) / u := by ring
  constructor
  · intro h
    have hdiv : (t : ℝ) / u = (t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d :=
      (div_eq_iff (ne_of_gt hu)).mpr (by linarith)
    linarith
  · intro h
    have hdiv : (t : ℝ) / u = (t : ℝ) - (-1 : ℝ) ^ (σ : ℕ) * A t + d := by linarith
    have hmul := (div_eq_iff (ne_of_gt hu)).mp hdiv
    linarith

private theorem reachEvas_other_lt_one (A : Strategy) {d : ℝ} (hd : 0 < d) {σ : Fin 2}
    {t : ℝ≥0} (h : 1 ≤ reachEvas A d σ t) :
    reachEvas A d (1 - σ) t < 1 := by
  rw [one_le_reachEvas_iff A hd σ t] at h
  by_contra hge
  push Not at hge
  rw [one_le_reachEvas_iff A hd (1 - σ) t] at hge
  fin_cases σ <;> simp at h hge <;> linarith

private theorem parity_add_two (i : ℕ) :
    (⟨(i + 2) % 2, Nat.mod_lt (i + 2) (by omega)⟩ : Fin 2) =
      ⟨i % 2, Nat.mod_lt i (by omega)⟩ := by
  ext; simp

private theorem parity_succ_eq_sub (i : ℕ) :
    (⟨(i + 1) % 2, Nat.mod_lt (i + 1) (by omega)⟩ : Fin 2) =
      1 - ⟨i % 2, Nat.mod_lt i (by omega)⟩ := by
  ext
  change (i + 1) % 2 = (1 - (⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2)).val
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
  rcases hmod with h | h <;> simp [h] <;> omega

private theorem fin2_sub_sub (σ : Fin 2) : (1 : Fin 2) - (1 - σ) = σ := by
  fin_cases σ <;> rfl

/-- Maximum evasiveness reached on side `σ` during `[0, T]`. -/
private noncomputable def maxEvas (A : Strategy) (d : ℝ) (σ : Fin 2) (T : ℝ≥0) : ℝ :=
  sSup (reachEvas A d σ '' Set.Icc 0 T)

private theorem exists_attains_maxEvas (A : Strategy) {d : ℝ} (hd : 0 < d) (σ : Fin 2)
    (T : ℝ≥0) :
    ∃ τ ∈ Set.Icc (0 : ℝ≥0) T,
      reachEvas A d σ τ = maxEvas A d σ T ∧ ∀ t ≤ T, reachEvas A d σ t ≤ maxEvas A d σ T := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) T) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ≥0) T).Nonempty := ⟨0, le_rfl, zero_le⟩
  obtain ⟨τ, hτ, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_reachEvas A hd σ).continuousOn
  have hsup : maxEvas A d σ T = reachEvas A d σ τ := by
    unfold maxEvas
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmax ht
    · exact le_csSup ⟨reachEvas A d σ τ, fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hmax ht⟩
        ⟨τ, hτ, rfl⟩
  refine ⟨τ, hτ, hsup.symm, fun t ht ↦ ?_⟩
  rw [hsup]
  exact hmax ⟨zero_le, ht⟩

private theorem le_maxEvas (A : Strategy) {d : ℝ} (hd : 0 < d) (σ : Fin 2)
    {t T : ℝ≥0} (ht : t ≤ T) : reachEvas A d σ t ≤ maxEvas A d σ T := by
  obtain ⟨_, _, _, hle⟩ := exists_attains_maxEvas A hd σ T
  exact hle t ht

/-- First time at which `A` reaches distance `d` on side `σ`. -/
private noncomputable def firstReach (A : Strategy) (d : ℝ) (σ : Fin 2) : ℝ≥0 :=
  sInf {t : ℝ≥0 | 1 ≤ reachEvas A d σ t}

private theorem firstReach_set_nonempty {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) :
    {t : ℝ≥0 | 1 ≤ reachEvas A d σ t}.Nonempty := by
  obtain ⟨t, ht⟩ := Strategy.catches_iff.mp (hA.catches σ le_rfl)
  refine ⟨t, ?_⟩
  change 1 ≤ reachEvas A d σ t
  rw [one_le_reachEvas_iff A hd σ t]
  have h := congrArg (fun x ↦ (-1 : ℝ) ^ (σ : ℕ) * x) ht
  rw [sign_mul_targetPos] at h
  norm_num at h
  linarith

private theorem one_le_reachEvas_firstReach {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) :
    1 ≤ reachEvas A d σ (firstReach A d σ) := by
  have hclosed : IsClosed {t : ℝ≥0 | 1 ≤ reachEvas A d σ t} :=
    isClosed_le continuous_const (continuous_reachEvas A hd σ)
  exact hclosed.csInf_mem (firstReach_set_nonempty hd hA σ) (OrderBot.bddBelow _)

private theorem reachEvas_lt_one_of_lt_firstReach {A : Strategy} {d : ℝ}
    (σ : Fin 2) {t : ℝ≥0} (ht : t < firstReach A d σ) :
    reachEvas A d σ t < 1 := by
  by_contra hge
  push Not at hge
  have hle : firstReach A d σ ≤ t := csInf_le (OrderBot.bddBelow _) hge
  exact not_lt_of_ge hle ht

private theorem firstReach_ne {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) :
    firstReach A d 0 ≠ firstReach A d 1 := by
  intro heq
  have h0 := one_le_reachEvas_firstReach hd hA 0
  have h1 := one_le_reachEvas_firstReach hd hA 1
  rw [← heq] at h1
  have hlt := reachEvas_other_lt_one A hd h0
  simp only [show (1 : Fin 2) - 0 = 1 from rfl] at hlt
  linarith

/-- First time `t ≥ T` after which `reachEvas A d σ t` strictly exceeds `u`. -/
private noncomputable def nextBreak (A : Strategy) (d : ℝ) (σ : Fin 2)
    (T : ℝ≥0) (u : ℝ) : ℝ≥0 :=
  sInf {t : ℝ≥0 | T ≤ t ∧ u < reachEvas A d σ t}

private theorem nextBreak_set_nonempty {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) {T : ℝ≥0} {u : ℝ} (hu : 1 ≤ u)
    (hmax : ∀ t ≤ T, reachEvas A d σ t ≤ u) :
    {t : ℝ≥0 | T ≤ t ∧ u < reachEvas A d σ t}.Nonempty := by
  obtain ⟨t, ht⟩ := Strategy.catches_iff.mp (hA.catches σ (by linarith : 1 ≤ u + 1))
  have hEq : reachEvas A d σ t = u + 1 := by
    rw [reachEvas_eq_iff A hd σ t (by linarith)]
    have h := congrArg (fun x ↦ (-1 : ℝ) ^ (σ : ℕ) * x) ht
    simpa [sign_mul_targetPos] using h
  have hgt : u < reachEvas A d σ t := by linarith
  have hT : T ≤ t := by
    by_contra hlt
    push Not at hlt
    linarith [hmax t (le_of_lt hlt)]
  exact ⟨t, hT, hgt⟩

private theorem le_nextBreak {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) {T : ℝ≥0} {u : ℝ} (hu : 1 ≤ u)
    (hmax : ∀ t ≤ T, reachEvas A d σ t ≤ u) :
    T ≤ nextBreak A d σ T u :=
  le_csInf (nextBreak_set_nonempty hd hA σ hu hmax) fun _ ht ↦ ht.1

private theorem reachEvas_le_of_lt_nextBreak {A : Strategy} {d : ℝ} (σ : Fin 2)
    {T : ℝ≥0} {u : ℝ} (hmax : ∀ t ≤ T, reachEvas A d σ t ≤ u)
    {t : ℝ≥0} (ht : t < nextBreak A d σ T u) :
    reachEvas A d σ t ≤ u := by
  by_cases hT : t ≤ T
  · exact hmax t hT
  · push Not at hT
    by_contra hgt
    push Not at hgt
    have hle : nextBreak A d σ T u ≤ t := csInf_le (OrderBot.bddBelow _) ⟨le_of_lt hT, hgt⟩
    exact not_lt_of_ge hle ht

private theorem le_reachEvas_nextBreak {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) {T : ℝ≥0} {u : ℝ} (hu : 1 ≤ u)
    (hmax : ∀ t ≤ T, reachEvas A d σ t ≤ u) :
    u ≤ reachEvas A d σ (nextBreak A d σ T u) := by
  by_contra hlt
  push Not at hlt
  set s := nextBreak A d σ T u
  have hcont := (continuous_reachEvas A hd σ).continuousAt (x := s)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (u - reachEvas A d σ s) (by linarith)
  have hne := nextBreak_set_nonempty hd hA σ hu hmax
  have hlt_add : s < s + ⟨δ, le_of_lt hδ_pos⟩ := by
    change (s : ℝ) < (s : ℝ) + δ
    linarith
  obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hne hlt_add
  have hs_le_t : s ≤ t := csInf_le (OrderBot.bddBelow _) ht_mem
  have hdist : dist t s < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_le_t))]
    have : (t : ℝ) < (s : ℝ) + δ := ht_lt
    linarith
  have hclose := hδ hdist
  rw [Real.dist_eq] at hclose
  have habs := (abs_lt.mp hclose).2
  linarith [ht_mem.2]

private theorem exists_gt_of_nextBreak_lt {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) {T T' : ℝ≥0} {u : ℝ} (hu : 1 ≤ u)
    (hmax : ∀ t ≤ T, reachEvas A d σ t ≤ u) (hTT' : nextBreak A d σ T u < T') :
    ∃ t : ℝ≥0, t < T' ∧ u < reachEvas A d σ t := by
  obtain ⟨t, ht_mem, ht_lt⟩ :=
    exists_lt_of_csInf_lt (nextBreak_set_nonempty hd hA σ hu hmax) hTT'
  exact ⟨t, ht_lt, ht_mem.2⟩

/-- Record-breaking side-switch epochs `(b_i)_{i=0}^∞` extracted from a general strategy `A`. -/
private noncomputable def breakTime (A : Strategy) (d : ℝ) : ℕ → ℝ≥0
  | 0 => firstReach A d 0
  | 1 => firstReach A d 1
  | i + 2 =>
    let prev := breakTime A d (i + 1)
    let σ : Fin 2 := ⟨i % 2, Nat.mod_lt i (by omega)⟩
    nextBreak A d σ prev (maxEvas A d σ prev)

/-- Extracted zigzag evasiveness sequence `u_i = max_{t ∈ [0, b_{i+1}]} m_{i % 2}(t)`. -/
private noncomputable def extractedEvas (A : Strategy) (d : ℝ) (i : ℕ) : ℝ :=
  maxEvas A d ⟨i % 2, Nat.mod_lt i (by omega)⟩ (breakTime A d (i + 1))

private theorem breakTime_step_invariants {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (h01 : firstReach A d 0 < firstReach A d 1) :
    ∀ i : ℕ,
      1 ≤ reachEvas A d ⟨i % 2, Nat.mod_lt i (by omega)⟩ (breakTime A d i) ∧
      1 ≤ reachEvas A d ⟨(i + 1) % 2, Nat.mod_lt (i + 1) (by omega)⟩ (breakTime A d (i + 1)) ∧
      breakTime A d i < breakTime A d (i + 1) ∧
      (i ≥ 1 → (breakTime A d i : ℝ) + 2 * d ≤ (breakTime A d (i + 1) : ℝ)) := by
  intro i
  induction i with
  | zero =>
    refine ⟨?_, ?_, h01, fun h ↦ by omega⟩
    · exact one_le_reachEvas_firstReach hd hA 0
    · exact one_le_reachEvas_firstReach hd hA 1
  | succ i ih =>
    rcases ih with ⟨hri, hri1, hlt, _⟩
    let σi : Fin 2 := ⟨i % 2, Nat.mod_lt i (by omega)⟩
    let σi1 : Fin 2 := ⟨(i + 1) % 2, Nat.mod_lt (i + 1) (by omega)⟩
    have hui_ge : 1 ≤ maxEvas A d σi (breakTime A d (i + 1)) :=
      le_trans hri (le_maxEvas A hd σi (le_of_lt hlt))
    have hmax : ∀ t ≤ breakTime A d (i + 1),
        reachEvas A d σi t ≤ maxEvas A d σi (breakTime A d (i + 1)) :=
      fun t ht ↦ le_maxEvas A hd σi ht
    have hle_next : breakTime A d (i + 1) ≤ breakTime A d (i + 2) :=
      le_nextBreak hd hA σi hui_ge hmax
    have hri2_ge_ui : maxEvas A d σi (breakTime A d (i + 1)) ≤
        reachEvas A d σi (breakTime A d (i + 2)) :=
      le_reachEvas_nextBreak hd hA σi hui_ge hmax
    have hri2 : 1 ≤ reachEvas A d ⟨(i + 2) % 2, Nat.mod_lt (i + 2) (by omega)⟩
        (breakTime A d (i + 2)) := by
      rw [parity_add_two]
      exact le_trans hui_ge hri2_ge_ui
    have hgap : (breakTime A d (i + 1) : ℝ) + 2 * d ≤ (breakTime A d (i + 2) : ℝ) := by
      have ha1 : d ≤ (-1 : ℝ) ^ (σi1 : ℕ) * A (breakTime A d (i + 1)) :=
        (one_le_reachEvas_iff A hd σi1 _).mp hri1
      have ha2 : d ≤ (-1 : ℝ) ^ (σi : ℕ) * A (breakTime A d (i + 2)) :=
        (one_le_reachEvas_iff A hd σi _).mp (le_trans hui_ge hri2_ge_ui)
      have hlip := A.abs_sub_le (breakTime A d (i + 2)) (breakTime A d (i + 1))
      have hsub_nn : 0 ≤ (breakTime A d (i + 2) : ℝ) - (breakTime A d (i + 1) : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle_next)
      rw [abs_of_nonneg hsub_nn] at hlip
      have hsep : 2 * d ≤ |A (breakTime A d (i + 2)) - A (breakTime A d (i + 1))| := by
        have hσ_eq : σi1 = 1 - σi := parity_succ_eq_sub i
        rw [hσ_eq] at ha1
        have hmod : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
        rcases hmod with hm | hm
        · have hσ0 : σi = 0 := by ext; exact hm
          rw [hσ0] at ha1 ha2
          simp only [show (1 : Fin 2) - 0 = 1 from rfl, Fin.val_one, Fin.val_zero,
            pow_one, pow_zero, neg_one_mul, one_mul] at ha1 ha2
          have : 2 * d ≤ A (breakTime A d (i + 2)) - A (breakTime A d (i + 1)) := by linarith
          exact le_trans this (le_abs_self _)
        · have hσ1 : σi = 1 := by ext; exact hm
          rw [hσ1] at ha1 ha2
          simp only [show (1 : Fin 2) - 1 = 0 from rfl, Fin.val_one, Fin.val_zero,
            pow_one, pow_zero, neg_one_mul, one_mul] at ha1 ha2
          have : 2 * d ≤ -(A (breakTime A d (i + 2)) - A (breakTime A d (i + 1))) := by linarith
          exact le_trans this (neg_le_abs _)
      linarith
    have hlt' : breakTime A d (i + 1) < breakTime A d (i + 2) := by
      change (breakTime A d (i + 1) : ℝ) < (breakTime A d (i + 2) : ℝ)
      linarith
    exact ⟨hri1, hri2, hlt', fun _ ↦ hgap⟩

private theorem abs_eq_sign_mul {σ : Fin 2} {x : ℝ} (hx : 0 ≤ (-1 : ℝ) ^ (σ : ℕ) * x) :
    |x| = (-1 : ℝ) ^ (σ : ℕ) * x := by
  fin_cases σ
  · simp only [pow_zero, one_mul] at hx ⊢
    exact abs_of_nonneg hx
  · simp only [pow_one, neg_one_mul] at hx ⊢
    exact abs_of_nonpos (by linarith)

/-- Opposite-side `1`-Lipschitz recurrence step for any strategy `A`: if `t₁ ≤ t₂` with
`(-1)^σ A(t₁) = d + (1 - 1/u₁) t₁` and `(-1)^{1-σ} A(t₂) = d + (1 - 1/u₂) t₂`, then
`t₂ ≥ u₂ * (d + t₁ + |A(t₁)|)`. -/
private theorem lipschitz_opposite_side_step {A : Strategy} {d : ℝ} (hd : 0 < d)
    {σ : Fin 2} {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (h1 : (-1 : ℝ) ^ (σ : ℕ) * A t₁ = d + (1 - 1 / u₁) * (t₁ : ℝ))
    (h2 : (-1 : ℝ) ^ ((1 - σ : Fin 2) : ℕ) * A t₂ = d + (1 - 1 / u₂) * (t₂ : ℝ)) :
    u₂ * (d + ((t₁ : ℝ) + |A t₁|)) ≤ (t₂ : ℝ) := by
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le zero_lt_one hu₂
  have hv1 : 0 ≤ 1 - 1 / u₁ := by simpa [targetSpeed_eq] using targetSpeed_nonneg hu₁
  have hv2 : 0 ≤ 1 - 1 / u₂ := by simpa [targetSpeed_eq] using targetSpeed_nonneg hu₂
  have hpos1 : 0 ≤ (-1 : ℝ) ^ (σ : ℕ) * A t₁ := by
    rw [h1]; nlinarith [t₁.coe_nonneg]
  have hpos2 : 0 ≤ (-1 : ℝ) ^ ((1 - σ : Fin 2) : ℕ) * A t₂ := by
    rw [h2]; nlinarith [t₂.coe_nonneg]
  have habs1 : |A t₁| = (-1 : ℝ) ^ (σ : ℕ) * A t₁ := abs_eq_sign_mul hpos1
  have habs2 : |A t₂| = (-1 : ℝ) ^ ((1 - σ : Fin 2) : ℕ) * A t₂ := abs_eq_sign_mul hpos2
  have hsum_abs : |A t₂| + |A t₁| ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
    have hlip := A.abs_sub_le t₂ t₁
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))] at hlip
    have hopp : |A t₂| + |A t₁| ≤ |A t₂ - A t₁| := by
      rw [habs1, habs2]
      fin_cases σ
      · have hval : (-1 : ℝ) ^ ((1 - (0 : Fin 2) : Fin 2) : ℕ) * A t₂ +
            (-1 : ℝ) ^ ((0 : Fin 2) : ℕ) * A t₁ = -(A t₂ - A t₁) := by
          norm_num; ring
        change (-1 : ℝ) ^ ((1 - (0 : Fin 2) : Fin 2) : ℕ) * A t₂ +
            (-1 : ℝ) ^ ((0 : Fin 2) : ℕ) * A t₁ ≤ |A t₂ - A t₁|
        rw [hval]
        exact neg_le_abs _
      · have hval : (-1 : ℝ) ^ ((1 - (1 : Fin 2) : Fin 2) : ℕ) * A t₂ +
            (-1 : ℝ) ^ ((1 : Fin 2) : ℕ) * A t₁ = A t₂ - A t₁ := by
          norm_num; ring
        change (-1 : ℝ) ^ ((1 - (1 : Fin 2) : Fin 2) : ℕ) * A t₂ +
            (-1 : ℝ) ^ ((1 : Fin 2) : ℕ) * A t₁ ≤ |A t₂ - A t₁|
        rw [hval]
        exact le_abs_self _
    linarith
  have hdiv : d + ((t₁ : ℝ) + |A t₁|) ≤ (t₂ : ℝ) / u₂ := by
    rw [habs2, h2] at hsum_abs
    have hsub : (1 - 1 / u₂) * (t₂ : ℝ) = (t₂ : ℝ) - (t₂ : ℝ) / u₂ := by ring
    linarith
  have hmul := (le_div_iff₀ hu₂_pos).mp hdiv
  linarith

private theorem exists_zigzag_le_competitiveRatio_of_lt {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) (h01 : firstReach A d 0 < firstReach A d 1) :
    ∃ Z : ZigzagStrategy, Z.d = d ∧
      ∀ u ≥ 1, competitiveRatio Z.toStrategy u d ≤ competitiveRatio A u d := by
  have hinv := breakTime_step_invariants hd hA h01
  have hevas_ge_one : ∀ i, 1 ≤ extractedEvas A d i := fun i ↦
    le_trans (hinv i).1 (le_maxEvas A hd _ (le_of_lt (hinv i).2.2.1))
  have hevas_lt : ∀ i, extractedEvas A d i < extractedEvas A d (i + 2) := by
    intro i
    let σi : Fin 2 := ⟨i % 2, Nat.mod_lt i (by omega)⟩
    have hmax : ∀ t ≤ breakTime A d (i + 1),
        reachEvas A d σi t ≤ maxEvas A d σi (breakTime A d (i + 1)) :=
      fun t ht ↦ le_maxEvas A hd σi ht
    have hlt23 : breakTime A d (i + 2) < breakTime A d (i + 3) := (hinv (i + 2)).2.2.1
    obtain ⟨t, ht_lt, ht_gt⟩ :=
      exists_gt_of_nextBreak_lt hd hA σi (hevas_ge_one i) hmax hlt23
    have hle : reachEvas A d σi t ≤ extractedEvas A d (i + 2) := by
      unfold extractedEvas
      rw [parity_add_two]
      exact le_maxEvas A hd σi (le_of_lt ht_lt)
    exact lt_of_lt_of_le ht_gt hle
  have hb_tendsto : Tendsto (fun i : ℕ ↦ (breakTime A d i : ℝ)) atTop atTop := by
    have hlin : ∀ n : ℕ, (breakTime A d 1 : ℝ) + (n : ℝ) * (2 * d) ≤
        (breakTime A d (n + 1) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hgap := (hinv (n + 1)).2.2.2 (by omega)
        push_cast
        linarith
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (2 * d))
    refine ⟨N + 1, fun i hi ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show N ≤ k by omega)
    have h1 : B < (N : ℝ) * (2 * d) := (div_lt_iff₀ (by linarith)).mp hN
    have h2 := hlin k
    have h3 : (0 : ℝ) ≤ (breakTime A d 1 : ℝ) := (breakTime A d 1).coe_nonneg
    nlinarith
  have hevas_tendsto : Tendsto (extractedEvas A d) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    set U := max B 1
    obtain ⟨t0, ht0⟩ := Strategy.catches_iff.mp (hA.catches 0 (le_max_right B 1))
    obtain ⟨t1, ht1⟩ := Strategy.catches_iff.mp (hA.catches 1 (le_max_right B 1))
    have hr0 : reachEvas A d 0 t0 = U := by
      rw [reachEvas_eq_iff A hd 0 t0 (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
      have h := congrArg (fun x ↦ (-1 : ℝ) ^ ((0 : Fin 2) : ℕ) * x) ht0
      rwa [sign_mul_targetPos] at h
    have hr1 : reachEvas A d 1 t1 = U := by
      rw [reachEvas_eq_iff A hd 1 t1 (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
      have h := congrArg (fun x ↦ (-1 : ℝ) ^ ((1 : Fin 2) : ℕ) * x) ht1
      rwa [sign_mul_targetPos] at h
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hb_tendsto) (max (t0 : ℝ) (t1 : ℝ))
    refine ⟨N, fun i hi ↦ ?_⟩
    have hbi : max (t0 : ℝ) (t1 : ℝ) ≤ (breakTime A d (i + 1) : ℝ) := hN (i + 1) (by omega)
    have hmod : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
    rcases hmod with hm | hm
    · have hpar : (⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2) = 0 := by ext; exact hm
      have hle : U ≤ extractedEvas A d i := by
        unfold extractedEvas
        rw [hpar, ← hr0]
        exact le_maxEvas A hd 0 (le_trans (le_max_left _ _) hbi)
      exact le_trans (le_max_left _ _) hle
    · have hpar : (⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2) = 1 := by ext; exact hm
      have hle : U ≤ extractedEvas A d i := by
        unfold extractedEvas
        rw [hpar, ← hr1]
        exact le_maxEvas A hd 1 (le_trans (le_max_right _ _) hbi)
      exact le_trans (le_max_left _ _) hle
  let Z : ZigzagStrategy :=
    { d := d
      d_pos := hd
      evas := extractedEvas A d
      one_le_evas := hevas_ge_one
      evas_lt_add_two := hevas_lt
      tendsto_evas := hevas_tendsto }
  have hτ_ex : ∀ i : ℕ, ∃ τ : ℝ≥0,
      breakTime A d i ≤ τ ∧ τ < breakTime A d (i + 1) ∧
        reachEvas A d ⟨i % 2, Nat.mod_lt i (by omega)⟩ τ = extractedEvas A d i := by
    intro i
    let σi : Fin 2 := ⟨i % 2, Nat.mod_lt i (by omega)⟩
    obtain ⟨τ, hτ_mem, hτ_eq, _⟩ := exists_attains_maxEvas A hd σi (breakTime A d (i + 1))
    have hτ_eq' : reachEvas A d σi τ = extractedEvas A d i := hτ_eq
    have hτ_lt : τ < breakTime A d (i + 1) := by
      refine lt_of_le_of_ne hτ_mem.2 fun heq ↦ ?_
      rw [heq] at hτ_eq'
      have h1 := (hinv i).2.1
      have hσ_eq : (⟨(i + 1) % 2, Nat.mod_lt (i + 1) (by omega)⟩ : Fin 2) = 1 - σi :=
        parity_succ_eq_sub i
      rw [hσ_eq] at h1
      have hlt1 := reachEvas_other_lt_one A hd h1
      rw [fin2_sub_sub] at hlt1
      have hge1 : 1 ≤ extractedEvas A d i := hevas_ge_one i
      linarith
    have hbi_le : breakTime A d i ≤ τ := by
      by_contra hlt_bi
      push Not at hlt_bi
      rcases i with _ | _ | i
      · have hlt1 := reachEvas_lt_one_of_lt_firstReach (A := A) (d := d) 0 hlt_bi
        have hσ0 : σi = 0 := rfl
        rw [hσ0] at hτ_eq'
        linarith [hevas_ge_one 0]
      · have hlt1 := reachEvas_lt_one_of_lt_firstReach (A := A) (d := d) 1 hlt_bi
        have hσ1 : σi = 1 := rfl
        rw [hσ1] at hτ_eq'
        linarith [hevas_ge_one 1]
      · have hmax_prev : ∀ t ≤ breakTime A d (i + 1),
            reachEvas A d ⟨i % 2, Nat.mod_lt i (by omega)⟩ t ≤ extractedEvas A d i :=
          fun t ht ↦ le_maxEvas A hd _ ht
        have hle_prev := reachEvas_le_of_lt_nextBreak (A := A) (d := d)
          ⟨i % 2, Nat.mod_lt i (by omega)⟩ hmax_prev hlt_bi
        have hpar : (⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2) = σi := (parity_add_two i).symm
        rw [hpar] at hle_prev
        have hstrict := hevas_lt i
        linarith
    exact ⟨τ, hbi_le, hτ_lt, hτ_eq'⟩
  let τ : ℕ → ℝ≥0 := fun i ↦ (hτ_ex i).choose
  have hτ_spec : ∀ i : ℕ,
      breakTime A d i ≤ τ i ∧ τ i < breakTime A d (i + 1) ∧
        reachEvas A d ⟨i % 2, Nat.mod_lt i (by omega)⟩ (τ i) = extractedEvas A d i :=
    fun i ↦ (hτ_ex i).choose_spec
  have hτ_eq_pos : ∀ i : ℕ,
      (-1 : ℝ) ^ ((⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2) : ℕ) * A (τ i) =
        d + (1 - 1 / extractedEvas A d i) * (τ i : ℝ) := fun i ↦
    (reachEvas_eq_iff A hd _ (τ i) (lt_of_lt_of_le zero_lt_one (hevas_ge_one i))).mp
      (hτ_spec i).2.2
  have hr_ge : ∀ i : ℕ, 2 * Z.cumDist (i + 1) ≤ (τ i : ℝ) + |A (τ i)| := by
    intro i
    induction i with
    | zero =>
      have hpos0 := hτ_eq_pos 0
      have hu0 := hevas_ge_one 0
      have hopt : optTime (extractedEvas A d 0) d ≤ (τ 0 : ℝ) :=
        optTime_le_of_ge hu0 (le_of_eq hpos0.symm)
      rw [optTime_eq] at hopt
      have habs0 : |A (τ 0)| = d + (1 - 1 / extractedEvas A d 0) * (τ 0 : ℝ) := by
        have hv0 : 0 ≤ 1 - 1 / extractedEvas A d 0 := by
          simpa [targetSpeed_eq] using targetSpeed_nonneg hu0
        have hnn0 : 0 ≤ (-1 : ℝ) ^ ((⟨0 % 2, Nat.mod_lt 0 (by omega)⟩ : Fin 2) : ℕ) * A (τ 0) := by
          rw [hpos0]; nlinarith [(τ 0).coe_nonneg]
        rw [abs_eq_sign_mul hnn0, hpos0]
      rw [Z.cumDist_one, habs0]
      change 2 * (extractedEvas A d 0 * d) ≤
        (τ 0 : ℝ) + (d + (1 - 1 / extractedEvas A d 0) * (τ 0 : ℝ))
      have hu0_pos : 0 < extractedEvas A d 0 := lt_of_lt_of_le zero_lt_one hu0
      have hcoeff : 0 ≤ 2 - 1 / extractedEvas A d 0 := by
        have : 1 / extractedEvas A d 0 ≤ 1 := (div_le_one hu0_pos).mpr hu0
        linarith
      have hmul : (2 - 1 / extractedEvas A d 0) * (extractedEvas A d 0 * d) ≤
          (2 - 1 / extractedEvas A d 0) * (τ 0 : ℝ) :=
        mul_le_mul_of_nonneg_left hopt hcoeff
      have hlhs : (2 - 1 / extractedEvas A d 0) * (extractedEvas A d 0 * d) =
          2 * (extractedEvas A d 0 * d) - d := by
        field_simp [ne_of_gt hu0_pos]
      have hrhs : (2 - 1 / extractedEvas A d 0) * (τ 0 : ℝ) =
          (τ 0 : ℝ) + (1 - 1 / extractedEvas A d 0) * (τ 0 : ℝ) := by ring
      linarith
    | succ i ih =>
      have hle_τ : τ i ≤ τ (i + 1) :=
        le_trans (le_of_lt (hτ_spec i).2.1) (hτ_spec (i + 1)).1
      have hpos_i := hτ_eq_pos i
      have hpos_i1 := hτ_eq_pos (i + 1)
      rw [parity_succ_eq_sub i] at hpos_i1
      have hτ_ge := lipschitz_opposite_side_step hd hle_τ (hevas_ge_one i) (hevas_ge_one (i + 1))
        hpos_i hpos_i1
      have hu1 := hevas_ge_one (i + 1)
      have hu1_pos : 0 < extractedEvas A d (i + 1) := lt_of_lt_of_le zero_lt_one hu1
      have hv1 : 0 ≤ 1 - 1 / extractedEvas A d (i + 1) := by
        simpa [targetSpeed_eq] using targetSpeed_nonneg hu1
      have hpos_i1' :
          0 ≤ (-1 : ℝ) ^ ((1 - (⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2) : Fin 2) : ℕ) *
            A (τ (i + 1)) := by
        rw [hpos_i1]
        nlinarith [(τ (i + 1)).coe_nonneg]
      have habs_i1 : |A (τ (i + 1))| =
          d + (1 - 1 / extractedEvas A d (i + 1)) * (τ (i + 1) : ℝ) := by
        rw [abs_eq_sign_mul hpos_i1', hpos_i1]
      have hcoeff : 0 ≤ 2 - 1 / extractedEvas A d (i + 1) := by
        have : 1 / extractedEvas A d (i + 1) ≤ 1 := (div_le_one hu1_pos).mpr hu1
        linarith
      have hstep_le :
          (2 - 1 / extractedEvas A d (i + 1)) *
            (extractedEvas A d (i + 1) * (d + 2 * Z.cumDist (i + 1))) ≤
          (2 - 1 / extractedEvas A d (i + 1)) * (τ (i + 1) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff
        have h1 : extractedEvas A d (i + 1) * (d + 2 * Z.cumDist (i + 1)) ≤
            extractedEvas A d (i + 1) * (d + ((τ i : ℝ) + |A (τ i)|)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu1_pos)
        exact le_trans h1 hτ_ge
      have hlhs : (2 - 1 / extractedEvas A d (i + 1)) *
            (extractedEvas A d (i + 1) * (d + 2 * Z.cumDist (i + 1))) + d =
          2 * (extractedEvas A d (i + 1) * d +
            (2 * extractedEvas A d (i + 1) - 1) * Z.cumDist (i + 1)) := by
        field_simp [ne_of_gt hu1_pos]
        ring
      have hrhs : (2 - 1 / extractedEvas A d (i + 1)) * (τ (i + 1) : ℝ) + d =
          (τ (i + 1) : ℝ) + (d + (1 - 1 / extractedEvas A d (i + 1)) * (τ (i + 1) : ℝ)) := by
        ring
      rw [Z.cumDist_succ, habs_i1]
      change 2 * (extractedEvas A d (i + 1) * d +
          (2 * extractedEvas A d (i + 1) - 1) * Z.cumDist (i + 1)) ≤
        (τ (i + 1) : ℝ) + (d + (1 - 1 / extractedEvas A d (i + 1)) * (τ (i + 1) : ℝ))
      linarith
  refine ⟨Z, rfl, fun u hu ↦ competitiveRatio_le_competitiveRatio_of_sides fun σ ↦ ?_⟩
  rw [Z.competitiveRatioSide_eq σ hu]
  set k := Z.catchRound σ u
  cases hk : k with
  | zero =>
    simp only [Z.cumDist_zero, mul_zero, add_zero]
    exact one_le_competitiveRatioSide hu hd (hA.catches σ hu)
  | succ j =>
    have hk_spec : k % 2 = (σ : ℕ) ∧ u ≤ Z.evas k := Z.catchRound_spec σ u
    rw [hk] at hk_spec
    have hj_par : (⟨j % 2, Nat.mod_lt j (by omega)⟩ : Fin 2) = 1 - σ := by
      ext
      change j % 2 = (1 - σ).val
      have hpar : (j + 1) % 2 = (σ : ℕ) := hk_spec.1
      fin_cases σ <;> simp at hpar ⊢ <;> omega
    let tA : ℝ≥0 := ⟨catchTime A σ u d, catchTime_nonneg (hA.catches σ hu)⟩
    have htA_eq : (-1 : ℝ) ^ (σ : ℕ) * A tA = d + (1 - 1 / u) * (tA : ℝ) := by
      have h := catchTime_eq_targetPos (hA.catches σ hu)
      change A tA = targetPos σ u d (tA : ℝ) at h
      rw [h, sign_mul_targetPos]
    have htA_reach : reachEvas A d σ tA = u :=
      (reachEvas_eq_iff A hd σ tA (lt_of_lt_of_le zero_lt_one hu)).mpr htA_eq
    have hτj_lt_tA : τ j < tA := by
      have hτj_lt_b : τ j < breakTime A d (j + 1) := (hτ_spec j).2.1
      suffices hb_le_tA : breakTime A d (j + 1) ≤ tA from lt_of_lt_of_le hτj_lt_b hb_le_tA
      by_contra hlt_b
      push Not at hlt_b
      cases j with
      | zero =>
        have hσ1 : σ = 1 := by
          have hpar : 1 % 2 = (σ : ℕ) := hk_spec.1
          fin_cases σ
          · exfalso; exact absurd hpar (by decide)
          · rfl
        subst hσ1
        have hlt1 := reachEvas_lt_one_of_lt_firstReach (A := A) (d := d) 1 hlt_b
        linarith
      | succ j' =>
        have hpar_j' : j' % 2 = (σ : ℕ) := by
          have hpar : (j' + 2) % 2 = (σ : ℕ) := hk_spec.1
          omega
        have hu_gt : extractedEvas A d j' < u :=
          Z.catchRound_min σ u (j := j') (by omega) hpar_j'
        have hmax_prev : ∀ t ≤ breakTime A d (j' + 1),
            reachEvas A d ⟨j' % 2, Nat.mod_lt j' (by omega)⟩ t ≤ extractedEvas A d j' :=
          fun t ht ↦ le_maxEvas A hd _ ht
        have hle_prev := reachEvas_le_of_lt_nextBreak (A := A) (d := d)
          ⟨j' % 2, Nat.mod_lt j' (by omega)⟩ hmax_prev hlt_b
        have hpar_eq : (⟨j' % 2, Nat.mod_lt j' (by omega)⟩ : Fin 2) = σ := by
          ext; exact hpar_j'
        rw [hpar_eq] at hle_prev
        linarith
    have hpos_j := hτ_eq_pos j
    rw [hj_par] at hpos_j
    have htA_eq' : (-1 : ℝ) ^ ((1 - (1 - σ) : Fin 2) : ℕ) * A tA =
        d + (1 - 1 / u) * (tA : ℝ) := by
      rwa [fin2_sub_sub]
    have hstep := lipschitz_opposite_side_step hd (le_of_lt hτj_lt_tA)
      (hevas_ge_one j) hu hpos_j htA_eq'
    have hT_ge : u * (d + 2 * Z.cumDist (j + 1)) ≤ catchTime A σ u d := by
      have h1 := hr_ge j
      have h2 : u * (d + 2 * Z.cumDist (j + 1)) ≤ u * (d + ((τ j : ℝ) + |A (τ j)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (lt_of_lt_of_le zero_lt_one hu))
      exact le_trans h2 hstep
    rw [competitiveRatioSide_eq_div]
    have hopt_pos : 0 < u * d := mul_pos (lt_of_lt_of_le zero_lt_one hu) hd
    rw [le_div_iff₀ hopt_pos]
    have hcancel : (1 + 2 / d * Z.cumDist (j + 1)) * (u * d) =
        u * (d + 2 * Z.cumDist (j + 1)) := by
      field_simp [ne_of_gt hd]
    linarith

/-- **Zigzag Dominance** (`main.tex:241`): for any known starting distance `d > 0` and any
successful strategy `A : Strategy` (Definition 1), there exists a `ZigzagStrategy` `Z` with
`Z.d = d` such that `CR_Z(u, d) ≤ CR_A(u, d)` for all `u ≥ 1`. -/
theorem exists_zigzag_le_competitiveRatio {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) :
    ∃ Z : ZigzagStrategy, Z.d = d ∧
      ∀ u ≥ 1, competitiveRatio Z.toStrategy u d ≤ competitiveRatio A u d := by
  rcases lt_or_gt_of_ne (firstReach_ne hd hA) with h01 | h10
  · exact exists_zigzag_le_competitiveRatio_of_lt hd hA h01
  · have hAneg := hA.neg
    have h01' : firstReach A.neg d 0 < firstReach A.neg d 1 := by
      have hswap : ∀ σ : Fin 2, firstReach A.neg d σ = firstReach A d (1 - σ) := by
        intro σ
        unfold firstReach reachEvas
        congr 1; ext t
        simp only [Set.mem_ofPred_eq, Strategy.neg_apply]
        have hsign : (-1 : ℝ) ^ (σ : ℕ) * -A t = (-1 : ℝ) ^ ((1 - σ : Fin 2) : ℕ) * A t := by
          fin_cases σ <;> simp
        rw [hsign]
      rw [hswap 0, hswap 1]
      exact h10
    obtain ⟨Z, hZd, hle⟩ := exists_zigzag_le_competitiveRatio_of_lt hd hAneg h01'
    refine ⟨Z, hZd, fun u hu ↦ ?_⟩
    simpa [competitiveRatio_neg] using hle u hu

/-! ### Theorem 1 for Arbitrary Successful Strategies -/

/-- **Theorem 1** (`thm:no_speed:lower`, `main.tex:243-410`):
in the case where initial distance `d > 0` is known and speed `v` is unknown, no successful
strategy `A : Strategy` can satisfy `CR_A(u, d) ∈ O(u^{4 - ε})` for any constant `ε > 0`. -/
theorem not_isBigO_competitiveRatio {A : Strategy} {d : ℝ} (hd : 0 < d)
    (hA : A.IsSuccessfulForDist d) {ε : ℝ} (hε : 0 < ε) :
    ¬ (fun u : ℝ ↦ competitiveRatio A u d) =O[atTop] (fun u : ℝ ↦ u ^ (4 - ε)) := by
  intro hBigO
  obtain ⟨Z, hZd, hle⟩ := exists_zigzag_le_competitiveRatio hd hA
  have hZBigO : (fun u : ℝ ↦ competitiveRatio Z.toStrategy u Z.d) =O[atTop]
      (fun u : ℝ ↦ u ^ (4 - ε)) := by
    rw [Asymptotics.isBigO_iff] at hBigO ⊢
    rcases hBigO with ⟨C, hev⟩
    refine ⟨C, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with u hu hu1
    have hCRZ_nn : 0 ≤ competitiveRatio Z.toStrategy u Z.d :=
      le_trans zero_le_one
        (one_le_competitiveRatio hu1 Z.d_pos (Z.toStrategy_isSuccessfulForDist.catches 0 hu1))
    have hCRA_nn : 0 ≤ competitiveRatio A u d :=
      le_trans zero_le_one (one_le_competitiveRatio hu1 hd (hA.catches 0 hu1))
    rw [Real.norm_of_nonneg hCRZ_nn]
    rw [Real.norm_of_nonneg hCRA_nn] at hu
    rw [hZd]
    exact le_trans (hle u hu1) hu
  exact not_isBigO_competitiveRatio_zigzag Z hε hZBigO

end Papers.arxiv_2404_14300
