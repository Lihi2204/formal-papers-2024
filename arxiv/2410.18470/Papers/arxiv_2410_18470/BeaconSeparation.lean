module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_18470.GeometryBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Automatic Uniform Beacon Separation from Subgradient Non-Dominance

This module proves uniform positive beacon separation along collision-free Lipschitz trajectories
without artificial `∃ ε > 0` distance assumptions, using `BeaconConfig.SubgradientCondition`
(`autosam.tex`, Sections 3.2 and 4):

1. `BeaconConfig.bearingSum_inner_lower_of_subgradientCondition`: near each beacon `p_k`,
   `SubgradientCondition` forces a uniform positive directional projection
   `c ≤ ⟪∑ i, ω_i • g_i(x), e⟫` on a ball around `p_k`.
2. `BeaconConfig.exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum`: for Theorems 4 and 5,
   Lipschitzness of `δ`, `L²`-integrability of `∑ i, ω_i • g_i(δ(t))`, and `δ(t) ≠ p_i` imply
   `∃ ε > 0, ∀ t ≥ 0, ∀ i, ε ≤ cfg.distTo (δ t) i`.
3. `BeaconConfig.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv`: for Theorems 7, 8, and 9,
   Lipschitzness of `δ`, `z'(t) = ∑ i, ω_i • g_i(δ(t)) + rem(t)` with `z → 0` and `rem → 0`,
   and `δ(t) ≠ p_i` imply `∃ ε > 0, ∀ t ≥ 0, ∀ i, ε ≤ cfg.distTo (δ t) i`.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.bearingSum_inner_lower_of_subgradientCondition`
- `Papers.arxiv_2410_18470.BeaconConfig.exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum`
- `Papers.arxiv_2410_18470.BeaconConfig.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv`

## Source correspondence

- Supports collision-free non-dominance separation arguments in Theorems 4, 5, 7, 8, and 9 of
  `autosam.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Near any beacon `p_k`, `cfg.SubgradientCondition` forces a uniform positive directional
projection `c ≤ ⟪∑ i, ω_i g_i(x), e⟫` on a ball around `p_k`. -/
theorem bearingSum_inner_lower_of_subgradientCondition (hsub : cfg.SubgradientCondition)
    (k : Fin n) :
    ∃ (e : EuclideanSpace ℝ (Fin d)) (ρ c : ℝ),
      ‖e‖ = 1 ∧ 0 < ρ ∧ 0 < c ∧
      ∀ x ∈ Metric.ball (cfg.pos k) ρ,
        c ≤ ⟪∑ i : Fin n, cfg.weight i • cfg.bearing x i, e⟫_ℝ := by
  let u := ∑ i ∈ Finset.univ.erase k, cfg.weight i • cfg.bearing (cfg.pos k) i
  have hu_gt : cfg.weight k < ‖u‖ := hsub k
  have hu_pos : 0 < ‖u‖ := lt_trans (cfg.weight_pos k) hu_gt
  let e : EuclideanSpace ℝ (Fin d) := (‖u‖)⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hue : ⟪u, e⟫_ℝ = ‖u‖ := by
    dsimp only [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hu_pos.ne', one_mul]
  let S_erase : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∑ i ∈ Finset.univ.erase k, cfg.weight i • cfg.bearing x i
  have hS_cont : ContinuousAt S_erase (cfg.pos k) := by
    have hfn : S_erase = ∑ i ∈ Finset.univ.erase k, fun x ↦ cfg.weight i • cfg.bearing x i := by
      ext x; simp [S_erase]
    rw [hfn]
    refine Finset.sum_induction _ (fun f ↦ ContinuousAt f (cfg.pos k))
      (fun _ _ ha hb ↦ ha.add hb)
      (continuousAt_const : ContinuousAt (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) _)
      fun i hi ↦ ?_
    have hne_ik : cfg.pos k ≠ cfg.pos i :=
      fun h ↦ (Finset.ne_of_mem_erase hi) (cfg.pos_injective h).symm
    exact (cfg.continuousAt_bearing_of_ne hne_ik).const_smul (cfg.weight i)
  let gap := ‖u‖ - cfg.weight k
  have hgap_pos : 0 < gap := sub_pos.mpr hu_gt
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.continuousAt_iff.mp hS_cont (gap / 2) (half_pos hgap_pos)
  refine ⟨e, ρ, gap / 2, he_norm, hρ_pos, half_pos hgap_pos, fun x hx ↦ ?_⟩
  have hdiff_lt : ‖u - S_erase x‖ < gap / 2 := by
    have h1 := hρ_ball (by simpa [Metric.mem_ball] using hx)
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact h1
  have hinner_diff : ⟪u - S_erase x, e⟫_ℝ < gap / 2 := by
    calc
      ⟪u - S_erase x, e⟫_ℝ ≤ ‖u - S_erase x‖ * ‖e‖ := real_inner_le_norm _ _
      _ = ‖u - S_erase x‖ := by rw [he_norm, mul_one]
      _ < gap / 2 := hdiff_lt
  have hS_lower : ‖u‖ - gap / 2 ≤ ⟪S_erase x, e⟫_ℝ := by
    have h1 : ⟪u, e⟫_ℝ - ⟪S_erase x, e⟫_ℝ = ⟪u - S_erase x, e⟫_ℝ := (inner_sub_left _ _ _).symm
    linarith [hue]
  have hk_lower : -cfg.weight k ≤ cfg.weight k * ⟪cfg.bearing x k, e⟫_ℝ := by
    have hcs : -1 ≤ ⟪cfg.bearing x k, e⟫_ℝ := by
      have h1 := neg_le_abs ⟪cfg.bearing x k, e⟫_ℝ
      have h2 := abs_real_inner_le_norm (cfg.bearing x k) e
      have h3 : ‖cfg.bearing x k‖ * ‖e‖ ≤ 1 := by
        rw [he_norm, mul_one]; exact cfg.norm_bearing_le_one x k
      linarith
    nlinarith [cfg.weight_pos k]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), inner_add_left, real_inner_smul_left]
  change gap / 2 ≤ cfg.weight k * ⟪cfg.bearing x k, e⟫_ℝ + ⟪S_erase x, e⟫_ℝ
  dsimp only [gap] at hS_lower ⊢
  linarith

private lemma continuousOn_Ici_of_lipschitz {δ : ℝ → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M)
    (hδ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ‖δ t₁ - δ t₂‖ ≤ M * |t₁ - t₂|) :
    ContinuousOn δ (Set.Ici 0) := by
  let K : ℝ≥0 := ⟨M, hM⟩
  have hlip : LipschitzOnWith K δ (Set.Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq]
    exact hδ_lip t₁ ht₁ t₂ ht₂
  exact hlip.continuousOn

private lemma exists_ge_distTo_lt_of_not_uniform_sep
    {δ : ℝ → EuclideanSpace ℝ (Fin d)} (hδ_cont : ContinuousOn δ (Set.Ici 0))
    (hne : ∀ t ≥ 0, ∀ i, δ t ≠ cfg.pos i)
    (hnot : ¬ ∃ ε > 0, ∀ t ≥ 0, ∀ i, ε ≤ cfg.distTo (δ t) i)
    {T₀ r : ℝ} (hT₀ : 0 ≤ T₀) (hr : 0 < r) :
    ∃ t ≥ T₀, ∃ k : Fin n, cfg.distTo (δ t) k < r := by
  have hcomp_i : ∀ i : Fin n, ∃ εᵢ > 0, ∀ t ∈ Set.Icc 0 T₀, εᵢ ≤ cfg.distTo (δ t) i := by
    intro i
    have hcont_i : ContinuousOn (fun t ↦ cfg.distTo (δ t) i) (Set.Icc 0 T₀) := by
      have hfn : (fun t ↦ cfg.distTo (δ t) i) = fun t ↦ ‖cfg.pos i - δ t‖ :=
        funext fun t ↦ cfg.distTo_def (δ t) i
      rw [hfn]
      exact (continuousOn_const.sub (hδ_cont.mono Set.Icc_subset_Ici_self)).norm
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT₀⟩ hcont_i
    exact ⟨cfg.distTo (δ t₀) i, cfg.distTo_pos_iff.mpr (hne t₀ ht₀_mem.1 i),
      fun t ht ↦ ht₀_min ht⟩
  choose εᵢ hεᵢ_pos hεᵢ_bound using hcomp_i
  let idx0 : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  let ε := min r (Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ εᵢ)
  have hε_pos : 0 < ε := lt_min hr ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hεᵢ_pos i)
  have hnot' := hnot
  push Not at hnot'
  obtain ⟨t, ht0, k, hk⟩ := hnot' ε hε_pos
  have ht_ge : T₀ ≤ t := by
    by_contra ht_lt
    push Not at ht_lt
    have hle1 : ε ≤ εᵢ k := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
    have hle2 : εᵢ k ≤ cfg.distTo (δ t) k := hεᵢ_bound k t ⟨ht0, ht_lt.le⟩
    linarith
  exact ⟨t, ht_ge, k, lt_of_lt_of_le hk (min_le_left _ _)⟩

private lemma mem_ball_of_lipschitz_distTo_lt
    {δ : ℝ → EuclideanSpace ℝ (Fin d)} {M ρ₀ ρk t s : ℝ} {k : Fin n}
    (hM : 0 ≤ M) (hρ₀ : 0 < ρ₀) (hρ_le : ρ₀ ≤ ρk)
    (ht0 : 0 ≤ t) (hs : s ∈ Set.Icc t (t + ρ₀ / (2 * (M + 1))))
    (hδ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ‖δ t₁ - δ t₂‖ ≤ M * |t₁ - t₂|)
    (hk_dist : cfg.distTo (δ t) k < ρ₀ / 2) :
    δ s ∈ Metric.ball (cfg.pos k) ρk := by
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← distTo_def]
  have htri : cfg.distTo (δ s) k ≤ ‖δ s - δ t‖ + cfg.distTo (δ t) k := by
    have h := norm_sub_le (cfg.pos k - δ t) (δ s - δ t)
    have hsub : (cfg.pos k - δ t) - (δ s - δ t) = cfg.pos k - δ s := by abel
    rw [hsub] at h
    rw [distTo_def, distTo_def]
    linarith
  have hlip_s : ‖δ s - δ t‖ ≤ M * |s - t| := hδ_lip s (ht0.trans hs.1) t ht0
  let Δ := ρ₀ / (2 * (M + 1))
  have habs_s : |s - t| ≤ Δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact sub_le_iff_le_add'.mpr hs.2
  have hMΔ : M * Δ < ρ₀ / 2 := by
    have hM1 : (0 : ℝ) < M + 1 := by linarith
    have heq : M * Δ = (M / (M + 1)) * (ρ₀ / 2) := by
      dsimp only [Δ]; field_simp [hM1.ne']
    rw [heq]
    exact mul_lt_of_lt_one_left (half_pos hρ₀) ((div_lt_one hM1).mpr (by linarith))
  calc
    cfg.distTo (δ s) k ≤ M * |s - t| + cfg.distTo (δ t) k := by linarith
    _ ≤ M * Δ + cfg.distTo (δ t) k := by gcongr
    _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add hMΔ hk_dist
    _ = ρ₀ := by ring
    _ ≤ ρk := hρ_le

/-- Automatic uniform beacon separation from Lipschitzness of `δ`, `L²`-integrability of
`∑ i, ω_i g_i(δ(t))`, collision avoidance `δ(t) ≠ p_i`, and `cfg.SubgradientCondition`
(used to remove artificial margin assumptions in Theorems 4 and 5). -/
theorem exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum
    (hsub : cfg.SubgradientCondition)
    {δ : ℝ → EuclideanSpace ℝ (Fin d)} {M C : ℝ} (hM : 0 ≤ M)
    (hδ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ‖δ t₁ - δ t₂‖ ≤ M * |t₁ - t₂|)
    (hne : ∀ t ≥ 0, ∀ i, δ t ≠ cfg.pos i)
    (hl2 : ∀ T ≥ 0,
      ∫ t in (0 : ℝ)..T, ‖∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i‖ ^ 2 ≤ C) :
    ∃ ε > 0, ∀ t ≥ 0, ∀ i, ε ≤ cfg.distTo (δ t) i := by
  by_contra hnot
  have hδ_cont := continuousOn_Ici_of_lipschitz hM hδ_lip
  let S : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i
  have hS_cont : ContinuousOn S (Set.Ici 0) := cfg.continuousOn_sum_bearing_of_ne hδ_cont hne
  have hSq_cont : ContinuousOn (fun t ↦ ‖S t‖ ^ 2) (Set.Ici 0) := hS_cont.norm.pow 2
  have hSq_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ ‖S t‖ ^ 2) MeasureTheory.volume a b := fun a b ha hab ↦
    (hSq_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs ↦ ha.trans hs.1)).intervalIntegrable
  choose e ρ c he_norm hρ_pos hc_pos hc_bound using
    fun k ↦ cfg.bearingSum_inner_lower_of_subgradientCondition hsub k
  let idx0 : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  let ρ₀ := Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ ρ
  let c₀ := Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ c
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hρ_pos k
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hc_pos k
  let Δ := ρ₀ / (2 * (M + 1))
  have hΔ_pos : 0 < Δ := by positivity
  have hvisit : ∀ T₀ ≥ 0, ∃ t ≥ T₀, ∃ k : Fin n, cfg.distTo (δ t) k < ρ₀ / 2 :=
    fun T₀ hT₀ ↦ cfg.exists_ge_distTo_lt_of_not_uniform_sep hδ_cont hne hnot hT₀ (half_pos hρ₀_pos)
  let nextT : ℝ → ℝ := fun T₀ ↦ Classical.choose (hvisit (max 0 T₀) (le_max_left 0 T₀))
  let tSeq : ℕ → ℝ := Nat.rec (nextT 0) (fun _ prev ↦ nextT (prev + Δ))
  have htSeq_spec : ∀ m : ℕ, 0 ≤ tSeq m ∧ (∃ k : Fin n, cfg.distTo (δ (tSeq m)) k < ρ₀ / 2) ∧
      tSeq m + Δ ≤ tSeq (m + 1) := by
    intro m
    induction m with
    | zero =>
      have hspec := Classical.choose_spec (hvisit (max 0 0) (le_max_left 0 0))
      have h0 : 0 ≤ nextT 0 := le_trans (le_max_left 0 0) hspec.1
      have hspec1 := Classical.choose_spec
        (hvisit (max 0 (nextT 0 + Δ)) (le_max_left 0 (nextT 0 + Δ)))
      exact ⟨h0, hspec.2, le_trans (le_max_right 0 (nextT 0 + Δ)) hspec1.1⟩
    | succ m ih =>
      have hspec := Classical.choose_spec
        (hvisit (max 0 (tSeq m + Δ)) (le_max_left 0 (tSeq m + Δ)))
      have hnn : 0 ≤ tSeq (m + 1) := le_trans ih.1 (by linarith [ih.2.2])
      have hspec1 := Classical.choose_spec
        (hvisit (max 0 (tSeq (m + 1) + Δ)) (le_max_left 0 (tSeq (m + 1) + Δ)))
      exact ⟨hnn, hspec.2, le_trans (le_max_right 0 (tSeq (m + 1) + Δ)) hspec1.1⟩
  have hchunk : ∀ m : ℕ, Δ * c₀ ^ 2 ≤ ∫ s in (tSeq m)..(tSeq m + Δ), ‖S s‖ ^ 2 := by
    intro m
    obtain ⟨hm_nn, ⟨k, hk_dist⟩, _⟩ := htSeq_spec m
    have hs_mem : ∀ s ∈ Set.Icc (tSeq m) (tSeq m + Δ), c₀ ^ 2 ≤ ‖S s‖ ^ 2 := by
      intro s hs
      have hball := cfg.mem_ball_of_lipschitz_distTo_lt hM hρ₀_pos
        (Finset.inf'_le ρ (Finset.mem_univ k)) hm_nn hs hδ_lip hk_dist
      have hc_le : c₀ ≤ ⟪S s, e k⟫_ℝ :=
        (Finset.inf'_le c (Finset.mem_univ k)).trans (hc_bound k (δ s) hball)
      have hnorm_ge : c₀ ≤ ‖S s‖ := by
        have hcs : ⟪S s, e k⟫_ℝ ≤ ‖S s‖ := by
          have h := real_inner_le_norm (S s) (e k)
          rwa [he_norm k, mul_one] at h
        exact hc_le.trans hcs
      exact pow_le_pow_left₀ hc₀_pos.le hnorm_ge 2
    have hint_c := intervalIntegral.integral_mono_on (by linarith : tSeq m ≤ tSeq m + Δ)
      intervalIntegrable_const (hSq_int (tSeq m) (tSeq m + Δ) hm_nn (by linarith)) hs_mem
    simpa [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] using hint_c
  have hind : ∀ m : ℕ, (m : ℝ) * (Δ * c₀ ^ 2) ≤ ∫ s in (0 : ℝ)..(tSeq m), ‖S s‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact intervalIntegral.integral_nonneg (htSeq_spec 0).1 fun _ _ ↦ sq_nonneg _
    | succ m ih =>
      obtain ⟨hm_nn, _, hm_next⟩ := htSeq_spec m
      have hm1_nn : 0 ≤ tSeq m + Δ := by linarith
      have hi1 := intervalIntegral.integral_add_adjacent_intervals
        (hSq_int 0 (tSeq m) le_rfl hm_nn)
        (hSq_int (tSeq m) (tSeq m + Δ) hm_nn (by linarith))
      have hi2 := intervalIntegral.integral_add_adjacent_intervals
        (hSq_int 0 (tSeq m + Δ) le_rfl hm1_nn)
        (hSq_int (tSeq m + Δ) (tSeq (m + 1)) hm1_nn hm_next)
      have htail : 0 ≤ ∫ s in (tSeq m + Δ)..(tSeq (m + 1)), ‖S s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hm_next fun _ _ ↦ sq_nonneg _
      have hchunk_m := hchunk m
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (Δ * c₀ ^ 2))
  have hunit_pos : 0 < Δ * c₀ ^ 2 := mul_pos hΔ_pos (sq_pos_of_pos hc₀_pos)
  have hN_mul : C < (N : ℝ) * (Δ * c₀ ^ 2) := (div_lt_iff₀ hunit_pos).mp hN
  have hC_ge := hl2 (tSeq N) (htSeq_spec N).1
  linarith [hind N]

/-- Automatic uniform beacon separation from Lipschitzness of `δ`, a vanishing antiderivative
`z'(t) = ∑ i, ω_i g_i(δ(t)) + rem(t)` with `z(t) → 0` and `rem(t) → 0`, collision avoidance
`δ(t) ≠ p_i`, and `cfg.SubgradientCondition` (used in Theorems 7, 8, and 9). -/
theorem exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv
    (hsub : cfg.SubgradientCondition)
    {δ z rem : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (hδ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ‖δ t₁ - δ t₂‖ ≤ M * |t₁ - t₂|)
    (hne : ∀ t ≥ 0, ∀ i, δ t ≠ cfg.pos i)
    (hz : ∀ t ≥ 0,
      HasDerivAt z ((∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i) + rem t) t)
    (hz_lim : Tendsto z atTop (𝓝 0))
    (hrem_lim : Tendsto rem atTop (𝓝 0)) :
    ∃ ε > 0, ∀ t ≥ 0, ∀ i, ε ≤ cfg.distTo (δ t) i := by
  by_contra hnot
  have hδ_cont := continuousOn_Ici_of_lipschitz hM hδ_lip
  choose e ρ c he_norm hρ_pos hc_pos hc_bound using
    fun k ↦ cfg.bearingSum_inner_lower_of_subgradientCondition hsub k
  let idx0 : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  let ρ₀ := Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ ρ
  let c₀ := Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ c
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hρ_pos k
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hc_pos k
  let Δ := ρ₀ / (2 * (M + 1))
  have hΔ_pos : 0 < Δ := by positivity
  rw [Metric.tendsto_atTop] at hrem_lim hz_lim
  obtain ⟨T₁, hT₁⟩ := hrem_lim (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨T₂, hT₂⟩ := hz_lim (Δ * c₀ / 8) (by positivity)
  let T₀ := max 0 (max T₁ T₂)
  obtain ⟨t, ht_ge, k, hk_dist⟩ :=
    cfg.exists_ge_distTo_lt_of_not_uniform_sep hδ_cont hne hnot (le_max_left 0 (max T₁ T₂))
      (half_pos hρ₀_pos)
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht_ge
  let φ : ℝ → ℝ := fun s ↦ ⟪e k, z s⟫_ℝ
  let φ' : ℝ → ℝ :=
    fun s ↦ ⟪e k, (∑ i : Fin n, cfg.weight i • cfg.bearing (δ s) i) + rem s⟫_ℝ
  have hφ_deriv : ∀ s ∈ Set.Icc t (t + Δ), HasDerivAt φ (φ' s) s := fun s hs ↦
    HasFDerivAt.comp_hasDerivAt s (innerSL ℝ (e k)).hasFDerivAt (hz s (ht0.trans hs.1))
  have hφ_cont : ContinuousOn φ (Set.Icc t (t + Δ)) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith) hφ_cont
    fun s hs ↦ hφ_deriv s ⟨hs.1.le, hs.2.le⟩
  have hφ'_ge : c₀ / 2 ≤ φ' ξ := by
    have hξ_icc : ξ ∈ Set.Icc t (t + Δ) := ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    have hball := cfg.mem_ball_of_lipschitz_distTo_lt hM hρ₀_pos
      (Finset.inf'_le ρ (Finset.mem_univ k)) ht0 hξ_icc hδ_lip hk_dist
    have hc_le : c₀ ≤ ⟪∑ i : Fin n, cfg.weight i • cfg.bearing (δ ξ) i, e k⟫_ℝ :=
      (Finset.inf'_le c (Finset.mem_univ k)).trans (hc_bound k (δ ξ) hball)
    have hξ_T₁ : T₁ ≤ ξ := le_trans (le_trans (le_max_left T₁ T₂) (le_max_right 0 _))
      (ht_ge.trans hξ_icc.1)
    have hrem_lt : ‖rem ξ‖ < c₀ / 2 := by
      simpa [dist_zero_right] using hT₁ ξ hξ_T₁
    have hrem_in : -(c₀ / 2) ≤ ⟪e k, rem ξ⟫_ℝ := by
      have h1 := neg_le_abs ⟪e k, rem ξ⟫_ℝ
      have h2 := abs_real_inner_le_norm (e k) (rem ξ)
      rw [he_norm k, one_mul] at h2
      linarith
    rw [real_inner_comm] at hc_le
    dsimp only [φ']
    rw [inner_add_right]
    linarith
  have hdiff_ge : Δ * (c₀ / 2) ≤ φ (t + Δ) - φ t := by
    have hslope' : φ (t + Δ) - φ t = Δ * φ' ξ := by
      rw [hξ_slope, show (t + Δ) - t = Δ by ring]
      field_simp [hΔ_pos.ne']
    rw [hslope']
    exact mul_le_mul_of_nonneg_left hφ'_ge hΔ_pos.le
  have ht_T₂ : T₂ ≤ t := le_trans (le_trans (le_max_right T₁ T₂) (le_max_right 0 _)) ht_ge
  have htΔ_T₂ : T₂ ≤ t + Δ := by linarith
  have hz1 : ‖z t‖ < Δ * c₀ / 8 := by simpa [dist_zero_right] using hT₂ t ht_T₂
  have hz2 : ‖z (t + Δ)‖ < Δ * c₀ / 8 := by simpa [dist_zero_right] using hT₂ (t + Δ) htΔ_T₂
  have hφ1 : |φ t| ≤ ‖z t‖ := by
    dsimp only [φ]
    simpa [he_norm k] using abs_real_inner_le_norm (e k) (z t)
  have hφ2 : |φ (t + Δ)| ≤ ‖z (t + Δ)‖ := by
    dsimp only [φ]
    simpa [he_norm k] using abs_real_inner_le_norm (e k) (z (t + Δ))
  have hpos : 0 < Δ * c₀ := mul_pos hΔ_pos hc₀_pos
  linarith [(abs_le.mp hφ1).1, (abs_le.mp hφ2).2,
    show Δ * c₀ / 8 + Δ * c₀ / 8 < Δ * (c₀ / 2) by linarith]

end BeaconConfig

end Papers.arxiv_2410_18470
