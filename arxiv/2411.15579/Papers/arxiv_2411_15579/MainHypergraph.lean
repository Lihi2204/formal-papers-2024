module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15579.HypergraphCritical
public import Papers.arxiv_2411_15579.HypergraphSupercritical

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Main Phase-Transition Theorem for Degenerate Hypergraph $p$-Norm Turán Problems

This module formalizes the main hypergraph phase-transition theorem
and the subsequent remarks from Section 1 (`lines 333–371`) of `arXiv:2411.15579` (*Phase
transition of degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi Liu, Jie Ma, and Oleg
Pikhurko), re-exporting `HypergraphSubcritical`, `HypergraphSupercritical`, and
`HypergraphCritical` under strictly standard Lean axioms inside
`namespace Papers.arxiv_2411_15579`.

## Main declarations

- `thm_main_r_graph`, `thm_main_r_graph_two`: main hypergraph phase-transition theorem and exact
  `r = 2` supercritical limit.
- `remark_rational_exponent_tight`: consequence of Erdős–Simonovits's Rational Exponent
  Conjecture (`UniformHypergraph.RationalExponentConjecture`) showing exponent tightness of
  `\label{THM:main-r-graph}` for `r = 2` and `1 < p < 1 / (1 - α)` (Section 1 Remark, bullet 1).
- `remark_main_r_graph_le_sub_two`, `remark_main_r_graph_two_tau_one`,
  `counterexample_remark_main_r_graph_p_one`: the `β ≤ r - 2` corollary, the `r = 2`,
  `\tau_{\mathrm{part}}(F) = 1` linear-exponent remark for `p ≥ 1`, and the `p = 1`
  counterexample on `K_{1, 3}`.
- Re-exported from `HypergraphSubcritical`, `HypergraphSupercritical`, and `HypergraphCritical`:
  `thm_erdos_exponent`, `prop_hypergraph_kst_zaran`, `prop_r_graph_small_p`,
  `prop_r_graph_small_p_theta`, `claim_r_gp_p_large_U_upper`, `claim_r_gp_p_large_tilde_H`,
  `prop_r_graph_large_p`, `prop_divide_log_bound`, `thm_r_graph_critical_point`, and
  `counterexample_r_graph_critical_point_ge_r_sub_one`.

## Source correspondence

- `arXiv-version.tex`:
  - `\label{THM:main-r-graph}` (`lines 333–352`): `thm_main_r_graph`, `thm_main_r_graph_two`.
  - Remark, bullet 1 (`lines 356–361`): `remark_rational_exponent_tight`.
  - Remark, bullet 2 (`lines 363–371`): `remark_main_r_graph_le_sub_two`,
    `remark_main_r_graph_two_tau_one`, `counterexample_remark_main_r_graph_p_one`.

## Formalization Notes

1. In the remark after `\label{THM:main-r-graph}` (`arXiv-version.tex`, line 367), the case `p = 1`
   with `\tau_{\mathrm{part}}(\mathcal{F}) = 1` (for example `F = K_{1, 3}` when `r = 2`, where
   `\mathrm{ex}(n, K_{1, 3}) \le n` and `\mathrm{ex}_1(n, K_{1, 3}) \ge 2n` for `n \ge 3`)
   requires `1 < p` as in `\label{THM:main-r-graph}` (line 334); `remark_main_r_graph_le_sub_two`
   states this conclusion with `1 < p`, `counterexample_remark_main_r_graph_p_one` certifies the
   failure at `p = 1` on `K_{1, 3}`, and `remark_main_r_graph_two_tau_one` formalizes the
   `r = 2`, `\tau_{\mathrm{part}}(F) = 1` bound `\mathrm{ex}_p(n, \mathcal{F}) =
   \Theta(\mathrm{ex}(n, \mathcal{F}))` for every `p \ge 1`.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter TauCeti

/-! ### Section 1: Main phase-transition theorem and remarks -/

section MainTheorem

private lemma turanNumber_isBigO_rpow_mono {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {β γ : ℝ} (hβγ : β ≤ γ)
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) :
    (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + γ) := by
  refine hO.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)

/-- Main hypergraph `p`-norm phase-transition theorem: for `2 ≤ r`,
`(r : ℝ) - 2 ≤ α < (r : ℝ) - 1`, `1 < p`, and a Turán-degenerate family `ℱ` of `r`-graphs with
`ex(n, ℱ) = O(n ^ (1 + α))`:
(1) if `p < 1 / (r - 1 - α)`, then `ex_p(n, ℱ) = O(n ^ (1 + p * α))`;
(2) if `1 / (r - 1 - α) < p`, then
`ex_p(n, ℱ) ≤ (τ_part(ℱ) - 1 + o(1)) * n.choose (r - 1) ^ p`. -/
theorem thm_main_r_graph {r : ℕ} (hr : 2 ≤ r) {α p : ℝ}
    (hα_lo : (r : ℝ) - 2 ≤ α) (hα_hi : α < (r : ℝ) - 1) (hp1 : 1 < p)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hdeg : UniformHypergraph.IsTuranDegenerate r ℱ)
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α)) :
    (p < 1 / ((r : ℝ) - 1 - α) →
      ∃ C_ℱ : ℝ, 0 < C_ℱ ∧ ∀ᶠ n : ℕ in Filter.atTop,
        UniformHypergraph.pNormTuranNumber r ℱ n p ≤ C_ℱ * (n : ℝ) ^ (1 + p * α)) ∧
    (1 / ((r : ℝ) - 1 - α) < p →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        UniformHypergraph.pNormTuranNumber r ℱ n p ≤
          (((UniformHypergraph.familyPartitionCoverNum r ℱ - 1 : ℕ) : ℝ) + ε) *
            (n.choose (r - 1) : ℝ) ^ p) := by
  refine ⟨fun hp_lt ↦ prop_r_graph_small_p hr hO hp1 hp_lt, fun hp_gt ε hε ↦ ?_⟩
  rcases lt_or_eq_of_le hα_lo with hα_strict | rfl
  · exact prop_r_graph_large_p hr hα_strict hα_hi hdeg hO hp_gt ε hε
  · have hp_pos : 0 < p := zero_lt_one.trans hp1
    let α' : ℝ := (r : ℝ) - 1 - (1 + 1 / p) / 2
    have hα'_lo : (r : ℝ) - 2 < α' := by
      have : 1 / p < 1 := (div_lt_one hp_pos).mpr hp1
      dsimp [α']; linarith
    have hα'_hi : α' < (r : ℝ) - 1 := by dsimp [α']; linarith [one_div_pos.mpr hp_pos]
    have hp_gt' : 1 / ((r : ℝ) - 1 - α') < p := by
      rw [div_lt_iff₀ (sub_pos.mpr hα'_hi),
        show p * ((r : ℝ) - 1 - α') = (p + 1) / 2 by dsimp [α']; field_simp [hp_pos.ne']; ring]
      linarith
    exact prop_r_graph_large_p hr hα'_lo hα'_hi hdeg
      (turanNumber_isBigO_rpow_mono hα'_lo.le hO) hp_gt' ε hε

/-- Exact asymptotic leading constant in the supercritical `r = 2` regime: for `0 ≤ α < 1`,
`1 / (1 - α) < p`, and a degenerate family `ℱ` of `2`-uniform hypergraphs with
`ex(n, ℱ) = O(n ^ (1 + α))`, `ex_p(n, ℱ) / n ^ p → τ_ind(ℱ) - 1` as `n → ∞`. -/
theorem thm_main_r_graph_two {α p : ℝ} (hα_lo : 0 ≤ α) (hα_hi : α < 1)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m))}
    (hdeg : UniformHypergraph.IsTuranDegenerate 2 ℱ)
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber 2 ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α))
    (hp_gt : 1 / (1 - α) < p) :
    Filter.Tendsto
      (fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber 2 ℱ n p / (n : ℝ) ^ p)
      Filter.atTop (nhds ((UniformHypergraph.familyIndepCoverNum 2 ℱ - 1 : ℕ) : ℝ)) := by
  by_cases hne : ∀ G ∈ ℱ, G.2.edges.Nonempty
  swap
  · push Not at hne
    rcases hne with ⟨G₀, hG₀, hemp⟩
    have hGp : G₀.2.IsPartite := UniformHypergraph.isPartite_iff.mpr
      ⟨fun _ ↦ 0, fun e he ↦ absurd he (hemp ▸ notMem_empty e)⟩
    have hG0_ind : G₀.2.indepCoverNum = 0 := Nat.eq_zero_of_le_zero <|
      (UniformHypergraph.indepCoverNum_le_of_forall_card_inter (S := ∅)
        fun e he ↦ absurd he (hemp ▸ notMem_empty e)).trans_eq card_empty
    have hτ0 : UniformHypergraph.familyIndepCoverNum 2 ℱ = 0 := Nat.eq_zero_of_le_zero <|
      (UniformHypergraph.familyIndepCoverNum_le hG₀ hGp).trans_eq hG0_ind
    rw [hτ0, Nat.zero_sub, Nat.cast_zero]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop G₀.1] with n hn
    rw [pNormTuranNumber_eq_zero_of_exists_edges_empty hG₀ hemp hn p, zero_div]
  have hp1 : 1 < p := ((one_le_div (sub_pos.mpr hα_hi)).mpr (by linarith)).trans_lt hp_gt
  have hτ_eq : UniformHypergraph.familyIndepCoverNum 2 ℱ =
      UniformHypergraph.familyPartitionCoverNum 2 ℱ :=
    UniformHypergraph.familyIndepCoverNum_eq_familyPartitionCoverNum_of_two ℱ
  let t : ℕ := UniformHypergraph.familyIndepCoverNum 2 ℱ - 1
  have hτ_pos : 1 ≤ UniformHypergraph.familyIndepCoverNum 2 ℱ := by
    rcases exists_min_part_coloring (by omega : 1 ≤ 2)
      ((UniformHypergraph.isTuranDegenerate_iff_exists_isPartite (by omega)).mp hdeg) hne with
      ⟨_, _, s, _, hs_pos, hs0_eq, _⟩
    rw [hτ_eq, ← hs0_eq]; exact hs_pos ⟨0, by omega⟩
  have ht_lt : t < UniformHypergraph.familyIndepCoverNum 2 ℱ := by omega
  have hstar_free : ∀ n : ℕ, (UniformHypergraph.starLikeHypergraph 2 n t).IsFree ℱ := by
    intro n
    have hstar_part : (UniformHypergraph.starLikeHypergraph 2 n t).IsPartite := by
      rw [UniformHypergraph.isPartite_iff]
      refine ⟨fun v ↦ if v.val < t then 0 else 1, fun e he ⦃u⦄ hue ⦃v⦄ hve hcol ↦ ?_⟩
      rcases UniformHypergraph.mem_edges_starLikeHypergraph_iff.mp he with ⟨hec, heA⟩
      by_cases hu : u.val < t <;> by_cases hv : v.val < t
      · exact card_le_one.mp heA.le u (mem_inter.mpr ⟨hue, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
          v (mem_inter.mpr ⟨hve, mem_filter.mpr ⟨mem_univ _, hv⟩⟩)
      · simp [hu, hv] at hcol
      · simp [hu, hv] at hcol
      · rcases card_eq_one.mp heA with ⟨w, hw⟩
        rcases mem_inter.mp (hw ▸ mem_singleton_self w) with ⟨hw_mem, hwA⟩
        have hwlt : w.val < t := (mem_filter.mp hwA).2
        have huw : u ≠ w := fun hEq ↦ hu (hEq ▸ hwlt)
        have hvw : v ≠ w := fun hEq ↦ hv (hEq ▸ hwlt)
        exact card_le_one.mp (by rw [card_erase_of_mem hw_mem, hec] : #(e.erase w) ≤ 1)
          u (mem_erase.mpr ⟨huw, hue⟩) v (mem_erase.mpr ⟨hvw, hve⟩)
    rw [UniformHypergraph.isFree_iff]
    intro G hG hemb
    by_cases hGp : G.2.IsPartite
    · exact UniformHypergraph.isFree_starLikeHypergraph
        (ht_lt.trans_le (UniformHypergraph.familyIndepCoverNum_le hG hGp)) hemb
    · exact hGp (UniformHypergraph.IsPartite.of_embeds hemb hstar_part)
  have htend_lo : Filter.Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 - (t : ℝ) / (n : ℝ)) ^ p)
      Filter.atTop (nhds (t : ℝ)) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 - (t : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa only [Real.one_rpow, mul_one] using
      (hdiv.rpow_const (Or.inl one_ne_zero)).const_mul (t : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← Filter.eventually_atTop]
  have hup := (thm_main_r_graph (r := 2) (by omega) (by norm_num; exact hα_lo)
    (by norm_num; exact hα_hi) hp1 hdeg hO).2
    (by rw [show ((2 : ℕ) : ℝ) - 1 - α = 1 - α by norm_num]; exact hp_gt)
    (ε / 2) (half_pos hε)
  have hlo_ev := htend_lo.eventually (lt_mem_nhds (by linarith : (t : ℝ) - ε / 2 < (t : ℝ)))
  filter_upwards [eventually_ge_atTop (max t 1), hup, hlo_ev] with n hn hup_n hlo_n
  have hnt : t ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hupper_div : UniformHypergraph.pNormTuranNumber 2 ℱ n p / (n : ℝ) ^ p ≤ (t : ℝ) + ε / 2 := by
    rw [show (n.choose (2 - 1) : ℝ) = (n : ℝ) by simp, ← hτ_eq] at hup_n
    exact (div_le_iff₀ hnp_pos).mpr hup_n
  have hlower_div : (t : ℝ) - ε / 2 < UniformHypergraph.pNormTuranNumber 2 ℱ n p / (n : ℝ) ^ p := by
    have hstar : (t : ℝ) * ((n - t : ℕ) : ℝ) ^ p ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n p := by
      simpa [Nat.choose_one_right] using (UniformHypergraph.degreePower_starLikeHypergraph_ge
        (by omega : 1 ≤ 2) hnt p).trans (UniformHypergraph.degreePower_le_pNormTuranNumber
        (hstar_free n) p)
    have hratio : (t : ℝ) * (1 - (t : ℝ) / (n : ℝ)) ^ p =
        (t : ℝ) * ((n - t : ℕ) : ℝ) ^ p / (n : ℝ) ^ p := by
      rw [show 1 - (t : ℝ) / (n : ℝ) = ((n - t : ℕ) : ℝ) / (n : ℝ) by
        rw [Nat.cast_sub hnt, sub_div, div_self hn_pos.ne'],
        Real.div_rpow (Nat.cast_nonneg _) hn_pos.le, mul_div_assoc]
    exact hlo_n.trans_le (hratio.trans_le (div_le_div_of_nonneg_right hstar hnp_pos.le))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Section 1 Remark, bullet 1 (`arXiv-version.tex`, lines 356–361): assuming Erdős–Simonovits's
Rational Exponent Conjecture (`UniformHypergraph.RationalExponentConjecture`), for every finite
Turán-degenerate family `ℱ` of `2`-graphs with `2 ≤ #F.2.edges` for all `F ∈ ℱ`, there exist
`α : ℚ` (`α < 1`) and `c > 0` with `ex(n, ℱ) / n ^ (1 + α) → c`, which entails
`n ^ (1 + p * α) =O ex_p(n, ℱ)` for every `p ≥ 1` and `ex_p(n, ℱ) =O n ^ (1 + p * α)` for every
`p ∈ (1, 1 / (2 - 1 - α))`. -/
theorem remark_rational_exponent_tight
    (hConj : UniformHypergraph.RationalExponentConjecture)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m))}
    (hfin : ℱ.Finite) (hdeg : UniformHypergraph.IsTuranDegenerate 2 ℱ)
    (hE : ∀ F ∈ ℱ, 2 ≤ #F.2.edges) :
    ∃ (α : ℚ) (c : ℝ), 0 < c ∧ (α : ℝ) < 1 ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)))
        Filter.atTop (nhds c) ∧
      (∀ p : ℝ, 1 ≤ p →
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + p * (α : ℝ))) =O[Filter.atTop]
          fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber 2 ℱ n p) ∧
      (∀ p : ℝ, 1 < p → p < 1 / ((2 : ℝ) - 1 - (α : ℝ)) →
        (fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber 2 ℱ n p) =O[Filter.atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (1 + p * (α : ℝ))) := by
  obtain ⟨α, c, hc, htend⟩ :=
    (UniformHypergraph.rationalExponentConjecture_iff.mp hConj) ℱ hfin hdeg hE
  have hα_lt1 : (α : ℝ) < 1 := by
    by_contra! hge
    obtain ⟨δ, hδ, C, _, hC⟩ :=
      UniformHypergraph.exists_turanNumber_le_rpow_of_isTuranDegenerate (by omega : 2 ≤ 2) hdeg
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C
    have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
        (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)) ≤
          C * (n : ℝ) ^ (-δ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have h1 : (UniformHypergraph.turanNumber 2 ℱ n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - δ) := by
        simpa using hC n
      have hpow_le : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (1 + (α : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hnp_pos : 0 < (n : ℝ) ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      calc (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ))
          ≤ C * (n : ℝ) ^ ((2 : ℝ) - δ) / (n : ℝ) ^ (1 + (α : ℝ)) :=
            div_le_div_of_nonneg_right h1 hnp_pos.le
        _ ≤ C * (n : ℝ) ^ ((2 : ℝ) - δ) / (n : ℝ) ^ (2 : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity)
              (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_pos_of_pos hn_pos _) hpow_le
        _ = C * ((n : ℝ) ^ ((2 : ℝ) - δ) / (n : ℝ) ^ (2 : ℝ)) := by ring
        _ = C * (n : ℝ) ^ (-δ) := by
            rw [← Real.rpow_sub hn_pos]; ring_nf
    have hc_le : c ≤ 0 := le_of_tendsto_of_tendsto htend htend0 hle_ev
    linarith
  have hev_two_sided : ∀ᶠ n : ℕ in Filter.atTop,
      (c / 2) * (n : ℝ) ^ (1 + (α : ℝ)) ≤ (UniformHypergraph.turanNumber 2 ℱ n : ℝ) ∧
        (UniformHypergraph.turanNumber 2 ℱ n : ℝ) ≤
          (c + c / 2) * (n : ℝ) ^ (1 + (α : ℝ)) := by
    have hmetric := (Metric.tendsto_atTop.mp htend) (c / 2) (half_pos hc)
    rw [← Filter.eventually_atTop] at hmetric
    filter_upwards [hmetric, eventually_ge_atTop 1] with n hdist hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnp_pos : 0 < (n : ℝ) ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.dist_eq, abs_lt] at hdist
    have hlo : c / 2 ≤ (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)) := by
      linarith
    have hhi : (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)) ≤
        c + c / 2 := by
      linarith
    exact ⟨(le_div_iff₀ hnp_pos).mp hlo, (div_le_iff₀ hnp_pos).mp hhi⟩
  have hO_ex : (fun n : ℕ ↦ (UniformHypergraph.turanNumber 2 ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + (α : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨c + c / 2, ?_⟩
    filter_upwards [hev_two_sided, eventually_ge_atTop 1] with n hn _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact hn.2
  refine ⟨α, c, hc, hα_lt1, htend, fun p hp ↦ ?_, fun p hp1 hp_lt ↦ ?_⟩
  · have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
    refine Asymptotics.isBigO_iff.mpr ⟨(c ^ p)⁻¹, ?_⟩
    filter_upwards [hev_two_sided, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlow := turan_number_p_lower_bound hp n (r := 2) (ℱ := ℱ)
    have hdiv : c * (n : ℝ) ^ (α : ℝ) ≤
        (2 : ℝ) * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hn.1 (by norm_num : (0 : ℝ) ≤ 2)
      have hlhs : 2 * (c / 2 * (n : ℝ) ^ (1 + (α : ℝ))) = c * (n : ℝ) * (n : ℝ) ^ (α : ℝ) := by
        rw [Real.rpow_add hn_pos 1 (α : ℝ), Real.rpow_one]; ring
      rw [hlhs] at hmul
      rw [le_div_iff₀ hn_pos]
      linarith
    have hpow : (c * (n : ℝ) ^ (α : ℝ)) ^ p ≤
        ((2 : ℝ) * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ)) ^ p :=
      Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg hn_pos.le _)) hdiv (by positivity)
    have hmain : c ^ p * (n : ℝ) ^ (1 + p * (α : ℝ)) ≤
        UniformHypergraph.pNormTuranNumber 2 ℱ n p := by
      calc c ^ p * (n : ℝ) ^ (1 + p * (α : ℝ))
          = (n : ℝ) * (c ^ p * ((n : ℝ) ^ (α : ℝ)) ^ p) := by
            rw [← Real.rpow_mul hn_pos.le, show (α : ℝ) * p = p * (α : ℝ) by ring,
              Real.rpow_add hn_pos 1 (p * (α : ℝ)), Real.rpow_one]
            ring
        _ = (n : ℝ) * (c * (n : ℝ) ^ (α : ℝ)) ^ p := by
            rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn_pos.le _)]
        _ ≤ (n : ℝ) * ((2 : ℝ) * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) / (n : ℝ)) ^ p :=
            mul_le_mul_of_nonneg_left hpow hn_pos.le
        _ ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n p := by simpa using hlow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _)]
    exact (le_inv_mul_iff₀ hcp_pos).mpr hmain
  · have h1a_pos : 0 < (2 : ℝ) - 1 - (α : ℝ) := by linarith
    have hα_nonneg : (2 : ℝ) - 2 ≤ (α : ℝ) := by
      have h1lt : 1 < 1 / ((2 : ℝ) - 1 - (α : ℝ)) := hp1.trans hp_lt
      have : (2 : ℝ) - 1 - (α : ℝ) < 1 := (one_lt_div h1a_pos).mp h1lt
      linarith
    have hα_hi : (α : ℝ) < (2 : ℝ) - 1 := by linarith
    obtain ⟨C_ℱ, _, hCℱ⟩ :=
      (thm_main_r_graph (r := 2) (by omega) hα_nonneg hα_hi hp1 hdeg hO_ex).1 hp_lt
    refine Asymptotics.isBigO_iff.mpr ⟨C_ℱ, ?_⟩
    filter_upwards [hCℱ, eventually_ge_atTop 1] with n hn _
    rw [Real.norm_of_nonneg (UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact hn

/-- Sub-`(r - 2)` Turán exponent bound: if `ex(n, ℱ) = O(n ^ (1 + β))` for some `β ≤ r - 2`,
then for every `p > 1`, `ex_p(n, ℱ) ≤ (τ_part(ℱ) - 1 + o(1)) * n.choose (r - 1) ^ p`. -/
theorem remark_main_r_graph_le_sub_two {r : ℕ} (hr : 2 ≤ r) {β p : ℝ}
    (hβ : β ≤ (r : ℝ) - 2) (hp1 : 1 < p)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hdeg : UniformHypergraph.IsTuranDegenerate r ℱ)
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      UniformHypergraph.pNormTuranNumber r ℱ n p ≤
        (((UniformHypergraph.familyPartitionCoverNum r ℱ - 1 : ℕ) : ℝ) + ε) *
          (n.choose (r - 1) : ℝ) ^ p := by
  have hp_gt : 1 / ((r : ℝ) - 1 - ((r : ℝ) - 2)) < p := by
    rw [show (r : ℝ) - 1 - ((r : ℝ) - 2) = 1 by ring, div_one]; exact hp1
  exact (thm_main_r_graph hr le_rfl (by linarith) hp1 hdeg
    (turanNumber_isBigO_rpow_mono hβ hO)).2 hp_gt

private lemma two_hypergraph_degree_lt_of_isFree_partitionCoverNum_eq_one {m n : ℕ}
    {F : UniformHypergraph 2 (Fin m)} (htau : F.partitionCoverNum = 1)
    {H : UniformHypergraph 2 (Fin n)} (hfree : ¬ F.Embeds H) (v : Fin n) :
    H.degree v + 1 < m := by
  classical
  have hpart : F.IsPartite := by
    by_contra hnot
    rw [UniformHypergraph.partitionCoverNum_eq_zero_of_not_isPartite hnot] at htau
    omega
  have hneF : F.edges.Nonempty := by
    by_contra! hemp
    have h0 : F.partitionCoverNum ≤ 0 := by
      rw [F.partitionCoverNum_eq_sInf_coloring (by omega : 1 ≤ 2)]
      refine Nat.sInf_le ⟨fun _ ↦ 1, fun e he ↦ absurd he (hemp ▸ notMem_empty e), ?_⟩
      simp
    omega
  rcases hneF with ⟨e₀, he₀⟩
  have hm2 : 2 ≤ m := by
    have := card_le_univ e₀; rw [F.edge_card e₀ he₀, Fintype.card_fin] at this; exact this
  have hne_col : ((fun col : Fin m → Fin 2 ↦ #(univ.filter fun u ↦ col u = ⟨0, by omega⟩)) ''
      {col : Fin m → Fin 2 | ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}).Nonempty := by
    rcases UniformHypergraph.isPartite_iff.mp hpart with ⟨c, hc⟩
    exact ⟨_, c, fun e he u hu v hv ↦ hc e he hu hv, rfl⟩
  have hmin := Nat.sInf_mem hne_col
  rw [← F.partitionCoverNum_eq_sInf_coloring (by omega : 1 ≤ 2), htau] at hmin
  rcases hmin with ⟨col, hcol, hcol1⟩
  rcases card_eq_one.mp hcol1 with ⟨u₀, hu₀⟩
  have hu₀_mem : ∀ e ∈ F.edges, u₀ ∈ e := fun e he ↦ by
    have himg : e.image col = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (hcol e he), F.edge_card e he, Fintype.card_fin]
    rcases mem_image.mp (himg ▸ mem_univ (⟨0, by omega⟩ : Fin 2)) with ⟨x, hxe, hcx⟩
    have hx_eq : x = u₀ := mem_singleton.mp (hu₀ ▸ mem_filter.mpr ⟨mem_univ x, hcx⟩)
    exact hx_eq ▸ hxe
  by_contra! hm_le
  let N : Finset (Fin n) := univ.filter fun w ↦ ({v, w} : Finset (Fin n)) ∈ H.edges
  have hv_notN : v ∉ N := fun hv ↦ by
    have := H.edge_card ({v, v} : Finset (Fin n)) (mem_filter.mp hv).2
    simp at this
  have hN_card : #N = H.degree v := by
    rw [UniformHypergraph.degree_def]
    refine card_bij (fun w _ ↦ ({v, w} : Finset (Fin n)))
      (fun w hw ↦ UniformHypergraph.mem_incEdges_iff.mpr
        ⟨(mem_filter.mp hw).2, mem_insert_self v _⟩)
      (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_) fun e he ↦ ?_
    · have hw₁_ne : w₁ ≠ v := fun h ↦ hv_notN (h ▸ hw₁)
      have hw₂_ne : w₂ ≠ v := fun h ↦ hv_notN (h ▸ hw₂)
      have hmem : w₁ ∈ ({v, w₂} : Finset (Fin n)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hmem with h1 | h1
      · exact False.elim (hw₁_ne h1)
      · exact mem_singleton.mp h1
    · rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hve⟩
      rcases card_eq_one.mp (by rw [card_erase_of_mem hve, H.edge_card e heH] :
          #(e.erase v) = 1) with ⟨w, hw⟩
      have he_eq : e = {v, w} := by
        have hw_mem : w ∈ e.erase v := hw ▸ mem_singleton_self w
        refine (eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr
          (mem_erase.mp hw_mem).2)) ?_).symm
        rw [H.edge_card e heH, card_pair (mem_erase.mp hw_mem).1.symm]
      exact ⟨w, mem_filter.mpr ⟨mem_univ w, he_eq ▸ heH⟩, he_eq.symm⟩
  have hc_le : Fintype.card {x : Fin m // x ≠ u₀} ≤ Fintype.card ↥N := by
    have hsub : #(univ.erase u₀) = m - 1 := by
      rw [card_erase_of_mem (mem_univ u₀), card_univ, Fintype.card_fin]
    have hcoe : Fintype.card {x : Fin m // x ≠ u₀} = #(univ.erase u₀) := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp [mem_erase]
    rw [hcoe, hsub, Fintype.card_coe, hN_card]; omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc_le
  let f : Fin m → Fin n := fun x ↦ if hx : x = u₀ then v else (g ⟨x, hx⟩).1
  apply hfree
  refine UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
    ⟨fun x y hxy ↦ ?_, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  · by_cases hx : x = u₀ <;> by_cases hy : y = u₀ <;> simp only [f, hx, hy, ↓reduceDIte] at hxy
    · exact hx.trans hy.symm
    · exact False.elim (hv_notN (hxy ▸ (g ⟨y, hy⟩).2))
    · exact False.elim (hv_notN (hxy.symm ▸ (g ⟨x, hx⟩).2))
    · exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
  · have hu₀e := hu₀_mem e he
    rcases card_eq_one.mp (by rw [card_erase_of_mem hu₀e, F.edge_card e he] :
        #(e.erase u₀) = 1) with ⟨y, hy⟩
    have hy_mem : y ∈ e.erase u₀ := hy ▸ mem_singleton_self y
    have hyu₀ : y ≠ u₀ := (mem_erase.mp hy_mem).1
    have he_eq : e = {u₀, y} := (eq_of_subset_of_card_le (insert_subset hu₀e
      (singleton_subset_iff.mpr (mem_erase.mp hy_mem).2)) (by
      rw [F.edge_card e he, card_pair hyu₀.symm])).symm
    rw [he_eq, image_insert, image_singleton]
    simp only [f, ↓reduceDIte, hyu₀]
    exact (mem_filter.mp (g ⟨y, hyu₀⟩).2).2

/-- Remark after Theorem 1.1 (`arXiv-version.tex`, lines 370–371): if `ℱ` contains a `2`-graph
`F` with `τ_part(F) = 1`, then for every `p ≥ 1` and `n : ℕ`,
`2 * ex(n, ℱ) ≤ ex_p(n, ℱ) ≤ 2 * |V(F)| ^ (p - 1) * ex(n, ℱ)`, so `ex_p(n, ℱ) = Θ(ex(n, ℱ))`. -/
theorem remark_main_r_graph_two_tau_one
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m))}
    {F : Σ m : ℕ, UniformHypergraph 2 (Fin m)} (hF : F ∈ ℱ)
    (htau : F.2.partitionCoverNum = 1) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    2 * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n p ∧
      UniformHypergraph.pNormTuranNumber 2 ℱ n p ≤
        2 * (F.1 : ℝ) ^ (p - 1) * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases (UniformHypergraph.freeHypergraphs 2 ℱ n).eq_empty_or_nonempty with hemp | hne_fin
  · have hset : {H : UniformHypergraph 2 (Fin n) | H.IsFree ℱ} = ∅ := by
      ext H
      have hmem := UniformHypergraph.mem_freeHypergraphs_iff (r := 2) (ℱ := ℱ) (G := H)
      rw [hemp] at hmem; exact hmem.symm.trans (by simp)
    rw [UniformHypergraph.turanNumber_def, hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero,
      UniformHypergraph.pNormTuranNumber_def, hset, Set.image_empty, Real.sSup_empty]
    simp
  · constructor
    · rcases Finset.exists_mem_eq_sup (UniformHypergraph.freeHypergraphs 2 ℱ n) hne_fin
          (fun G ↦ #G.edges) with ⟨H₀, hH₀_mem, hsup⟩
      have hH₀_free : H₀.IsFree ℱ := UniformHypergraph.mem_freeHypergraphs_iff.mp hH₀_mem
      have h1_le_p : H₀.degreePower 1 ≤ H₀.degreePower p := by
        rw [UniformHypergraph.degreePower_def, UniformHypergraph.degreePower_def]
        refine sum_le_sum fun v _ ↦ ?_
        rcases Nat.eq_zero_or_pos (H₀.degree v) with hd0 | hd_pos
        · simp [hd0, hp_pos.ne']
        · exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd_pos) hp
      rw [H₀.degreePower_one, ← hsup, ← UniformHypergraph.turanNumber_def] at h1_le_p
      simpa using h1_le_p.trans (UniformHypergraph.degreePower_le_pNormTuranNumber hH₀_free p)
    · have hset_ne : {H : UniformHypergraph 2 (Fin n) | H.IsFree ℱ}.Nonempty := by
        rcases hne_fin with ⟨H, hH⟩; exact ⟨H, UniformHypergraph.mem_freeHypergraphs_iff.mp hH⟩
      rw [UniformHypergraph.pNormTuranNumber_def]
      refine csSup_le (hset_ne.image _) ?_
      rintro _ ⟨H, hHfree, rfl⟩
      have hnotF : ¬ F.2.Embeds H := fun hemb ↦ (UniformHypergraph.isFree_iff.mp hHfree) F hF hemb
      have hp_deg : H.degreePower p ≤ H.degreePower 1 * (F.1 : ℝ) ^ (p - 1) := by
        rw [UniformHypergraph.degreePower_def, UniformHypergraph.degreePower_def, sum_mul]
        refine sum_le_sum fun v _ ↦ ?_
        rcases Nat.eq_zero_or_pos (H.degree v) with hd0 | hd_pos
        · simp [hd0, hp_pos.ne']
        · have hle : (H.degree v : ℝ) ≤ (F.1 : ℝ) := Nat.cast_le.mpr (by
            have hlt := two_hypergraph_degree_lt_of_isFree_partitionCoverNum_eq_one htau hnotF v
            omega)
          have hpow_le : (H.degree v : ℝ) ^ (p - 1) ≤ (F.1 : ℝ) ^ (p - 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hle (sub_nonneg.mpr hp)
          have hp_eq : (H.degree v : ℝ) ^ p =
              (H.degree v : ℝ) * (H.degree v : ℝ) ^ (p - 1) := by
            have hd : (0 : ℝ) < (H.degree v : ℝ) := Nat.cast_pos.mpr hd_pos
            conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hd, Real.rpow_one]
          rw [hp_eq, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      have hH_turan : #H.edges ≤ UniformHypergraph.turanNumber 2 ℱ n := by
        rw [UniformHypergraph.turanNumber_def]
        exact Finset.le_sup (f := fun G ↦ #G.edges)
          (UniformHypergraph.mem_freeHypergraphs_iff.mpr hHfree)
      have hle_rhs : H.degreePower 1 * (F.1 : ℝ) ^ (p - 1) ≤
          2 * (F.1 : ℝ) ^ (p - 1) * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) := by
        rw [H.degreePower_one, Nat.cast_ofNat]
        calc 2 * (#H.edges : ℝ) * (F.1 : ℝ) ^ (p - 1)
            = 2 * (F.1 : ℝ) ^ (p - 1) * (#H.edges : ℝ) := by ring
          _ ≤ 2 * (F.1 : ℝ) ^ (p - 1) * (UniformHypergraph.turanNumber 2 ℱ n : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH_turan) (by positivity)
      exact hp_deg.trans hle_rhs

private lemma starLike_four_one_coloring :
    let col : Fin 4 → Fin 2 := fun v ↦ if v.val < 1 then 0 else 1
    ∀ e ∈ (UniformHypergraph.starLikeHypergraph 2 4 1).edges,
      ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v := by
  intro col e he u hue v hve hcol
  rcases UniformHypergraph.mem_edges_starLikeHypergraph_iff.mp he with ⟨hec, heA⟩
  by_cases hu : u.val < 1 <;> by_cases hv : v.val < 1
  · exact card_le_one.mp heA.le u (mem_inter.mpr ⟨hue, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
      v (mem_inter.mpr ⟨hve, mem_filter.mpr ⟨mem_univ _, hv⟩⟩)
  · dsimp only [col] at hcol; split_ifs at hcol; exact absurd hcol (by decide)
  · dsimp only [col] at hcol; split_ifs at hcol; exact absurd hcol (by decide)
  · rcases card_eq_one.mp heA with ⟨w, hw⟩
    rcases mem_inter.mp (hw ▸ mem_singleton_self w) with ⟨hw_mem, hwA⟩
    have hwlt : w.val < 1 := (mem_filter.mp hwA).2
    exact card_le_one.mp (by rw [card_erase_of_mem hw_mem, hec] : #(e.erase w) ≤ 1)
      u (mem_erase.mpr ⟨fun hEq ↦ hu (hEq ▸ hwlt), hue⟩)
      v (mem_erase.mpr ⟨fun hEq ↦ hv (hEq ▸ hwlt), hve⟩)

/-- Counterexample witnessing Source Erratum 1 (`arXiv-version.tex`, line 367): for the star
`F = K_{1, 3}` (`starLikeHypergraph 2 4 1`) and `ℱ = singletonFamily F`, `ℱ` is Turán-degenerate
with `τ_part(ℱ) = 1` and `ex(n, ℱ) ≤ n` (`β = 0 = 2 - 2`), yet `2n ≤ ex_1(n, ℱ)` for all
`n ≥ 3`, refuting `(τ_part(ℱ) - 1 + o(1)) * n` at `p = 1`. -/
theorem counterexample_remark_main_r_graph_p_one :
    let F : UniformHypergraph 2 (Fin 4) := UniformHypergraph.starLikeHypergraph 2 4 1
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := UniformHypergraph.singletonFamily F
    UniformHypergraph.IsTuranDegenerate 2 ℱ ∧
      UniformHypergraph.familyPartitionCoverNum 2 ℱ = 1 ∧
      (∀ n : ℕ, UniformHypergraph.turanNumber 2 ℱ n ≤ n) ∧
      (∀ n : ℕ, 3 ≤ n → 2 * (n : ℝ) ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n 1) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
          UniformHypergraph.pNormTuranNumber 2 ℱ n 1 ≤
            (((UniformHypergraph.familyPartitionCoverNum 2 ℱ - 1 : ℕ) : ℝ) + ε) *
              (n.choose (2 - 1) : ℝ) ^ (1 : ℝ)) := by
  intro F ℱ
  have hFpart : F.IsPartite := UniformHypergraph.isPartite_iff.mpr
    ⟨fun v ↦ if v.val < 1 then 0 else 1,
      fun e he ⦃u⦄ hu ⦃v⦄ hv ↦ starLike_four_one_coloring e he u hu v hv⟩
  have he01 : ({0, 1} : Finset (Fin 4)) ∈ F.edges := by
    refine UniformHypergraph.mem_edges_starLikeHypergraph_iff.mpr ⟨by decide, ?_⟩
    decide
  have hF_tau : F.partitionCoverNum = 1 := by
    rw [F.partitionCoverNum_eq_sInf_coloring (by omega : 1 ≤ 2)]
    have hle1 : sInf ((fun col : Fin 4 → Fin 2 ↦ #(univ.filter fun v ↦ col v = ⟨0, by omega⟩)) ''
        {col : Fin 4 → Fin 2 | ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}) ≤ 1 := by
      let S_col : Fin 4 → Fin 2 := fun v ↦ if v.val < 1 then 0 else 1
      have hmem : #(univ.filter fun v ↦ S_col v = ⟨0, by omega⟩) ∈
          (fun col : Fin 4 → Fin 2 ↦ #(univ.filter fun v ↦ col v = ⟨0, by omega⟩)) ''
            {col : Fin 4 → Fin 2 |
              ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v} :=
        ⟨S_col, starLike_four_one_coloring, rfl⟩
      exact (Nat.sInf_le hmem).trans
        (by decide : #(univ.filter fun v : Fin 4 ↦ S_col v = ⟨0, by omega⟩) ≤ 1)
    refine le_antisymm hle1 ?_
    have hne_col : ((fun col : Fin 4 → Fin 2 ↦ #(univ.filter fun v ↦ col v = ⟨0, by omega⟩)) ''
        {col : Fin 4 → Fin 2 |
          ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}).Nonempty := by
      rcases UniformHypergraph.isPartite_iff.mp hFpart with ⟨c, hc⟩
      exact ⟨_, c, fun e he u hu v hv ↦ hc e he hu hv, rfl⟩
    rcases Nat.sInf_mem hne_col with ⟨c, hc, hc_eq⟩
    rw [← hc_eq]
    have himg : ({0, 1} : Finset (Fin 4)).image c = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (hc _ he01), F.edge_card _ he01, Fintype.card_fin]
    rcases mem_image.mp (himg ▸ mem_univ (⟨0, by omega⟩ : Fin 2)) with ⟨v, _, hcv⟩
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hcv⟩⟩
  have hℱ_tau : UniformHypergraph.familyPartitionCoverNum 2 ℱ = 1 := by
    have hF_mem : (⟨4, F⟩ : Σ m : ℕ, UniformHypergraph 2 (Fin m)) ∈ ℱ := by
      dsimp only [ℱ]; rw [UniformHypergraph.singletonFamily_def]
      exact ⟨rfl, UniformHypergraph.isIso_iff.mpr ⟨UniformHypergraph.Iso.refl F⟩⟩
    refine le_antisymm
      ((UniformHypergraph.familyPartitionCoverNum_le hF_mem hFpart).trans_eq hF_tau) ?_
    have hne_part : {G ∈ ℱ | G.2.IsPartite}.Nonempty := ⟨⟨4, F⟩, hF_mem, hFpart⟩
    rcases Nat.sInf_mem (hne_part.image fun G : Σ m : ℕ, UniformHypergraph 2 (Fin m) ↦
        G.2.partitionCoverNum) with ⟨⟨m, G⟩, ⟨hG_mem, hGp⟩, hGtau⟩
    dsimp only at hGtau
    rw [← UniformHypergraph.familyPartitionCoverNum_def] at hGtau
    dsimp only [ℱ] at hG_mem
    rw [UniformHypergraph.singletonFamily_def] at hG_mem
    rcases hG_mem with ⟨hm4, hGiso⟩
    rw [Fintype.card_fin] at hm4
    subst hm4
    rw [← hGtau, G.partitionCoverNum_eq_sInf_coloring (by omega : 1 ≤ 2)]
    rcases UniformHypergraph.isIso_iff.mp hGiso with ⟨φ⟩
    have hG_ne : G.edges.Nonempty := ⟨({0, 1} : Finset (Fin 4)).image φ,
      (UniformHypergraph.isEmbed_iff.mp φ.isInducedEmbed.isEmbed).2.image_mem he01⟩
    rcases hG_ne with ⟨e₀, he₀⟩
    have hne_c : ((fun col : Fin 4 → Fin 2 ↦ #(univ.filter fun v ↦ col v = ⟨0, by omega⟩)) ''
        {col : Fin 4 → Fin 2 |
          ∀ e ∈ G.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}).Nonempty := by
      rcases UniformHypergraph.isPartite_iff.mp hGp with ⟨c, hc⟩
      exact ⟨_, c, fun e he u hu v hv ↦ hc e he hu hv, rfl⟩
    rcases Nat.sInf_mem hne_c with ⟨c, hc, hc_eq⟩
    dsimp only at hc_eq
    rw [← hc_eq]
    have himg : e₀.image c = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (hc e₀ he₀), G.edge_card e₀ he₀, Fintype.card_fin]
    rcases mem_image.mp (himg ▸ mem_univ (⟨0, by omega⟩ : Fin 2)) with ⟨v, _, hcv⟩
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hcv⟩⟩
  have h_ex_le : ∀ n : ℕ, UniformHypergraph.turanNumber 2 ℱ n ≤ n := by
    intro n
    rw [UniformHypergraph.turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    have hHfree := UniformHypergraph.mem_freeHypergraphs_iff.mp hH
    have hnotF : ¬ F.Embeds H := fun hemb ↦ (UniformHypergraph.isFree_iff.mp hHfree) ⟨4, F⟩
      (by
        dsimp only [ℱ]
        rw [UniformHypergraph.singletonFamily_def]
        exact ⟨rfl, UniformHypergraph.isIso_iff.mpr ⟨UniformHypergraph.Iso.refl F⟩⟩)
      hemb
    have hdeg_le : ∀ v : Fin n, H.degree v ≤ 2 := fun v ↦ by
      have hlt := two_hypergraph_degree_lt_of_isFree_partitionCoverNum_eq_one hF_tau hnotF v
      omega
    have hsum : 2 * #H.edges ≤ 2 * n := by
      rw [← H.sum_degree_eq_mul_card_edges]
      exact (sum_le_sum fun v _ ↦ hdeg_le v).trans_eq (by simp [mul_comm])
    omega
  have h_ex1_ge : ∀ n : ℕ, 3 ≤ n → 2 * (n : ℝ) ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    let C := SimpleGraph.cycleGraph (k + 3)
    have hnotF : ¬ F.Embeds C.toUniformHypergraph := by
      intro hemb
      rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
      have hadj : ∀ j : Fin 4, j ≠ 0 → C.Adj (f 0) (f j) := fun j hj ↦ by
        have hej : ({0, j} : Finset (Fin 4)) ∈ F.edges := by
          refine UniformHypergraph.mem_edges_starLikeHypergraph_iff.mpr ⟨card_pair hj.symm, ?_⟩
          have hj_not : j ∉ (univ.filter fun x : Fin 4 ↦ x.val < 1) := by
            simp only [mem_filter, mem_univ, true_and]
            intro hlt; exact hj (Fin.ext (by omega))
          have h0_mem : (0 : Fin 4) ∈ (univ.filter fun x : Fin 4 ↦ x.val < 1) := by simp
          have hinter :
              ({0, j} : Finset (Fin 4)) ∩ (univ.filter fun x : Fin 4 ↦ x.val < 1) = {0} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun hxj ↦ False.elim (hj_not (hxj ▸ hxA)),
              fun hEq ↦ ⟨Or.inl hEq, hEq ▸ h0_mem⟩⟩
          rw [hinter, card_singleton]
        have himg := hf_hom.image_mem hej
        rw [image_insert, image_singleton] at himg
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp himg
      have hsub : ({f 1, f 2, f 3} : Finset (Fin (k + 3))) ⊆ C.neighborFinset (f 0) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact (C.mem_neighborFinset _ _).mpr (hadj _ (by decide))
      have hcard3 : 3 ≤ C.degree (f 0) := by
        rw [← C.card_neighborFinset_eq_degree]
        have h12 : f 1 ≠ f 2 := hf_inj.ne (by decide)
        have h13 : f 1 ≠ f 3 := hf_inj.ne (by decide)
        have h23 : f 2 ≠ f 3 := hf_inj.ne (by decide)
        have hc3 : #({f 1, f 2, f 3} : Finset (Fin (k + 3))) = 3 := by
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        exact hc3.symm.trans_le (card_le_card hsub)
      have hcdeg : C.degree (f 0) = 2 := SimpleGraph.cycleGraph_degree_three_le
      omega
    have hfree : C.toUniformHypergraph.IsFree ℱ :=
      UniformHypergraph.isFree_singletonFamily_iff.mpr hnotF
    have hpow : C.toUniformHypergraph.degreePower 1 = 2 * ((k + 3 : ℕ) : ℝ) := by
      rw [SimpleGraph.toUniformHypergraph_degreePower_eq, SimpleGraph.degreePower_def]
      calc ∑ v : Fin (k + 3), (C.degree v : ℝ) ^ (1 : ℝ)
          = ∑ _v : Fin (k + 3), (2 : ℝ) := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [SimpleGraph.cycleGraph_degree_three_le, Real.rpow_one, Nat.cast_ofNat]
        _ = 2 * ((k + 3 : ℕ) : ℝ) := by rw [sum_const, card_fin, nsmul_eq_mul, mul_comm]
    exact hpow.symm.trans_le (UniformHypergraph.degreePower_le_pNormTuranNumber hfree 1)
  refine ⟨(UniformHypergraph.isTuranDegenerate_singletonFamily_iff (by omega)).mpr hFpart,
    hℱ_tau, h_ex_le, h_ex1_ge, fun hbad ↦ ?_⟩
  rcases eventually_atTop.mp (hbad 1 zero_lt_one) with ⟨N, hN⟩
  let n := max N 3
  have hn := hN n (le_max_left _ _)
  have hge := h_ex1_ge n (le_max_right _ _)
  rw [hℱ_tau, Nat.sub_self, Nat.cast_zero, zero_add, show (2 - 1 : ℕ) = 1 from rfl,
    Nat.choose_one_right, Real.rpow_one, one_mul] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  linarith

end MainTheorem

end Papers.arxiv_2411_15579
