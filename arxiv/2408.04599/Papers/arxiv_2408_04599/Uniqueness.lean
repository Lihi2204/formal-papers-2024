module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Papers.arxiv_2408_04599.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2408_04599.TwoStageBFS

/-!
# Uniqueness of the Giant Component After Sprinkling

This module formalizes Lemma `\label{l: uniqueness}` (via its alternative two-stage BFS proof)
of Diskin--Krivelevich (`arXiv:2408.04599`):

- `Papers.arxiv_2408_04599.tendsto_card_mul_log_rpow_mul_exp_neg_sq`: asymptotic vanishing of
  `n * (log n)^C * exp (-(a * (log n)^2))` for `a > 0` as `n → ∞`.
- `Papers.arxiv_2408_04599.no_large_component_disjoint_W`: for `3 ≤ d`, `1 < lam₁ ≤ lam < d - 1`,
  `lam₁ / (d - 1) ≤ p₁ ≤ lam / (d - 1)`, `4 ≤ C`, `0 < c ≤ min (1 / 9) ((lam₁ - 1) / 8)`, and
  `0 < ε`, for all sufficiently large `d`-regular graphs satisfying `HasLocalEdgeSparsity G c C`,
  with `((G.bondMeasure p₁).prod (G.bondMeasure p₂))`-probability at least `1 - ε`, every vertex
  whose sprinkled open cluster has size at least `(log |V|)^C` can reach a vertex of
  `largeComponentVertices G z.1 (5 * lam * log |V| / (lam₁ - 1)^2)` in the sprinkled graph.

## Main declarations

- `Papers.arxiv_2408_04599.tendsto_card_mul_log_rpow_mul_exp_neg_sq`
- `Papers.arxiv_2408_04599.no_large_component_disjoint_W`

## Source correspondence

- `main.tex`, Lemma `\label{l: uniqueness}` and its alternative
  two-stage BFS proof (lines 252–298): `tendsto_card_mul_log_rpow_mul_exp_neg_sq`,
  `no_large_component_disjoint_W`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

/-! ### Asymptotic Decay and Two-Stage Per-Vertex Bound -/

section UniquenessLemma

/-- Asymptotic vanishing of `n * (log n)^C * exp (-(a * (log n)^2))` for `a > 0` as `n → ∞`. -/
theorem tendsto_card_mul_log_rpow_mul_exp_neg_sq (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ C * Real.exp (-(a * (Real.log n) ^ 2)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  have hlim_real : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x) ^ C / x ^ (1 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop C zero_lt_one).tendsto_div_nhds_zero
  have hlim_nat : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ C / (n : ℝ) ^ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hlim_real.comp tendsto_natCast_atTop_atTop
  have hlim_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ a * Real.log (n : ℝ) :=
    Filter.tendsto_atTop.mp (hlim_log.const_mul_atTop ha) 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hlim_nat ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlog_nn C))
        (Real.exp_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1, hev_log] with n hn hlog2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    have hquad : 2 * Real.log (n : ℝ) ≤ a * (Real.log (n : ℝ)) ^ 2 := by
      calc 2 * Real.log (n : ℝ)
          ≤ (a * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlog2 hlog_nn
        _ = a * (Real.log (n : ℝ)) ^ 2 := by ring
    have hexp_le : Real.exp (-(a * (Real.log (n : ℝ)) ^ 2)) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      calc Real.exp (-(a * (Real.log (n : ℝ)) ^ 2))
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hquad)
        _ = (n : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_def_of_pos hn_pos]
            congr 1
            ring
    have hmul_eq : (n : ℝ) * (Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-2 : ℝ) =
        (Real.log (n : ℝ)) ^ C / (n : ℝ) ^ (1 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      calc (n : ℝ) * (Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-2 : ℝ)
          = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) * (Real.log (n : ℝ)) ^ C := by
            rw [Real.rpow_one]
            ring
        _ = (n : ℝ) ^ ((1 : ℝ) + (-2 : ℝ)) * (Real.log (n : ℝ)) ^ C := by
            rw [← Real.rpow_add hn_pos]
        _ = (Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-(1 : ℝ)) := by
            norm_num
            ring
    rw [← hmul_eq]
    gcongr

private lemma twoStage_bad_vertex_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p₁ p₂ : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p₁ : ℝ)) (hp_hi : (p₁ : ℝ) ≤ lam / ((d : ℝ) - 1))
    {c C : ℝ} (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (hlog1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hM₂_log : ((⌈(Real.log (Fintype.card V : ℝ)) ^ 2⌉₊ *
        ⌊5 * lam * Real.log (Fintype.card V : ℝ) / (lam₁ - 1) ^ 2⌋₊ : ℕ) : ℝ) ≤
      (Real.log (Fintype.card V : ℝ)) ^ C)
    (v : V) :
    ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
        {z : (G.edgeSet → Bool) × (G.edgeSet → Bool) |
          ⌈(Real.log (Fintype.card V : ℝ)) ^ 2⌉₊ ≤
            (G.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
          ∀ u ∈ G.bondCluster (fun e ↦ z.1 e || z.2 e) v,
            (G.bondCluster z.1 u).ncard ≤
              ⌊5 * lam * Real.log (Fintype.card V : ℝ) / (lam₁ - 1) ^ 2⌋₊} ≤
      (Real.log (Fintype.card V : ℝ)) ^ C *
        Real.exp (-((lam₁ - 1) ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 2 / (4 * lam))) := by
  classical
  let nR : ℝ := (Fintype.card V : ℝ)
  let M₁ : ℕ := ⌈(Real.log nR) ^ 2⌉₊
  let L : ℕ := ⌊5 * lam * Real.log nR / (lam₁ - 1) ^ 2⌋₊
  let M₂ : ℕ := M₁ * L
  let M_cut : ℕ → ℕ := fun k ↦ ⌈((d : ℝ) - 2 - 2 * c) * (k : ℝ)⌉₊
  have hc9 : c ≤ 1 / 9 := hc_le.trans (min_le_left _ _)
  have hclam : c ≤ (lam₁ - 1) / 8 := hc_le.trans (min_le_right _ _)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hslope_pos : 0 < (d : ℝ) - 2 - 2 * c := by linarith
  have hlog_pos : 0 < Real.log nR := by linarith
  have hM₁_pos : 1 ≤ M₁ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (sq_pos_of_pos hlog_pos)).ne'
  have hcut : ∀ k ∈ Finset.Icc M₁ M₂, ∀ S : Finset V, S.card = k →
      M_cut k ≤ (G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card := by
    intro k hk S hS
    obtain ⟨_, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hS_log : (S.card : ℝ) ≤ (Real.log nR) ^ C := by
      have hk_le : (k : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hk_hi
      rw [hS]
      exact hk_le.trans hM₂_log
    rw [← cutEdgeCount_def]
    refine Nat.ceil_le.mpr ?_
    simpa [hS] using cutEdgeCount_ge_of_hasLocalEdgeSparsity hreg hsp hS_log
  have hterm : ∀ k ∈ Finset.Icc M₁ M₂,
      (if M_cut k + (k - 1) ≤ Fintype.card G.edgeSet then
        (bernoulliHomMeasure (Fin (M_cut k + (k - 1))) p₁).real
          {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ k - 1}
      else 0) ≤
        Real.exp (-((lam₁ - 1) ^ 2 * (Real.log nR) ^ 2 / (4 * lam))) := by
    intro k hk
    obtain ⟨hk_lo, _⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := hM₁_pos.trans hk_lo
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    split_ifs with hN
    · set N : ℕ := M_cut k + (k - 1)
      have hM_ge : ((d : ℝ) - 2 - 2 * c) * (k : ℝ) ≤ (M_cut k : ℝ) := Nat.le_ceil _
      have hM_lt : (M_cut k : ℝ) < ((d : ℝ) - 2 - 2 * c) * (k : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hslope_pos.le hk_pos.le)
      have hN_cast : (N : ℝ) = (M_cut k : ℝ) + ((k : ℝ) - 1) := by
        dsimp only [N]
        rw [Nat.cast_add, Nat.cast_sub hk1, Nat.cast_one]
      have hN_lo : ((d : ℝ) - 1 - 2 * c) * (k : ℝ) - 1 ≤ (N : ℝ) := by
        rw [hN_cast]; linarith only [hM_ge]
      have hN_hi : (N : ℝ) ≤ ((d : ℝ) - 1) * (k : ℝ) := by
        rw [hN_cast]
        have hc_mul : 0 ≤ 2 * c * (k : ℝ) := by positivity
        linarith only [hM_lt, hc_mul]
      have hp_pos : 0 < (p₁ : ℝ) :=
        lt_of_lt_of_le (div_pos (by linarith only [hlam₁]) hd1_pos) hp_lo
      have hN_pos : 0 < (N : ℝ) := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hsub_pos : 0 < ((d : ℝ) - 2 - 2 * c) * (k : ℝ) := mul_pos hslope_pos hk_pos
        linarith only [hN_lo, hk_ge1, hsub_pos]
      have hμ_pos : 0 < (N : ℝ) * (p₁ : ℝ) := mul_pos hN_pos hp_pos
      have hμ_hi : (N : ℝ) * (p₁ : ℝ) ≤ lam * (k : ℝ) := by
        have hp_mul : ((d : ℝ) - 1) * (p₁ : ℝ) ≤ lam := (le_div_iff₀' hd1_pos).mp hp_hi
        calc (N : ℝ) * (p₁ : ℝ)
            ≤ (((d : ℝ) - 1) * (k : ℝ)) * (p₁ : ℝ) := mul_le_mul_of_nonneg_right hN_hi hp_pos.le
          _ = (k : ℝ) * (((d : ℝ) - 1) * (p₁ : ℝ)) := by ring
          _ ≤ (k : ℝ) * lam := mul_le_mul_of_nonneg_left hp_mul hk_pos.le
          _ = lam * (k : ℝ) := by ring
      have hgap : (3 / 4) * (lam₁ - 1) * (k : ℝ) ≤
          (N : ℝ) * (p₁ : ℝ) - ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        have hp_mul1 : lam₁ ≤ ((d : ℝ) - 1) * (p₁ : ℝ) := (div_le_iff₀' hd1_pos).mp hp_lo
        have hp_le1 : (p₁ : ℝ) ≤ 1 := hp_hi.trans ((div_le_one hd1_pos).mpr hlam_hi.le)
        have h2cp : 2 * c * (p₁ : ℝ) ≤ (lam₁ - 1) / 4 := by
          have h1 : 2 * c * (p₁ : ℝ) ≤ 2 * c * 1 :=
            mul_le_mul_of_nonneg_left hp_le1 (by positivity)
          linarith only [h1, hclam]
        have hNp_lo : (((d : ℝ) - 1 - 2 * c) * (k : ℝ) - 1) * (p₁ : ℝ) ≤
            (N : ℝ) * (p₁ : ℝ) := mul_le_mul_of_nonneg_right hN_lo hp_pos.le
        have hmul_k : ((3 / 4) * (lam₁ - 1) + 1) * (k : ℝ) ≤
            (((d : ℝ) - 1) * (p₁ : ℝ) - 2 * c * (p₁ : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hp_mul1, h2cp]) hk_pos.le
        linarith only [hNp_lo, hmul_k, hp_le1]
      have hset : {X : Fin N → Bool | (Finset.univ.filter fun i ↦ X i = true).card ≤ k - 1} =
          {X : Fin N → Bool | ((Finset.univ.filter fun i ↦ X i = true).card : ℝ) ≤
            ((k - 1 : ℕ) : ℝ)} := by
        ext X; simp only [Set.mem_ofPred_eq, Nat.cast_le]
      rw [hset]
      have hcher := chernoff_bernoulliHom_fin_le_exp N p₁ ((k - 1 : ℕ) : ℝ) hμ_pos
        (by linarith only [hgap, show 0 ≤ (3 / 4) * (lam₁ - 1) * (k : ℝ) by positivity])
      refine hcher.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have hsq : ((3 / 4) * (lam₁ - 1) * (k : ℝ)) ^ 2 ≤
          ((N : ℝ) * (p₁ : ℝ) - ((k - 1 : ℕ) : ℝ)) ^ 2 := by
        have h0 : 0 ≤ (3 / 4) * (lam₁ - 1) * (k : ℝ) := by positivity
        exact pow_le_pow_left₀ h0 hgap 2
      have hden : 0 < 2 * (N : ℝ) * (p₁ : ℝ) := by linarith only [hμ_pos]
      have hden2 : 0 < 2 * (lam * (k : ℝ)) := by positivity
      have hk_log2 : (Real.log nR) ^ 2 ≤ (k : ℝ) :=
        (Nat.le_ceil ((Real.log nR) ^ 2)).trans (Nat.cast_le.mpr hk_lo)
      calc (lam₁ - 1) ^ 2 * (Real.log nR) ^ 2 / (4 * lam)
          ≤ (lam₁ - 1) ^ 2 * (k : ℝ) / (4 * lam) := by gcongr
        _ ≤ ((3 / 4) * (lam₁ - 1) * (k : ℝ)) ^ 2 / (2 * (lam * (k : ℝ))) := by
            have heq : ((3 / 4) * (lam₁ - 1) * (k : ℝ)) ^ 2 / (2 * (lam * (k : ℝ))) =
                (9 / 8) * ((lam₁ - 1) ^ 2 * (k : ℝ) / (4 * lam)) := by
              field_simp [hlam_pos.ne', hk_pos.ne']
              norm_num
            rw [heq]
            linarith only [show 0 ≤ (lam₁ - 1) ^ 2 * (k : ℝ) / (4 * lam) by positivity]
        _ ≤ ((3 / 4) * (lam₁ - 1) * (k : ℝ)) ^ 2 / (2 * (N : ℝ) * (p₁ : ℝ)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith only [hμ_hi])
        _ ≤ ((N : ℝ) * (p₁ : ℝ) - ((k - 1 : ℕ) : ℝ)) ^ 2 / (2 * (N : ℝ) * (p₁ : ℝ)) :=
            div_le_div_of_nonneg_right hsq hden.le
    · exact Real.exp_nonneg _
  have hcard_icc : ((Finset.Icc M₁ M₂).card : ℝ) ≤ (Real.log nR) ^ C := by
    rw [Nat.card_Icc]
    have hle : M₂ + 1 - M₁ ≤ M₂ := by omega
    exact (Nat.cast_le.mpr hle).trans hM₂_log
  calc ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
        {z : (G.edgeSet → Bool) × (G.edgeSet → Bool) |
          M₁ ≤ (G.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
          ∀ u ∈ G.bondCluster (fun e ↦ z.1 e || z.2 e) v, (G.bondCluster z.1 u).ncard ≤ L}
      ≤ ∑ k ∈ Finset.Icc M₁ M₂,
          if M_cut k + (k - 1) ≤ Fintype.card G.edgeSet then
            (bernoulliHomMeasure (Fin (M_cut k + (k - 1))) p₁).real
              {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ k - 1}
          else 0 :=
        measureReal_twoStage_event_le_sum_prefix G p₁ p₂ v hM₁_pos le_rfl M_cut hcut
    _ ≤ ∑ _k ∈ Finset.Icc M₁ M₂,
          Real.exp (-((lam₁ - 1) ^ 2 * (Real.log nR) ^ 2 / (4 * lam))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc M₁ M₂).card : ℝ) *
          Real.exp (-((lam₁ - 1) ^ 2 * (Real.log nR) ^ 2 / (4 * lam))) := by
        simp [nsmul_eq_mul]
    _ ≤ (Real.log nR) ^ C *
          Real.exp (-((lam₁ - 1) ^ 2 * (Real.log nR) ^ 2 / (4 * lam))) := by
        gcongr

/-- **Uniqueness of the giant component after sprinkling**:
for `3 ≤ d`, `1 < lam₁ ≤ lam < d - 1`, `lam₁ / (d - 1) ≤ p₁ ≤ lam / (d - 1)`, `4 ≤ C`,
`0 < c ≤ min (1 / 9) ((lam₁ - 1) / 8)`, and `0 < ε`, there exists `N₀ : ℕ` such that for every
`d`-regular graph `G` on `n ≥ N₀` vertices satisfying `HasLocalEdgeSparsity G c C`, with
`((G.bondMeasure p₁).prod (G.bondMeasure p₂))`-probability at least `1 - ε`, every vertex whose
sprinkled open cluster has size at least `(log n)^C` is connected in the sprinkled graph to some
vertex of `largeComponentVertices G z.1 (5 * lam * log n / (lam₁ - 1)^2)`. -/
theorem no_large_component_disjoint_W {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p₁ p₂ : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p₁ : ℝ)) (hp_hi : (p₁ : ℝ) ≤ lam / ((d : ℝ) - 1))
    {C c ε : ℝ} (hC : 4 ≤ C) (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      N₀ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
      1 - ε ≤ ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
        {z : (G.edgeSet → Bool) × (G.edgeSet → Bool) |
          ∀ v : V,
            (Real.log (Fintype.card V)) ^ C ≤
              (bondClusterCard G (fun e ↦ z.1 e || z.2 e) v : ℝ) →
            ∃ w ∈ largeComponentVertices G z.1
                (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
              (G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)).Reachable v w} := by
  classical
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam₁ - 1 := by linarith
  let a : ℝ := (lam₁ - 1) ^ 2 / (4 * lam)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hev_prob : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (Real.log (n : ℝ)) ^ C * Real.exp (-(a * (Real.log (n : ℝ)) ^ 2)) ≤ ε :=
    (tendsto_card_mul_log_rpow_mul_exp_neg_sq C ha_pos).eventually (Iic_mem_nhds hε)
  have hlim_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    Filter.tendsto_atTop.mp hlim_log 1
  have hev_log_m2 : ∀ᶠ n : ℕ in Filter.atTop, 10 * lam / (lam₁ - 1) ^ 2 ≤ Real.log (n : ℝ) :=
    Filter.tendsto_atTop.mp hlim_log (10 * lam / (lam₁ - 1) ^ 2)
  have hev_L1 : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ 5 * lam * Real.log (n : ℝ) / (lam₁ - 1) ^ 2 := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 5 * lam * Real.log (n : ℝ) / (lam₁ - 1) ^ 2)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (sq_pos_of_pos hlam1_pos)
        (hlim_log.const_mul_atTop (by positivity))
    exact Filter.tendsto_atTop.mp hlim 1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hev_prob.and (hev_log1.and (hev_log_m2.and hev_L1)))
  refine ⟨N₀, fun {V} _ G _ hn hreg hsp ↦ ?_⟩
  obtain ⟨hprob, hlog1, hlog_m2, hL1⟩ := hN₀ (Fintype.card V) hn
  let nR : ℝ := (Fintype.card V : ℝ)
  let thresh : ℝ := 5 * lam * Real.log nR / (lam₁ - 1) ^ 2
  let M₁ : ℕ := ⌈(Real.log nR) ^ 2⌉₊
  let L : ℕ := ⌊thresh⌋₊
  let M₂ : ℕ := M₁ * L
  change 1 ≤ Real.log nR at hlog1
  change 10 * lam / (lam₁ - 1) ^ 2 ≤ Real.log nR at hlog_m2
  change 1 ≤ thresh at hL1
  have hlog2_ge1 : 1 ≤ (Real.log nR) ^ 2 := by nlinarith
  have hL_ge1 : 1 ≤ L := Nat.le_floor (by simpa using hL1)
  have hM₁_le_M₂ : M₁ ≤ M₂ := Nat.le_mul_of_pos_right M₁ hL_ge1
  have hM₂_log : (M₂ : ℝ) ≤ (Real.log nR) ^ C := by
    have hM₁_le : (M₁ : ℝ) ≤ 2 * (Real.log nR) ^ 2 := by
      have hceil : (M₁ : ℝ) < (Real.log nR) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [hceil, hlog2_ge1]
    have hL_le : (L : ℝ) ≤ thresh := Nat.floor_le (by positivity)
    have hprod : (M₂ : ℝ) ≤ (10 * lam / (lam₁ - 1) ^ 2) * (Real.log nR) ^ 3 := by
      have hcast : (M₂ : ℝ) = (M₁ : ℝ) * (L : ℝ) := Nat.cast_mul M₁ L
      have hmul : (M₁ : ℝ) * (L : ℝ) ≤ (2 * (Real.log nR) ^ 2) * thresh :=
        mul_le_mul hM₁_le hL_le (Nat.cast_nonneg L) (by positivity)
      have heq : (2 * (Real.log nR) ^ 2) * thresh =
          (10 * lam / (lam₁ - 1) ^ 2) * (Real.log nR) ^ 3 := by
        dsimp only [thresh]
        ring
      linarith only [hcast, hmul, heq]
    have hdeg4 : (10 * lam / (lam₁ - 1) ^ 2) * (Real.log nR) ^ 3 ≤ (Real.log nR) ^ (4 : ℝ) := by
      calc (10 * lam / (lam₁ - 1) ^ 2) * (Real.log nR) ^ 3
          ≤ Real.log nR * (Real.log nR) ^ 3 :=
            mul_le_mul_of_nonneg_right hlog_m2 (by positivity)
        _ = (Real.log nR) ^ (4 : ℕ) := by ring
        _ = (Real.log nR) ^ (4 : ℝ) := by norm_num
    exact (hprod.trans hdeg4).trans (Real.rpow_le_rpow_of_exponent_le hlog1 hC)
  let Good : Set ((G.edgeSet → Bool) × (G.edgeSet → Bool)) :=
    {z | ∀ v : V, (Real.log nR) ^ C ≤ (bondClusterCard G (fun e ↦ z.1 e || z.2 e) v : ℝ) →
      ∃ w ∈ largeComponentVertices G z.1 thresh,
        (G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)).Reachable v w}
  have hbad_sub : Goodᶜ ⊆
      ⋃ v : V, {z : (G.edgeSet → Bool) × (G.edgeSet → Bool) |
        M₁ ≤ (G.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
        ∀ u ∈ G.bondCluster (fun e ↦ z.1 e || z.2 e) v, (G.bondCluster z.1 u).ncard ≤ L} := by
    intro z hz
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion] at hz ⊢
    obtain ⟨v, hcard_ge, hno_w⟩ := hz
    refine ⟨v, ?_, ?_⟩
    · rw [← bondClusterCard_eq_ncard]
      have hM₁_real : (M₁ : ℝ) ≤ (bondClusterCard G (fun e ↦ z.1 e || z.2 e) v : ℝ) :=
        ((Nat.cast_le.mpr hM₁_le_M₂).trans hM₂_log).trans hcard_ge
      exact Nat.cast_le.mp hM₁_real
    · intro u hu
      rw [← bondClusterCard_eq_ncard]
      have hreach : (G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)).Reachable v u :=
        (mem_bondClusterFinset G (fun e ↦ z.1 e || z.2 e) v u).mp
          ((G.bondCluster (fun e ↦ z.1 e || z.2 e) v).toFinite.mem_toFinset.mpr hu)
      have hu_not_W : u ∉ largeComponentVertices G z.1 thresh :=
        fun huW ↦ hno_w ⟨u, huW, hreach⟩
      have hu_lt : (bondClusterCard G z.1 u : ℝ) < thresh := by
        by_contra hge
        push Not at hge
        exact hu_not_W ((mem_largeComponentVertices G z.1 thresh u).mpr hge)
      by_contra hgt
      push Not at hgt
      have hlt1 : thresh < (L : ℝ) + 1 := Nat.lt_floor_add_one thresh
      have hge1 : (L : ℝ) + 1 ≤ (bondClusterCard G z.1 u : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hbad_le : ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Goodᶜ ≤ ε := by
    calc ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Goodᶜ
        ≤ ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
            (⋃ v : V, {z : (G.edgeSet → Bool) × (G.edgeSet → Bool) |
              M₁ ≤ (G.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
              ∀ u ∈ G.bondCluster (fun e ↦ z.1 e || z.2 e) v,
                (G.bondCluster z.1 u).ncard ≤ L}) :=
          measureReal_mono hbad_sub (measure_ne_top _ _)
      _ ≤ ∑ v : V, ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
            {z : (G.edgeSet → Bool) × (G.edgeSet → Bool) |
              M₁ ≤ (G.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
              ∀ u ∈ G.bondCluster (fun e ↦ z.1 e || z.2 e) v,
                (G.bondCluster z.1 u).ncard ≤ L} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : V, (Real.log nR) ^ C *
            Real.exp (-((lam₁ - 1) ^ 2 * (Real.log nR) ^ 2 / (4 * lam))) :=
          Finset.sum_le_sum fun v _ ↦ twoStage_bad_vertex_le G hd hlam₁ hlam_le hlam_hi p₁ p₂
            hp_lo hp_hi hc0 hc_le hreg hsp hlog1 hM₂_log v
      _ = (Fintype.card V : ℝ) * (Real.log nR) ^ C *
            Real.exp (-(a * (Real.log nR) ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a]
          dsimp only [nR]
          rw [← mul_assoc]
          congr 2
          ring
      _ ≤ ε := hprob
  have huniv : (1 : ℝ) ≤
      ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Good +
        ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Goodᶜ := by
    have h1 : ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Set.univ = 1 := by simp
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  linarith

end UniquenessLemma

end Papers.arxiv_2408_04599
