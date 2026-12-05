module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan
   Wang, "On the Spread of Graph-Related Matrices", arXiv:2412.14789,
   https://arxiv.org/abs/2412.14789. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjSpread
public import Papers.arxiv_2412_14789.UniqueSmallDegree

/-!
# Extremal Connected Graph Characterization, Main Theorem, and Spread Corollaries

This module proves the main extremal spectral graph theorems under standard Lean axioms,
covering Section 3.3 (lines 648–667) and Section 1 (Theorem 1.1, asymptotic
resolution of Conjecture 1.1, and Corollaries 1.1–1.2) of Lele Liu, Yi-Zheng Fan,
Yi Wang, and Wenyan Wang, *On the Spread of Graph-Related Matrices* (`arXiv:2412.14789`):

1. **Connected maximizer characterization (Section 3.3, lines 648–667)**:
   using the unique small-degree vertex `w` (`smallDegFinset G c₀ = {w}`) and the eigenvector
   asymptotics from `UniqueSmallDegree` and `VertexSets`, we prove via the edge-switching criteria
   `adj_of_pairSwitchVal_pos` and `not_adj_of_pairSwitchVal_lt` that `V \ {w}` induces a complete
   graph and `G.degree w = 1`, yielding `G ≃g SimpleGraph.kiteGraph |V|`.
2. **Main extremal theorem (Theorem 1.1)**:
   among all connected graphs `G` on `V` with `|V| ≥ N₀` and parameters `0 ≤ α < 1`,
   `1 / 2 ≤ γ < 1`, `0 < β * γ ≤ 1`, `alphaBetaGammaObj G α β γ` is bounded above by that of
   `SimpleGraph.kiteGraph |V|`, with equality if and only if `G ≃g SimpleGraph.kiteGraph |V|`.
3. **Asymptotic resolution of the Lin–Miao–Guo conjecture (Conjecture 1.1) and
   spectral spread corollaries**:
   - for `1 / 2 ≤ α < 1`, every sufficiently large connected graph satisfies
     `G.LinMiaoGuoSpreadAt α`,
   - Corollary 1.1 (lines 190–193): asymptotic maximization of signless Laplacian spread
     $q_1(G) - q_n(G)$ by $Ki_{n, n - 1}$,
   - Corollary 1.2 (lines 198–201): asymptotic maximization of mixed spread
     $\lambda_1(G) - q_n(G)$ by $Ki_{n, n - 1}$.
4. **Non-degenerate intended-domain joint-satisfiability witnesses**:
   explicit verification at strict interior parameters `(1 / 3, 1, 2 / 3)` and Corollary 1.2
   parameters `(0, 2, 1 / 2)` that `SimpleGraph.kiteGraph n` achieves the connected maximum while
   `⊤ : SimpleGraph (Fin n)` is connected, non-isomorphic to `kiteGraph n`, and strictly
   suboptimal.

## Main declarations

- **Connected maximizer characterization (`Papers.arxiv_2412_14789`)**:
  `exists_threshold_nonempty_iso_kiteGraph_of_isConnectedMaximizer`.
- **Main theorem (`Papers.arxiv_2412_14789`)**:
  `exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph`,
  `exists_threshold_isConnectedMaximizer_iff_iso_kiteGraph`,
  `exists_threshold_fin_alphaBetaGammaObj_max_iff_iso_kiteGraph`.
- **Conjecture 1.1 and Corollaries 1.1–1.2 (`Papers.arxiv_2412_14789`)**:
  `alphaBetaGammaObj_self_one_eq_convexAdjSpread`,
  `exists_threshold_linMiaoGuoSpreadAt`,
  `two_mul_alphaBetaGammaObj_half_one_half`,
  `signlessLapSpectralRadius_sub_minEigenvalue_eq_realSpectralSpread`,
  `exists_threshold_signlessLapSpread_max_iff_iso_kiteGraph`,
  `exists_threshold_signlessLapSpectralRadius_sub_min_max_iff_iso_kiteGraph`,
  `adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj`,
  `exists_threshold_adjSpectralRadius_sub_signlessLapMin_max_iff_iso_kiteGraph`.
- **Joint-satisfiability witnesses (`Papers.arxiv_2412_14789`)**:
  `joint_intended_domain_witness_alphaBetaGamma`,
  `joint_intended_domain_witness_adjSpectralRadius_sub_signlessLapMin`.

## Source correspondence

Corresponds to `On_the_spread_of_graph-related_matrices.tex`
(`arXiv:2412.14789`):
- Section 3.3 (lines 648–667):
  `exists_threshold_nonempty_iso_kiteGraph_of_isConnectedMaximizer`.
- Theorem 1.1 (lines 176–180):
  `exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph`,
  `exists_threshold_isConnectedMaximizer_iff_iso_kiteGraph`,
  `exists_threshold_fin_alphaBetaGammaObj_max_iff_iso_kiteGraph`.
- Conjecture 1.1 (lines 166–172, 182–183):
  `alphaBetaGammaObj_self_one_eq_convexAdjSpread`,
  `exists_threshold_linMiaoGuoSpreadAt`.
- Corollary 1.1 (lines 190–193):
  `two_mul_alphaBetaGammaObj_half_one_half`,
  `signlessLapSpectralRadius_sub_minEigenvalue_eq_realSpectralSpread`,
  `exists_threshold_signlessLapSpread_max_iff_iso_kiteGraph`,
  `exists_threshold_signlessLapSpectralRadius_sub_min_max_iff_iso_kiteGraph`.
- Corollary 1.2 (lines 198–201):
  `adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj`,
  `exists_threshold_adjSpectralRadius_sub_signlessLapMin_max_iff_iso_kiteGraph`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2412_14789

/-! ### 1. Connected Maximizer Characterization (Section 3.3) -/

section ConnectedMaximizerCharacterization

private lemma connected_deleteEdges_of_clique_outside {V : Type*} {G : SimpleGraph V}
    {w u₁ u₂ : V} (hu₁_ne : u₁ ≠ w) (hu₂_ne : u₂ ≠ w) (hu₁₂ : u₁ ≠ u₂)
    (hadj_wu₂ : G.Adj w u₂)
    (hclique : ∀ u : V, u ≠ w → ∀ v : V, v ≠ w → u ≠ v → G.Adj u v) :
    (G.deleteEdges {s(w, u₁)}).Connected := by
  let H : SimpleGraph V := G.deleteEdges {s(w, u₁)}
  have : Nonempty V := ⟨w⟩
  have hne_wu₂ : s(w, u₂) ≠ s(w, u₁) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hu₁₂ h2.symm
    · exact hu₁_ne h1.symm
  have hadj_H_wu₂ : H.Adj w u₂ :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj_wu₂, by simpa using hne_wu₂⟩
  have hreach_w : ∀ t : V, H.Reachable w t := fun t ↦ by
    by_cases htw : t = w
    · rw [htw]
    · by_cases htu₂ : t = u₂
      · rw [htu₂]; exact hadj_H_wu₂.reachable
      · have hG_u₂t : G.Adj u₂ t := hclique u₂ hu₂_ne t htw (Ne.symm htu₂)
        have hne_u₂t : s(u₂, t) ≠ s(w, u₁) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu₂_ne h1
          · exact htw h2
        have hadj_H_u₂t : H.Adj u₂ t :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hG_u₂t, by simpa using hne_u₂t⟩
        exact hadj_H_wu₂.reachable.trans hadj_H_u₂t.reachable
  exact ⟨fun a b ↦ (hreach_w a).symm.trans (hreach_w b)⟩

private lemma pairSwitchVal_pos_of_clique_pair {V : Type*} [Fintype V] {α β γ c₁ η : ℝ}
    (hα0 : 0 ≤ α) (hγ_pos : 0 < γ) (hβ_pos : 0 < β) (hc₁_pos : 0 < c₁) (hη_pos : 0 < η)
    (hgap : (4 * β * γ + 2 * β) * η ^ 2 < 2 * c₁ ^ 2)
    (hn_pos : (0 : ℝ) < Fintype.card V) {x z : V → ℝ} {u v : V}
    (hxu : c₁ / Real.sqrt (Fintype.card V) ≤ x u)
    (hxv : c₁ / Real.sqrt (Fintype.card V) ≤ x v)
    (hzu : |z u| < η / Real.sqrt (Fintype.card V))
    (hzv : |z v| < η / Real.sqrt (Fintype.card V)) :
    0 < pairSwitchVal α β γ x z u v := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiv_pos : 0 < c₁ / Real.sqrt n := div_pos hc₁_pos hsqrt_pos
  have hxu_xv : c₁ ^ 2 / n ≤ x u * x v := by
    have hmul : (c₁ / Real.sqrt n) * (c₁ / Real.sqrt n) ≤ x u * x v :=
      mul_le_mul hxu hxv hdiv_pos.le (hdiv_pos.le.trans hxu)
    have heq : (c₁ / Real.sqrt n) * (c₁ / Real.sqrt n) = c₁ ^ 2 / n := by
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hn_pos.le]
    linarith
  have hzdiff_sq : (z u - z v) ^ 2 ≤ 4 * η ^ 2 / n := by
    have habs : |z u - z v| ≤ 2 * η / Real.sqrt n := by
      have htri : |z u - z v| ≤ |z u| + |z v| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (z u) (-z v)
      have hsum : |z u| + |z v| < 2 * η / Real.sqrt n := by
        have h2 : η / Real.sqrt n + η / Real.sqrt n = 2 * η / Real.sqrt n := by ring
        linarith
      exact htri.trans hsum.le
    have hsq : |z u - z v| ^ 2 ≤ (2 * η / Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hn_pos.le] at hsq
    linarith [show (2 : ℝ) ^ 2 * η ^ 2 / n = 4 * η ^ 2 / n by ring]
  have hzu_zv : z u * z v ≤ η ^ 2 / n := by
    have h1 : z u * z v ≤ |z u * z v| := le_abs_self _
    have h2 : |z u * z v| = |z u| * |z v| := abs_mul _ _
    have h3 : |z u| * |z v| ≤ (η / Real.sqrt n) * (η / Real.sqrt n) :=
      mul_le_mul hzu.le hzv.le (abs_nonneg _) (by positivity)
    have h4 : (η / Real.sqrt n) * (η / Real.sqrt n) = η ^ 2 / n := by
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hn_pos.le]
    linarith
  have hα_nn : 0 ≤ α * (x u - x v) ^ 2 := mul_nonneg hα0 (sq_nonneg _)
  have hβγ_le : β * γ * (z u - z v) ^ 2 ≤ 4 * β * γ * η ^ 2 / n := by
    have hm := mul_le_mul_of_nonneg_left hzdiff_sq (mul_pos hβ_pos hγ_pos).le
    have hr : β * γ * (4 * η ^ 2 / n) = 4 * β * γ * η ^ 2 / n := by ring
    linarith
  have hβ_le : 2 * β * (z u * z v) ≤ 2 * β * η ^ 2 / n := by
    have hm := mul_le_mul_of_nonneg_left hzu_zv (by positivity : 0 ≤ 2 * β)
    have hr : 2 * β * (η ^ 2 / n) = 2 * β * η ^ 2 / n := by ring
    linarith
  have hnum_pos : 0 < (2 * c₁ ^ 2 - (4 * β * γ + 2 * β) * η ^ 2) / n :=
    div_pos (sub_pos.mpr hgap) hn_pos
  have hpair :
      pairSwitchVal α β γ x z u v =
        α * (x u - x v) ^ 2 - β * γ * (z u - z v) ^ 2 + 2 * (x u * x v) -
          2 * β * (z u * z v) := by
    rw [pairSwitchVal_def]
    ring
  have hrew :
      (2 * c₁ ^ 2 - (4 * β * γ + 2 * β) * η ^ 2) / n =
        -(4 * β * γ * η ^ 2 / n) + 2 * (c₁ ^ 2 / n) - 2 * β * η ^ 2 / n := by
    ring
  linarith

private lemma pairSwitchVal_lt_zero_of_pendant {V : Type*} [Fintype V]
    {α β γ η : ℝ} (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hβ_pos : 0 < β)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hn_144 : 144 < (Fintype.card V : ℝ))
    (hn_bg : 144 / (β * γ) < (Fintype.card V : ℝ))
    {x z : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_ub : ∀ v, x v ≤ 2 / Real.sqrt (Fintype.card V))
    (hz1 : z ⬝ᵥ z = 1) {w u₁ : V} (hu₁w : u₁ ≠ w)
    (hz_small : ∀ u : V, u ≠ w → |z u| < η / Real.sqrt (Fintype.card V)) :
    pairSwitchVal α β γ x z w u₁ < 0 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hγ_pos : 0 < γ := by linarith
  have hβγ_pos : 0 < β * γ := mul_pos hβ_pos hγ_pos
  have hsqrt_gt12 : 12 < Real.sqrt n := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) hn_144
    rwa [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have hsum_erase : ∑ u ∈ Finset.univ.erase w, z u ^ 2 ≤ 1 / 16 := by
    have hterm : ∀ u ∈ Finset.univ.erase w, z u ^ 2 ≤ η ^ 2 / n := fun u hu ↦ by
      have hlt := hz_small u (Finset.mem_erase.mp hu).1
      have hsq : z u ^ 2 ≤ (η / Real.sqrt n) ^ 2 := by
        rw [← sq_abs (z u)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      have heq : (η / Real.sqrt n) ^ 2 = η ^ 2 / n := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      linarith
    calc ∑ u ∈ Finset.univ.erase w, z u ^ 2
        ≤ ∑ _u ∈ Finset.univ.erase w, η ^ 2 / n := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase w).card : ℝ) * (η ^ 2 / n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (η ^ 2 / n) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
      _ = η ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le 2
      _ = 1 / 16 := by norm_num
  have hsplit : z w ^ 2 + ∑ u ∈ Finset.univ.erase w, z u ^ 2 = 1 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun u ↦ z u ^ 2) (Finset.mem_univ w)
    have h2 : ∑ u : V, z u ^ 2 = 1 := by
      rw [← hz1, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ sq _
    linarith
  have hzw_sq_ge : 15 / 16 ≤ z w ^ 2 := by linarith
  have hzw_sq_le : z w ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase w, z u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hzw_abs_ge : 3 / 4 ≤ |z w| := by
    have h1 : (3 / 4 : ℝ) ^ 2 ≤ |z w| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (z w)]
  have hzw_abs_le : |z w| ≤ 1 := by
    have h1 : |z w| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; exact hzw_sq_le
    nlinarith [abs_nonneg (z w)]
  have hzu₁_lt : |z u₁| < (1 / 4) / Real.sqrt n := by
    have h1 := hz_small u₁ hu₁w
    have h2 : η / Real.sqrt n ≤ (1 / 4) / Real.sqrt n :=
      div_le_div_of_nonneg_right hη_le hsqrt_pos.le
    exact h1.trans_le h2
  have hzu₁_lt8 : |z u₁| < 1 / 8 := by
    have h1 : (1 / 4 : ℝ) / Real.sqrt n < 1 / 48 := by
      have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hsqrt_gt12
      linarith [show (1 / 4 : ℝ) / 12 = 1 / 48 by norm_num]
    linarith
  have hzdiff_ge : 5 / 8 ≤ |z w - z u₁| := by
    have htri : |z w| ≤ |z w - z u₁| + |z u₁| := by
      simpa [sub_add_cancel] using abs_add_le (z w - z u₁) (z u₁)
    linarith
  have hzdiff_sq : 1 / 3 < (z w - z u₁) ^ 2 := by
    have h1 : (5 / 8 : ℝ) ^ 2 ≤ |z w - z u₁| ^ 2 := by nlinarith
    rw [sq_abs] at h1
    linarith
  have hβγ_term : -(β * γ * (z w - z u₁) ^ 2) < -(β * γ) / 3 := by
    have hm := mul_lt_mul_of_pos_left hzdiff_sq hβγ_pos
    linarith
  have hprod_z : -(2 * β * (z w * z u₁)) ≤ β / (2 * Real.sqrt n) := by
    have hneg : -(z w * z u₁) ≤ |z w * z u₁| := neg_le_abs _
    have hmul : |z w * z u₁| ≤ (1 / 4) / Real.sqrt n := by
      rw [abs_mul]
      have h1 : |z w| * |z u₁| ≤ 1 * ((1 / 4) / Real.sqrt n) :=
        mul_le_mul hzw_abs_le hzu₁_lt.le (abs_nonneg _) zero_le_one
      linarith
    have hm := mul_le_mul_of_nonneg_left (hneg.trans hmul) (by positivity : 0 ≤ 2 * β)
    have hr : 2 * β * ((1 / 4) / Real.sqrt n) = β / (2 * Real.sqrt n) := by ring
    linarith
  have hx_term : α * (x w - x u₁) ^ 2 + 2 * (x w * x u₁) ≤ 12 / n := by
    have hdiff : (x w - x u₁) ^ 2 ≤ 4 / n := by
      have h1 : x w - x u₁ ≤ 2 / Real.sqrt n := by
        dsimp only [n]; linarith [hx_nn u₁, hx_ub w]
      have h2 : -(2 / Real.sqrt n) ≤ x w - x u₁ := by
        dsimp only [n]; linarith [hx_nn w, hx_ub u₁]
      have h3 : (x w - x u₁) ^ 2 ≤ (2 / Real.sqrt n) ^ 2 := by nlinarith only [h1, h2]
      have h4 : (2 / Real.sqrt n) ^ 2 = 4 / n := by rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
      linarith
    have hα_part : α * (x w - x u₁) ^ 2 ≤ 4 / n := by
      have h1 : α * (x w - x u₁) ^ 2 ≤ 1 * (x w - x u₁) ^ 2 :=
        mul_le_mul_of_nonneg_right hα1.le (sq_nonneg _)
      linarith
    have hprod_x : 2 * (x w * x u₁) ≤ 8 / n := by
      have h1 : x w * x u₁ ≤ (2 / Real.sqrt n) * (2 / Real.sqrt n) := by
        dsimp only [n]
        exact mul_le_mul (hx_ub w) (hx_ub u₁) (hx_nn u₁) (by positivity)
      have h2 : (2 / Real.sqrt n) * (2 / Real.sqrt n) = 4 / n := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le]; norm_num
      have h3 : x w * x u₁ ≤ 4 / n := h1.trans_eq h2
      have h4 : (2 : ℝ) * (4 / n) = 8 / n := by ring
      linarith
    have hsum_x : (4 : ℝ) / n + 8 / n = 12 / n := by ring
    linarith
  have h12_lt : 12 / n < β * γ / 12 := by
    have h1 : 144 < n * (β * γ) := (div_lt_iff₀ hβγ_pos).mp hn_bg
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hβ_sqrt_lt : β / (2 * Real.sqrt n) < β * γ / 12 := by
    have hγ_sqrt : 6 < γ * Real.sqrt n := by nlinarith
    have hmul : 6 * β < β * γ * Real.sqrt n := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpair :
      pairSwitchVal α β γ x z w u₁ =
        (α * (x w - x u₁) ^ 2 + 2 * (x w * x u₁)) +
          (-(β * γ * (z w - z u₁) ^ 2)) + (-(2 * β * (z w * z u₁))) := by
    rw [pairSwitchVal_def]
    ring
  linarith

/-- Characterization of sufficiently large connected maximizers: for parameters `0 ≤ α < 1`,
`1 / 2 ≤ γ < 1`, and `0 < β * γ ≤ 1`, every sufficiently large connected maximizer `G` of
`alphaBetaGammaObj` is isomorphic to `SimpleGraph.kiteGraph (Fintype.card V)`. -/
theorem exists_threshold_nonempty_iso_kiteGraph_of_isConnectedMaximizer {α β γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V)) := by
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  let c₀ : ℝ := smallDegConst α β γ
  have hc₀_pos : 0 < c₀ := smallDegConst_pos hα1 hγ0 hγ1 hβγ0
  let c₁ : ℝ := (1 - α) * c₀ / 4
  have hc₁_pos : 0 < c₁ := by positivity
  let S : ℝ := 4 * β * γ + 2 * β + 1
  have hS_pos : 0 < S := by positivity
  let η : ℝ := min (1 / 4) (c₁ / Real.sqrt S)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hc₁_pos (Real.sqrt_pos.mpr hS_pos))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hgap : (4 * β * γ + 2 * β) * η ^ 2 < 2 * c₁ ^ 2 := by
    have hη_le_div : η ≤ c₁ / Real.sqrt S := min_le_right _ _
    have hsq : η ^ 2 ≤ (c₁ / Real.sqrt S) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le_div 2
    rw [div_pow, Real.sq_sqrt hS_pos.le] at hsq
    have hmul : S * η ^ 2 ≤ c₁ ^ 2 := (le_div_iff₀ hS_pos).mp hsq |> fun h ↦ by linarith
    have hη_sq_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
    have hc₁_sq_pos : 0 < c₁ ^ 2 := sq_pos_of_pos hc₁_pos
    dsimp only [S] at hmul
    linarith
  obtain ⟨N₁, hN₁⟩ :=
    card_smallDegFinset_eq_one_of_le_smallDegConst hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hc₀_pos le_rfl
  obtain ⟨N₂, hN₂⟩ :=
    forall_pos_exists_abs_eigenvector_min_lt_of_degree_ge hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hc₀_pos
      hη_pos
  let B : ℝ := max (max (8 / (1 - α)) (64 / ((1 - α) * c₀))) (max 144 (144 / (β * γ)))
  refine ⟨max N₁ (max N₂ (Nat.floor B + 1)), fun {V} _ _ hN G _ hmax ↦ ?_⟩
  have : Nonempty V := hmax.1.nonempty
  have hN₁_le : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hN₂_le : N₂ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hB_lt : B < (Fintype.card V : ℝ) :=
    (Nat.lt_floor_add_one B).trans_le
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hn_max_eig : max (8 / (1 - α)) (64 / ((1 - α) * c₀)) < (Fintype.card V : ℝ) :=
    (le_max_left _ _).trans_lt hB_lt
  have hn_8 : 8 / (1 - α) < (Fintype.card V : ℝ) := (le_max_left _ _).trans_lt hn_max_eig
  have hn_144 : 144 < (Fintype.card V : ℝ) :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hB_lt)
  have hn_bg : 144 / (β * γ) < (Fintype.card V : ℝ) :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hB_lt)
  have h3 : 3 ≤ Fintype.card V := by
    by_contra hlt
    have hle2 : Fintype.card V ≤ 2 := by omega
    have hle2R : (Fintype.card V : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨x, hx_nn, hx1, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1.le
  rw [← maxAlphaEig_def] at hx_eig
  obtain ⟨z, hz1, hz_eig⟩ := (G.isSymm_convexAdjMatrix γ).exists_unit_eigenvector_minEigenvalue
  rw [← minAlphaEig_def] at hz_eig
  obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp (hN₁ hN₁_le G hmax)
  have hdeg_ge : ∀ {u : V}, u ≠ w → c₀ * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) :=
    fun huw ↦ le_degree_of_not_mem_smallDegFinset (by
      rw [hw_sing]
      exact Finset.notMem_singleton.mpr huw)
  have hx_ge : ∀ {u : V}, u ≠ w → c₁ / Real.sqrt (Fintype.card V) ≤ x u := fun huw ↦
    (eigenvector_max_bounds_of_degree_ge hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc₀_pos hn_max_eig hx_nn
      hx1 hx_eig (hdeg_ge huw)).1
  have hz_lt : ∀ {u : V}, u ≠ w → |z u| < η / Real.sqrt (Fintype.card V) := fun huw ↦
    hN₂ hN₂_le G hmax z hz1 hz_eig _ (hdeg_ge huw)
  have hclique : ∀ u : V, u ≠ w → ∀ v : V, v ≠ w → u ≠ v → G.Adj u v := fun u huw v hvw huv ↦ by
    have hpos := pairSwitchVal_pos_of_clique_pair hα0 hγ_pos hβ_pos hc₁_pos hη_pos hgap hn_pos
      (hx_ge huw) (hx_ge hvw) (hz_lt huw) (hz_lt hvw)
    exact adj_of_pairSwitchVal_pos hβ_pos.le hmax hx1 hx_eig hz1 hz_eig huv hpos
  have hw_deg : G.degree w = 1 := by
    have hdeg_pos : 1 ≤ G.degree w := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v₀, hv₀⟩ := exists_ne w
      obtain ⟨p⟩ := hmax.1 w v₀
      cases p with
      | nil => exact absurd rfl hv₀
      | @cons _ u _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr hadj⟩)
    by_contra hdeg_ne1
    have hcard_gt1 : 1 < (G.neighborFinset w).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁₂⟩ := Finset.one_lt_card.mp hcard_gt1
    have hadj_wu₁ : G.Adj w u₁ := (G.mem_neighborFinset w u₁).mp hu₁_mem
    have hadj_wu₂ : G.Adj w u₂ := (G.mem_neighborFinset w u₂).mp hu₂_mem
    have hu₁_ne : u₁ ≠ w := (G.ne_of_adj hadj_wu₁).symm
    have hu₂_ne : u₂ ≠ w := (G.ne_of_adj hadj_wu₂).symm
    have hH_conn := connected_deleteEdges_of_clique_outside hu₁_ne hu₂_ne hu₁₂ hadj_wu₂ hclique
    have hx_ub : ∀ v : V, x v ≤ 2 / Real.sqrt (Fintype.card V) := fun v ↦ by
      have hlt :=
        eigenvector_max_entry_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hn_8 hx_nn hx1 hx_eig v
      have hdiv_lt : (8 / (1 - α)) / (Fintype.card V : ℝ) < 1 := (div_lt_one hn_pos).mpr hn_8
      have hrew :
          (8 / (1 - α)) / ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) =
            ((8 / (1 - α)) / (Fintype.card V : ℝ)) / Real.sqrt (Fintype.card V) := by
        field_simp
      have hterm_lt :
          (8 / (1 - α)) / ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) <
            1 / Real.sqrt (Fintype.card V) := by
        rw [hrew]
        exact div_lt_div_of_pos_right hdiv_lt hsqrt_pos
      have h2 :
          1 / Real.sqrt (Fintype.card V) + 1 / Real.sqrt (Fintype.card V) =
            2 / Real.sqrt (Fintype.card V) := by
        ring
      linarith
    have hneg := pairSwitchVal_lt_zero_of_pendant hα1 hγ0 hβ_pos hη_pos hη_le_quarter hn_144
      hn_bg hx_nn hx_ub hz1 hu₁_ne (fun u huw ↦ hz_lt huw)
    exact not_adj_of_pairSwitchVal_lt hβ_pos.le hmax hx1 hx_eig hz1 hz_eig hH_conn hneg
      hadj_wu₁
  exact (SimpleGraph.nonempty_iso_kiteGraph_iff h3).mpr ⟨hmax.1, w, hw_deg, hclique⟩

end ConnectedMaximizerCharacterization

/-! ### 2. Main Extremal Theorem and Spread Corollaries -/

section MainTheorems

/-- For parameters `0 ≤ α < 1`, `1 / 2 ≤ γ < 1`, and `0 < β * γ ≤ 1`, there exists `N₀` such that
among all connected graphs `G` on any finite vertex type `V` with `N₀ ≤ Fintype.card V`,
`alphaBetaGammaObj G α β γ` is bounded above by that of `SimpleGraph.kiteGraph (Fintype.card V)`,
with equality if and only if `G ≃g SimpleGraph.kiteGraph (Fintype.card V)`. -/
theorem exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph {α β γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        alphaBetaGammaObj G α β γ ≤
            alphaBetaGammaObj (SimpleGraph.kiteGraph (Fintype.card V)) α β γ ∧
          (alphaBetaGammaObj G α β γ =
              alphaBetaGammaObj (SimpleGraph.kiteGraph (Fintype.card V)) α β γ ↔
            Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V))) := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_threshold_nonempty_iso_kiteGraph_of_isConnectedMaximizer hα0 hα1 hγ0 hγ1 hβγ0 hβγ1
  refine ⟨max N₁ 1, fun {V} _ _ hN G _ hG ↦ ?_⟩
  have : Nonempty V := hG.nonempty
  have hN₁_le : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hN
  obtain ⟨M, dM, hM⟩ := exists_isConnectedMaximizer (V := V) α β γ
  have hM_iso : Nonempty (M ≃g SimpleGraph.kiteGraph (Fintype.card V)) :=
    @hN₁ V _ _ hN₁_le M dM hM
  obtain ⟨eM⟩ := hM_iso
  have hM_val :
      @alphaBetaGammaObj V _ _ M dM α β γ =
        alphaBetaGammaObj (SimpleGraph.kiteGraph (Fintype.card V)) α β γ :=
    @Iso.alphaBetaGammaObj_eq V _ _ (Fin (Fintype.card V)) _ _ M
      (SimpleGraph.kiteGraph (Fintype.card V)) dM _ eM α β γ
  have hle :
      alphaBetaGammaObj G α β γ ≤
        alphaBetaGammaObj (SimpleGraph.kiteGraph (Fintype.card V)) α β γ :=
    hM_val ▸ hM.2 G hG
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Iso.alphaBetaGammaObj_eq e α β γ⟩⟩
  have hG_max : IsConnectedMaximizer G α β γ := by
    refine ⟨hG, fun H dH hH ↦ ?_⟩
    have hH_le := @hM.2 H dH hH
    linarith
  exact hN₁ hN₁_le G hG_max

/-- Equivalence form of the main theorem: for sufficiently large `Fintype.card V`, a graph `G`
satisfies `IsConnectedMaximizer G α β γ` if and only if
`Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V))`. -/
theorem exists_threshold_isConnectedMaximizer_iff_iso_kiteGraph {α β γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        IsConnectedMaximizer G α β γ ↔
          Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V)) := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_threshold_nonempty_iso_kiteGraph_of_isConnectedMaximizer hα0 hα1 hγ0 hγ1 hβγ0 hβγ1
  obtain ⟨N₂, hN₂⟩ :=
    exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph hα0 hα1 hγ0 hγ1 hβγ0 hβγ1
  refine ⟨max (max N₁ N₂) 1, fun {V} _ _ hN G _ ↦ ?_⟩
  have hN₁_le : N₁ ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂_le : N₂ ≤ Fintype.card V :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have h1_le : 1 ≤ Fintype.card V := (le_max_right _ _).trans hN
  refine ⟨fun hmax ↦ hN₁ hN₁_le G hmax, fun ⟨e⟩ ↦ ?_⟩
  have hG_conn : G.Connected :=
    e.symm.connected_iff.mp (SimpleGraph.connected_kiteGraph h1_le)
  have hG_eq :
      alphaBetaGammaObj G α β γ =
        alphaBetaGammaObj (SimpleGraph.kiteGraph (Fintype.card V)) α β γ :=
    Iso.alphaBetaGammaObj_eq e α β γ
  exact ⟨hG_conn, fun H dH hH ↦ hG_eq ▸ (@hN₂ V _ _ hN₂_le H dH hH).1⟩

private def kiteGraphCastIso {m n : ℕ} (h : m = n) :
    SimpleGraph.kiteGraph m ≃g SimpleGraph.kiteGraph n where
  toFun u := ⟨u.val, h ▸ u.isLt⟩
  invFun v := ⟨v.val, h.symm ▸ v.isLt⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by subst h; intro _ _; rfl

/-- Concrete `Fin n` specialization of
`exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph`. -/
theorem exists_threshold_fin_alphaBetaGammaObj_max_iff_iso_kiteGraph {α β γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      alphaBetaGammaObj G α β γ ≤ alphaBetaGammaObj (SimpleGraph.kiteGraph n) α β γ ∧
        (alphaBetaGammaObj G α β γ = alphaBetaGammaObj (SimpleGraph.kiteGraph n) α β γ ↔
          Nonempty (G ≃g SimpleGraph.kiteGraph n)) := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph hα0 hα1 hγ0 hγ1 hβγ0 hβγ1
  refine ⟨N₀, fun n hn G _ hG ↦ ?_⟩
  let eCast := kiteGraphCastIso (Fintype.card_fin n)
  have hobj_eq :
      alphaBetaGammaObj (SimpleGraph.kiteGraph (Fintype.card (Fin n))) α β γ =
        alphaBetaGammaObj (SimpleGraph.kiteGraph n) α β γ :=
    Iso.alphaBetaGammaObj_eq eCast α β γ
  have hiso_iff :
      Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card (Fin n))) ↔
        Nonempty (G ≃g SimpleGraph.kiteGraph n) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.trans eCast⟩, fun ⟨e⟩ ↦ ⟨e.trans eCast.symm⟩⟩
  have h := hN₀ (V := Fin n) (by simpa only [Fintype.card_fin] using hn) G hG
  rw [hobj_eq, hiso_iff] at h
  exact h

/-- When `β = 1` and `γ = α`, `alphaBetaGammaObj G α 1 α` coincides with `G.convexAdjSpread α`. -/
theorem alphaBetaGammaObj_self_one_eq_convexAdjSpread {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    alphaBetaGammaObj G α 1 α = G.convexAdjSpread α := by
  rw [alphaBetaGammaObj_def, one_mul, maxAlphaEig_def, minAlphaEig_def,
    ← G.convexAdjSpread_eq_maxEigenvalue_sub_minEigenvalue α]

/-- Asymptotic resolution of the Lin–Miao–Guo conjecture: for every `1 / 2 ≤ α < 1`, there exists
`N₀` such that every simple graph `G` on `V` with `N₀ ≤ Fintype.card V` satisfies
`G.LinMiaoGuoSpreadAt α`. -/
theorem exists_threshold_linMiaoGuoSpreadAt {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.LinMiaoGuoSpreadAt α := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph (α := α) (β := 1) (γ := α)
      (by linarith) hα1 hα0 hα1 (by linarith) (by linarith)
  refine ⟨N₀, fun {V} _ _ hN G _ hG ↦ ?_⟩
  simpa only [alphaBetaGammaObj_self_one_eq_convexAdjSpread] using hN₀ hN G hG

/-- Twice `alphaBetaGammaObj G (1 / 2) 1 (1 / 2)` equals the signless Laplacian spectral spread
`(G.signlessLapMatrix ℝ).realSpectralSpread`. -/
theorem two_mul_alphaBetaGammaObj_half_one_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℝ).realSpectralSpread = 2 * alphaBetaGammaObj G (1 / 2) 1 (1 / 2) := by
  rw [alphaBetaGammaObj_self_one_eq_convexAdjSpread, G.convexAdjSpread_half]

/-- On a nonempty finite vertex type, `G.signlessLapSpectralRadius - q_n(G)` coincides with
`(G.signlessLapMatrix ℝ).realSpectralSpread`. -/
theorem signlessLapSpectralRadius_sub_minEigenvalue_eq_realSpectralSpread {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue =
      (G.signlessLapMatrix ℝ).realSpectralSpread := by
  rw [G.signlessLapSpectralRadius_eq_maxEigenvalue,
    (G.isSymm_signlessLapMatrix ℝ).realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]

/-- Extremal signless Laplacian spread theorem (`realSpectralSpread` form): for sufficiently large
`Fintype.card V`, `(G.signlessLapMatrix ℝ).realSpectralSpread` among connected graphs is maximized
uniquely up to isomorphism by `SimpleGraph.kiteGraph (Fintype.card V)`. -/
theorem exists_threshold_signlessLapSpread_max_iff_iso_kiteGraph :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        (G.signlessLapMatrix ℝ).realSpectralSpread ≤
            ((SimpleGraph.kiteGraph (Fintype.card V)).signlessLapMatrix ℝ).realSpectralSpread ∧
          ((G.signlessLapMatrix ℝ).realSpectralSpread =
              ((SimpleGraph.kiteGraph (Fintype.card V)).signlessLapMatrix ℝ).realSpectralSpread ↔
            Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V))) := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph (α := 1 / 2) (β := 1) (γ := 1 / 2)
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N₀, fun {V} _ _ hN G _ hG ↦ ?_⟩
  obtain ⟨hle, heq⟩ := hN₀ hN G hG
  rw [two_mul_alphaBetaGammaObj_half_one_half G,
    two_mul_alphaBetaGammaObj_half_one_half (SimpleGraph.kiteGraph (Fintype.card V))]
  constructor
  · linarith
  · constructor
    · intro h
      exact heq.mp (by linarith)
    · intro h
      rw [heq.mpr h]

/-- Extremal signless Laplacian spread theorem (`q₁(G) - qₙ(G)` form): for sufficiently large
`Fintype.card V`, `G.signlessLapSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue`
among connected graphs is maximized uniquely up to isomorphism by
`SimpleGraph.kiteGraph (Fintype.card V)`. -/
theorem exists_threshold_signlessLapSpectralRadius_sub_min_max_iff_iso_kiteGraph :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        G.signlessLapSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue ≤
            (SimpleGraph.kiteGraph (Fintype.card V)).signlessLapSpectralRadius -
              ((SimpleGraph.kiteGraph (Fintype.card V)).isSymm_signlessLapMatrix
                ℝ).minEigenvalue ∧
          (G.signlessLapSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue =
              (SimpleGraph.kiteGraph (Fintype.card V)).signlessLapSpectralRadius -
                ((SimpleGraph.kiteGraph (Fintype.card V)).isSymm_signlessLapMatrix
                  ℝ).minEigenvalue ↔
            Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V))) := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_signlessLapSpread_max_iff_iso_kiteGraph
  refine ⟨max N₀ 1, fun {V} _ _ hN G _ hG ↦ ?_⟩
  have : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, hpos⟩⟩
  have hN₀_le : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hN
  rw [signlessLapSpectralRadius_sub_minEigenvalue_eq_realSpectralSpread G,
    signlessLapSpectralRadius_sub_minEigenvalue_eq_realSpectralSpread
      (SimpleGraph.kiteGraph (Fintype.card V))]
  exact hN₀ hN₀_le G hG

/-- On a nonempty finite vertex type, `G.adjSpectralRadius - q_n(G)` equals
`alphaBetaGammaObj G 0 2 (1 / 2)`. -/
theorem adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue =
      alphaBetaGammaObj G 0 2 (1 / 2) := by
  rw [alphaBetaGammaObj_def, maxAlphaEig_zero, two_mul_minAlphaEig_half]

/-- Extremal mixed adjacency–signless-Laplacian spread theorem: for sufficiently large
`Fintype.card V`, `G.adjSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue` among
connected graphs is maximized uniquely up to isomorphism by
`SimpleGraph.kiteGraph (Fintype.card V)`. -/
theorem exists_threshold_adjSpectralRadius_sub_signlessLapMin_max_iff_iso_kiteGraph :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        G.adjSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue ≤
            (SimpleGraph.kiteGraph (Fintype.card V)).adjSpectralRadius -
              ((SimpleGraph.kiteGraph (Fintype.card V)).isSymm_signlessLapMatrix
                ℝ).minEigenvalue ∧
          (G.adjSpectralRadius - (G.isSymm_signlessLapMatrix ℝ).minEigenvalue =
              (SimpleGraph.kiteGraph (Fintype.card V)).adjSpectralRadius -
                ((SimpleGraph.kiteGraph (Fintype.card V)).isSymm_signlessLapMatrix
                  ℝ).minEigenvalue ↔
            Nonempty (G ≃g SimpleGraph.kiteGraph (Fintype.card V))) := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph (α := 0) (β := 2) (γ := 1 / 2)
      le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max N₀ 1, fun {V} _ _ hN G _ hG ↦ ?_⟩
  have : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, hpos⟩⟩
  have hN₀_le : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hN
  rw [adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj G,
    adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj
      (SimpleGraph.kiteGraph (Fintype.card V))]
  exact hN₀ hN₀_le G hG

end MainTheorems

/-! ### 3. Non-Degenerate Intended-Domain Joint-Satisfiability Witnesses -/

section Witnesses

private lemma not_nonempty_top_iso_kiteGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g SimpleGraph.kiteGraph n) := by
  rintro ⟨e⟩
  let u : Fin n := e.symm ⟨n - 1, by omega⟩
  have hdeg_kite : (SimpleGraph.kiteGraph n).degree (e u) = 1 := by
    dsimp [u]
    rw [e.apply_symm_apply, SimpleGraph.degree_kiteGraph_last (by omega)]
  have hdeg_top : (⊤ : SimpleGraph (Fin n)).degree u = n - 1 := by
    have hnbr : (⊤ : SimpleGraph (Fin n)).neighborFinset u = Finset.univ.erase u := by
      ext v
      simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hdeg_eq : (⊤ : SimpleGraph (Fin n)).degree u = (SimpleGraph.kiteGraph n).degree (e u) :=
    (e.degree_eq u).symm
  omega

/-- Concrete non-degenerate intended-domain joint-satisfiability and non-maximality witness for the
generalized spread objective at strict interior parameters `(α, β, γ) = (1 / 3, 1, 2 / 3)`: there
exists `N₀ ≥ 5` such that `SimpleGraph.kiteGraph N₀` is a connected maximizer while
`⊤ : SimpleGraph (Fin N₀)` is connected, non-isomorphic to `SimpleGraph.kiteGraph N₀`, and
strictly suboptimal. -/
theorem joint_intended_domain_witness_alphaBetaGamma :
    ∃ N₀ : ℕ, 5 ≤ N₀ ∧
      let α : ℝ := 1 / 3
      let β : ℝ := 1
      let γ : ℝ := 2 / 3
      0 < α ∧ α < 1 ∧ 1 / 2 < γ ∧ γ < 1 ∧ 0 < β * γ ∧ β * γ < 1 ∧
      (SimpleGraph.kiteGraph N₀).Connected ∧
      IsConnectedMaximizer (SimpleGraph.kiteGraph N₀) α β γ ∧
      (⊤ : SimpleGraph (Fin N₀)).Connected ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin N₀)) ≃g SimpleGraph.kiteGraph N₀) ∧
      alphaBetaGammaObj (⊤ : SimpleGraph (Fin N₀)) α β γ <
        alphaBetaGammaObj (SimpleGraph.kiteGraph N₀) α β γ := by
  let α : ℝ := 1 / 3
  let β : ℝ := 1
  let γ : ℝ := 2 / 3
  obtain ⟨N₁, hN₁⟩ :=
    exists_threshold_fin_alphaBetaGammaObj_max_iff_iso_kiteGraph (α := α) (β := β) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ :=
    exists_threshold_isConnectedMaximizer_iff_iso_kiteGraph (α := α) (β := β) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let N₀ : ℕ := max (max N₁ N₂) 5
  have : Nonempty (Fin N₀) := ⟨⟨0, by omega⟩⟩
  have h5 : 5 ≤ N₀ := le_max_right _ _
  have hN₁_le : N₁ ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hN₂_le : N₂ ≤ Fintype.card (Fin N₀) := by
    rw [Fintype.card_fin]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hk_conn : (SimpleGraph.kiteGraph N₀).Connected :=
    SimpleGraph.connected_kiteGraph (by omega)
  have hk_max : IsConnectedMaximizer (SimpleGraph.kiteGraph N₀) α β γ :=
    (hN₂ hN₂_le (SimpleGraph.kiteGraph N₀)).mpr
      ⟨(kiteGraphCastIso (Fintype.card_fin N₀)).symm⟩
  have htop_conn : (⊤ : SimpleGraph (Fin N₀)).Connected := SimpleGraph.connected_top
  have htop_niso : ¬ Nonempty ((⊤ : SimpleGraph (Fin N₀)) ≃g SimpleGraph.kiteGraph N₀) :=
    not_nonempty_top_iso_kiteGraph (by omega)
  have htop_lt :
      alphaBetaGammaObj (⊤ : SimpleGraph (Fin N₀)) α β γ <
        alphaBetaGammaObj (SimpleGraph.kiteGraph N₀) α β γ := by
    have hobj := hN₁ N₀ hN₁_le (⊤ : SimpleGraph (Fin N₀)) htop_conn
    refine lt_of_le_of_ne hobj.1 ?_
    intro heq
    exact htop_niso (hobj.2.mp heq)
  refine ⟨N₀, h5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hk_conn, hk_max, htop_conn, htop_niso, htop_lt⟩

/-- Concrete non-degenerate intended-domain non-maximality witness for the mixed spread
`λ₁(G) - qₙ(G)` at `(α, β, γ) = (0, 2, 1 / 2)`: there exists `n ≥ 5` such that
`⊤ : SimpleGraph (Fin n)` is connected, non-isomorphic to `SimpleGraph.kiteGraph n`, and attains
strictly smaller `λ₁(G) - qₙ(G)` than `SimpleGraph.kiteGraph n`. -/
theorem joint_intended_domain_witness_adjSpectralRadius_sub_signlessLapMin :
    ∃ n : ℕ, 5 ≤ n ∧
      (SimpleGraph.kiteGraph n).Connected ∧
      (⊤ : SimpleGraph (Fin n)).Connected ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g SimpleGraph.kiteGraph n) ∧
      (⊤ : SimpleGraph (Fin n)).adjSpectralRadius -
          ((⊤ : SimpleGraph (Fin n)).isSymm_signlessLapMatrix ℝ).minEigenvalue <
        (SimpleGraph.kiteGraph n).adjSpectralRadius -
          ((SimpleGraph.kiteGraph n).isSymm_signlessLapMatrix ℝ).minEigenvalue := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_threshold_fin_alphaBetaGammaObj_max_iff_iso_kiteGraph (α := 0) (β := 2) (γ := 1 / 2)
      le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  let n : ℕ := max N₀ 5
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h5 : 5 ≤ n := le_max_right _ _
  have hN₀_le : N₀ ≤ n := le_max_left _ _
  have hk_conn : (SimpleGraph.kiteGraph n).Connected := SimpleGraph.connected_kiteGraph (by omega)
  have htop_conn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
  have htop_niso : ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g SimpleGraph.kiteGraph n) :=
    not_nonempty_top_iso_kiteGraph (by omega)
  have hobj := hN₀ n hN₀_le (⊤ : SimpleGraph (Fin n)) htop_conn
  have hlt :
      alphaBetaGammaObj (⊤ : SimpleGraph (Fin n)) 0 2 (1 / 2) <
        alphaBetaGammaObj (SimpleGraph.kiteGraph n) 0 2 (1 / 2) := by
    refine lt_of_le_of_ne hobj.1 ?_
    intro heq
    exact htop_niso (hobj.2.mp heq)
  rw [← adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj (⊤ : SimpleGraph (Fin n)),
    ← adjSpectralRadius_sub_signlessLapMin_eq_alphaBetaGammaObj (SimpleGraph.kiteGraph n)] at hlt
  exact ⟨n, h5, hk_conn, htop_conn, htop_niso, hlt⟩

end Witnesses

end Papers.arxiv_2412_14789
