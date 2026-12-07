module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexi Cai, Wenbo Fei, Doudou Zhou, "MATES:
   Multi-view Aggregated Two-Sample Test", arXiv:2412.16684 (v1),
   https://arxiv.org/abs/2412.16684v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16684.Asymptotics

/-!
# MATES Section 4, Lemma 1: $k$-NNG and $k$-MST Specializations

Explicit specializations of `lemma1_sparse_graph_limit_distribution` (Section 4, Lemma 1,
`arxiv.tex:836–846`, Supplementary S.2.5) to both graph constructions named in Section 2 and
Lemma 1 of *MATES: Multi-view Aggregated Two-Sample Test* by Zexi Cai, Wenbo Fei, and Doudou Zhou
(`arXiv:2412.16684v1`):
1. **$k$-Nearest Neighbor Graph (`kNNGAdjacency`)**:
   - $O(1)$ similarity/kernel edge weights (`lemma1_kNNG_const_weights_frob_and_entry`,
     `lemma1_kNNG_const_limit_distribution`);
   - graph-induced neighbor-rank weights (`lemma1_kNNG_rank_limit_distribution`).
2. **$k$-Minimum Spanning Tree (`kMSTAdjacency`, `kMSTRank`)**:
   - $O(1)$ similarity/kernel edge weights (`lemma1_kMST_const_weights_frob_and_entry`,
     `lemma1_kMST_const_limit_distribution`);
   - graph-induced layer-rank weights (`lemma1_rankWeights_kMST_frob_and_entry`,
     `lemma1_kMST_rank_limit_distribution`).

## Source correspondence

Corresponds to `arXiv:2412.16684v1`, Section 2 (`arxiv.tex:295–303`) and Section 4, Lemma 1
(`arxiv.tex:836–846`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Finset MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_16684

section SparseGraphSpecializations

private lemma symmetrized_const_weights_bounds {N : ℕ} {c_w C_w : ℝ}
    (hc_w : 0 < c_w) (hC_w : c_w ≤ C_w)
    {G W_raw : Matrix (Fin N) (Fin N) ℝ}
    (hG_hollow : IsHollowMatrix G)
    (hG_zero_one : ∀ i j, G i j = 0 ∨ G i j = 1)
    (hRaw_zero : ∀ i j, G i j = 0 → W_raw i j = 0)
    (hRaw_bounds : ∀ i j, G i j ≠ 0 → c_w ≤ W_raw i j ∧ W_raw i j ≤ C_w) :
    let W := graphSymmetrize W_raw
    W.IsSymm ∧
      IsHollowMatrix W ∧
      (∀ i j : Fin N, 0 ≤ W i j ∧ W i j ≤ C_w) ∧
      (1 / 4 : ℝ) * c_w ^ 2 * graphWeightSum2 G G ≤ graphWeightSum2 W W := by
  intro W
  have hRaw_nn (u v : Fin N) : 0 ≤ W_raw u v := by
    by_cases h : G u v = 0
    · rw [hRaw_zero u v h]
    · exact hc_w.le.trans (hRaw_bounds u v h).1
  have hRaw_le (u v : Fin N) : W_raw u v ≤ C_w := by
    by_cases h : G u v = 0
    · rw [hRaw_zero u v h]; linarith
    · exact (hRaw_bounds u v h).2
  refine ⟨isSymm_graphSymmetrize W_raw,
    isHollowMatrix_graphSymmetrize fun i ↦ hRaw_zero i i (hG_hollow i),
    fun i j ↦ ?_, ?_⟩
  · dsimp only [W]
    rw [graphSymmetrize_apply]
    exact ⟨by linarith [hRaw_nn i j, hRaw_nn j i], by linarith [hRaw_le i j, hRaw_le j i]⟩
  · rw [graphWeightSum2_def, graphWeightSum2_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases hG_zero_one i j with h0 | h1
    · rw [h0]; simp only [mul_zero]; exact mul_self_nonneg _
    · have hne : G i j ≠ 0 := by rw [h1]; exact one_ne_zero
      have hlow : c_w / 2 ≤ W i j := by
        dsimp only [W]
        rw [graphSymmetrize_apply]
        linarith [(hRaw_bounds i j hne).1, hRaw_nn j i]
      have hsq : (c_w / 2) ^ 2 ≤ W i j * W i j := by
        nlinarith [sq_nonneg (W i j - c_w / 2)]
      rw [h1]
      linarith

private lemma degree_le_of_symmetrized_support {N : ℕ} {G W_raw : Matrix (Fin N) (Fin N) ℝ}
    (hRaw_zero : ∀ i j, G i j = 0 → W_raw i j = 0) (i : Fin N) :
    #{j : Fin N | graphSymmetrize W_raw i j ≠ 0} ≤
      #{j : Fin N | G i j ≠ 0 ∨ G j i ≠ 0} := by
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra hnot
  push Not at hnot
  apply hj
  rw [graphSymmetrize_apply, hRaw_zero i j hnot.1, hRaw_zero j i hnot.2]
  norm_num

private lemma one_le_of_posDef_covW {S N m n : ℕ} (hS : 1 ≤ S)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hPos : (multiViewCovW N m n W).PosDef) :
    1 ≤ N := by
  by_contra hN
  have h0 : N = 0 := by omega
  subst h0
  have hd := hPos.diag_pos (i := ⟨0, hS⟩)
  simp [multiViewCovW_apply, graphCovWW_def, graphCenteredWeight2_def] at hd

/-- **Symmetrized $k$-NNG $O(1)$-weight Frobenius and entry bounds**: for $k \le N - 1$ and
any edge weights `W_raw` supported on `kNNGAdjacency k D` with `c_w ≤ W_raw i j ≤ C_w` on active
edges (`0 < c_w ≤ C_w`), the symmetrized matrix `W = graphSymmetrize W_raw` is symmetric and hollow
and satisfies $0 \le W_{ij} \le C_w$ and $\frac{1}{4} c_w^2 N k \le W_2(W, W)$. -/
theorem lemma1_kNNG_const_weights_frob_and_entry {N k : ℕ} (hkN : k ≤ N - 1)
    {c_w C_w : ℝ} (hc_w : 0 < c_w) (hC_w : c_w ≤ C_w)
    (D W_raw : Matrix (Fin N) (Fin N) ℝ)
    (hRaw_zero : ∀ i j, kNNGAdjacency k D i j = 0 → W_raw i j = 0)
    (hRaw_bounds : ∀ i j, kNNGAdjacency k D i j ≠ 0 → c_w ≤ W_raw i j ∧ W_raw i j ≤ C_w) :
    let W := graphSymmetrize W_raw
    W.IsSymm ∧
      IsHollowMatrix W ∧
      (∀ i j : Fin N, 0 ≤ W i j ∧ W i j ≤ C_w * 1) ∧
      (1 / 4 : ℝ) * c_w ^ 2 * (N : ℝ) * (k : ℝ) * 1 ^ 2 ≤ graphWeightSum2 W W := by
  have hzo (i j : Fin N) : kNNGAdjacency k D i j = 0 ∨ kNNGAdjacency k D i j = 1 := by
    rw [kNNGAdjacency_apply]; split_ifs <;> [right; left] <;> rfl
  obtain ⟨hS, hH, hB, hF⟩ := symmetrized_const_weights_bounds hc_w hC_w
    (isHollowMatrix_kNNGAdjacency k D) hzo hRaw_zero hRaw_bounds
  rw [graphWeightSum2_kNNGAdjacency_eq hkN D] at hF
  refine ⟨hS, hH, fun i j ↦ ?_, by linarith⟩
  simpa only [mul_one] using hB i j

/-- **Symmetrized $k$-MST $O(1)$-weight Frobenius and entry bounds**: for $2 \le N$, $4k \le N$, and
any edge weights `W_raw` supported on `kMSTAdjacency k D` with `c_w ≤ W_raw i j ≤ C_w` on active
edges (`0 < c_w ≤ C_w`), the symmetrized matrix `W = graphSymmetrize W_raw` is symmetric and hollow
and satisfies $0 \le W_{ij} \le C_w$ and $\frac{1}{4} c_w^2 N k \le W_2(W, W)$. -/
theorem lemma1_kMST_const_weights_frob_and_entry {N k : ℕ} (hN : 2 ≤ N) (hk : 4 * k ≤ N)
    {c_w C_w : ℝ} (hc_w : 0 < c_w) (hC_w : c_w ≤ C_w)
    (D W_raw : Matrix (Fin N) (Fin N) ℝ)
    (hRaw_zero : ∀ i j, kMSTAdjacency k D i j = 0 → W_raw i j = 0)
    (hRaw_bounds : ∀ i j, kMSTAdjacency k D i j ≠ 0 → c_w ≤ W_raw i j ∧ W_raw i j ≤ C_w) :
    let W := graphSymmetrize W_raw
    W.IsSymm ∧
      IsHollowMatrix W ∧
      (∀ i j : Fin N, 0 ≤ W i j ∧ W i j ≤ C_w * 1) ∧
      (1 / 4 : ℝ) * c_w ^ 2 * (N : ℝ) * (k : ℝ) * 1 ^ 2 ≤ graphWeightSum2 W W := by
  have hzo (i j : Fin N) : kMSTAdjacency k D i j = 0 ∨ kMSTAdjacency k D i j = 1 := by
    rw [kMSTAdjacency_apply]; split_ifs <;> [right; left] <;> rfl
  obtain ⟨hS, hH, hB, hF⟩ := symmetrized_const_weights_bounds hc_w hC_w
    (isHollowMatrix_kMSTAdjacency k D) hzo hRaw_zero hRaw_bounds
  have hF_kmst := graphWeightSum2_kMSTAdjacency_ge hN hk D
  have hmul := mul_le_mul_of_nonneg_left hF_kmst (by positivity : 0 ≤ (1 / 4 : ℝ) * c_w ^ 2)
  refine ⟨hS, hH, fun i j ↦ ?_, by linarith⟩
  simpa only [mul_one] using hB i j

/-- **Symmetrized $k$-MST rank-weight Frobenius and entry bounds**: for $2 \le N$, $4k \le N$, and
any dissimilarity matrix `D : Matrix (Fin N) (Fin N) ℝ`, the layer-rank weight matrix
`rankWeights k (kMSTRank k D) (kMSTAdjacency k D)` is symmetric and hollow and satisfies
$0 \le W_{ij} \le k$ and $(1 / 3) N k^3 \le W_2(W, W)$. -/
theorem lemma1_rankWeights_kMST_frob_and_entry {N k : ℕ} (hN : 2 ≤ N) (hk : 4 * k ≤ N)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    let W := rankWeights k (kMSTRank k D) (kMSTAdjacency k D)
    W.IsSymm ∧
      IsHollowMatrix W ∧
      (∀ i j : Fin N, 0 ≤ W i j ∧ W i j ≤ 1 * (k : ℝ)) ∧
      (1 / 3 : ℝ) * (N : ℝ) * (k : ℝ) * (k : ℝ) ^ 2 ≤ graphWeightSum2 W W := by
  intro W
  refine ⟨isSymm_rankWeights k (kMSTRank k D) (kMSTAdjacency k D),
    isHollowMatrix_rankWeights k (kMSTRank k D) (isHollowMatrix_kMSTAdjacency k D),
    fun i j ↦ ?_, ?_⟩
  · obtain ⟨h0, hk_le⟩ := rankWeights_bounds k (kMSTRank k D) (kMSTAdjacency k D) i j
    exact ⟨h0, by linarith⟩
  · refine (le_of_eq ?_).trans (graphWeightSum2_rankWeights_kMSTAdjacency_ge hN hk D)
    ring

/-- **Lemma 1 for $k$-NNG with $O(1)$ weights**: for $k_r = \Theta(N_r^\beta)$ with
$0 \le \beta < 1$ and $k_r \le N_r - 1$, symmetrized $O(1)$ edge weights supported on the
$k_r$-NNG graph with maximum degree $\le C_{\mathrm{deg}} k_r$ satisfy `matesTestStat`
convergence in distribution to `chiSquaredMeasure (2 * S)` under positive definiteness, uniform
view correlation non-collinearity, Condition `(1')` with $\gamma > \beta / 2$, and Condition
`(2')`. -/
theorem lemma1_kNNG_const_limit_distribution
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N k : ℕ → ℕ} (hmn : ∀ r, m r + n r = N r) (hkN : ∀ r, k r ≤ N r - 1)
    [∀ r, MeasurableSpace (Equiv.Perm (Fin (N r)))]
    [∀ r, MeasurableSingletonClass (Equiv.Perm (Fin (N r)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun r ↦ (m r : ℝ) / (N r : ℝ)) atTop (𝓝 p))
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : β / 2 < γ)
    {c_d C_d C_deg c_w C_w C_hub : ℝ}
    (hc_d : 0 < c_d) (hC_d : 0 < C_d) (hC_deg : 0 < C_deg) (hc_w : 0 < c_w) (hC_w : c_w ≤ C_w)
    (hk_low : ∀ r, c_d * (N r : ℝ) ^ β ≤ (k r : ℝ))
    (hk_high : ∀ r, (k r : ℝ) ≤ C_d * (N r : ℝ) ^ β)
    (D W_raw : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ)
    (hRaw_zero : ∀ r s i j, kNNGAdjacency (k r) (D r s) i j = 0 → W_raw r s i j = 0)
    (hRaw_bounds : ∀ r s i j,
      kNNGAdjacency (k r) (D r s) i j ≠ 0 → c_w ≤ W_raw r s i j ∧ W_raw r s i j ≤ C_w)
    (hDeg : ∀ r s (i : Fin (N r)),
      (#{j : Fin (N r) |
        kNNGAdjacency (k r) (D r s) i j ≠ 0 ∨
          kNNGAdjacency (k r) (D r s) j i ≠ 0} : ℝ) ≤ C_deg * (k r : ℝ))
    (hPosW : ∀ r, (multiViewCovW (N r) (m r) (n r)
      (fun s ↦ graphSymmetrize (W_raw r s))).PosDef)
    (hPosDiff : ∀ r, (multiViewCovDiff (N r) (m r) (n r)
      (fun s ↦ graphSymmetrize (W_raw r s))).PosDef)
    (hCorrW : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N r) (m r) (n r)
          (fun s ↦ graphSymmetrize (W_raw r s)))).mulVec x)
    (hCorrDiff : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N r) (m r) (n r)
          (fun s ↦ graphSymmetrize (W_raw r s)))).mulVec x)
    (hCond1' : ∀ r s, graphMaxHubRatio (graphSymmetrize (W_raw r s)) ≤
      C_hub * (N r : ℝ) ^ (-γ))
    (hCond2' : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ r,
        |b r s| ≤ C_b / √(graphWeightSum2 (graphSymmetrize (W_raw r s))
          (graphSymmetrize (W_raw r s)))) →
      Tendsto (fun r ↦
        (graphFourCycleCount (graphAggregatedMatrix (b r)
          (fun s ↦ graphSymmetrize (W_raw r s))) : ℝ) /
          (N r : ℝ) ^ (2 * β + 2)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun r ↦ matesTestStat (N r) (m r) (n r) (fun s ↦ graphSymmetrize (W_raw r s)))
      atTop (id : ℝ → ℝ)
      (fun r ↦ Equiv.Perm.uniformMeasure (Fin (N r)))
      (chiSquaredMeasure (2 * (S : ℝ))) := by
  let W : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ :=
    fun r s ↦ graphSymmetrize (W_raw r s)
  have hinfo : ∀ r s,
      (W r s).IsSymm ∧
        IsHollowMatrix (W r s) ∧
        (∀ i j, 0 ≤ W r s i j ∧ W r s i j ≤ C_w * 1) ∧
        ((1 / 4 : ℝ) * c_w ^ 2) * (N r : ℝ) * (k r : ℝ) * 1 ^ 2 ≤
          graphWeightSum2 (W r s) (W r s) := fun r s ↦ by
    simpa only [mul_assoc] using lemma1_kNNG_const_weights_frob_and_entry (hkN r) hc_w hC_w
      (D r s) (W_raw r s) (hRaw_zero r s) (hRaw_bounds r s)
  have hDegW : ∀ r s (i : Fin (N r)), (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
      C_deg * (k r : ℝ) := fun r s i ↦ by
    have hcard : (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
        (#{j : Fin (N r) |
          kNNGAdjacency (k r) (D r s) i j ≠ 0 ∨
            kNNGAdjacency (k r) (D r s) j i ≠ 0} : ℝ) := by
      exact_mod_cast degree_le_of_symmetrized_support (hRaw_zero r s) i
    exact hcard.trans (hDeg r s i)
  exact lemma1_sparse_graph_limit_distribution hS hp0 hp1 hc_corr hmn hN_top hp_lim hβ0 hβ1 hγ
    hc_d hC_d hC_deg (hc_w.trans_le hC_w) (by positivity) hk_low hk_high (fun _ ↦ one_pos) W
    (fun r s ↦ (hinfo r s).1) (fun r s ↦ (hinfo r s).2.1) (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.1)
    hPosW hPosDiff hCorrW hCorrDiff hDegW
    (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.2) (fun r s ↦ (hinfo r s).2.2.2) hCond1' hCond2'

/-- **Lemma 1 for $k$-NNG with graph-induced rank weights**: for $k_r = \Theta(N_r^\beta)$ with
$0 \le \beta < 1$ and $k_r \le N_r - 1$, symmetrized $k_r$-NNG rank-weight matrices with maximum
degree $\le C_{\mathrm{deg}} k_r$ satisfy `matesTestStat` convergence in distribution to
`chiSquaredMeasure (2 * S)` under positive definiteness, uniform view correlation non-collinearity,
Condition `(1')` with $\gamma > \beta / 2$, and Condition `(2')`. -/
theorem lemma1_kNNG_rank_limit_distribution
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N k : ℕ → ℕ} (hmn : ∀ r, m r + n r = N r) (hkN : ∀ r, k r ≤ N r - 1)
    [∀ r, MeasurableSpace (Equiv.Perm (Fin (N r)))]
    [∀ r, MeasurableSingletonClass (Equiv.Perm (Fin (N r)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun r ↦ (m r : ℝ) / (N r : ℝ)) atTop (𝓝 p))
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : β / 2 < γ)
    {c_d C_d C_deg C_hub : ℝ}
    (hc_d : 0 < c_d) (hC_d : 0 < C_d) (hC_deg : 0 < C_deg)
    (hk_low : ∀ r, c_d * (N r : ℝ) ^ β ≤ (k r : ℝ))
    (hk_high : ∀ r, (k r : ℝ) ≤ C_d * (N r : ℝ) ^ β)
    (D : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ)
    (hDeg : ∀ r s (i : Fin (N r)),
      (#{j : Fin (N r) |
        kNNGAdjacency (k r) (D r s) i j ≠ 0 ∨
          kNNGAdjacency (k r) (D r s) j i ≠ 0} : ℝ) ≤ C_deg * (k r : ℝ))
    (hPosW : ∀ r, (multiViewCovW (N r) (m r) (n r)
      (fun s ↦ rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s)))).PosDef)
    (hPosDiff : ∀ r, (multiViewCovDiff (N r) (m r) (n r)
      (fun s ↦ rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s)))).PosDef)
    (hCorrW : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N r) (m r) (n r)
          (fun s ↦ rankWeights (k r) (neighborRank (D r s))
            (kNNGAdjacency (k r) (D r s))))).mulVec x)
    (hCorrDiff : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N r) (m r) (n r)
          (fun s ↦ rankWeights (k r) (neighborRank (D r s))
            (kNNGAdjacency (k r) (D r s))))).mulVec x)
    (hCond1' : ∀ r s, graphMaxHubRatio
      (rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s))) ≤
      C_hub * (N r : ℝ) ^ (-γ))
    (hCond2' : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ r,
        |b r s| ≤ C_b / √(graphWeightSum2
          (rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s)))
          (rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s))))) →
      Tendsto (fun r ↦
        (graphFourCycleCount (graphAggregatedMatrix (b r)
          (fun s ↦ rankWeights (k r) (neighborRank (D r s))
            (kNNGAdjacency (k r) (D r s)))) : ℝ) /
          (N r : ℝ) ^ (2 * β + 2)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun r ↦ matesTestStat (N r) (m r) (n r)
        (fun s ↦ rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s))))
      atTop (id : ℝ → ℝ)
      (fun r ↦ Equiv.Perm.uniformMeasure (Fin (N r)))
      (chiSquaredMeasure (2 * (S : ℝ))) := by
  let W : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ :=
    fun r s ↦ rankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s))
  have hN1 : ∀ r, 1 ≤ N r := fun r ↦ one_le_of_posDef_covW hS (hPosW r)
  have hk_pos : ∀ r, 0 < (k r : ℝ) := fun r ↦
    lt_of_lt_of_le (mul_pos hc_d (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN1 r)) β)) (hk_low r)
  have hinfo : ∀ r s,
      (W r s).IsSymm ∧
        IsHollowMatrix (W r s) ∧
        (∀ i j, 0 ≤ W r s i j ∧ W r s i j ≤ 1 * (k r : ℝ)) ∧
        (1 / 12 : ℝ) * (N r : ℝ) * (k r : ℝ) * (k r : ℝ) ^ 2 ≤
          graphWeightSum2 (W r s) (W r s) := fun r s ↦
    lemma1_rankWeights_kNNG_frob_and_entry (hkN r) (D r s)
  have hRaw_zero : ∀ r s i j,
      kNNGAdjacency (k r) (D r s) i j = 0 →
        rawRankWeights (k r) (neighborRank (D r s)) (kNNGAdjacency (k r) (D r s)) i j = 0 := by
    intro r s i j hij
    rw [rawRankWeights_apply, hij]
    simp
  have hDegW : ∀ r s (i : Fin (N r)), (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
      C_deg * (k r : ℝ) := fun r s i ↦ by
    have hcard : (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
        (#{j : Fin (N r) |
          kNNGAdjacency (k r) (D r s) i j ≠ 0 ∨
            kNNGAdjacency (k r) (D r s) j i ≠ 0} : ℝ) := by
      simp_rw [W, rankWeights_def]
      exact_mod_cast degree_le_of_symmetrized_support (hRaw_zero r s) i
    exact hcard.trans (hDeg r s i)
  exact lemma1_sparse_graph_limit_distribution hS hp0 hp1 hc_corr hmn hN_top hp_lim hβ0 hβ1 hγ
    hc_d hC_d hC_deg one_pos (by norm_num) hk_low hk_high hk_pos W
    (fun r s ↦ (hinfo r s).1) (fun r s ↦ (hinfo r s).2.1) (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.1)
    hPosW hPosDiff hCorrW hCorrDiff hDegW
    (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.2) (fun r s ↦ (hinfo r s).2.2.2) hCond1' hCond2'

/-- **Lemma 1 for $k$-MST with $O(1)$ weights**: for $k_r = \Theta(N_r^\beta)$ with
$0 \le \beta < 1$ and $4 k_r \le N_r$, symmetrized $O(1)$ edge weights supported on the
$k_r$-MST graph with maximum degree $\le C_{\mathrm{deg}} k_r$ satisfy `matesTestStat`
convergence in distribution to `chiSquaredMeasure (2 * S)` under positive definiteness, uniform
view correlation non-collinearity, Condition `(1')` with $\gamma > \beta / 2$, and Condition
`(2')`. -/
theorem lemma1_kMST_const_limit_distribution
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N k : ℕ → ℕ} (hmn : ∀ r, m r + n r = N r) (hkN : ∀ r, 4 * k r ≤ N r)
    [∀ r, MeasurableSpace (Equiv.Perm (Fin (N r)))]
    [∀ r, MeasurableSingletonClass (Equiv.Perm (Fin (N r)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun r ↦ (m r : ℝ) / (N r : ℝ)) atTop (𝓝 p))
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : β / 2 < γ)
    {c_d C_d C_deg c_w C_w C_hub : ℝ}
    (hc_d : 0 < c_d) (hC_d : 0 < C_d) (hC_deg : 0 < C_deg) (hc_w : 0 < c_w) (hC_w : c_w ≤ C_w)
    (hk_low : ∀ r, c_d * (N r : ℝ) ^ β ≤ (k r : ℝ))
    (hk_high : ∀ r, (k r : ℝ) ≤ C_d * (N r : ℝ) ^ β)
    (D W_raw : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ)
    (hRaw_zero : ∀ r s i j, kMSTAdjacency (k r) (D r s) i j = 0 → W_raw r s i j = 0)
    (hRaw_bounds : ∀ r s i j,
      kMSTAdjacency (k r) (D r s) i j ≠ 0 → c_w ≤ W_raw r s i j ∧ W_raw r s i j ≤ C_w)
    (hDeg : ∀ r s (i : Fin (N r)),
      (#{j : Fin (N r) | kMSTAdjacency (k r) (D r s) i j ≠ 0} : ℝ) ≤ C_deg * (k r : ℝ))
    (hPosW : ∀ r, (multiViewCovW (N r) (m r) (n r)
      (fun s ↦ graphSymmetrize (W_raw r s))).PosDef)
    (hPosDiff : ∀ r, (multiViewCovDiff (N r) (m r) (n r)
      (fun s ↦ graphSymmetrize (W_raw r s))).PosDef)
    (hCorrW : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N r) (m r) (n r)
          (fun s ↦ graphSymmetrize (W_raw r s)))).mulVec x)
    (hCorrDiff : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N r) (m r) (n r)
          (fun s ↦ graphSymmetrize (W_raw r s)))).mulVec x)
    (hCond1' : ∀ r s, graphMaxHubRatio (graphSymmetrize (W_raw r s)) ≤
      C_hub * (N r : ℝ) ^ (-γ))
    (hCond2' : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ r,
        |b r s| ≤ C_b / √(graphWeightSum2 (graphSymmetrize (W_raw r s))
          (graphSymmetrize (W_raw r s)))) →
      Tendsto (fun r ↦
        (graphFourCycleCount (graphAggregatedMatrix (b r)
          (fun s ↦ graphSymmetrize (W_raw r s))) : ℝ) /
          (N r : ℝ) ^ (2 * β + 2)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun r ↦ matesTestStat (N r) (m r) (n r) (fun s ↦ graphSymmetrize (W_raw r s)))
      atTop (id : ℝ → ℝ)
      (fun r ↦ Equiv.Perm.uniformMeasure (Fin (N r)))
      (chiSquaredMeasure (2 * (S : ℝ))) := by
  let W : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ :=
    fun r s ↦ graphSymmetrize (W_raw r s)
  have hN1 : ∀ r, 1 ≤ N r := fun r ↦ one_le_of_posDef_covW hS (hPosW r)
  have hk_pos : ∀ r, 1 ≤ k r := fun r ↦ by
    have hkr : 0 < (k r : ℝ) := lt_of_lt_of_le
      (mul_pos hc_d (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN1 r)) β)) (hk_low r)
    exact_mod_cast hkr
  have hN2 : ∀ r, 2 ≤ N r := fun r ↦ by have := hk_pos r; have := hkN r; omega
  have hinfo : ∀ r s,
      (W r s).IsSymm ∧
        IsHollowMatrix (W r s) ∧
        (∀ i j, 0 ≤ W r s i j ∧ W r s i j ≤ C_w * 1) ∧
        ((1 / 4 : ℝ) * c_w ^ 2) * (N r : ℝ) * (k r : ℝ) * 1 ^ 2 ≤
          graphWeightSum2 (W r s) (W r s) := fun r s ↦ by
    simpa only [mul_assoc] using lemma1_kMST_const_weights_frob_and_entry (hN2 r) (hkN r)
      hc_w hC_w (D r s) (W_raw r s) (hRaw_zero r s) (hRaw_bounds r s)
  have hDegW : ∀ r s (i : Fin (N r)), (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
      C_deg * (k r : ℝ) := fun r s i ↦ by
    have hcard : (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
        (#{j : Fin (N r) |
          kMSTAdjacency (k r) (D r s) i j ≠ 0 ∨
            kMSTAdjacency (k r) (D r s) j i ≠ 0} : ℝ) := by
      exact_mod_cast degree_le_of_symmetrized_support (hRaw_zero r s) i
    have hsymm : #{j : Fin (N r) |
        kMSTAdjacency (k r) (D r s) i j ≠ 0 ∨ kMSTAdjacency (k r) (D r s) j i ≠ 0} =
        #{j : Fin (N r) | kMSTAdjacency (k r) (D r s) i j ≠ 0} := by
      congr 1; ext j
      simp [kMSTAdjacency_apply, Sym2.eq_swap]
    rw [hsymm] at hcard
    exact hcard.trans (hDeg r s i)
  exact lemma1_sparse_graph_limit_distribution hS hp0 hp1 hc_corr hmn hN_top hp_lim hβ0 hβ1 hγ
    hc_d hC_d hC_deg (hc_w.trans_le hC_w) (by positivity) hk_low hk_high (fun _ ↦ one_pos) W
    (fun r s ↦ (hinfo r s).1) (fun r s ↦ (hinfo r s).2.1) (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.1)
    hPosW hPosDiff hCorrW hCorrDiff hDegW
    (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.2) (fun r s ↦ (hinfo r s).2.2.2) hCond1' hCond2'

/-- **Lemma 1 for $k$-MST with graph-induced layer-rank weights**: for $k_r = \Theta(N_r^\beta)$
with $0 \le \beta < 1$ and $4 k_r \le N_r$, $k_r$-MST layer-rank weight matrices with maximum
degree $\le C_{\mathrm{deg}} k_r$ satisfy `matesTestStat` convergence in distribution to
`chiSquaredMeasure (2 * S)` under positive definiteness, uniform view correlation non-collinearity,
Condition `(1')` with $\gamma > \beta / 2$, and Condition `(2')`. -/
theorem lemma1_kMST_rank_limit_distribution
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N k : ℕ → ℕ} (hmn : ∀ r, m r + n r = N r) (hkN : ∀ r, 4 * k r ≤ N r)
    [∀ r, MeasurableSpace (Equiv.Perm (Fin (N r)))]
    [∀ r, MeasurableSingletonClass (Equiv.Perm (Fin (N r)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun r ↦ (m r : ℝ) / (N r : ℝ)) atTop (𝓝 p))
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : β / 2 < γ)
    {c_d C_d C_deg C_hub : ℝ}
    (hc_d : 0 < c_d) (hC_d : 0 < C_d) (hC_deg : 0 < C_deg)
    (hk_low : ∀ r, c_d * (N r : ℝ) ^ β ≤ (k r : ℝ))
    (hk_high : ∀ r, (k r : ℝ) ≤ C_d * (N r : ℝ) ^ β)
    (D : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ)
    (hDeg : ∀ r s (i : Fin (N r)),
      (#{j : Fin (N r) | kMSTAdjacency (k r) (D r s) i j ≠ 0} : ℝ) ≤ C_deg * (k r : ℝ))
    (hPosW : ∀ r, (multiViewCovW (N r) (m r) (n r)
      (fun s ↦ rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s)))).PosDef)
    (hPosDiff : ∀ r, (multiViewCovDiff (N r) (m r) (n r)
      (fun s ↦ rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s)))).PosDef)
    (hCorrW : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N r) (m r) (n r)
          (fun s ↦ rankWeights (k r) (kMSTRank (k r) (D r s))
            (kMSTAdjacency (k r) (D r s))))).mulVec x)
    (hCorrDiff : ∀ r (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N r) (m r) (n r)
          (fun s ↦ rankWeights (k r) (kMSTRank (k r) (D r s))
            (kMSTAdjacency (k r) (D r s))))).mulVec x)
    (hCond1' : ∀ r s, graphMaxHubRatio
      (rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s))) ≤
      C_hub * (N r : ℝ) ^ (-γ))
    (hCond2' : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ r,
        |b r s| ≤ C_b / √(graphWeightSum2
          (rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s)))
          (rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s))))) →
      Tendsto (fun r ↦
        (graphFourCycleCount (graphAggregatedMatrix (b r)
          (fun s ↦ rankWeights (k r) (kMSTRank (k r) (D r s))
            (kMSTAdjacency (k r) (D r s)))) : ℝ) /
          (N r : ℝ) ^ (2 * β + 2)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun r ↦ matesTestStat (N r) (m r) (n r)
        (fun s ↦ rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s))))
      atTop (id : ℝ → ℝ)
      (fun r ↦ Equiv.Perm.uniformMeasure (Fin (N r)))
      (chiSquaredMeasure (2 * (S : ℝ))) := by
  let W : (r : ℕ) → Fin S → Matrix (Fin (N r)) (Fin (N r)) ℝ :=
    fun r s ↦ rankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s))
  have hN1 : ∀ r, 1 ≤ N r := fun r ↦ one_le_of_posDef_covW hS (hPosW r)
  have hk_pos : ∀ r, 0 < (k r : ℝ) := fun r ↦
    lt_of_lt_of_le (mul_pos hc_d (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN1 r)) β)) (hk_low r)
  have hk_one : ∀ r, 1 ≤ k r := fun r ↦ by exact_mod_cast hk_pos r
  have hN2 : ∀ r, 2 ≤ N r := fun r ↦ by have := hk_one r; have := hkN r; omega
  have hinfo : ∀ r s,
      (W r s).IsSymm ∧
        IsHollowMatrix (W r s) ∧
        (∀ i j, 0 ≤ W r s i j ∧ W r s i j ≤ 1 * (k r : ℝ)) ∧
        (1 / 3 : ℝ) * (N r : ℝ) * (k r : ℝ) * (k r : ℝ) ^ 2 ≤
          graphWeightSum2 (W r s) (W r s) := fun r s ↦
    lemma1_rankWeights_kMST_frob_and_entry (hN2 r) (hkN r) (D r s)
  have hRaw_zero : ∀ r s i j,
      kMSTAdjacency (k r) (D r s) i j = 0 →
        rawRankWeights (k r) (kMSTRank (k r) (D r s)) (kMSTAdjacency (k r) (D r s)) i j = 0 := by
    intro r s i j hij
    rw [rawRankWeights_apply, hij]
    simp
  have hDegW : ∀ r s (i : Fin (N r)), (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
      C_deg * (k r : ℝ) := fun r s i ↦ by
    have hcard : (#{j : Fin (N r) | W r s i j ≠ 0} : ℝ) ≤
        (#{j : Fin (N r) |
          kMSTAdjacency (k r) (D r s) i j ≠ 0 ∨
            kMSTAdjacency (k r) (D r s) j i ≠ 0} : ℝ) := by
      simp_rw [W, rankWeights_def]
      exact_mod_cast degree_le_of_symmetrized_support (hRaw_zero r s) i
    have hsymm : #{j : Fin (N r) |
        kMSTAdjacency (k r) (D r s) i j ≠ 0 ∨ kMSTAdjacency (k r) (D r s) j i ≠ 0} =
        #{j : Fin (N r) | kMSTAdjacency (k r) (D r s) i j ≠ 0} := by
      congr 1; ext j
      simp [kMSTAdjacency_apply, Sym2.eq_swap]
    rw [hsymm] at hcard
    exact hcard.trans (hDeg r s i)
  exact lemma1_sparse_graph_limit_distribution hS hp0 hp1 hc_corr hmn hN_top hp_lim hβ0 hβ1 hγ
    hc_d hC_d hC_deg one_pos (by norm_num) hk_low hk_high hk_pos W
    (fun r s ↦ (hinfo r s).1) (fun r s ↦ (hinfo r s).2.1) (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.1)
    hPosW hPosDiff hCorrW hCorrDiff hDegW
    (fun r s i j ↦ (hinfo r s).2.2.1 i j |>.2) (fun r s ↦ (hinfo r s).2.2.2) hCond1' hCond2'

end SparseGraphSpecializations

end Papers.arxiv_2412_16684

end
