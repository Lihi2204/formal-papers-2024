module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2406_04260.Defs
public import Papers.arxiv_2406_04260.MainEmbedding
public import Papers.arxiv_2406_04260.RandomAndRamsey

/-!
# Non-Vacuity Witness for the Main Induced Tree Embedding Theorems

Constructs a genuine non-degenerate finite sparse expanding graph satisfying all hypotheses of
`thm_main_simplev2` and `thm_main_simp` simultaneously with $\Delta = 10^{11} \ge 1$ and
$n = 5 \ge 2$ (embedding the $5$-vertex path `pathGraph 5`), using the sparse expander existence
theorem `exists_sparse_expander_graph_from_gnp`.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph

/-- Genuine non-vacuity witness showing that all hypotheses of `thm_main_simplev2` and
`thm_main_simp` are jointly satisfiable on a non-degenerate sparse expander graph with
$\Delta = 10^{11} \ge 1$ and $n = 5 \ge 2$ (embedding the $5$-vertex path $P_5$). -/
theorem exists_nontrivial_main_simplev2_witness :
    ∃ (M : ℕ) (_ : Nonempty (Fin M)) (G J : SimpleGraph (Fin M))
      (_ : DecidableRel G.Adj) (_ : DecidableRel J.Adj)
      (Δ n : ℕ) (T : SimpleGraph (Fin 5)) (_ : DecidableRel T.Adj),
      1 ≤ Δ ∧
      2 ≤ n ∧
      G ≠ ⊥ ∧
      J ≤ G ∧
      (∀ v : Fin M, (G.degree v : ℝ) ≤ Real.exp ((Δ : ℝ) / 10 ^ 9)) ∧
      HasBoundedSubgraphAvgDeg G ((10 ^ 7 * Δ + 1) * n) (12 / 5) ∧
      (∀ v : Fin M, 10 ^ 7 * Δ ≤ J.degree v) ∧
      T.IsTree ∧
      Fintype.card (Fin 5) = n ∧
      (∀ w : Fin 5, T.degree w ≤ Δ) ∧
      ContainsInducedIn J G T ∧
      Nonempty (T ↪g G) := by
  obtain ⟨Δ, hΔeq⟩ : ∃ Δ : ℕ, Δ = 10 ^ 11 := ⟨10 ^ 11, rfl⟩
  let n : ℕ := 5
  obtain ⟨d, hdeq⟩ : ∃ d : ℝ, d = 32 * (10 : ℝ) ^ 18 := ⟨_, rfl⟩
  have h10_18 : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 18 :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hd : (1000 : ℝ) ≤ d := by
    rw [hdeq]
    nlinarith [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num]
  obtain ⟨N₀, hN₀⟩ := exists_sparse_expander_graph_from_gnp hd
  let N : ℕ := max N₀ (Nat.ceil ((((10 ^ 7 * Δ + 1) * n : ℕ) : ℝ) * (10 ^ 5 * d ^ 6)) + 1)
  obtain ⟨M, G, instG, hM1, _, hGdeg, hGavg, _⟩ := hN₀ N (le_max_left _ _)
  have hMne : Nonempty (Fin M) := ⟨⟨0, hM1⟩⟩
  have hmin : ∀ v : Fin M, 10 ^ 7 * Δ ≤ G.degree v := by
    intro v
    have hv := (hGdeg v).1
    have hd32 : ((10 ^ 7 * Δ : ℕ) : ℝ) = d / 32 := by
      rw [hΔeq, hdeq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      ring
    exact_mod_cast hd32.le.trans hv
  have hmax : ∀ v : Fin M, (G.degree v : ℝ) ≤ Real.exp ((Δ : ℝ) / 10 ^ 9) := by
    intro v
    have hv := (hGdeg v).2
    have hexp100 : 100 * d ≤ Real.exp 100 := by
      have h2_10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
      have h10_30 : (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100 := by
        calc (10 : ℝ) ^ 30 = ((10 : ℝ) ^ 3) ^ 10 := by rw [← pow_mul]
          _ ≤ ((2 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) h2_10 10
          _ = (2 : ℝ) ^ 100 := by rw [← pow_mul]
      have hbd : 100 * d ≤ (2 : ℝ) ^ 100 := by
        have h22 : (10 : ℝ) ^ 22 ≤ (10 : ℝ) ^ 30 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h100d : 100 * d ≤ (10 : ℝ) ^ 22 := by
          rw [hdeq]
          calc 100 * (32 * (10 : ℝ) ^ 18) = 3200 * (10 : ℝ) ^ 18 := by ring
            _ ≤ (10 : ℝ) ^ 4 * (10 : ℝ) ^ 18 := by gcongr; norm_num
            _ = (10 : ℝ) ^ 22 := by rw [← pow_add]
        exact h100d.trans (h22.trans h10_30)
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (Real.exp_one_gt_d9.le.trans' (by norm_num)) 100
      rw [show Real.exp 100 = (Real.exp 1) ^ 100 by rw [← Real.exp_nat_mul]; norm_num]
      exact hbd.trans hpow
    have hdiv : ((Δ : ℝ) / 10 ^ 9) = 100 := by
      rw [hΔeq, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (10 : ℝ) ^ 11 = (10 : ℝ) ^ 9 * (10 : ℝ) ^ 2 by rw [← pow_add]]
      have hne : (10 : ℝ) ^ 9 ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    rw [hdiv]
    exact hv.trans hexp100
  have hK_le : (10 ^ 7 * Δ + 1) * n ≤ Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)) := by
    have hd_pos : 0 < d := by linarith
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right N₀ _)))
  have havg : HasBoundedSubgraphAvgDeg G ((10 ^ 7 * Δ + 1) * n) (12 / 5) := by
    rw [hasBoundedSubgraphAvgDeg_def] at hGavg ⊢
    intro S hSK _
    exact hGavg S (hSK.trans hK_le)
  have hΔ_ge1 : 1 ≤ Δ := by rw [hΔeq]; exact one_le_pow₀ (by norm_num)
  have hGne : G ≠ ⊥ := by
    intro hbot
    have hpos : 0 < G.degree ⟨0, hM1⟩ :=
      lt_of_lt_of_le (Nat.mul_pos (by positivity) (by omega)) (hmin ⟨0, hM1⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos
    have hadj : G.Adj ⟨0, hM1⟩ w := (SimpleGraph.mem_neighborFinset G ⟨0, hM1⟩ w).mp hw
    rw [hbot] at hadj
    exact hadj
  have hTree : (pathGraph 5).IsTree := SimpleGraph.isTree_pathGraph_add_one 4
  have hTΔ : ∀ w : Fin 5, (pathGraph 5).degree w ≤ Δ := fun w ↦ by
    have hlt := (pathGraph 5).degree_lt_card_verts w
    simp only [Fintype.card_fin] at hlt
    have h5Δ : 5 ≤ Δ := by
      rw [hΔeq]
      exact le_trans (by norm_num : 5 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact (Nat.le_of_lt hlt).trans h5Δ
  have hCont := thm_main_simplev2 le_rfl hmax havg hmin (pathGraph 5) hTree
    (Fintype.card_fin 5) hTΔ
  have hEmb := thm_main_simp hmin hmax havg (pathGraph 5) hTree (Fintype.card_fin 5) hTΔ
  refine ⟨M, hMne, G, G, instG, instG, Δ, n, pathGraph 5, inferInstance, ?_⟩
  exact ⟨hΔ_ge1, by norm_num [n], hGne, le_rfl, hmax, havg, hmin, hTree,
    Fintype.card_fin 5, hTΔ, hCont, hEmb⟩

end Papers.arxiv_2406_04260
