module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang
   Zhou, "Piercing Independent Sets in Graphs without Large Induced Matching", arXiv:2403.19737,
   https://arxiv.org/abs/2403.19737, DOI: https://doi.org/10.37236/13469. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Trace
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Papers.arxiv_2403_19737.Defs

/-!
# Boundary Counterexamples for Piercing Maximum Independent Sets

This module formalizes two nonempty-graph boundary counterexamples on the two-vertex edgeless graph
`G = (⊥ : SimpleGraph (Fin 2))` illustrating the positivity hypotheses required by the literal
inequalities in `main.tex`:

1. **Clique-number-one boundary**
   (`Papers.arxiv_2403_19737.exists_counterexample_theorem1_cliqueNum_one`):
   the edgeless two-vertex graph `G = (⊥ : SimpleGraph (Fin 2))` has no induced matching of size
   `t = 2`, clique number `G.cliqueNum = 1`, and maximum-independent-set piercing numbers
   `maxIndepPiercingNum G = 1` and `maxIndepPiercingENum G = 1`, whereas
   `10 * t ^ t * G.cliqueNum ^ (3 * t - 3) * Real.log G.cliqueNum = 0 < 1` because
   `Real.log 1 = 0`.
2. **Zero-VC-dimension boundary**
   (`Papers.arxiv_2403_19737.exists_counterexample_thm_transversal_maxIndep_bot`):
   on `G = (⊥ : SimpleGraph (Fin 2))`, the maximum-independent-set family `maxIndepFinsets G`
   equals `{Finset.univ}`, so `maxIndepFinsets G` is nonempty, consists of nonempty sets, and has
   `vcDim = 0`, `transversalNatNum = 1`, and `fracTransversalNum = 1`, making
   `2 * vcDim * fracTransversalNum * Real.log (11 * fracTransversalNum) = 0 < 1`.

## Main declarations

- `Papers.arxiv_2403_19737.exists_counterexample_theorem1_cliqueNum_one`
- `Papers.arxiv_2403_19737.exists_counterexample_thm_transversal_maxIndep_bot`

## Source correspondence

Corresponds to boundary counterexamples for `main.tex`:
- `\label{theorem1}` (lines 138–140 and 155):
  `Papers.arxiv_2403_19737.exists_counterexample_theorem1_cliqueNum_one`.
- `\label{thm:transversal}` (lines 145–147):
  `Papers.arxiv_2403_19737.exists_counterexample_thm_transversal_maxIndep_bot`.

## Formalization Notes

- `\label{theorem1}` (`main.tex`, lines 138–140 and 155) states
  $h(G) \le 10 t^t \omega(G)^{3t - 3} \log \omega(G)$ without excluding $\omega(G) = 1$, where
  edgeless nonempty graphs satisfy $h(G) = 1$ while $\log \omega(G) = \log 1 = 0$ (witnessed on
  `G = (⊥ : SimpleGraph (Fin 2))` by
  `Papers.arxiv_2403_19737.exists_counterexample_theorem1_cliqueNum_one`, and repaired under
  `2 ≤ G.cliqueNum` in `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log`).
- `\label{thm:transversal}` (`main.tex`, lines 145–147) states
  $\tau(\mathcal{F}) \le 2 d \tau^*(\mathcal{F}) \log(11 \tau^*(\mathcal{F}))$ without requiring
  $1 \le d$, whereas on `maxIndepFinsets (⊥ : SimpleGraph (Fin 2))` we have $d = 0$ and
  $\tau(\mathcal{F}) = \tau^*(\mathcal{F}) = 1$ (witnessed by
  `Papers.arxiv_2403_19737.exists_counterexample_thm_transversal_maxIndep_bot`, and repaired via
  `1 ≤ d` in `Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log`).
-/

public section

namespace Papers.arxiv_2403_19737

open SimpleGraph

/-! ### Private Helpers on Edgeless Graphs -/

private lemma not_exists_isInducedMatching_bot {V : Type*} {t : ℕ} (ht : 1 ≤ t) :
    ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ (⊥ : SimpleGraph V).IsInducedMatching M := by
  rintro ⟨M, hcard, hM⟩
  have hsub : M ⊆ ∅ := by simpa using hM.subset_edgeSet
  have hMeq : M = ∅ := Set.subset_empty_iff.mp hsub
  rw [hMeq, Set.ncard_empty] at hcard
  omega

private lemma maxIndepFinsets_bot {V : Type*} [Fintype V] :
    maxIndepFinsets (⊥ : SimpleGraph V) = {Finset.univ} := by
  ext I
  rw [mem_maxIndepFinsets_iff, Finset.mem_singleton]
  constructor
  · intro hI
    have hle : Finset.univ.card ≤ I.card :=
      hI.maximum Finset.univ (fun _ _ _ _ _ ↦ by simp)
    exact Finset.eq_univ_of_card I (le_antisymm (Finset.card_le_univ I) hle)
  · rintro rfl
    exact ⟨fun _ _ _ _ _ ↦ by simp, fun J _ ↦ Finset.card_le_univ J⟩

private lemma cliqueNum_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).cliqueNum = 1 := by
  simp

/-! ### Nonempty-Graph Boundary Counterexamples on `Fin 2` -/

/-- On `Fin 2`, the edgeless graph `G = ⊥` has no `2`-edge induced matching, clique number `1`, and
maximum-independent-set piercing number `1` (`maxIndepPiercingENum G = 1`), whereas
`10 * t ^ t * G.cliqueNum ^ (3 * t - 3) * Real.log G.cliqueNum = 0 < 1` at `t = 2`. -/
theorem exists_counterexample_theorem1_cliqueNum_one :
    ∃ (G : SimpleGraph (Fin 2)) (t : ℕ),
      1 ≤ t ∧
      (¬ ∃ M : Set (Sym2 (Fin 2)), M.ncard = t ∧ G.IsInducedMatching M) ∧
      G.cliqueNum = 1 ∧
      maxIndepPiercingNum G = 1 ∧
      maxIndepPiercingENum G = 1 ∧
      10 * (t : ℝ) ^ t * (G.cliqueNum : ℝ) ^ (3 * t - 3) * Real.log (G.cliqueNum : ℝ) <
        (maxIndepPiercingNum G : ℝ) := by
  refine ⟨⊥, 2, by omega, not_exists_isInducedMatching_bot (by omega), cliqueNum_bot_fin_two,
    maxIndepPiercingNum_bot, ?_, ?_⟩
  · rw [maxIndepPiercingENum_eq_coe_maxIndepPiercingNum, maxIndepPiercingNum_bot]
    rfl
  · rw [cliqueNum_bot_fin_two, maxIndepPiercingNum_bot]
    norm_num

/-- On `Fin 2`, the maximum-independent-set family `maxIndepFinsets G` of the edgeless graph
`G = ⊥` is nonempty, consists of nonempty sets, and satisfies `vcDim = 0`, `transversalNatNum = 1`,
and `fracTransversalNum = 1`, so
`2 * vcDim * fracTransversalNum * Real.log (11 * fracTransversalNum) = 0 < 1`. -/
theorem exists_counterexample_thm_transversal_maxIndep_bot :
    ∃ G : SimpleGraph (Fin 2),
      (maxIndepFinsets G).Nonempty ∧
      (∀ F ∈ maxIndepFinsets G, F.Nonempty) ∧
      (maxIndepFinsets G).vcDim = 0 ∧
      (maxIndepFinsets G).transversalNatNum = 1 ∧
      (maxIndepFinsets G).fracTransversalNum = 1 ∧
      2 * ((maxIndepFinsets G).vcDim : ℝ) * (maxIndepFinsets G).fracTransversalNum *
          Real.log (11 * (maxIndepFinsets G).fracTransversalNum) <
        ((maxIndepFinsets G).transversalNatNum : ℝ) := by
  let G : SimpleGraph (Fin 2) := ⊥
  refine ⟨G, ?_⟩
  have hne_fam : (maxIndepFinsets G).Nonempty := maxIndepFinsets_nonempty G
  have hne_mem : ∀ F ∈ maxIndepFinsets G, F.Nonempty :=
    fun _ hF ↦ nonempty_of_mem_maxIndepFinsets hF
  have hvc : (maxIndepFinsets G).vcDim = 0 := by
    rw [maxIndepFinsets_bot]
    exact Finset.vcDim_singleton Finset.univ
  have htr : (maxIndepFinsets G).transversalNatNum = 1 := by
    rw [transversalNatNum_maxIndepFinsets G]
    exact maxIndepPiercingNum_bot
  have hfrac : (maxIndepFinsets G).fracTransversalNum = 1 := by
    refine le_antisymm ?_ (Finset.one_le_fracTransversalNum hne_fam hne_mem)
    exact (Finset.fracTransversalNum_le_transversalNatNum hne_mem).trans (by rw [htr]; norm_num)
  refine ⟨hne_fam, hne_mem, hvc, htr, hfrac, ?_⟩
  rw [hvc, htr, hfrac]
  norm_num

end Papers.arxiv_2403_19737
