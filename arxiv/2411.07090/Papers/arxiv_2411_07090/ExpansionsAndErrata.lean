module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Sijie Ren, Jian Wang, "Positive
   codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem for the generalized triangle",
   arXiv:2411.07090, https://arxiv.org/abs/2411.07090. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PositiveCodegree.CliqueExpansion
public import Papers.arxiv_2411_07090.MainTheorem

/-!
# Clique Expansions and Errata Verification (`Section 3`)

This module formalizes Section 3 of Liu–Ren–Wang (`arXiv:2411.07090v2`),
together with an explicit counterexample and sharp repair for the vertex-count threshold in
printed Theorem 3.2:

1. **Clique expansion `H_{l+1}^r` and shadow-clique criteria (Fact 3.1)**:
   - `Papers.arxiv_2411_07090.fact_3_1_expansion_codegree`: if `∂_{r-2} H` is `K_{l+1}`-free
     (`2 ≤ r`), then `H` is `H_{l+1}^r`-free (without needing any positive codegree bound).
   - `Papers.arxiv_2411_07090.embeds_cliqueExpansion_of_shadowClique` and
     `Papers.arxiv_2411_07090.embeds_cliqueExpansion_self_of_shadowClique`: sharp greedy converse
     showing that `K_{l+1} ⊆ ∂_{r-2} H` together with
     `(l - 1) + (r - 2) * ((l + 1).choose 2 - 1) < minPosCodegree H` (for `l = r`,
     `1 + (r - 2) * (r + 1).choose 2 < minPosCodegree H`) forces `H_{l+1}^r ⊆ H`.
   - `Papers.arxiv_2411_07090.not_embeds_cliqueExpansion_complete_pred`: tightness of the
     threshold `(l - 1) + (r - 2) * ((l + 1).choose 2 - 1)` on `K_M^{(r)}`.
2. **Disproof of printed Theorem 3.2**:
   - Printed Theorem 3.2 leaves `l` unbound and states `n ≥ (2r + 1)(r - 2) * l.choose 2 / 2`. Even
     for `l ∈ {r, r + 1}`, for every `r ≥ 3`, setting
     `M = r + (r - 2) * (r + 1).choose 2` and
     `n = ((2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) - 1) / 2`, the `n`-vertex hypergraph
     `expansionCounterexample r = K_M^{(r)} ⊔ \overline{K_{n - M}}` satisfies the printed
     vertex threshold, is `H_{r+1}^r`-free, has `δ_{r-1}^+(H) > 2n / (2r + 1)`, and is not
     `r`-partite (`Papers.arxiv_2411_07090.disproof_printed_thm_3_2`,
     `Papers.arxiv_2411_07090.disproof_printed_thm_3_2_r3`).
3. **Sharp repaired Theorem 3.2**:
   - `Papers.arxiv_2411_07090.repaired_thm_3_2` and
     `Papers.arxiv_2411_07090.repaired_thm_3_2_real`: replacing the vertex-count threshold by
     `n ≥ (2r + 1) * (1 + (r - 2) * (r + 1).choose 2) / 2` yields the true sharp Andrásfai–Erdős–Sós
     theorem for `H_{r+1}^r`.

## Main declarations

- `Papers.arxiv_2411_07090.fact_3_1_expansion_codegree`
- `Papers.arxiv_2411_07090.embeds_cliqueExpansion_of_shadowClique`
- `Papers.arxiv_2411_07090.embeds_cliqueExpansion_self_of_shadowClique`
- `Papers.arxiv_2411_07090.not_embeds_cliqueExpansion_complete_pred`
- `Papers.arxiv_2411_07090.expansionCounterexample`, `disproof_printed_thm_3_2`,
  `disproof_printed_thm_3_2_r3`
- `Papers.arxiv_2411_07090.repaired_thm_3_2`, `repaired_thm_3_2_real`,
  `repaired_thm_3_2_joint_nonvacuity`

## Source correspondence

- `CodegreeAES-F5.tex` (Section 3):
  - Iterated shadow `∂_i H`, link `L_H(S)`, and minimum positive `i`-degree `δ_i^+(H)` are
    canonical library definitions in `TauCeti.UniformHypergraph` (`iterShadow`, `link`,
    `minPosDegree`).
  - Fact 3.1: `fact_3_1_expansion_codegree` and
    `embeds_cliqueExpansion_of_shadowClique`.
  - Theorem 3.2: refuted in `disproof_printed_thm_3_2` and proved with the corrected threshold in
    `repaired_thm_3_2`. See `README.md#formalization-notes` for full details on printed
    Theorem 3.2.
-/

@[expose] public section

open Finset TauCeti UniformHypergraph PaperLib.UniformHypergraph

namespace Papers.arxiv_2411_07090

section CliqueExpansions

/-- Forward shadow-clique criterion: for every `r ≥ 2` and `l : ℕ`, if `H.shadowGraph`
(`∂_{r-2} H`) is `K_{l+1}`-free, then `H` is `H_{l+1}^r`-free (no positive codegree hypothesis is
needed; compare `embeds_cliqueExpansion_of_shadowClique` for the sharp converse). -/
theorem fact_3_1_expansion_codegree {V : Type*} [DecidableEq V] {r l : ℕ}
    (hr : 2 ≤ r) (H : UniformHypergraph r V)
    (hcl : H.shadowGraph.CliqueFree (l + 1)) :
    ¬ (cliqueExpansion r l).Embeds H :=
  fun hemb ↦ not_cliqueFree_shadowGraph_of_embeds_cliqueExpansion hr hemb hcl

/-- Sharp greedy shadow-clique converse: if `2 ≤ r`, `H.shadowGraph` contains `K_{l+1}`, and
`(l - 1) + (r - 2) * ((l + 1).choose 2 - 1) < minPosCodegree H`, then `H_{l+1}^r` embeds in `H`.
-/
theorem embeds_cliqueExpansion_of_shadowClique {V : Type*} [DecidableEq V] {r l : ℕ}
    (hr : 2 ≤ r) (H : UniformHypergraph r V)
    (hcl : ¬ H.shadowGraph.CliqueFree (l + 1))
    (hcodeg : (l - 1) + (r - 2) * ((l + 1).choose 2 - 1) < minPosCodegree H) :
    (cliqueExpansion r l).Embeds H :=
  embeds_cliqueExpansion_of_not_cliqueFree_shadowGraph hr hcl
    (fun _ he ↦ lt_of_lt_of_le hcodeg (minPosCodegree_le_card_coNeighborhood he))

/-- Diagonal (`l = r`) shadow-clique converse: for `2 ≤ r`, if `H.shadowGraph` contains
`K_{r+1}` and `1 + (r - 2) * (r + 1).choose 2 < minPosCodegree H`, then `H_{r+1}^r` embeds into
`H`. -/
theorem embeds_cliqueExpansion_self_of_shadowClique {V : Type*} [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) (H : UniformHypergraph r V)
    (hcl : ¬ H.shadowGraph.CliqueFree (r + 1))
    (hcodeg : 1 + (r - 2) * (r + 1).choose 2 < minPosCodegree H) :
    (cliqueExpansion r r).Embeds H := by
  have hc : 1 ≤ (r + 1).choose 2 := Nat.choose_pos (by omega)
  have hthresh : (r - 1) + (r - 2) * ((r + 1).choose 2 - 1) =
      1 + (r - 2) * (r + 1).choose 2 := by
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega, hc]
    ring
  exact embeds_cliqueExpansion_of_not_cliqueFree_shadowGraph hr hcl
    (fun _ he ↦ lt_of_lt_of_le (hthresh ▸ hcodeg) (minPosCodegree_le_card_coNeighborhood he))

/-- Tightness of the greedy shadow-clique converse threshold: for all integers `r ≥ 3` and `l ≥ r`,
the complete `r`-graph `K_M^{(r)}` on `M = (l + 1) + (r - 2) * (l + 1).choose 2 - 1` vertices has
`K_{l+1} ⊆ ∂_{r-2} K_M^{(r)}`, achieves
`δ_{r-1}^+(K_M^{(r)}) = (l - 1) + (r - 2) * ((l + 1).choose 2 - 1)`, and is `H_{l+1}^r`-free. -/
theorem not_embeds_cliqueExpansion_complete_pred {r l : ℕ} (hr : 3 ≤ r) (hl : r ≤ l) :
    let M := (l + 1) + (r - 2) * (l + 1).choose 2 - 1
    let H := complete r (Fin M)
    ¬ H.shadowGraph.CliqueFree (l + 1) ∧
      minPosCodegree H = (l - 1) + (r - 2) * ((l + 1).choose 2 - 1) ∧
      ¬ (cliqueExpansion r l).Embeds H := by
  intro M H
  have hc : 1 ≤ (l + 1).choose 2 := Nat.choose_pos (by omega)
  have hmul : 1 ≤ (r - 2) * (l + 1).choose 2 :=
    Nat.mul_le_mul (by omega : 1 ≤ r - 2) hc
  have hrM : r ≤ M := by dsimp [M]; omega
  have hlM : l + 1 ≤ M := by dsimp [M]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [not_cliqueFree_shadowGraph_iff H (by omega) (l + 1)]
    obtain ⟨K, _, hK⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := l + 1)
      (by rw [card_univ, Fintype.card_fin]; exact hlM)
    refine ⟨K, hK, fun u _ v _ huv ↦ ?_⟩
    obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M)) \ {u, v})
      (n := r - 2) (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair huv]; omega)
    let E : Finset (Fin M) := insert u (insert v T)
    have huT : u ∉ T := fun h ↦ (mem_sdiff.mp (hT h)).2 (mem_insert_self u {v})
    have hvT : v ∉ T := fun h ↦
      (mem_sdiff.mp (hT h)).2 (mem_insert_of_mem (mem_singleton_self v))
    have hEcard : #E = r := by
      rw [card_insert_of_notMem (fun h ↦ (mem_insert.mp h).elim huv huT),
        card_insert_of_notMem hvT, hTcard]
      omega
    exact ⟨E, mem_edges_complete.mpr hEcard,
      insert_subset_iff.mpr ⟨mem_insert_self u _,
        singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self v T))⟩⟩
  · obtain ⟨E₀, _, hE₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := r)
      (by rw [card_univ, Fintype.card_fin]; exact hrM)
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [hE₀]; omega : 0 < #E₀)
    have he₀ : E₀.erase v₀ ∈ H.shadow :=
      TauCeti.UniformHypergraph.erase_mem_shadow (mem_edges_complete.mpr hE₀) hv₀
    have hco : ∀ e ∈ H.shadow,
        #(H.coNeighborhood e) = (l - 1) + (r - 2) * ((l + 1).choose 2 - 1) := fun e he ↦ by
      have he_card : #e = r - 1 := card_eq_of_mem_iterShadow (iterShadow_one H ▸ he)
      have hsub : univ \ e = H.coNeighborhood e := by
        ext w
        rw [mem_sdiff, mem_coNeighborhood_iff, mem_edges_complete]
        refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hcard ↦ ⟨mem_univ w, fun hw ↦ ?_⟩⟩
        · rw [card_insert_of_notMem hw, he_card]
          omega
        · rw [insert_eq_of_mem hw, he_card] at hcard
          omega
      rw [← hsub, card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, he_card]
      dsimp [M]
      zify [show 1 ≤ r by omega, show 2 ≤ r by omega, show 1 ≤ l by omega, hc,
        show 1 ≤ (l + 1) + (r - 2) * (l + 1).choose 2 by omega,
        show r - 1 ≤ (l + 1) + (r - 2) * (l + 1).choose 2 - 1 by omega]
      ring
    rw [minPosCodegree_eq_iff ⟨E₀.erase v₀, he₀⟩]
    exact ⟨fun e he ↦ (hco e he).ge, ⟨E₀.erase v₀, he₀, (hco _ he₀).le⟩⟩
  · refine not_embeds_cliqueExpansion_of_subset (by omega) (by omega)
      (U := univ) (fun E _ ↦ subset_univ E) ?_
    rw [card_univ, Fintype.card_fin]
    dsimp [M]
    omega

end CliqueExpansions

section ExpansionErratumAndRepair

/-- Core clique order `M(r) = r + (r - 2) * (r + 1).choose 2` in the counterexample hypergraph
`expansionCounterexample r`. -/
def expansionCoreCard (r : ℕ) : ℕ :=
  r + (r - 2) * (r + 1).choose 2

/-- Definitional unfolding of `expansionCoreCard r`. -/
lemma expansionCoreCard_def (r : ℕ) :
    expansionCoreCard r = r + (r - 2) * (r + 1).choose 2 := rfl

/-- Vertex count `n(r) = ((2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) - 1) / 2` of the
counterexample hypergraph `expansionCounterexample r`. -/
def expansionOrder (r : ℕ) : ℕ :=
  ((2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) - 1) / 2

/-- Definitional unfolding of `expansionOrder r`. -/
lemma expansionOrder_def (r : ℕ) :
    expansionOrder r = ((2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) - 1) / 2 := rfl

/-- Counterexample hypergraph `K_{M(r)}^{(r)} ⊔ \overline{K_{n(r) - M(r)}}` on
`Fin (expansionOrder r)`: all `r`-subsets of the first `expansionCoreCard r` vertices. -/
def expansionCounterexample (r : ℕ) : UniformHypergraph r (Fin (expansionOrder r)) where
  edges := univ.filter (fun E ↦ #E = r ∧ ∀ v ∈ E, v.1 < expansionCoreCard r)
  edge_card _ hE := (mem_filter.mp hE).2.1

/-- Membership characterization for hyperedges of `expansionCounterexample r`. -/
@[simp, grind =]
lemma mem_edges_expansionCounterexample_iff {r : ℕ}
    {E : Finset (Fin (expansionOrder r))} :
    E ∈ (expansionCounterexample r).edges ↔ #E = r ∧ ∀ v ∈ E, v.1 < expansionCoreCard r := by
  simp [expansionCounterexample]

private lemma expansionCoreCard_lt_expansionOrder {r : ℕ} (hr : 3 ≤ r) :
    expansionCoreCard r + 1 ≤ expansionOrder r := by
  dsimp [expansionCoreCard, expansionOrder]
  obtain ⟨c, hc_eq⟩ : ∃ c, (r + 1).choose 2 = c := ⟨_, rfl⟩
  have hc : 1 ≤ c := hc_eq ▸ Nat.choose_pos (by omega)
  have h1 : 1 ≤ (r - 2) * c := Nat.mul_le_mul (by omega : 1 ≤ r - 2) hc
  have h2 : 5 ≤ (2 * r - 1) * ((r - 2) * c) := Nat.mul_le_mul (by omega : 5 ≤ 2 * r - 1) h1
  have hpos : 1 ≤ (2 * r + 1) * (1 + (r - 2) * c) :=
    Nat.mul_le_mul (by omega : 1 ≤ 2 * r + 1) (by omega : 1 ≤ 1 + (r - 2) * c)
  have hdiff : (r + (r - 2) * c + 1) * 2 ≤ (2 * r + 1) * (1 + (r - 2) * c) - 1 := by
    zify [show 1 ≤ 2 * r by omega, show 2 ≤ r by omega, hpos] at h2 ⊢
    nlinarith
  rw [hc_eq]
  exact (Nat.le_div_iff_mul_le (by decide)).mpr hdiff

private lemma minPosCodegree_expansionCounterexample {r : ℕ} (hr : 3 ≤ r) :
    minPosCodegree (expansionCounterexample r) = 1 + (r - 2) * (r + 1).choose 2 := by
  set n := expansionOrder r
  set M := expansionCoreCard r
  set H := expansionCounterexample r
  obtain ⟨c, hc_eq⟩ : ∃ c, (r + 1).choose 2 = c := ⟨_, rfl⟩
  have hc : 1 ≤ c := hc_eq ▸ Nat.choose_pos (by omega)
  have hmul : 1 ≤ (r - 2) * c := Nat.mul_le_mul (by omega : 1 ≤ r - 2) hc
  have hMn : M ≤ n := by have := expansionCoreCard_lt_expansionOrder hr; omega
  have hrM : r ≤ M := by dsimp [M, expansionCoreCard]; rw [hc_eq]; omega
  let U : Finset (Fin n) := univ.filter (fun v : Fin n ↦ v.1 < M)
  have hU_card : #U = M := by
    refine Eq.trans ?_ (card_range M)
    refine card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ mem_range.mpr (mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
  obtain ⟨E₀, hE₀U, hE₀card⟩ := exists_subset_card_eq (s := U) (n := r) (by omega)
  have hE₀ : E₀ ∈ H.edges := mem_edges_expansionCounterexample_iff.mpr
    ⟨hE₀card, fun v hv ↦ (mem_filter.mp (hE₀U hv)).2⟩
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [hE₀card]; omega : 0 < #E₀)
  have he₀ : E₀.erase v₀ ∈ H.shadow :=
    TauCeti.UniformHypergraph.erase_mem_shadow hE₀ hv₀
  have hco : ∀ e ∈ H.shadow, #(H.coNeighborhood e) = 1 + (r - 2) * c := fun e he ↦ by
    rcases mem_shadow_iff_exists_erase.mp he with ⟨E, hE, u, huE, rfl⟩
    rcases mem_edges_expansionCounterexample_iff.mp hE with ⟨hEcard, hEU⟩
    have her_sub : E.erase u ⊆ U := fun z hz ↦
      mem_filter.mpr ⟨mem_univ z, hEU z (mem_erase.mp hz).2⟩
    have her_card : #(E.erase u) = r - 1 := by rw [card_erase_of_mem huE, hEcard]
    have hco_eq : H.coNeighborhood (E.erase u) = U \ (E.erase u) := by
      ext w
      rw [mem_coNeighborhood_iff, mem_edges_expansionCounterexample_iff, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨hcard_ins, hsub_ins⟩
        have hw_not : w ∉ E.erase u := fun hw ↦ by
          rw [insert_eq_of_mem hw, her_card] at hcard_ins
          omega
        exact ⟨⟨mem_univ w, hsub_ins w (mem_insert_self w _)⟩, hw_not⟩
      · rintro ⟨⟨_, hwU⟩, hw_not⟩
        refine ⟨by rw [card_insert_of_notMem hw_not, her_card]; omega, fun z hz ↦ ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact hwU
        · exact hEU z (mem_erase.mp hz).2
    rw [hco_eq, card_sdiff_of_subset her_sub, hU_card, her_card]
    dsimp [M, expansionCoreCard]
    rw [hc_eq]
    omega
  rw [hc_eq, minPosCodegree_eq_iff ⟨E₀.erase v₀, he₀⟩]
  exact ⟨fun e he ↦ (hco e he).ge, ⟨E₀.erase v₀, he₀, (hco _ he₀).le⟩⟩

/-- Universal counterexample for `r ≥ 3` showing that `H = expansionCounterexample r` on
`n = expansionOrder r` vertices satisfies `(2 * r + 1) * (r - 2) * r.choose 2 ≤ 2 * n` and
`(2 * r + 1) * (r - 2) * (r + 1).choose 2 ≤ 2 * n`, is `H_{r+1}^r`-free, satisfies
`2 * n < (2 * r + 1) * minPosCodegree H`, and is not `r`-partite. -/
theorem disproof_printed_thm_3_2 {r : ℕ} (hr : 3 ≤ r) :
    let n := expansionOrder r
    let H := expansionCounterexample r
    (2 * r + 1) * (r - 2) * r.choose 2 ≤ 2 * n ∧
      (2 * r + 1) * (r - 2) * (r + 1).choose 2 ≤ 2 * n ∧
      ¬ (cliqueExpansion r r).Embeds H ∧
      2 * n < (2 * r + 1) * minPosCodegree H ∧
      ¬ H.IsRPartite := by
  intro n H
  set M := expansionCoreCard r
  obtain ⟨c, hc_eq⟩ : ∃ c, (r + 1).choose 2 = c := ⟨_, rfl⟩
  have hc : 1 ≤ c := hc_eq ▸ Nat.choose_pos (by omega)
  have hmul : 1 ≤ (r - 2) * c := Nat.mul_le_mul (by omega : 1 ≤ r - 2) hc
  have hMn : M ≤ n := by have := expansionCoreCard_lt_expansionOrder hr; omega
  let U : Finset (Fin n) := univ.filter (fun v : Fin n ↦ v.1 < M)
  have hU_card : #U = M := by
    refine Eq.trans ?_ (card_range M)
    refine card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ mem_range.mpr (mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
  have hfree : ¬ (cliqueExpansion r r).Embeds H := by
    refine not_embeds_cliqueExpansion_of_subset (by omega) (by omega) (U := U)
      (fun E hE v hv ↦ mem_filter.mpr ⟨mem_univ v,
        (mem_edges_expansionCounterexample_iff.mp hE).2 v hv⟩) ?_
    rw [hU_card]
    dsimp [M, expansionCoreCard]
    omega
  have hcodeg : minPosCodegree H = 1 + (r - 2) * c :=
    hc_eq ▸ minPosCodegree_expansionCounterexample hr
  have hnot_part : ¬ H.IsRPartite := by
    rw [isRPartite_iff_exists_injOn]
    rintro ⟨col, hcol⟩
    have hlt : Fintype.card (Fin r) < Fintype.card U := by
      rw [Fintype.card_fin, Fintype.card_coe, hU_card]
      dsimp [M, expansionCoreCard]
      rw [hc_eq]
      omega
    obtain ⟨⟨u, huU⟩, ⟨v, hvU⟩, huv, hcu⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun x : U ↦ col x.1) hlt
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    have hrM : r ≤ M := by dsimp [M, expansionCoreCard]; rw [hc_eq]; omega
    have huvU : ({u, v} : Finset (Fin n)) ⊆ U :=
      insert_subset_iff.mpr ⟨huU, singleton_subset_iff.mpr hvU⟩
    obtain ⟨T, hTU, hTcard⟩ := exists_subset_card_eq (s := U \ {u, v}) (n := r - 2)
      (by rw [card_sdiff_of_subset huvU, hU_card, card_pair huv']; omega)
    let S : Finset (Fin n) := insert u (insert v T)
    have hSuv : ({u, v} : Finset (Fin n)) ⊆ S :=
      insert_subset_iff.mpr ⟨mem_insert_self u _,
        singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self v T))⟩
    have hSU : S ⊆ U := insert_subset_iff.mpr
      ⟨huU, insert_subset_iff.mpr ⟨hvU, hTU.trans sdiff_subset⟩⟩
    have huT : u ∉ T := fun h ↦ (mem_sdiff.mp (hTU h)).2 (mem_insert_self u {v})
    have hvT : v ∉ T := fun h ↦
      (mem_sdiff.mp (hTU h)).2 (mem_insert_of_mem (mem_singleton_self v))
    have hScard : #S = r := by
      rw [card_insert_of_notMem (fun h ↦ (mem_insert.mp h).elim huv' huT),
        card_insert_of_notMem hvT, hTcard]
      omega
    have hS : S ∈ H.edges := mem_edges_expansionCounterexample_iff.mpr
      ⟨hScard, fun z hz ↦ (mem_filter.mp (hSU hz)).2⟩
    exact huv' (hcol S hS (hSuv (mem_insert_self u {v}))
      (hSuv (mem_insert_of_mem (mem_singleton_self v))) hcu)
  have h2n_lo : (2 * r + 1) * (r - 2) * c ≤ 2 * n := by
    dsimp [n, expansionOrder]
    rw [hc_eq]
    have hlt_div := Nat.lt_mul_div_succ ((2 * r + 1) * (1 + (r - 2) * c) - 1) (by decide : 0 < 2)
    have hmul' : (2 * r + 1) * (r - 2) * c + (2 * r + 1) =
        (2 * r + 1) * (1 + (r - 2) * c) := by ring
    omega
  have h2n_hi : 2 * n < (2 * r + 1) * (1 + (r - 2) * c) := by
    dsimp [n, expansionOrder]
    rw [hc_eq]
    have hpos : 1 ≤ (2 * r + 1) * (1 + (r - 2) * c) :=
      Nat.mul_le_mul (by omega : 1 ≤ 2 * r + 1) (by omega : 1 ≤ 1 + (r - 2) * c)
    have hle_div := Nat.mul_div_le ((2 * r + 1) * (1 + (r - 2) * c) - 1) 2
    omega
  rw [hc_eq]
  refine ⟨?_, h2n_lo, hfree, hcodeg ▸ h2n_hi, hnot_part⟩
  have hc_le : r.choose 2 ≤ c := hc_eq ▸ Nat.choose_le_choose 2 (Nat.le_succ r)
  exact le_trans (Nat.mul_le_mul_left ((2 * r + 1) * (r - 2)) hc_le) h2n_lo

/-- Concrete `r = 3` witness (`n = 24`, `M = 9`, `δ_2^+(H) = 7 > 48/7`) refuting the printed
vertex-count threshold for `H_{r+1}^r`. -/
theorem disproof_printed_thm_3_2_r3 :
    let H := expansionCounterexample 3
    expansionOrder 3 = 24 ∧
      expansionCoreCard 3 = 9 ∧
      ¬ (cliqueExpansion 3 3).Embeds H ∧
      minPosCodegree H = 7 ∧
      ¬ H.IsRPartite := by
  intro H
  have hn : expansionOrder 3 = 24 := by rw [expansionOrder_def, Nat.choose_two_right]
  have hM : expansionCoreCard 3 = 9 := by rw [expansionCoreCard_def, Nat.choose_two_right]
  have hcodeg : minPosCodegree H = 7 := by
    dsimp [H]
    rw [minPosCodegree_expansionCounterexample (by decide), Nat.choose_two_right]
  obtain ⟨_, _, hfree, _, hnot_part⟩ := disproof_printed_thm_3_2 (r := 3) (by decide)
  exact ⟨hn, hM, hfree, hcodeg, hnot_part⟩

/-- Sharp vertex-threshold form (natural-number version): for every `r ≥ 3` and every finite vertex
type `V` with `(2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) ≤ 2 * Fintype.card V`, every
`H_{r+1}^r`-free `r`-uniform hypergraph `H` on `V` with
`2 * Fintype.card V < (2 * r + 1) * minPosCodegree H` is `r`-partite. -/
theorem repaired_thm_3_2 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    (hn : (2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) ≤ 2 * Fintype.card V)
    (H : UniformHypergraph r V)
    (hfree : ¬ (cliqueExpansion r r).Embeds H)
    (hcodeg : 2 * Fintype.card V < (2 * r + 1) * minPosCodegree H) :
    H.IsRPartite := by
  have hthresh_lt : 1 + (r - 2) * (r + 1).choose 2 < minPosCodegree H := by nlinarith
  have hTri_free : ¬ (genTriangle r).Embeds H := by
    intro hTri
    have hcl : ¬ H.shadowGraph.CliqueFree (r + 1) :=
      not_cliqueFree_shadowGraph_genTriangle_of_embeds (by omega) hTri
    exact hfree (embeds_cliqueExpansion_self_of_shadowClique (by omega) H hcl hthresh_lt)
  have hc_ge : r + 1 ≤ (r + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (r + 1) * 2 ≤ (r + 1) * r := Nat.mul_le_mul_left (r + 1) (by omega)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
  have hstep : r - 1 ≤ 1 + (r - 2) * (r + 1).choose 2 := by
    have hmul : (r - 2) * (r + 1) ≤ (r - 2) * (r + 1).choose 2 :=
      Nat.mul_le_mul_left (r - 2) hc_ge
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega] at hmul ⊢
    nlinarith
  have hn_main : (r - 1) * (2 * r + 1) ≤ 2 * Fintype.card V := by
    have hmul := Nat.mul_le_mul_left (2 * r + 1) hstep
    rw [Nat.mul_comm] at hmul
    exact hmul.trans hn
  exact isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt hr hn_main H hTri_free hcodeg

/-- Sharp vertex-threshold form (real-division version): for every `r ≥ 3` and finite vertex type
`V` with `(2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) / 2 ≤ Fintype.card V`, every
`H_{r+1}^r`-free `r`-uniform hypergraph `H` on `V` with
`(2 : ℝ) * (Fintype.card V : ℝ) / (2 * r + 1 : ℝ) < (minPosCodegree H : ℝ)` is `r`-partite. -/
theorem repaired_thm_3_2_real {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    (hn : (2 * r + 1 : ℝ) * (1 + ((r - 2 : ℕ) : ℝ) * ((r + 1).choose 2 : ℝ)) / 2 ≤
      (Fintype.card V : ℝ))
    (H : UniformHypergraph r V)
    (hfree : ¬ (cliqueExpansion r r).Embeds H)
    (hcodeg : (2 : ℝ) * (Fintype.card V : ℝ) / (2 * r + 1 : ℝ) < (minPosCodegree H : ℝ)) :
    H.IsRPartite := by
  have hpos : (0 : ℝ) < (2 * r + 1 : ℝ) := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hn
  rw [div_lt_iff₀ hpos] at hcodeg
  have hn_nat : (2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) ≤ 2 * Fintype.card V := by
    refine Nat.cast_le (α := ℝ).mp ?_
    push_cast
    linarith only [hn]
  have hcodeg_nat : 2 * Fintype.card V < (2 * r + 1) * minPosCodegree H := by
    refine Nat.cast_lt (α := ℝ).mp ?_
    push_cast
    linarith only [hcodeg]
  exact repaired_thm_3_2 hr hn_nat H hfree hcodeg_nat

/-- Intended-domain joint non-vacuity check for `repaired_thm_3_2`: for every `r ≥ 3` and
`m ≥ (2 * r + 1) * (r + 1).choose 2`, the balanced complete `r`-partite `r`-graph
`completeRPartite r (r * m)` simultaneously satisfies all hypotheses and the conclusion of
`repaired_thm_3_2`. -/
theorem repaired_thm_3_2_joint_nonvacuity {r m : ℕ} (hr : 3 ≤ r)
    (hm : (2 * r + 1) * (r + 1).choose 2 ≤ m) :
    let H := completeRPartite r (r * m)
    (2 * r + 1) * (1 + (r - 2) * (r + 1).choose 2) ≤ 2 * Fintype.card (Fin (r * m)) ∧
      ¬ (cliqueExpansion r r).Embeds H ∧
      2 * Fintype.card (Fin (r * m)) < (2 * r + 1) * minPosCodegree H ∧
      H.IsRPartite := by
  intro H
  have hc : 1 ≤ (r + 1).choose 2 := Nat.choose_pos (by omega)
  have hm_pos : 0 < m := by
    have hmul : 7 * 1 ≤ (2 * r + 1) * (r + 1).choose 2 := Nat.mul_le_mul (by omega) hc
    omega
  have hrn : r ≤ r * m := Nat.le_mul_of_pos_right r hm_pos
  have hpart : H.IsRPartite := isRPartite_completeRPartite (by omega) (r * m)
  have hfree : ¬ (cliqueExpansion r r).Embeds H := by
    intro hemb
    have hcl : ¬ H.shadowGraph.CliqueFree (r + 1) :=
      not_cliqueFree_shadowGraph_of_embeds_cliqueExpansion (by omega) hemb
    rcases (not_cliqueFree_shadowGraph_iff H (by omega) (r + 1)).mp hcl with
      ⟨K, hKcard, hKpair⟩
    have hpart' := hpart
    rw [isRPartite_iff_exists_injOn] at hpart'
    rcases hpart' with ⟨col, hcol⟩
    have hlt : Fintype.card (Fin r) < Fintype.card K := by
      rw [Fintype.card_fin, Fintype.card_coe, hKcard]
      omega
    obtain ⟨⟨a, haK⟩, ⟨b, hbK⟩, hab, hcab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun x : K ↦ col x.1) hlt
    have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
    obtain ⟨E', hE', habE'⟩ := hKpair a haK b hbK hab'
    exact hab' (hcol E' hE' (habE' (mem_insert_self a {b}))
      (habE' (mem_insert_of_mem (mem_singleton_self b))) hcab)
  have hmin : minPosCodegree H = m := by
    rw [minPosCodegree_completeRPartite (by omega) hrn, Nat.mul_div_cancel_left m (by omega)]
  refine ⟨?_, hfree, ?_, hpart⟩
  · rw [Fintype.card_fin]
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega, hc]
    nlinarith
  · rw [Fintype.card_fin, hmin]
    nlinarith

end ExpansionErratumAndRepair

end Papers.arxiv_2411_07090
