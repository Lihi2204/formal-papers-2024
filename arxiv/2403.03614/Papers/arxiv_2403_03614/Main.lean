module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oothan Nweit, Daqing Yang, "On the mod $k$
   chromatic index of graphs", arXiv:2403.03614v3 (arXiv:2403.03614),
   https://arxiv.org/abs/2403.03614, DOI: https://doi.org/10.46298/dmtcs.13187. Original paper
   copyright (c) 2024 Oothan Nweit, Daqing Yang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.EdgeColoring.ModColoring
public import PaperLib.Combinatorics.SimpleGraph.GraphFactor.ModuloFactor

import PaperLib.Combinatorics.SimpleGraph.OrientationDensity
import Papers.arxiv_2403_03614.KeyLemma
import Papers.arxiv_2403_03614.PartialColoring
import Papers.arxiv_2403_03614.SplitColoring

/-!
# Main Bounds on the Mod `k` Chromatic Index (`arXiv:2403.03614v3`)

Formalizes the main theorem, Botler–Colucci–Kohayakawa's bound, the exact `171k - 87`
split-ordering bound from Section 2's `\remark`, the `[Finite V]` interface to Conjecture
`\label{conj}`, and intended-domain non-vacuity benchmarks for Nweit–Yang (`arXiv:2403.03614v3`),
*"On the mod $k$ chromatic index of graphs"*:

1. **Maximal `1 mod k` subgraph decomposition (`exists_decomp_orientation`)**:
   - Picks a spanning subgraph `H ≤ G` of maximum edge count whose active vertex degrees satisfy
     `d_H(v) ≡ 1 [MOD k]`.
   - Proves that `I = V(H)ᶜ` is independent in `G' = G \ H`, every `u ∈ V(H)` has at most `k - 1`
     `G'`-neighbors in `I`, and `G'[V(H)]` contains no nonempty `k`-divisible subgraph.
   - Applies `SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph` (combining
     Mader's density theorem proved under standard Lean axioms with Thomassen's allowlisted
     modulo-`2k` factor `megatheorem`) together with Hakimi's theorem
     (`SimpleGraph.exists_isOrientationOf_outDegree_le_of_forall_edgeFinset_lt`) to orient
     `G'[V(H)]` with outdegree at most `24 * k - 12`, and directs `V(H)`-to-`I` edges into `I` to
     obtain an orientation `D'` of `G'` with outdegree at most `25 * k - 13`.
2. **Main chromatic index bounds**:
   - `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le`:
     `χ'_k(G) ≤ 177 * k - 93` for every finite graph `G` and `k ≥ 2` (depends on Thomassen's
     allowlisted `megatheorem` alongside standard Lean axioms).
   - `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_bck`:
     `χ'_k(G) ≤ 198 * k - 101`.
   - `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_split_orientation` (Section 2 `\remark`):
     applying `Papers.arxiv_2403_03614.isModEdgeColorable_of_split_orientation` to `(D', I)`
     with `d₀ = 24 * k - 12` yields `7 * (24 * k - 12) + 3 * k - 4 = 171 * k - 88` colors on
     `G \ H` and the exact bound `χ'_k(G) ≤ 171 * k - 87`.
3. **Conjecture bridge and non-vacuity benchmarks**:
   - `Papers.arxiv_2403_03614.exists_constant_modEdgeChromaticIndex_le_of_bckConjecture`.
   - `Papers.arxiv_2403_03614.keyLemma_top_fin_three_witness` (proved strictly under standard
     Lean axioms with zero `megatheorem` dependency).
   - `Papers.arxiv_2403_03614.top_fin_three_modEdgeChromaticIndex_bounds`,
     `Papers.arxiv_2403_03614.starGraph_modEdgeChromaticIndex_bounds`.

## Main declarations

- `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le`
- `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_bck`
- `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_split_orientation`
- `Papers.arxiv_2403_03614.exists_constant_modEdgeChromaticIndex_le_of_bckConjecture`
- `Papers.arxiv_2403_03614.keyLemma_top_fin_three_witness`
- `Papers.arxiv_2403_03614.top_fin_three_modEdgeChromaticIndex_bounds`
- `Papers.arxiv_2403_03614.starGraph_modEdgeChromaticIndex_bounds`

## Source correspondence

- `mkkk-11-07-dmtcs-episciences.tex` (`arXiv:2403.03614v3`):
  - Theorem `\label{BCK}` (`lines 134–136`): `modEdgeChromaticIndex_le_bck`.
  - Conjecture `\label{conj}` (`lines 139–141`):
    `exists_constant_modEdgeChromaticIndex_le_of_bckConjecture`.
  - Theorem `\label{Main-thm}` (`lines 149–151`, `385–408`): `modEdgeChromaticIndex_le`.
  - Section 2 Lemma `\label{HM-LL}` and Lemma `\label{Key}` benchmark (`lines 232–369`):
    `keyLemma_top_fin_three_witness`.
  - Section 2 `\remark` (`lines 413–418`):
    `modEdgeChromaticIndex_le_split_orientation` (`171k - 87`).

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

export PaperLib.SimpleGraph (HasNonemptyKDivisibleSubgraph)

end SimpleGraph

namespace Papers.arxiv_2403_03614

open Finset SimpleGraph PaperLib.SimpleGraph

universe u

section Decomposition

private lemma edgeSet_ncard_lt_of_le_of_adj {V : Type*} [Finite V]
    {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {u v : V} (hadj₂ : H₂.Adj u v)
    (hnot₁ : ¬ H₁.Adj u v) :
    H₁.edgeSet.ncard < H₂.edgeSet.ncard := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨edgeSet_mono hle, fun heq ↦ ?_⟩)
    (Set.toFinite _)
  have hm₂ : s(u, v) ∈ H₂.edgeSet := (H₂.mem_edgeSet).mpr hadj₂
  rw [← heq, H₁.mem_edgeSet] at hm₂
  exact hnot₁ hm₂

private lemma exists_maximal_modEq_one_subgraph {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v : V, (H.neighborSet v).Nonempty →
        (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≡ 1 [MOD k]) ∧
      ∀ H' : SimpleGraph V, H' ≤ G →
        (∀ v : V, (H'.neighborSet v).Nonempty →
          (H'.neighborSet v).Finite ∧ (H'.neighborSet v).ncard ≡ 1 [MOD k]) →
        H'.edgeSet.ncard ≤ H.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Valid : Finset (Sym2 V) → Prop := fun E ↦
    ∀ v : V, ((fromEdgeSet (E : Set (Sym2 V))).neighborSet v).Nonempty →
      ((fromEdgeSet (E : Set (Sym2 V))).neighborSet v).ncard ≡ 1 [MOD k]
  let cands : Finset (Finset (Sym2 V)) := G.edgeFinset.powerset.filter Valid
  have hempty : ∅ ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, fun v ⟨w, hw⟩ ↦ ?_⟩
    rw [Finset.coe_empty, fromEdgeSet_empty] at hw
    simp at hw
  obtain ⟨E₀, hE₀mem, hE₀max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, hempty⟩
  obtain ⟨hE₀pow, hE₀valid⟩ := Finset.mem_filter.mp hE₀mem
  have hE₀sub : E₀ ⊆ G.edgeFinset := Finset.mem_powerset.mp hE₀pow
  let H : SimpleGraph V := fromEdgeSet (E₀ : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro x y hxy
    simp only [H, fromEdgeSet_adj, Finset.mem_coe] at hxy
    exact (G.mem_edgeSet).mp (G.mem_edgeFinset.mp (hE₀sub hxy.1))
  have hHedge : H.edgeSet = (E₀ : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_edgeSet, H, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun ⟨hm, _⟩ ↦ hm, fun hm ↦ ⟨hm, ((G.mem_edgeSet).mp (G.mem_edgeFinset.mp
        (hE₀sub hm))).ne⟩⟩
  refine ⟨H, hHG, fun v hv ↦ ⟨Set.toFinite _, hE₀valid v hv⟩, fun H' hH'G hH'mod ↦ ?_⟩
  have hsub' : H'.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    G.mem_edgeFinset.mpr (edgeSet_mono hH'G (H'.mem_edgeFinset.mp he))
  have hfrom' : fromEdgeSet (H'.edgeFinset : Set (Sym2 V)) = H' := by
    rw [coe_edgeFinset, fromEdgeSet_edgeSet]
  have hmem' : H'.edgeFinset ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', fun v hv ↦ ?_⟩
    rw [hfrom'] at hv ⊢
    exact (hH'mod v hv).2
  have hcard_le := hE₀max H'.edgeFinset hmem'
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at hcard_le
  rwa [hHedge, Set.ncard_coe_finset]

private lemma exists_decomp_orientation {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (H : SimpleGraph V) (I : Set V) (D' : Digraph V),
      H ≤ G ∧
      (∀ v : V, (H.neighborSet v).Nonempty →
        (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≡ 1 [MOD k]) ∧
      D'.IsOrientationOf (G \ H) ∧
      (∀ v ∈ I, ∀ w : V, ¬ D'.Adj v w) ∧
      (∀ u : V, u ∉ I → ({w : V | w ∉ I ∧ D'.Adj u w} : Set V).ncard ≤ 24 * k - 12) ∧
      (∀ u : V, u ∉ I → ({w : V | w ∈ I ∧ D'.Adj u w} : Set V).ncard ≤ k - 1) ∧
      (∀ v : V, D'.outDegree v ≤ 25 * k - 13) := by
  classical
  obtain ⟨H, hHG, hHmod, hHmax⟩ := exists_maximal_modEq_one_subgraph G k
  let VH : Set V := {v : V | (H.neighborSet v).Nonempty}
  let I : Set V := VHᶜ
  let G' : SimpleGraph V := G \ H
  have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G'.Adj u v := by
    intro u hu v hv huv
    have huvG : G.Adj u v := huv.1
    have huvH : ¬ H.Adj u v := huv.2
    let H' : SimpleGraph V := H ⊔ fromEdgeSet ({s(u, v)} : Set (Sym2 V))
    have hH'G : H' ≤ G := by
      intro x y hxy
      rcases hxy with hxyH | hxyE
      · exact hHG hxyH
      · rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hxyE
        rcases Sym2.eq_iff.mp hxyE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huvG
        · exact huvG.symm
    have hH'mod : ∀ z : V, (H'.neighborSet z).Nonempty →
        (H'.neighborSet z).Finite ∧ (H'.neighborSet z).ncard ≡ 1 [MOD k] := by
      intro z hz
      refine ⟨Set.toFinite _, ?_⟩
      by_cases hzu : z = u
      · subst hzu
        have hns_empty : H.neighborSet z = ∅ := Set.not_nonempty_iff_eq_empty.mp hu
        have hns_eq : H'.neighborSet z = {v} := by
          ext w
          simp only [mem_neighborSet, H', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
          constructor
          · rintro (hwH | ⟨heq, _⟩)
            · have : w ∈ H.neighborSet z := hwH
              rw [hns_empty] at this
              simp at this
            · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
              · rfl
              · exact (huvG.ne h1).elim
          · rintro rfl
            exact Or.inr ⟨rfl, huvG.ne⟩
        rw [hns_eq, Set.ncard_singleton]
      · by_cases hzv : z = v
        · subst hzv
          have hns_empty : H.neighborSet z = ∅ := Set.not_nonempty_iff_eq_empty.mp hv
          have hns_eq : H'.neighborSet z = {u} := by
            ext w
            simp only [mem_neighborSet, H', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
            constructor
            · rintro (hwH | ⟨heq, _⟩)
              · have : w ∈ H.neighborSet z := hwH
                rw [hns_empty] at this
                simp at this
              · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact (huvG.ne h1.symm).elim
                · rfl
            · rintro rfl
              exact Or.inr ⟨Sym2.eq_swap, huvG.ne.symm⟩
          rw [hns_eq, Set.ncard_singleton]
        · have hns_eq : H'.neighborSet z = H.neighborSet z := by
            ext w
            simp only [mem_neighborSet, H', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
            refine ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ ?_, fun h ↦ Or.inl h⟩
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hzu h1).elim
            · exact (hzv h1).elim
          rw [hns_eq] at hz ⊢
          exact (hHmod z hz).2
    have hlt : H.edgeSet.ncard < H'.edgeSet.ncard :=
      edgeSet_ncard_lt_of_le_of_adj le_sup_left
        (Or.inr ((fromEdgeSet_adj ({s(u, v)} : Set (Sym2 V))).mpr
          ⟨Set.mem_singleton _, huvG.ne⟩)) huvH
    have hle := hHmax H' hH'G hH'mod
    omega
  have hI_out_G' : ∀ u ∈ VH, ({w : V | w ∈ I ∧ G'.Adj u w} : Set V).ncard ≤ k - 1 := by
    intro u hu
    by_contra! hgt
    let S : Finset V := Finset.univ.filter fun w : V ↦ w ∈ I ∧ G'.Adj u w
    have hS_ncard : S.card = ({w : V | w ∈ I ∧ G'.Adj u w} : Set V).ncard := by
      rw [← Set.ncard_coe_finset]; simp [S]
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
    let H' : SimpleGraph V :=
      H ⊔ fromEdgeSet ((T.image fun w ↦ s(u, w) : Finset (Sym2 V)) : Set (Sym2 V))
    have hu_not_T : u ∉ T := fun huT ↦ by
      have huI := (Finset.mem_filter.mp (hTS huT)).2.1
      exact huI hu
    have hH'_adj : ∀ x y : V, H'.Adj x y ↔ H.Adj x y ∨ (x = u ∧ y ∈ T) ∨ (y = u ∧ x ∈ T) := by
      intro x y
      simp only [H', sup_adj, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro (h | ⟨⟨w, hwT, hweq⟩, _⟩)
        · exact Or.inl h
        · rcases Sym2.eq_iff.mp hweq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, hwT⟩)
          · exact Or.inr (Or.inr ⟨rfl, hwT⟩)
      · rintro (h | ⟨rfl, hyT⟩ | ⟨rfl, hxT⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨y, hyT, rfl⟩, fun h ↦ hu_not_T (h ▸ hyT)⟩
        · exact Or.inr ⟨⟨x, hxT, Sym2.eq_swap⟩, fun h ↦ hu_not_T (h ▸ hxT)⟩
    have hH'G : H' ≤ G := by
      intro x y hxy
      rcases (hH'_adj x y).mp hxy with h | ⟨rfl, hyT⟩ | ⟨rfl, hxT⟩
      · exact hHG h
      · exact (Finset.mem_filter.mp (hTS hyT)).2.2.1
      · exact (Finset.mem_filter.mp (hTS hxT)).2.2.1.symm
    have hH'mod : ∀ z : V, (H'.neighborSet z).Nonempty →
        (H'.neighborSet z).Finite ∧ (H'.neighborSet z).ncard ≡ 1 [MOD k] := by
      intro z hz
      refine ⟨Set.toFinite _, ?_⟩
      by_cases hzT : z ∈ T
      · have hzI : z ∈ I := (Finset.mem_filter.mp (hTS hzT)).2.1
        have hz_empty : H.neighborSet z = ∅ := Set.not_nonempty_iff_eq_empty.mp hzI
        have hns_eq : H'.neighborSet z = {u} := by
          ext w
          rw [mem_neighborSet, hH'_adj, Set.mem_singleton_iff]
          constructor
          · rintro (hwH | ⟨rfl, _⟩ | ⟨rfl, _⟩)
            · have : w ∈ H.neighborSet z := hwH
              rw [hz_empty] at this
              simp at this
            · exact (hu_not_T hzT).elim
            · rfl
          · rintro rfl
            exact Or.inr (Or.inr ⟨rfl, hzT⟩)
        rw [hns_eq, Set.ncard_singleton]
      · by_cases hzu : z = u
        · subst hzu
          have hdisj : Disjoint (H.neighborSet z) (T : Set V) := by
            rw [Set.disjoint_left]
            intro w hwH hwT
            have hwI : w ∈ I := (Finset.mem_filter.mp (hTS (Finset.mem_coe.mp hwT))).2.1
            exact hwI ⟨z, hwH.symm⟩
          have hns_eq : H'.neighborSet z = H.neighborSet z ∪ (T : Set V) := by
            ext w
            rw [mem_neighborSet, hH'_adj, Set.mem_union, mem_neighborSet, Finset.mem_coe]
            constructor
            · rintro (hwH | ⟨_, hwT⟩ | ⟨rfl, hzT'⟩)
              · exact Or.inl hwH
              · exact Or.inr hwT
              · exact (hu_not_T hzT').elim
            · rintro (hwH | hwT)
              · exact Or.inl hwH
              · exact Or.inr (Or.inl ⟨rfl, hwT⟩)
          rw [hns_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            Set.ncard_coe_finset, hTcard]
          have hmod1 := (hHmod z hu).2
          rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
          exact hmod1
        · have hns_eq : H'.neighborSet z = H.neighborSet z := by
            ext w
            rw [mem_neighborSet, hH'_adj, mem_neighborSet]
            refine ⟨fun h ↦ h.elim id fun h' ↦ ?_, fun h ↦ Or.inl h⟩
            rcases h' with ⟨hzu', _⟩ | ⟨_, hzT'⟩
            · exact (hzu hzu').elim
            · exact (hzT hzT').elim
          rw [hns_eq] at hz ⊢
          exact (hHmod z hz).2
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hTne
    have hw₀G' : G'.Adj u w₀ := (Finset.mem_filter.mp (hTS hw₀)).2.2
    have hlt : H.edgeSet.ncard < H'.edgeSet.ncard :=
      edgeSet_ncard_lt_of_le_of_adj le_sup_left
        ((hH'_adj u w₀).mpr (Or.inr (Or.inl ⟨rfl, hw₀⟩))) hw₀G'.2
    have hle := hHmax H' hH'G hH'mod
    omega
  let GVH := G'.induce VH
  have hVH_no_kdiv : ¬ GVH.HasNonemptyKDivisibleSubgraph k := by
    rintro ⟨J, hJG', hJne, hJdiv⟩
    let J' : SimpleGraph V :=
      { Adj := fun x y ↦ ∃ hx : x ∈ VH, ∃ hy : y ∈ VH, J.Adj ⟨x, hx⟩ ⟨y, hy⟩
        symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
        loopless := ⟨fun x ⟨hx, _, hadj⟩ ↦ J.loopless.irrefl ⟨x, hx⟩ hadj⟩ }
    have hJ'G' : J' ≤ G' := fun x y ⟨_, _, hadj⟩ ↦ hJG' hadj
    let H' : SimpleGraph V := H ⊔ J'
    have hH'G : H' ≤ G := fun x y hxy ↦ hxy.elim (fun h ↦ hHG h) (fun h ↦ (hJ'G' h).1)
    have hH'mod : ∀ z : V, (H'.neighborSet z).Nonempty →
        (H'.neighborSet z).Finite ∧ (H'.neighborSet z).ncard ≡ 1 [MOD k] := by
      intro z hz
      refine ⟨Set.toFinite _, ?_⟩
      by_cases hzVH : z ∈ VH
      · have hdisj : Disjoint (H.neighborSet z) (J'.neighborSet z) := by
          rw [Set.disjoint_left]
          intro w hwH hwJ
          exact (hJ'G' hwJ).2 hwH
        have hns_eq : H'.neighborSet z = H.neighborSet z ∪ J'.neighborSet z := by
          ext w; rfl
        have himg : Subtype.val '' J.neighborSet ⟨z, hzVH⟩ = J'.neighborSet z := by
          ext w
          simp only [Set.mem_image, mem_neighborSet, J']
          refine ⟨?_, ?_⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨hzVH, y.2, hy⟩
          · rintro ⟨_, hwVH, hadj⟩
            exact ⟨⟨w, hwVH⟩, hadj, rfl⟩
        rw [hns_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← himg,
          Set.ncard_image_of_injective _ Subtype.val_injective]
        have hdvd := (hJdiv ⟨z, hzVH⟩).2
        have hmod1 := (hHmod z hzVH).2
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.ModEq, Nat.add_mul_mod_self_left]
        exact hmod1
      · have hHempty : H.neighborSet z = ∅ := Set.not_nonempty_iff_eq_empty.mp hzVH
        have hJempty : J'.neighborSet z = ∅ := by
          ext w
          simp only [mem_neighborSet, J', Set.mem_empty_iff_false, iff_false, not_exists]
          intro hz' _ _
          exact hzVH hz'
        have hns_empty : H'.neighborSet z = ∅ := by
          ext w
          simp only [mem_neighborSet, H', sup_adj, Set.mem_empty_iff_false, iff_false]
          rintro (hwH | hwJ)
          · have : w ∈ H.neighborSet z := hwH
            rw [hHempty] at this
            simp at this
          · have : w ∈ J'.neighborSet z := hwJ
            rw [hJempty] at this
            simp at this
        rw [hns_empty] at hz
        simp at hz
    have hex : ∃ a b : VH, J.Adj a b := by
      by_contra! hno
      apply hJne
      ext a b
      exact ⟨fun h ↦ (hno a b h).elim, False.elim⟩
    obtain ⟨a, b, hab⟩ := hex
    have hlt : H.edgeSet.ncard < H'.edgeSet.ncard :=
      edgeSet_ncard_lt_of_le_of_adj le_sup_left
        (Or.inr ⟨a.2, b.2, hab⟩) (hJ'G' ⟨a.2, b.2, hab⟩).2
    have hle := hHmax H' hH'G hH'mod
    omega
  have hden : ∀ S : Finset VH, S.Nonempty →
      #(GVH.induce (S : Set VH)).edgeFinset < (24 * k - 12) * S.card := by
    intro S hS
    have : Nonempty (S : Set VH) := hS.to_subtype
    have hno : ¬ (GVH.induce (S : Set VH)).HasNonemptyKDivisibleSubgraph k := by
      intro hsub
      exact hVH_no_kdiv
        (PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph.of_embedding
          (SimpleGraph.Embedding.induce (S : Set VH)) hsub)
    have hlt := card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph
      (GVH.induce (S : Set VH)) (by omega : 1 ≤ k) hno
    simp only [SetLike.coe_sort_coe, Fintype.card_coe] at hlt
    have hcoef : 2 * (12 * k - 6) = 24 * k - 12 := by omega
    rwa [hcoef] at hlt
  obtain ⟨DS, hDS, hDS_out⟩ :=
    exists_isOrientationOf_outDegree_le_of_forall_edgeFinset_lt GVH hden
  let D' : Digraph V :=
    { Adj := fun x y ↦
        (∃ hx : x ∈ VH, ∃ hy : y ∈ VH, DS.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (x ∈ VH ∧ y ∈ I ∧ G'.Adj x y) }
  have hD' : D'.IsOrientationOf G' := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    constructor
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and, D']
      rintro (⟨hx, _, hxy⟩ | ⟨_, hy, _⟩) (⟨hy', _, hyx⟩ | ⟨hy', hx', _⟩)
      · exact hDS.isOriented.not_adj_symm hxy hyx
      · exact hx' hx
      · exact hy hy'
      · exact hy hy'
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, D']
      constructor
      · rintro ((⟨_, _, hxy⟩ | ⟨_, _, hxy⟩) | (⟨_, _, hyx⟩ | ⟨_, _, hyx⟩))
        · exact hDS.adj_of_adj hxy
        · exact hxy
        · exact (hDS.adj_of_adj hyx).symm
        · exact hyx.symm
      · intro hxy
        by_cases hx : x ∈ VH <;> by_cases hy : y ∈ VH
        · rcases hDS.adj_or_adj_of_adj (show GVH.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) with h | h
          · exact Or.inl (Or.inl ⟨hx, hy, h⟩)
          · exact Or.inr (Or.inl ⟨hy, hx, h⟩)
        · exact Or.inl (Or.inr ⟨hx, hy, hxy⟩)
        · exact Or.inr (Or.inr ⟨hy, hx, hxy.symm⟩)
        · exact (hI_indep x hx y hy hxy).elim
  have hI_sink : ∀ v ∈ I, ∀ w : V, ¬ D'.Adj v w := by
    intro v hv w hvw
    rcases hvw with ⟨hv', _⟩ | ⟨hv', _⟩ <;> exact hv hv'
  have hS_out : ∀ u : V, u ∉ I →
      ({w : V | w ∉ I ∧ D'.Adj u w} : Set V).ncard ≤ 24 * k - 12 := by
    intro u hu
    have huVH : u ∈ VH := Set.not_notMem.mp hu
    have himg : Subtype.val '' DS.outNeighborSet ⟨u, huVH⟩ =
        {w : V | w ∉ I ∧ D'.Adj u w} := by
      ext w
      simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Set.mem_ofPred_eq, D']
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Set.not_notMem.mpr y.2, Or.inl ⟨huVH, y.2, hy⟩⟩
      · rintro ⟨hw_notI, ⟨_, hwVH, hadj⟩ | ⟨_, hwI, _⟩⟩
        · exact ⟨⟨w, hwVH⟩, hadj, rfl⟩
        · exact (hw_notI hwI).elim
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, ← DS.outDegree_eq_ncard]
    exact hDS_out ⟨u, huVH⟩
  have hI_out : ∀ u : V, u ∉ I →
      ({w : V | w ∈ I ∧ D'.Adj u w} : Set V).ncard ≤ k - 1 := by
    intro u hu
    have huVH : u ∈ VH := Set.not_notMem.mp hu
    have hsub : {w : V | w ∈ I ∧ D'.Adj u w} ⊆ {w : V | w ∈ I ∧ G'.Adj u w} := by
      intro w ⟨hwI, hw⟩
      exact ⟨hwI, hD'.adj_of_adj hw⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hI_out_G' u huVH)
  have hD'_out : ∀ v : V, D'.outDegree v ≤ 25 * k - 13 := by
    intro v
    rw [D'.outDegree_eq_ncard]
    by_cases hv : v ∈ I
    · have hempty : D'.outNeighborSet v = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
          hI_sink v hv w (Digraph.mem_outNeighborSet_iff.mp hw)
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le _
    · have hsub : D'.outNeighborSet v ⊆
          {w : V | w ∉ I ∧ D'.Adj v w} ∪ {w : V | w ∈ I ∧ D'.Adj v w} := by
        intro w hw
        have hadj : D'.Adj v w := Digraph.mem_outNeighborSet_iff.mp hw
        by_cases hwI : w ∈ I
        · exact Or.inr ⟨hwI, hadj⟩
        · exact Or.inl ⟨hwI, hadj⟩
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hS_out v hv) (hI_out v hv)))
      omega
  exact ⟨H, I, D', hHG, hHmod, hD', hI_sink, hS_out, hI_out, hD'_out⟩

end Decomposition

section MainTheorems

/-- For every integer `k ≥ 2` and every finite simple graph `G`, the mod `k` chromatic index
satisfies `G.modEdgeChromaticIndex k ≤ 177 * k - 93`. -/
theorem modEdgeChromaticIndex_le {V : Type u} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    G.modEdgeChromaticIndex k ≤ ((177 * k - 93 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨H, _, D', hHG, hHmod, hD', _, _, _, hD'_out⟩ := exists_decomp_orientation G hk
  have hG' : (G \ H).IsModEdgeColorable k (177 * k - 94) := by
    have hcol := isModEdgeColorable_of_isOrientationOf_outDegree_le hD' (by omega : 1 ≤ k)
      (by omega : 1 ≤ 25 * k - 13) hD'_out
    rwa [show 7 * (25 * k - 13) + 2 * k - 3 = 177 * k - 94 by omega] at hcol
  have hG : G.IsModEdgeColorable k (177 * k - 93) := by
    rw [show 177 * k - 93 = (177 * k - 94) + 1 by omega]
    exact isModEdgeColorable_add_one_of_forall_modEq_one hHG hHmod hG'
  exact hG.modEdgeChromaticIndex_le

/-- Botler–Colucci–Kohayakawa linear upper bound: for every integer `k ≥ 2` and every finite
simple graph `G`, `G.modEdgeChromaticIndex k ≤ 198 * k - 101`. -/
theorem modEdgeChromaticIndex_le_bck {V : Type u} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    G.modEdgeChromaticIndex k ≤ ((198 * k - 101 : ℕ) : ℕ∞) :=
  (modEdgeChromaticIndex_le G hk).trans
    (by exact_mod_cast (by omega : 177 * k - 93 ≤ 198 * k - 101))

/-- Refined split-ordering mod `k` chromatic index bound: ordering `V(G) \ V(H)` before `V(H)`
and allowing incoming stars to reuse outgoing `C₂`-colors with multiplicity `0 mod k` yields
`G.modEdgeChromaticIndex k ≤ 171 * k - 87` for every finite simple graph `G` and `k ≥ 2`. -/
theorem modEdgeChromaticIndex_le_split_orientation {V : Type u} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    G.modEdgeChromaticIndex k ≤ ((171 * k - 87 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨H, I, D', hHG, hHmod, hD', hI_sink, hS_out, hI_out, _⟩ :=
    exists_decomp_orientation G hk
  have hG' : (G \ H).IsModEdgeColorable k (171 * k - 88) := by
    have hcol := isModEdgeColorable_of_split_orientation hD' I hI_sink hk
      (by omega : 2 * k - 2 ≤ 24 * k - 12) hS_out hI_out
    rwa [show 7 * (24 * k - 12) + 3 * k - 4 = 171 * k - 88 by omega] at hcol
  have hG : G.IsModEdgeColorable k (171 * k - 87) := by
    rw [show 171 * k - 87 = (171 * k - 88) + 1 by omega]
    exact isModEdgeColorable_add_one_of_forall_modEq_one hHG hHmod hG'
  exact hG.modEdgeChromaticIndex_le

/-- Universe-polymorphic `[Finite V]` form of the Botler–Colucci–Kohayakawa additive-constant
conjecture: under `BotlerColucciKohayakawaConjecture`, there exists an absolute constant `C : ℕ`
with `G.modEdgeChromaticIndex k ≤ k + C` for all `k ≥ 2` and all finite simple graphs `G`. -/
theorem exists_constant_modEdgeChromaticIndex_le_of_bckConjecture
    (h : BotlerColucciKohayakawaConjecture) :
    ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) := by
  obtain ⟨C, hC⟩ := botlerColucciKohayakawaConjecture_iff_forall_fintype.{u}.mp h
  refine ⟨C, fun k hk V _ G ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  exact hC k hk V G

end MainTheorems

section NonVacuityWitnesses

/-- Intended-domain non-vacuity benchmark on `K_3` proved strictly under standard Lean axioms:
`K_3` admits a `1`-outdegree orientation and a backward-peeling linear ordering with at most `1`
preceding in-neighbor per vertex, and satisfies `χ'_k(K_3) = 3 ≤ 7 * 1 + 2 * k - 3` for all
`k ≥ 2`. -/
theorem keyLemma_top_fin_three_witness {k : ℕ} (hk : 2 ≤ k) :
    ∃ D : Digraph (Fin 3), D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      (∀ v : Fin 3, (D.outNeighborSet v).ncard ≤ 1) ∧
      (∃ inst : LinearOrder (Fin 3),
        ∀ u : Fin 3, ({v : Fin 3 | @LT.lt (Fin 3) inst.toLT v u ∧ D.Adj v u} :
          Set (Fin 3)).ncard ≤ 1) ∧
      (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k ≤ ((7 * 1 + 2 * k - 3 : ℕ) : ℕ∞) := by
  obtain ⟨D, hD, hout, _⟩ := exists_isOrientationOf_outDegree_le_one_top_fin_three
  have hout' : ∀ v : Fin 3, (D.outNeighborSet v).ncard ≤ 1 := fun v ↦ by
    rw [← D.outDegree_eq_ncard]
    exact hout v
  exact ⟨D, hD, hout', exists_linearOrder_ncard_inNeighbors_lt_le D hout',
    modEdgeChromaticIndex_top_fin_three hk,
    modEdgeChromaticIndex_le_of_isOrientationOf_outNeighborSet_le hD (by omega : 1 ≤ k)
      le_rfl hout'⟩

/-- Intended-domain non-vacuity benchmark on `K_3`: for `k ≥ 2`, `χ'_k(K_3) = 3` obeys all three
global upper bounds `171k - 87 ≤ 177k - 93 ≤ 198k - 101`. -/
theorem top_fin_three_modEdgeChromaticIndex_bounds {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k ≤ ((171 * k - 87 : ℕ) : ℕ∞) ∧
      (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k ≤ ((177 * k - 93 : ℕ) : ℕ∞) ∧
      (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k ≤ ((198 * k - 101 : ℕ) : ℕ∞) :=
  ⟨modEdgeChromaticIndex_top_fin_three hk,
    modEdgeChromaticIndex_le_split_orientation _ hk,
    modEdgeChromaticIndex_le _ hk,
    modEdgeChromaticIndex_le_bck _ hk⟩

/-- Intended-domain non-vacuity benchmark on `K_{1, k}`, `K_{k, k}`, and `K_{1, k - 1}`: for
`k ≥ 2`, `χ'_k(K_{1, k}) = k ≤ 171k - 87 ≤ 177k - 93 ≤ 198k - 101`, `K_{k, k}` contains a
nonempty `k`-divisible subgraph, and `K_{1, k - 1}` contains none. -/
theorem starGraph_modEdgeChromaticIndex_bounds {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k = k ∧
      (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k ≤ ((171 * k - 87 : ℕ) : ℕ∞) ∧
      (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k ≤ ((177 * k - 93 : ℕ) : ℕ∞) ∧
      (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k ≤ ((198 * k - 101 : ℕ) : ℕ∞) ∧
      (completeBipartiteGraph (Fin k) (Fin k)).HasNonemptyKDivisibleSubgraph k ∧
      ¬ (starGraph (⟨0, by omega⟩ : Fin k)).HasNonemptyKDivisibleSubgraph k :=
  ⟨modEdgeChromaticIndex_starGraph hk,
    modEdgeChromaticIndex_le_split_orientation _ hk,
    modEdgeChromaticIndex_le _ hk,
    modEdgeChromaticIndex_le_bck _ hk,
    hasNonemptyKDivisibleSubgraph_completeBipartiteGraph_self (by omega),
    not_hasNonemptyKDivisibleSubgraph_starGraph hk⟩

end NonVacuityWitnesses

end Papers.arxiv_2403_03614
