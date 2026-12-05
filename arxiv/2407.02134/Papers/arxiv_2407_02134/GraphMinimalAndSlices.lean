module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02134.FFCMIsAndMRF
public import Papers.arxiv_2407_02134.ProbabilisticStability

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Minimal Graph Representations, Subfield Marginalization, and Slices of $I$-Diagrams

Formalization of Appendix C (`sec:generalizing_yeung_2019`: `def:subgraph`,
`def:smallest_graph_rep`, `thm:smallest_graph_representation`, `def:marginalization`,
`thm:subfield_graphs`, `rem:philosophy`, `thm:atoms_in_mrfs`), Section 2.3
(`eq:slice_function`, `thm:charac_proba_mrfs`, `cor:Markov_Chain_Charac_proba`,
`cor:data_processing_in`), and Appendix D (`sec:slices`: `thm:charac_probabilistic_fcmis`) of
Leon Lang, Clélia de Mulatier, Rick Quax, and Patrick Forré, *Abstract Markov Random Fields*
(`arXiv:2407.02134v1`, DOI `10.46298/compositionality-8-1`), proved under standard Lean axioms.

## Main declarations

- `IsGraphRep`, `IsSmallestGraphRep`, `minimalRepGraph`, `minimalRepGraph_le_of_isGraphRep`,
  `smallestGraphRep_eq`.
- `marginalizeGraph`, `GraphImpliesMRF`, `graphImpliesMRF_marginalizeGraph`,
  `marginalizeGraph_le_of_graphImpliesMRF`, `subfield_graphs_smallest`,
  `graphImpliesMRF_bot_of_forall_eq_zero`.
- `atomBoundary`, `atomBoundary_nonempty`, `huMeasure_connected_atom_eq_boundary`,
  `huMeasure_atom_eq_atomBoundary`.
- `shannonSlice`, `shannonSlice_isGroupValuedMeasure`, `shannonSlice_eq_sum_atoms`,
  `shannonSlice_eq_iterCR`.
- `isPFCMI_iff_forall_shannonSlice`, `isPMRF_iff_forall_shannonSlice`,
  `isPMarkovChain_iff_non_interval_shannonSlice`, `condInteractionInfo_two_nonneg`,
  `data_processing_inequality`, `data_processing_inequality_ofFun`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `def:subgraph`, `def:smallest_graph_rep` (L3155–3165): `IsGraphRep`, `IsSmallestGraphRep`.
- `thm:smallest_graph_representation` (L3167–3182): `minimalRepGraph`, `smallestGraphRep_eq`.
- `def:marginalization` (L3187–3193): `marginalizeGraph`.
- `thm:subfield_graphs`, `rem:philosophy` (L3196–3220): `GraphImpliesMRF`,
  `subfield_graphs_smallest`, `graphImpliesMRF_bot_of_forall_eq_zero`.
- `thm:atoms_in_mrfs` (L3230–3250): `atomBoundary`, `atomBoundary_nonempty`,
  `huMeasure_connected_atom_eq_boundary`.
- `eq:slice_function` (L639–643): `shannonSlice`, `shannonSlice_isGroupValuedMeasure`.
- `thm:charac_probabilistic_fcmis` (L3285–3342): `isPFCMI_iff_forall_shannonSlice`.
- `thm:charac_proba_mrfs` (L656–667, L3348–3366): `isPMRF_iff_forall_shannonSlice`.
- `cor:Markov_Chain_Charac_proba` (L691–698): `isPMarkovChain_iff_non_interval_shannonSlice`.
- `cor:data_processing_in` (L722–737): `data_processing_inequality`,
  `data_processing_inequality_ofFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section SmallestGraphRepresentation

variable {M G' : Type*} [CommMonoid M] [AddCommGroup G'] [DistribMulAction M G']

/-- Graph representation predicate: `G` is a representation for `X` wrt `F` if `X` forms an
`F`-Markov random field wrt `G` (`sec:generalizing_yeung_2019`). -/
noncomputable def IsGraphRep {n : ℕ} (G : SimpleGraph (Fin n)) (F : M → G')
    (X : Fin n → M) : Prop :=
  IsSeparoidMRF G (fIndep F) X

/-- Definitional equality for `IsGraphRep`. -/
lemma isGraphRep_def {n : ℕ} (G : SimpleGraph (Fin n)) (F : M → G') (X : Fin n → M) :
    IsGraphRep G F X = IsSeparoidMRF G (fIndep F) X := rfl

/-- Characterization of `IsGraphRep`. -/
@[simp, grind =] lemma isGraphRep_iff {n : ℕ} {G : SimpleGraph (Fin n)} {F : M → G'}
    {X : Fin n → M} :
    IsGraphRep G F X ↔ IsSeparoidMRF G (fIndep F) X := Iff.rfl

/-- Smallest graph representation predicate: `G` represents `X` wrt `F` and is a subgraph of
every other graph representation for `X` (`def:smallest_graph_rep`). -/
noncomputable def IsSmallestGraphRep {n : ℕ} (G : SimpleGraph (Fin n)) (F : M → G')
    (X : Fin n → M) : Prop :=
  IsGraphRep G F X ∧ ∀ H : SimpleGraph (Fin n), IsGraphRep H F X → G ≤ H

/-- Definitional equality for `IsSmallestGraphRep`. -/
lemma isSmallestGraphRep_def {n : ℕ} (G : SimpleGraph (Fin n)) (F : M → G') (X : Fin n → M) :
    IsSmallestGraphRep G F X =
      (IsGraphRep G F X ∧ ∀ H : SimpleGraph (Fin n), IsGraphRep H F X → G ≤ H) := rfl

/-- Characterization of `IsSmallestGraphRep`. -/
@[simp, grind =] lemma isSmallestGraphRep_iff {n : ℕ} {G : SimpleGraph (Fin n)} {F : M → G'}
    {X : Fin n → M} :
    IsSmallestGraphRep G F X ↔
      IsGraphRep G F X ∧ ∀ H : SimpleGraph (Fin n), IsGraphRep H F X → G ≤ H := Iff.rfl

/-- Candidate minimal representation graph $\widehat{G}$ with edge `{i, j}` iff
`finsetProd X (Finset.univ \ {i, j}) • (F (X i) + F (X j) - F (X i * X j)) ≠ 0`
(`thm:smallest_graph_representation`). -/
def minimalRepGraph {n : ℕ} (F : M → G') (X : Fin n → M) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    finsetProd X (Finset.univ \ {i, j}) • (F (X i) + F (X j) - F (X i * X j)) ≠ 0
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by
    rw [Finset.pair_comm j i, add_comm (F (X j)) (F (X i)), mul_comm (X j) (X i)]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `minimalRepGraph`. -/
lemma minimalRepGraph_def {n : ℕ} (F : M → G') (X : Fin n → M) (i j : Fin n) :
    (minimalRepGraph F X).Adj i j =
      (i ≠ j ∧
        finsetProd X (Finset.univ \ {i, j}) • (F (X i) + F (X j) - F (X i * X j)) ≠ 0) := rfl

/-- Adjacency characterization for `minimalRepGraph`. -/
@[simp, grind =] lemma minimalRepGraph_adj {n : ℕ} {F : M → G'} {X : Fin n → M} {i j : Fin n} :
    (minimalRepGraph F X).Adj i j ↔
      i ≠ j ∧ finsetProd X (Finset.univ \ {i, j}) • (F (X i) + F (X j) - F (X i * X j)) ≠ 0 :=
  Iff.rfl

private lemma huMeasure_pair_eq_iterCR {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (i j : Fin n) :
    huMeasure F X {⟨{i, j}, Finset.insert_nonempty i {j}⟩} =
      finsetProd X (Finset.univ \ {i, j}) • iterCR F ![X i, X j] := by
  have hinter : (⋂ k : Fin 2, unionDisk (![{i}, {j}] k)) \ unionDisk (Finset.univ \ {i, j}) =
      {⟨{i, j}, Finset.insert_nonempty i {j}⟩} := by
    rw [← iInter_sdiff_iUnion_disk_eq_singleton {i, j} (Finset.insert_nonempty i {j})]
    ext p
    simp only [Set.mem_sdiff, Set.mem_iInter, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_unionDisk_iff, mem_disk_iff, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_iUnion, exists_prop, exists_eq_left]
    constructor
    · rintro ⟨⟨hi, hj⟩, hnot⟩
      exact ⟨fun k hk ↦ by rcases hk with rfl | rfl <;> assumption, hnot⟩
    · rintro ⟨hsub, hnot⟩
      exact ⟨⟨hsub i (Or.inl rfl), hsub j (Or.inr rfl)⟩, hnot⟩
  have hhu := huMeasure_eq_iterCR hF hidem X (Finset.univ \ {i, j}) ![{i}, {j}]
  rw [hinter] at hhu
  have hvec : (fun k : Fin 2 ↦ finsetProd X (![{i}, {j}] k)) = ![X i, X j] := by
    funext k; fin_cases k <;> exact finsetProd_singleton X _
  rwa [hvec] at hhu

/-- Under `IsChainRule F`, adjacency in `minimalRepGraph F X` matches
`finsetProd X (Finset.univ \ {i, j}) • iterCR F ![X i, X j] ≠ 0` (`eq:edge_condition`). -/
theorem minimalRepGraph_adj_iff_iterCR {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (X : Fin n → M) (i j : Fin n) :
    (minimalRepGraph F X).Adj i j ↔
      i ≠ j ∧ finsetProd X (Finset.univ \ {i, j}) • iterCR F ![X i, X j] ≠ 0 := by
  rw [minimalRepGraph_adj, iterCR_two_of_isChainRule hF]

/-- Under `IsChainRule F` and idempotence, adjacency in `minimalRepGraph F X` matches
nonvanishing of `huMeasure F X` on the pair atom `{⟨{i, j}, ...⟩}` (`eq:edge_condition`). -/
theorem minimalRepGraph_adj_iff_huMeasure {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (i j : Fin n) :
    (minimalRepGraph F X).Adj i j ↔
      i ≠ j ∧ huMeasure F X {⟨{i, j}, Finset.insert_nonempty i {j}⟩} ≠ 0 := by
  rw [minimalRepGraph_adj_iff_iterCR hF, huMeasure_pair_eq_iterCR hF hidem]

/-- Every graph representation `G` of `X` wrt `F` contains `minimalRepGraph F X` as a subgraph. -/
theorem minimalRepGraph_le_of_isGraphRep {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    {X : Fin n → M} {G : SimpleGraph (Fin n)} (hG : IsGraphRep G F X) :
    minimalRepGraph F X ≤ G := by
  intro i j hadj
  rw [minimalRepGraph_adj_iff_iterCR hF] at hadj
  by_contra hnadj
  have hij : i ≠ j := hadj.1
  have hAB : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr hij
  have hAC : Disjoint ({i} : Finset (Fin n)) (Finset.univ \ {i, j}) := by simp
  have hBC : Disjoint ({j} : Finset (Fin n)) (Finset.univ \ {i, j}) := by simp
  have hsep : G.SetSeparates (({i} : Finset (Fin n)) : Set (Fin n))
      (({j} : Finset (Fin n)) : Set (Fin n))
      ((Finset.univ \ {i, j} : Finset (Fin n)) : Set (Fin n)) := by
    rw [SimpleGraph.setSeparates_iff]
    intro a ha b hb p
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    cases p with
    | nil => exact absurd (ha.symm.trans hb) hij
    | @cons _ w _ hadj_w q =>
      have hadj_i : G.Adj i w := ha ▸ hadj_w
      have hwi : w ≠ i := hadj_i.ne.symm
      have hwj : w ≠ j := fun h ↦ hnadj (h ▸ hadj_i)
      refine ⟨w, List.mem_cons_of_mem _ q.start_mem_support, ?_⟩
      simp [hwi, hwj]
  have hind := (isSeparoidMRF_iff_finset G (fIndep F) X).mp hG hAB hAC hBC hsep
  simp only [finsetProd_singleton, fIndep_iff] at hind
  exact hadj.2 hind

/-- Characterization of the smallest graph representation (`thm:smallest_graph_representation`):
if `G` is the smallest graph representation of `X` wrt `F`, then `G = minimalRepGraph F X`. -/
theorem smallestGraphRep_eq {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) {X : Fin n → M} {G : SimpleGraph (Fin n)}
    (hG : IsSmallestGraphRep G F X) :
    G = minimalRepGraph F X := by
  refine le_antisymm ?_ (minimalRepGraph_le_of_isGraphRep hF hG.1)
  intro i j hadj_G
  by_contra hnadj_min
  have hij : i ≠ j := G.ne_of_adj hadj_G
  have hzero : huMeasure F X {⟨{i, j}, Finset.insert_nonempty i {j}⟩} = 0 := by
    by_contra hne
    exact hnadj_min ((minimalRepGraph_adj_iff_huMeasure hF hidem X i j).mpr ⟨hij, hne⟩)
  let H : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(i, j)}
  have hH_rep : IsGraphRep H F X := by
    rw [isGraphRep_iff, isFMRF_iff_forall_disconnectedAtom hF hidem]
    intro p hp
    rw [isDisconnectedAtom_iff_exists_not_reachable] at hp
    obtain ⟨u, v, hnr⟩ := hp
    have huv_ne : u ≠ v := fun h ↦ hnr (h ▸ SimpleGraph.Reachable.refl u)
    have hnot_adj : ¬ (H.induce (p.supp : Set (Fin n))).Adj u v := fun hadj ↦
      hnr hadj.reachable
    have hs_eq : s(u.1, v.1) = s(i, j) := by
      simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
        Set.mem_singleton_iff] at hnot_adj
      by_contra hne
      exact hnot_adj ⟨Subtype.coe_ne_coe.mpr huv_ne, hne⟩
    have hij_mem : i ∈ p.supp ∧ j ∈ p.supp := by
      rw [Sym2.eq_iff] at hs_eq
      rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u.2, v.2⟩
      · exact ⟨v.2, u.2⟩
    have hsupp_eq : p.supp = {i, j} := by
      refine Finset.Subset.antisymm (fun k hk ↦ ?_) fun k hk ↦ ?_
      · by_contra hkij
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkij
        have adj_ik : (H.induce (p.supp : Set (Fin n))).Adj ⟨u.1, u.2⟩ ⟨k, hk⟩ := by
          simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, not_or]
          have huk : u.1 ≠ k := by
            rw [Sym2.eq_iff] at hs_eq
            rcases hs_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
          refine ⟨huk, fun h ↦ hkij.2 h.2, fun h ↦ hkij.1 h.2⟩
        have adj_kv : (H.induce (p.supp : Set (Fin n))).Adj ⟨k, hk⟩ ⟨v.1, v.2⟩ := by
          simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, not_or]
          have hkv : k ≠ v.1 := by
            rw [Sym2.eq_iff] at hs_eq
            rcases hs_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact fun h ↦ by simp_all
          refine ⟨hkv, fun h ↦ hkij.1 h.1, fun h ↦ hkij.2 h.1⟩
        exact hnr (adj_ik.reachable.trans adj_kv.reachable)
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hij_mem.1
        · rw [Finset.mem_singleton.mp hk']; exact hij_mem.2
    have hp_eq : p = ⟨{i, j}, Finset.insert_nonempty i {j}⟩ := Atom.ext hsupp_eq
    rwa [hp_eq]
  have hle : G ≤ H := hG.2 H hH_rep
  have hH_adj : H.Adj i j := hle hadj_G
  simp [H] at hH_adj

end SmallestGraphRepresentation

section MarginalizationAndSubfields

variable {M G' : Type*} [CommMonoid M] [AddCommGroup G'] [DistribMulAction M G']

/-- Marginalization `G*(V')` of a graph `G : SimpleGraph (Fin n)` to a vertex subset
`V' : Finset (Fin n)`: distinct vertices `u, v ∈ V'` are adjacent iff there exists a walk in `G`
between them whose intermediate vertices all avoid `V'` (`def:marginalization`). -/
def marginalizeGraph {n : ℕ} (G : SimpleGraph (Fin n)) (V' : Finset (Fin n)) :
    SimpleGraph V' where
  Adj u v := u ≠ v ∧ ∃ p : G.Walk u.1 v.1, ∀ w ∈ p.support, w ≠ u.1 → w ≠ v.1 → w ∉ V'
  symm := ⟨by
    rintro u v ⟨hne, p, hp⟩
    refine ⟨hne.symm, p.reverse, fun w hw hwu hwv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    exact hp w hw hwv hwu⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `marginalizeGraph`. -/
lemma marginalizeGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) (V' : Finset (Fin n)) (u v : V') :
    (marginalizeGraph G V').Adj u v =
      (u ≠ v ∧ ∃ p : G.Walk u.1 v.1, ∀ w ∈ p.support, w ≠ u.1 → w ≠ v.1 → w ∉ V') := rfl

/-- Adjacency characterization for `marginalizeGraph`. -/
@[simp, grind =] lemma marginalizeGraph_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {V' : Finset (Fin n)} {u v : V'} :
    (marginalizeGraph G V').Adj u v ↔
      u ≠ v ∧ ∃ p : G.Walk u.1 v.1, ∀ w ∈ p.support, w ≠ u.1 → w ≠ v.1 → w ∉ V' := Iff.rfl

/-- Graph implication `G₁ ⟹ G₂` over a vertex subset `V'` with respect to `F`: every `F`-MRF
`Y` for `G₁` restricts to an `F`-MRF for `G₂` on `V'` (`thm:subfield_graphs`). -/
noncomputable def GraphImpliesMRF {n : ℕ} (F : M → G') (G₁ : SimpleGraph (Fin n))
    (V' : Finset (Fin n)) (G₂ : SimpleGraph V') : Prop :=
  ∀ Y : Fin n → M, IsSeparoidMRF G₁ (fIndep F) Y →
    IsSeparoidMRF (G₂.comap (V'.orderIsoOfFin rfl)) (fIndep F)
      (fun k : Fin V'.card ↦ Y ((V'.orderIsoOfFin rfl k).1))

/-- Definitional equality for `GraphImpliesMRF`. -/
lemma graphImpliesMRF_def {n : ℕ} (F : M → G') (G₁ : SimpleGraph (Fin n))
    (V' : Finset (Fin n)) (G₂ : SimpleGraph V') :
    GraphImpliesMRF F G₁ V' G₂ =
      (∀ Y : Fin n → M, IsSeparoidMRF G₁ (fIndep F) Y →
        IsSeparoidMRF (G₂.comap (V'.orderIsoOfFin rfl)) (fIndep F)
          (fun k : Fin V'.card ↦ Y ((V'.orderIsoOfFin rfl k).1))) := rfl

/-- Characterization of `GraphImpliesMRF`. -/
@[simp, grind =] lemma graphImpliesMRF_iff {n : ℕ} {F : M → G'} {G₁ : SimpleGraph (Fin n)}
    {V' : Finset (Fin n)} {G₂ : SimpleGraph V'} :
    GraphImpliesMRF F G₁ V' G₂ ↔
      ∀ Y : Fin n → M, IsSeparoidMRF G₁ (fIndep F) Y →
        IsSeparoidMRF (G₂.comap (V'.orderIsoOfFin rfl)) (fIndep F)
          (fun k : Fin V'.card ↦ Y ((V'.orderIsoOfFin rfl k).1)) := Iff.rfl

private lemma exists_marginalizeGraph_walk {n : ℕ} (G : SimpleGraph (Fin n))
    (V' : Finset (Fin n)) :
    ∀ (l : ℕ) {a b : Fin n} (ha : a ∈ V') (hb : b ∈ V') (p : G.Walk a b),
      p.length = l →
      ∃ q : (marginalizeGraph G V').Walk ⟨a, ha⟩ ⟨b, hb⟩, ∀ z ∈ q.support, z.1 ∈ p.support := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro a b ha hb p hlen
    by_cases hab : a = b
    · subst hab
      exact ⟨.nil, fun z hz ↦ by
        rw [SimpleGraph.Walk.mem_support_nil_iff.mp hz]
        exact p.start_mem_support⟩
    · by_cases hinter : ∃ w ∈ p.support, w ≠ a ∧ w ≠ b ∧ w ∈ V'
      · obtain ⟨w, hwp, hwa, hwb, hwV⟩ := hinter
        have hl1 : (p.takeUntil w hwp).length < l :=
          hlen ▸ p.length_takeUntil_lt_length hwp hwb
        have hl2 : (p.dropUntil w hwp).length < l :=
          hlen ▸ p.length_dropUntil_lt_length hwp hwa
        obtain ⟨q₁, hq₁⟩ := ih _ hl1 ha hwV (p.takeUntil w hwp) rfl
        obtain ⟨q₂, hq₂⟩ := ih _ hl2 hwV hb (p.dropUntil w hwp) rfl
        refine ⟨q₁.append q₂, fun z hz ↦ ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff q₁ q₂).mp hz with hz₁ | hz₂
        · exact p.support_takeUntil_subset_support hwp (hq₁ z hz₁)
        · exact p.support_dropUntil_subset_support hwp (hq₂ z hz₂)
      · push Not at hinter
        have hadj : (marginalizeGraph G V').Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
          ⟨fun h ↦ hab (congrArg Subtype.val h), p, hinter⟩
        refine ⟨hadj.toWalk, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact p.start_mem_support
        · exact p.end_mem_support

/-- `G ⟹ G*(V')` for every graph `G` and vertex subset `V'` (`thm:subfield_graphs`). -/
theorem graphImpliesMRF_marginalizeGraph {n : ℕ} (F : M → G') (G : SimpleGraph (Fin n))
    (V' : Finset (Fin n)) :
    GraphImpliesMRF F G V' (marginalizeGraph G V') := by
  rw [graphImpliesMRF_iff]
  intro Y hY
  rw [isSeparoidMRF_iff_finset]
  intro A' B' C' hAB' hAC' hBC' hsep'
  let e : Fin V'.card ≃o V' := V'.orderIsoOfFin rfl
  let A : Finset (Fin n) := A'.image fun k ↦ (e k).1
  let B : Finset (Fin n) := B'.image fun k ↦ (e k).1
  let C : Finset (Fin n) := C'.image fun k ↦ (e k).1
  have hinj : Function.Injective (fun k : Fin V'.card ↦ (e k).1) := fun k₁ k₂ h ↦
    e.injective (Subtype.ext h)
  have hAB : Disjoint A B := (Finset.disjoint_image hinj).mpr hAB'
  have hAC : Disjoint A C := (Finset.disjoint_image hinj).mpr hAC'
  have hBC : Disjoint B C := (Finset.disjoint_image hinj).mpr hBC'
  let iso : (marginalizeGraph G V').comap e ≃g marginalizeGraph G V' :=
    { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  have hsep_marg : (marginalizeGraph G V').SetSeparates
      (iso.symm ⁻¹' (A' : Set (Fin V'.card))) (iso.symm ⁻¹' (B' : Set (Fin V'.card)))
      (iso.symm ⁻¹' (C' : Set (Fin V'.card))) :=
    (iso.separates_symm_preimage_iff).mpr hsep'
  have hsep_G : G.SetSeparates (A : Set (Fin n)) (B : Set (Fin n)) (C : Set (Fin n)) := by
    rw [SimpleGraph.setSeparates_iff] at hsep_marg ⊢
    intro a ha b hb p
    simp only [A, B, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨ka, hka, rfl⟩ := ha
    obtain ⟨kb, hkb, rfl⟩ := hb
    obtain ⟨q, hq⟩ := exists_marginalizeGraph_walk G V' p.length (e ka).2 (e kb).2 p rfl
    have hka' : e ka ∈ iso.symm ⁻¹' (A' : Set (Fin V'.card)) := by
      change iso.symm (iso ka) ∈ A'
      rwa [iso.symm_apply_apply]
    have hkb' : e kb ∈ iso.symm ⁻¹' (B' : Set (Fin V'.card)) := by
      change iso.symm (iso kb) ∈ B'
      rwa [iso.symm_apply_apply]
    obtain ⟨z, hzq, hzC⟩ := hsep_marg hka' hkb' q
    refine ⟨z.1, hq z hzq, ?_⟩
    simp only [Set.mem_preimage, Finset.mem_coe] at hzC
    simp only [C, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨iso.symm z, hzC, congrArg Subtype.val (iso.apply_symm_apply z)⟩
  have hind := (isSeparoidMRF_iff_finset G (fIndep F) Y).mp hY hAB hAC hBC hsep_G
  have hprod : ∀ S' : Finset (Fin V'.card),
      finsetProd (fun k : Fin V'.card ↦ Y (e k).1) S' =
        finsetProd Y (S'.image fun k ↦ (e k).1) := fun S' ↦ by
    simp only [finsetProd_def]
    exact (Finset.prod_image fun _ _ _ _ h ↦ hinj h).symm
  rwa [hprod A', hprod B', hprod C']

private lemma finsetProd_ite_const {n : ℕ} (hidem : ∀ m : M, IsIdempotentElem m)
    (P : Fin n → Prop) [DecidablePred P] (Z : M) (S : Finset (Fin n)) :
    finsetProd (fun w ↦ if P w then Z else 1) S =
      if ∃ w ∈ S, P w then Z else 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert w S hw ih =>
    rw [finsetProd_insert _ hw, ih]
    by_cases hPw : P w
    · have hex : ∃ x ∈ insert w S, P x := ⟨w, Finset.mem_insert_self w S, hPw⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hPw h, ite_eq_left_iff.mpr fun h ↦ absurd hex h]
      split_ifs
      · exact (hidem Z).eq
      · exact mul_one Z
    · have hiff : (∃ x ∈ insert w S, P x) ↔ ∃ x ∈ S, P x := by
        simp [hPw]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPw, one_mul]
      by_cases hPS : ∃ x ∈ S, P x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hPS) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hPS h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hPS,
          ite_eq_right_iff.mpr fun h ↦ absurd h hPS]

/-- If `F` is nontrivial (`∃ Z, F Z ≠ 0`), then every graph `G'` on `V'` with `G ⟹ G'` contains
the marginalized graph `G*(V')` (`thm:subfield_graphs`). -/
theorem marginalizeGraph_le_of_graphImpliesMRF {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (hZ : ∃ Z : M, F Z ≠ 0)
    {G : SimpleGraph (Fin n)} {V' : Finset (Fin n)} {G₂ : SimpleGraph V'}
    (himp : GraphImpliesMRF F G V' G₂) :
    marginalizeGraph G V' ≤ G₂ := by
  classical
  obtain ⟨Z, hZ_ne⟩ := hZ
  intro u v huv
  obtain ⟨huv_ne, p, hp⟩ := marginalizeGraph_adj.mp huv
  let Y : Fin n → M := fun w ↦ if w ∈ p.support then Z else 1
  have hY_MRF : IsSeparoidMRF G (fIndep F) Y := by
    rw [isSeparoidMRF_iff_finset]
    intro A B C hAB hAC hBC hsep
    by_cases hC : ∃ w ∈ C, w ∈ p.support
    · have hYC : finsetProd Y C = Z := by
        rw [finsetProd_ite_const hidem (· ∈ p.support) Z C, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
      have hYA : finsetProd Y A * finsetProd Y C = finsetProd Y C := by
        rw [hYC, finsetProd_ite_const hidem (· ∈ p.support) Z A]
        split_ifs
        · exact (hidem Z).eq
        · exact one_mul Z
      exact (isSeparoid_fIndep hF hidem).redundancy hYA
    · push Not at hC
      have hnot_both : ¬ ((∃ a ∈ A, a ∈ p.support) ∧ (∃ b ∈ B, b ∈ p.support)) := by
        rintro ⟨⟨a, haA, hap⟩, ⟨b, hbB, hbp⟩⟩
        let q : G.Walk a b := (p.dropUntil a hap).append (p.dropUntil b hbp).reverse
        rw [SimpleGraph.setSeparates_iff] at hsep
        obtain ⟨w, hwq, hwC⟩ := hsep haA hbB q
        have hwp : w ∈ p.support := by
          rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hwq with h1 | h2
          · exact p.support_dropUntil_subset_support hap h1
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
            exact p.support_dropUntil_subset_support hbp h2
        exact hC w hwC hwp
      rcases not_and_or.mp hnot_both with hA | hB
      · have hYA : finsetProd Y A = 1 := by
          rw [finsetProd_ite_const hidem (· ∈ p.support) Z A]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hA
        rw [hYA]
        exact (isSeparoid_fIndep hF hidem).one_left _ _
      · have hYB : finsetProd Y B = 1 := by
          rw [finsetProd_ite_const hidem (· ∈ p.support) Z B]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hB
        rw [hYB]
        exact (isSeparoid_fIndep hF hidem).one_right _ _
  have hY_V' := himp Y hY_MRF
  let e : Fin V'.card ≃o V' := V'.orderIsoOfFin rfl
  let i : Fin V'.card := e.symm u
  let j : Fin V'.card := e.symm v
  have hij : i ≠ j := fun h ↦ huv_ne (e.symm.injective h)
  by_contra hnadj
  have hsep : (G₂.comap e).SetSeparates
      (({i} : Finset (Fin V'.card)) : Set (Fin V'.card))
      (({j} : Finset (Fin V'.card)) : Set (Fin V'.card))
      ((Finset.univ \ {i, j} : Finset (Fin V'.card)) : Set (Fin V'.card)) := by
    rw [SimpleGraph.setSeparates_iff]
    intro a ha b hb q
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    cases q with
    | nil => exact absurd (ha.symm.trans hb) hij
    | @cons _ w _ hadj_w q' =>
      have hadj_i : (G₂.comap e).Adj i w := ha ▸ hadj_w
      have hwi : w ≠ i := hadj_i.ne.symm
      have hwj : w ≠ j := fun h ↦ hnadj (by simpa [i, j, h] using hadj_i)
      refine ⟨w, List.mem_cons_of_mem _ q'.start_mem_support, ?_⟩
      simp [hwi, hwj]
  have hind := (isSeparoidMRF_iff_finset (G₂.comap e) (fIndep F)
    (fun k : Fin V'.card ↦ Y (e k).1)).mp hY_V'
    (Finset.disjoint_singleton.mpr hij) (by simp) (by simp) hsep
  have hYi : Y (e i).1 = Z := by
    have heu : (e i).1 = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
    simp [Y, heu]
  have hYj : Y (e j).1 = Z := by
    have hev : (e j).1 = v.1 := congrArg Subtype.val (e.apply_symm_apply v)
    simp [Y, hev]
  have hYc : finsetProd (fun k : Fin V'.card ↦ Y (e k).1) (Finset.univ \ {i, j}) = 1 := by
    rw [finsetProd_def]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hk
    have hku : (e k).1 ≠ u.1 := fun h ↦
      hk.1 ((e.symm_apply_apply k).symm.trans (congrArg e.symm (Subtype.ext h)))
    have hkv : (e k).1 ≠ v.1 := fun h ↦
      hk.2 ((e.symm_apply_apply k).symm.trans (congrArg e.symm (Subtype.ext h)))
    have hnot : (e k).1 ∉ p.support := fun hm ↦ hp (e k).1 hm hku hkv (e k).2
    simp [Y, hnot]
  simp only [finsetProd_singleton, hYi, hYj, hYc, fIndep_iff, one_smul, iterCR_two,
    hF.smul_self_eq_zero hidem Z, sub_zero] at hind
  exact hZ_ne hind

/-- Main theorem on subfield graphs (`thm:subfield_graphs`): when `∃ Z, F Z ≠ 0`, `G*(V')` is
the smallest graph `G'` on `V'` satisfying `G ⟹ G'`. -/
theorem subfield_graphs_smallest {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (hZ : ∃ Z : M, F Z ≠ 0)
    (G : SimpleGraph (Fin n)) (V' : Finset (Fin n)) :
    GraphImpliesMRF F G V' (marginalizeGraph G V') ∧
      ∀ H : SimpleGraph V', GraphImpliesMRF F G V' H → marginalizeGraph G V' ≤ H :=
  ⟨graphImpliesMRF_marginalizeGraph F G V',
    fun _ hH ↦ marginalizeGraph_le_of_graphImpliesMRF hF hidem hZ hH⟩

/-- When `F` vanishes identically (`∀ Z, F Z = 0`), the empty graph `⊥` satisfies `G ⟹ ⊥`,
showing the necessity of `∃ Z, F Z ≠ 0` in `subfield_graphs_smallest` (`rem:philosophy`). -/
theorem graphImpliesMRF_bot_of_forall_eq_zero {n : ℕ} {F : M → G'} (hF0 : ∀ Z : M, F Z = 0)
    (G : SimpleGraph (Fin n)) (V' : Finset (Fin n)) :
    GraphImpliesMRF F G V' ⊥ := by
  rw [graphImpliesMRF_iff]
  intro Y _
  rw [isSeparoidMRF_iff_finset]
  intro A B C _ _ _ _
  simp [fIndep_iff, hF0]

end MarginalizationAndSubfields

section ConnectedAtomsInMRFs

variable {M G' : Type*} [CommMonoid M] [AddCommGroup G'] [DistribMulAction M G']

/-- Boundary vertices of a subset `I : Finset (Fin n)` wrt `G`: elements `i ∈ I` whose removal
leaves `I.erase i` preconnected in `G` (`thm:atoms_in_mrfs`). -/
noncomputable def atomBoundary {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    Finset (Fin n) :=
  let _ := Classical.decPred fun i : Fin n ↦
    (G.induce ((I.erase i : Finset (Fin n)) : Set (Fin n))).Preconnected
  I.filter fun i ↦ (G.induce ((I.erase i : Finset (Fin n)) : Set (Fin n))).Preconnected

/-- Definitional equality for `atomBoundary`. -/
lemma atomBoundary_def {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    atomBoundary G I =
      let _ := Classical.decPred fun i : Fin n ↦
        (G.induce ((I.erase i : Finset (Fin n)) : Set (Fin n))).Preconnected
      I.filter fun i ↦ (G.induce ((I.erase i : Finset (Fin n)) : Set (Fin n))).Preconnected := rfl

/-- Membership characterization for `atomBoundary`. -/
@[simp, grind =] lemma mem_atomBoundary_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Finset (Fin n)} {i : Fin n} :
    i ∈ atomBoundary G I ↔
      i ∈ I ∧ (G.induce ((I.erase i : Finset (Fin n)) : Set (Fin n))).Preconnected := by
  classical
  simp only [atomBoundary_def, Finset.mem_filter]

/-- `atomBoundary G I` is a subset of `I`. -/
lemma atomBoundary_subset {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    atomBoundary G I ⊆ I := by
  intro i hi
  exact (mem_atomBoundary_iff.mp hi).1

private lemma exists_mem_sdiff_mem_atomBoundary {n : ℕ} (G : SimpleGraph (Fin n))
    {I S : Finset (Fin n)} (hconn : (G.induce (I : Set (Fin n))).Connected)
    (hSne : S.Nonempty) (hSI : S ⊆ I) (hSneI : S ≠ I)
    (hSconn : (G.induce (S : Set (Fin n))).Preconnected) :
    ∃ v ∈ I \ S, v ∈ atomBoundary G I := by
  classical
  let H := G.induce (I : Set (Fin n))
  let S_I : Finset I := Finset.univ.filter fun s : I ↦ s.1 ∈ S
  let D_I : Finset I := Finset.univ.filter fun x : I ↦ x.1 ∉ S
  obtain ⟨s₀, hs₀⟩ := hSne
  have hS_I : S_I.Nonempty := ⟨⟨s₀, hSI hs₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  have hD_I : D_I.Nonempty := by
    obtain ⟨v, hvI, hvS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hSI, hSneI⟩)
    exact ⟨⟨v, hvI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩⟩
  let d : I → ℕ := fun x ↦ (S_I.image fun s ↦ H.dist x s).min' (hS_I.image _)
  have hd_le : ∀ x : I, ∀ s ∈ S_I, d x ≤ H.dist x s := fun x s hs ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
  have hd_eq : ∀ x : I, ∃ s ∈ S_I, H.dist x s = d x := fun x ↦
    Finset.mem_image.mp (Finset.min'_mem _ (hS_I.image _))
  obtain ⟨v, hvD, hvd⟩ := D_I.exists_max_image d hD_I
  have hvI : v.1 ∈ I := v.2
  have hvS : v.1 ∉ S := (Finset.mem_filter.mp hvD).2
  refine ⟨v.1, Finset.mem_sdiff.mpr ⟨hvI, hvS⟩, mem_atomBoundary_iff.mpr ⟨hvI, ?_⟩⟩
  by_contra hnot_pre
  let I' : Set (Fin n) := ((I.erase v.1 : Finset (Fin n)) : Set (Fin n))
  have hS_I' : ∀ x ∈ S, x ∈ I' := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hvS (h ▸ hx), hSI hx⟩
  let sstar : I' := ⟨s₀, hS_I' s₀ hs₀⟩
  obtain ⟨a, b, hnr_ab⟩ := by
    rw [SimpleGraph.Preconnected] at hnot_pre
    push Not at hnot_pre
    exact hnot_pre
  have hu_ex : ∃ u₀ : I', ¬ (G.induce I').Reachable u₀ sstar := by
    by_cases ha : (G.induce I').Reachable a sstar
    · exact ⟨b, fun hb ↦ hnr_ab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨u₀, hu₀_nr⟩ := hu_ex
  have hu_erase : u₀.1 ∈ I.erase v.1 := Finset.mem_coe.mp u₀.2
  have huv_ne : u₀.1 ≠ v.1 := (Finset.mem_erase.mp hu_erase).1
  have huI : u₀.1 ∈ I := (Finset.mem_erase.mp hu_erase).2
  let fS : G.induce (S : Set (Fin n)) →g G.induce I' :=
    { toFun := fun x ↦ ⟨x.1, hS_I' x.1 x.2⟩, map_rel' := id }
  have hS_reach : ∀ x (hx : x ∈ S), (G.induce I').Reachable ⟨x, hS_I' x hx⟩ sstar := fun x hx ↦
    (hSconn ⟨x, hx⟩ ⟨s₀, hs₀⟩).map fS
  have huS : u₀.1 ∉ S := fun huS ↦ hu₀_nr (hS_reach u₀.1 huS)
  let u : I := ⟨u₀.1, huI⟩
  have huD : u ∈ D_I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩
  have hdu_dv : d u ≤ d v := hvd u huD
  obtain ⟨s_min, hs_min_mem, hs_min_dist⟩ := hd_eq u
  obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist u s_min
  change p.length = H.dist u s_min at hp_len
  have hv_mem : v ∈ p.support := by
    by_contra hv_nmem
    have hp_sub : ∀ z ∈ p.support, z.1 ∈ I' := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hv_nmem ((Subtype.ext h) ▸ hz), z.2⟩
    let p_ind := p.induce {z : I | z.1 ∈ I'} hp_sub
    let gI : H.induce {z : I | z.1 ∈ I'} →g G.induce I' :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := id }
    have hs_min_S : s_min.1 ∈ S := (Finset.mem_filter.mp hs_min_mem).2
    have hreach_us : (G.induce I').Reachable u₀ ⟨s_min.1, hS_I' s_min.1 hs_min_S⟩ :=
      ⟨p_ind.map gI⟩
    exact hu₀_nr (hreach_us.trans (hS_reach s_min.1 hs_min_S))
  have huv'_ne : u ≠ v := fun h ↦ huv_ne (congrArg Subtype.val h)
  have hdrop_lt : (p.dropUntil v hv_mem).length < p.length :=
    p.length_dropUntil_lt_length hv_mem huv'_ne.symm
  have hdv_le : d v ≤ (p.dropUntil v hv_mem).length :=
    (hd_le v s_min hs_min_mem).trans (SimpleGraph.dist_le (p.dropUntil v hv_mem))
  omega

/-- Every connected subset `I` with `2 ≤ I.card` has nonempty `atomBoundary G I`
(`thm:atoms_in_mrfs`). -/
theorem atomBoundary_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) {I : Finset (Fin n)}
    (hI2 : 2 ≤ I.card) (hconn : (G.induce (I : Set (Fin n))).Connected) :
    (atomBoundary G I).Nonempty := by
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hSI : ({r} : Finset (Fin n)) ⊆ I := Finset.singleton_subset_iff.mpr hr
  have hSneI : ({r} : Finset (Fin n)) ≠ I := fun h ↦ hrs (Finset.mem_singleton.mp (h ▸ hs)).symm
  have hSconn : (G.induce (({r} : Finset (Fin n)) : Set (Fin n))).Preconnected := by
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top.preconnected
  obtain ⟨v, _, hvB⟩ := exists_mem_sdiff_mem_atomBoundary G hconn
    (Finset.singleton_nonempty r) hSI hSneI hSconn
  exact ⟨v, hvB⟩

/-- Atom boundary reduction in `F`-Markov random fields (`thm:atoms_in_mrfs`):
for any connected atom `⟨I⟩` with `2 ≤ I.card`,
`X_{[n] \ I} • F(;_{i ∈ I} X_i) = X_{[n] \ I} • F(;_{i ∈ B} X_i)`. -/
theorem huMeasure_connected_atom_eq_boundary {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) {G : SimpleGraph (Fin n)} {X : Fin n → M}
    (hMRF : IsSeparoidMRF G (fIndep F) X) {I : Finset (Fin n)} (hI2 : 2 ≤ I.card)
    (hconn : (G.induce (I : Set (Fin n))).Connected) :
    finsetProd X (Finset.univ \ I) • finsetIterCR F X I (Finset.card_pos.mp (by omega)) =
      finsetProd X (Finset.univ \ I) •
        finsetIterCR F X (atomBoundary G I) (atomBoundary_nonempty G hI2 hconn) := by
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have hB : (atomBoundary G I).Nonempty := atomBoundary_nonempty G hI2 hconn
  let pI : Atom n := ⟨I, hI⟩
  have hLHS : huMeasure F X {pI} = finsetProd X (Finset.univ \ I) • finsetIterCR F X I hI :=
    huMeasure_singleton_atom hF hidem X pI
  let B := atomBoundary G I
  let k₀ : ℕ := B.card - 1
  let eB : Fin (k₀ + 1) ≃o B := B.orderIsoOfFin (Nat.sub_add_cancel hB.card_pos).symm
  let Lseq : Fin (k₀ + 1) → Finset (Fin n) := fun r ↦ {(eB r).1}
  have hinter : (⋂ r, unionDisk (Lseq r)) = ⋂ b ∈ B, disk b := by
    ext p
    simp only [Lseq, unionDisk_singleton, Set.mem_iInter, mem_disk_iff]
    refine ⟨fun h b hb ↦ ?_, fun h r ↦ h _ (eB r).2⟩
    have hp := h (eB.symm ⟨b, hb⟩)
    rwa [congrArg Subtype.val (eB.apply_symm_apply ⟨b, hb⟩)] at hp
  let C : Set (Atom n) := (⋂ b ∈ B, disk b) \ unionDisk (Finset.univ \ I)
  have hRHS : huMeasure F X C = finsetProd X (Finset.univ \ I) • finsetIterCR F X B hB := by
    have hhu := huMeasure_eq_iterCR hF hidem X (Finset.univ \ I) Lseq
    rw [hinter] at hhu
    rw [hhu, finsetIterCR_def]
    congr 1
    congr 1
    funext r
    exact finsetProd_singleton X (eB r).1
  have hpI_mem : pI ∈ C := by
    simp only [C, pI, Set.mem_sdiff, Set.mem_iInter, mem_disk_iff, mem_unionDisk_iff,
      Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists, not_and]
    exact ⟨fun b hb ↦ atomBoundary_subset G I hb, fun j hj h ↦ hj h⟩
  have hdiff_zero : huMeasure F X (C \ {pI}) = 0 := by
    rw [huMeasure_eq_sum_atoms]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpC := (Set.toFinite (C \ {pI})).mem_toFinset.mp hp
    simp only [C, Set.mem_sdiff, Set.mem_iInter, mem_disk_iff, mem_unionDisk_iff,
      Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists, not_and, Set.mem_singleton_iff]
      at hpC
    have hBp : B ⊆ p.supp := hpC.1.1
    have hpI_sub : p.supp ⊆ I := fun x hx ↦ by
      by_contra hxI
      exact hpC.1.2 x hxI hx
    have hpI_ne : p.supp ≠ I := fun h ↦ hpC.2 (Atom.ext h)
    have hdisc : IsDisconnectedAtom G p := by
      rw [isDisconnectedAtom_iff_not_preconnected]
      intro hpre
      obtain ⟨v, hv_sdiff, hvB⟩ := exists_mem_sdiff_mem_atomBoundary G hconn p.nonempty
        hpI_sub hpI_ne hpre
      exact (Finset.mem_sdiff.mp hv_sdiff).2 (hBp hvB)
    exact (isFMRF_iff_forall_disconnectedAtom hF hidem G X).mp hMRF p hdisc
  have hsdiff := (huMeasure_isGroupValuedMeasure F X).sdiff (Set.singleton_subset_iff.mpr hpI_mem)
  rw [hdiff_zero, eq_comm, sub_eq_zero] at hsdiff
  rw [← hLHS, ← hRHS, hsdiff]

/-- Atom-measure form of `huMeasure_connected_atom_eq_boundary` (`thm:atoms_in_mrfs`):
`huMeasure F X {⟨I, hI⟩}` equals `finsetProd X (univ \ I) • finsetIterCR F X (atomBoundary G I) _`.
-/
theorem huMeasure_atom_eq_atomBoundary {n : ℕ} {F : M → G'} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) {G : SimpleGraph (Fin n)} {X : Fin n → M}
    (hMRF : IsSeparoidMRF G (fIndep F) X) {I : Finset (Fin n)} (hI2 : 2 ≤ I.card)
    (hconn : (G.induce (I : Set (Fin n))).Connected) :
    huMeasure F X {⟨I, Finset.card_pos.mp (by omega)⟩} =
      finsetProd X (Finset.univ \ I) •
        finsetIterCR F X (atomBoundary G I) (atomBoundary_nonempty G hI2 hconn) := by
  rw [huMeasure_singleton_atom hF hidem]
  exact huMeasure_connected_atom_eq_boundary hF hidem hMRF hI2 hconn

end ConnectedAtomsInMRFs

section SlicesAndDataProcessing

/-- Slice $\tilde{I}^P(A) = [\tilde{I}(A)](P)$ of the Shannon entropy $I$-diagram at `P : PMF Ω`
(`eq:slice_function`). -/
noncomputable def shannonSlice {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) (P : PMF Ω) (A : Set (Atom n)) : ℝ :=
  (huMeasure shannonEntropyFun x A) P

/-- Definitional equality for `shannonSlice`. -/
lemma shannonSlice_def {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) (P : PMF Ω) (A : Set (Atom n)) :
    shannonSlice x P A = (huMeasure shannonEntropyFun x A) P := rfl

/-- `shannonSlice x P` assigns `0` to `∅`. -/
@[simp] lemma shannonSlice_empty {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) (P : PMF Ω) :
    shannonSlice x P ∅ = 0 := by
  simp [shannonSlice_def]

/-- `shannonSlice x P` is a real-valued finitely additive signed measure (`eq:slice_function`). -/
theorem shannonSlice_isGroupValuedMeasure {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) (P : PMF Ω) :
    IsGroupValuedMeasure (shannonSlice x P) := by
  intro A B hAB
  rw [shannonSlice_def, shannonSlice_def, shannonSlice_def,
    (huMeasure_isGroupValuedMeasure shannonEntropyFun x) hAB, add_apply]

/-- Every `shannonSlice x P A` decomposes as the finite sum over singletons `{p}` for `p ∈ A`. -/
theorem shannonSlice_eq_sum_atoms {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) (P : PMF Ω) (A : Set (Atom n)) :
    shannonSlice x P A = ∑ p ∈ (Set.toFinite A).toFinset, shannonSlice x P {p} :=
  (shannonSlice_isGroupValuedMeasure x P).eq_sum_singletons A

private lemma iterCR_eq_interactionInfo {Ω : Type*} [Countable Ω] :
    ∀ {q : ℕ} (Y : Fin (q + 1) → RVClass Ω),
      iterCR shannonEntropyFun Y = interactionInfo Y
  | 0, _ => rfl
  | _ + 1, Y => by
    rw [iterCR_succ, interactionInfo_succ, iterCR_eq_interactionInfo (Fin.init Y)]

/-- Evaluation of `shannonSlice` on `((⋂ k, unionDisk (L k)) \ unionDisk J)` as conditional
interaction information (`thm:hu_kuo_ting_generalized`, `eq:slice_function`). -/
theorem shannonSlice_eq_iterCR {Ω : Type*} [Countable Ω] {n q : ℕ}
    (x : Fin n → RVClass Ω) (P : PMF Ω) (J : Finset (Fin n))
    (L : Fin (q + 1) → Finset (Fin n)) :
    shannonSlice x P ((⋂ k, unionDisk (L k)) \ unionDisk J) =
      condInteractionInfo (finsetProd x J) (fun k ↦ finsetProd x (L k)) P := by
  rw [shannonSlice_def, huMeasure_eq_iterCR shannonEntropyFun_chainRule isIdempotentElem_rvClass,
    iterCR_eq_interactionInfo, condInteractionInfo_def]

private lemma restrictedPMFFun_sub_apply {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (f g : RestrictedPMFFun Ω r R) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    (f - g) t = f t - g t := rfl

private lemma restrictedPMFFun_zsmul_apply {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (k : ℤ) (f : RestrictedPMFFun Ω r R) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    (k • f) t = (k : ℝ) * f t := rfl

private lemma restrictedPMFFun_sum_apply {Ω ι : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (s : Finset ι) (f : ι → RestrictedPMFFun Ω r R)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma measurablePMFFun_zsmul_apply {Ω : Type*} (k : ℤ) (f : MeasurablePMFFun Ω)
    (p : PMF Ω) : (k • f) p = (k : ℝ) * f p := rfl

private lemma huMeasure_restrictFun_shannonTupleFun_apply {Ω : Type*} [Countable Ω] {n : ℕ}
    {R : PMFTuple Ω 0 → Prop} (x : Fin n → RVClass Ω) (A : Set (Atom n))
    (t : { t : PMFTuple Ω 0 // t ∈ acSet Ω 0 ∧ R t }) :
    (huMeasure (restrictFun (x := x) R shannonTupleFun)
      (fun i ↦ rvSubmonoid_gen x i) A) t = shannonSlice x t.1.1 A := by
  have hprod : ∀ S : Finset (Fin n),
      (finsetProd (fun i ↦ rvSubmonoid_gen x i) S).1 = finsetProd x S := fun S ↦ by
    simp [finsetProd_def]
  rw [shannonSlice_def, huMeasure_def, huMeasure_def, restrictedPMFFun_sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [huAtomVal_def, restrictedPMFFun_sum_apply, restrictedPMFFun_zsmul_apply,
    restrictedPMFFun_sub_apply, restrictFun_apply, shannonTupleFun_apply_eq, hprod,
    sum_apply, measurablePMFFun_zsmul_apply, sub_apply]

private lemma measurableSet_pIndep_pmf {Ω : Type*} [Countable Ω] (u v w : RVClass Ω) :
    @MeasurableSet _ (pmfMeasurableSpace Ω) { P : PMF Ω | PIndep P u v w } := by
  let _ := pmfMeasurableSpace Ω
  let _ := u.fintypeQuot; let _ := v.fintypeQuot; let _ := w.fintypeQuot
  have h_eq : { P : PMF Ω | PIndep P u v w } =
      ⋂ (a : Quotient u.rel) (b : Quotient v.rel) (c : Quotient w.rel),
        { P : PMF Ω | (P.map (fun ω ↦ ((u.proj ω, v.proj ω), w.proj ω)) ((a, b), c)).toReal *
            (P.map w.proj c).toReal - (P.map (fun ω ↦ (u.proj ω, w.proj ω)) (a, c)).toReal *
            (P.map (fun ω ↦ (v.proj ω, w.proj ω)) (b, c)).toReal = 0 } := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, pIndep_iff, pIndepFun_iff, sub_eq_zero]
    refine forall₃_congr fun a b c ↦ ?_
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  rw [h_eq]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun c ↦ ?_
  exact (((measurable_pmf_map_eval _ ((a, b), c)).mul (measurable_pmf_map_eval _ c)).sub
    ((measurable_pmf_map_eval _ (a, c)).mul (measurable_pmf_map_eval _ (b, c))))
    (measurableSet_singleton (0 : ℝ))

private lemma measurableSet_isPFCMI {Ω : Type*} [Countable Ω] {n q : ℕ}
    (x : Fin n → RVClass Ω) (K : CondPartition n q) :
    @MeasurableSet _ (pmfMeasurableSpace Ω) { P : PMF Ω | IsPFCMI P x K } := by
  let _ := pmfMeasurableSpace Ω
  have h_eq : { P : PMF Ω | IsPFCMI P x K } =
      ⋂ i : Fin q, { P : PMF Ω |
        PIndep P (finsetProd x (K.L i))
          (finsetProd (fun j ↦ finsetProd x (K.L j)) (Finset.univ.erase i))
          (finsetProd x K.J) } := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isPFCMI_iff, isFCMI_iff, isCondMutIndep_iff]
  rw [h_eq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_pIndep_pmf _ _ _

/-- Slice characterization of probabilistic full conditional mutual independence ($P$-FCMI)
(`thm:charac_probabilistic_fcmis`): `K` induces a $P$-FCMI iff `shannonSlice x P {p} = 0` for all
atoms `p ∈ condPartImage K`. -/
theorem isPFCMI_iff_forall_shannonSlice {Ω : Type*} [Countable Ω] {n q : ℕ}
    (P : PMF Ω) (x : Fin n → RVClass Ω) (K : CondPartition n q) :
    IsPFCMI P x K ↔ ∀ p ∈ condPartImage K, shannonSlice x P {p} = 0 := by
  constructor
  · intro hK
    let R : PMFTuple Ω 0 → Prop := fun t ↦ IsPFCMI t.1 x K
    have hR : IsStableProp x 0 R := by
      let _ := pmfTupleMeasurableSpace Ω 0
      refine ⟨?_, fun t ht I r hr ↦ ht.fiberCond I hr⟩
      have h_eq : { t : PMFTuple Ω 0 | R t } =
          (fun t : PMFTuple Ω 0 ↦ t.1) ⁻¹' { P' : PMF Ω | IsPFCMI P' x K } := rfl
      rw [h_eq]
      exact (measurableSet_isPFCMI x K).preimage (measurable_pmfTuple_fst Ω 0)
    let _ := restrictedDistribMulAction hR
    have hF : IsChainRule (restrictFun (x := x) R shannonTupleFun) :=
      restrictFun_isChainRule hR shannonTupleFun_chainRule
    have hFCMI_res : IsFCMI (fIndep (restrictFun (x := x) R shannonTupleFun))
        (fun i ↦ rvSubmonoid_gen x i) K := by
      rw [isFCMI_iff, isCondMutIndep_iff]
      intro i
      rw [fIndep_iff]
      ext t
      let a : rvSubmonoid x := finsetProd (fun j ↦ rvSubmonoid_gen x j) (K.L i)
      let b : rvSubmonoid x :=
        finsetProd (fun k ↦ finsetProd (fun j ↦ rvSubmonoid_gen x j) (K.L k))
          (Finset.univ.erase i)
      let c : rvSubmonoid x := finsetProd (fun j ↦ rvSubmonoid_gen x j) K.J
      have ha1 : a.1 = finsetProd x (K.L i) := by simp [a, finsetProd_def]
      have hb1 : b.1 = finsetProd (fun k ↦ finsetProd x (K.L k)) (Finset.univ.erase i) := by
        simp [b, finsetProd_def]
      have hc1 : c.1 = finsetProd x K.J := by simp [c, finsetProd_def]
      have hsmul_apply : ∀ (z : rvSubmonoid x) (w : rvSubmonoid x),
          (z • restrictFun (x := x) R shannonTupleFun w) t =
            (z.1 • shannonEntropyFun w.1) t.1.1 := fun z w ↦ by
        change restrictedKernelAction hR (MultiplicativeKernel.avg 0) z
          (restrictFun (x := x) R shannonTupleFun w) t = _
        rw [restrictedKernelAction_eq_of_extension hR (MultiplicativeKernel.avg 0) z
          (restrictFun (x := x) R shannonTupleFun w) (shannonTupleFun w.1) rfl t]
        have hlift :
            (z.1 • shannonTupleFun w.1) = liftFstMeasAC 0 (z.1 • shannonEntropyFun w.1) := by
          rw [shannonTupleFun_def, liftFstMeasAC_smul]
        exact congrArg (fun f : MeasACFun Ω 0 ↦ f ⟨t.1, t.2.1⟩) hlift
      change (c • iterCR (restrictFun (x := x) R shannonTupleFun) ![a, b]) t =
        (0 : RestrictedPMFFun Ω 0 R) t
      rw [iterCR_two, smul_sub, ← mul_smul, restrictedPMFFun_sub_apply, hsmul_apply c a,
        hsmul_apply (c * b) a, Submonoid.coe_mul, mul_smul, ← sub_apply, ← smul_sub,
        ← interactionInfo_two, ← condInteractionInfo_def, ha1, hb1, hc1,
        restrictedPMFFun_zero_apply]
      have hi_ind : PIndep t.1.1 (finsetProd x (K.L i))
          (finsetProd (fun k ↦ finsetProd x (K.L k)) (Finset.univ.erase i))
          (finsetProd x K.J) :=
        (isCondMutIndep_iff.mp (isFCMI_iff.mp (isPFCMI_iff.mp t.2.2))) i
      exact (pIndep_iff_condInteractionInfo_eq_zero t.1.1 _ _ _).mp hi_ind
    have hatoms := (isFCMI_fIndep_iff_forall_atom hF (isIdempotentElem_rvSubmonoid x)
      (fun i ↦ rvSubmonoid_gen x i) K).mp hFCMI_res
    let tP : { t : PMFTuple Ω 0 // t ∈ acSet Ω 0 ∧ R t } :=
      ⟨(P, Fin.elim0), fun i ↦ Fin.elim0 i, hK⟩
    intro p hp
    have hp0 := congrArg (fun f : RestrictedPMFFun Ω 0 R ↦ f tP) (hatoms p hp)
    rw [huMeasure_restrictFun_shannonTupleFun_apply, restrictedPMFFun_zero_apply] at hp0
    exact hp0
  · intro hslice
    rw [isPFCMI_iff, isFCMI_iff, isCondMutIndep_iff]
    intro i
    rw [pIndep_iff_condInteractionInfo_eq_zero]
    let Lrest : Finset (Fin n) := (Finset.univ.erase i).biUnion K.L
    have hprod_rest : finsetProd (fun j ↦ finsetProd x (K.L j)) (Finset.univ.erase i) =
        finsetProd x Lrest := by
      rw [finsetProd_def]
      exact (finsetProd_biUnion isIdempotentElem_rvClass x (Finset.univ.erase i) K.L).symm
    rw [hprod_rest]
    let L : Fin 2 → Finset (Fin n) := ![K.L i, Lrest]
    have hLvec : (fun k : Fin 2 ↦ finsetProd x (L k)) =
        ![finsetProd x (K.L i), finsetProd x Lrest] := by
      funext k; fin_cases k <;> rfl
    have hci : condInteractionInfo (finsetProd x K.J)
        ![finsetProd x (K.L i), finsetProd x Lrest] P =
        shannonSlice x P ((⋂ k, unionDisk (L k)) \ unionDisk K.J) := by
      rw [shannonSlice_eq_iterCR, hLvec]
    rw [hci, shannonSlice_eq_sum_atoms]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpA := (Set.toFinite ((⋂ k, unionDisk (L k)) \ unionDisk K.J)).mem_toFinset.mp hp
    simp only [Set.mem_sdiff, Set.mem_iInter, Fin.forall_fin_two, L, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_unionDisk_iff, not_exists, not_and] at hpA
    obtain ⟨⟨⟨a, haL, hap⟩, ⟨b, hbL, hbp⟩⟩, hnotJ⟩ := hpA
    simp only [Lrest, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hbL
    obtain ⟨j, hji, hbj⟩ := hbL
    classical
    let I : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ (p.supp ∩ K.L k).Nonempty
    let W : Fin q → Finset (Fin n) := fun k ↦ p.supp ∩ K.L k
    have hiI : i ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, Finset.mem_inter.mpr ⟨hap, haL⟩⟩⟩
    have hjI : j ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, Finset.mem_inter.mpr ⟨hbp, hbj⟩⟩⟩
    have hIcard : 2 ≤ I.card := Finset.one_lt_card.mpr ⟨i, hiI, j, hjI, hji.symm⟩
    have hW : ∀ k ∈ I, (W k).Nonempty ∧ W k ⊆ K.L k := fun k hk ↦
      ⟨(Finset.mem_filter.mp hk).2, Finset.inter_subset_right⟩
    have hsupp : p.supp = I.biUnion W := by
      ext v
      simp only [Finset.mem_biUnion, I, W, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · intro hv
        have hvU := K.union_LUnion_eq_univ ▸ Finset.mem_univ v
        rcases Finset.mem_union.mp hvU with hvJ | hvL
        · exact absurd hv (hnotJ v hvJ)
        · rw [CondPartition.LUnion_def] at hvL
          obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hvL
          exact ⟨k, ⟨v, Finset.mem_inter.mpr ⟨hv, hvk⟩⟩, hv, hvk⟩
      · rintro ⟨_, _, hv, _⟩
        exact hv
    exact hslice p (mem_condPartImage_iff.mpr ⟨I, W, hIcard, hW, hsupp⟩)

/-- Yeung's slice characterization of $P$-Markov random fields (`thm:charac_proba_mrfs`):
`IsPMRF P G x` iff `shannonSlice x P {p} = 0` for all atoms `p` disconnected wrt `G`. -/
theorem isPMRF_iff_forall_shannonSlice {Ω : Type*} [Countable Ω] {n : ℕ}
    (P : PMF Ω) (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) :
    IsPMRF P G x ↔ ∀ p : Atom n, IsDisconnectedAtom G p → shannonSlice x P {p} = 0 := by
  constructor
  · intro hPMRF
    let R := mrfProp G x 0
    have hR : IsStableProp x 0 R := isStableProp_mrfProp G x 0
    let _ := restrictedDistribMulAction hR
    have hMRF_res : IsSeparoidMRF G (fIndep (restrictFun (x := x) R shannonTupleFun))
        (fun i ↦ rvSubmonoid_gen x i) :=
      isFMRF_restrictFun_shannonTupleFun G x hR fun _ _ h ↦ h
    have hatoms := (isFMRF_iff_forall_disconnectedAtom
      (restrictFun_isChainRule hR shannonTupleFun_chainRule)
      (isIdempotentElem_rvSubmonoid x) G (fun i ↦ rvSubmonoid_gen x i)).mp hMRF_res
    let tP : { t : PMFTuple Ω 0 // t ∈ acSet Ω 0 ∧ R t } :=
      ⟨(P, Fin.elim0), fun i ↦ Fin.elim0 i, ⟨hPMRF, fun i ↦ Fin.elim0 i⟩⟩
    intro p hp
    have hp0 := congrArg (fun f : RestrictedPMFFun Ω 0 R ↦ f tP) (hatoms p hp)
    rw [huMeasure_restrictFun_shannonTupleFun_apply, restrictedPMFFun_zero_apply] at hp0
    exact hp0
  · intro hslice
    rw [isPMRF_iff_cutset_fcmi]
    intro U _
    rw [isPFCMI_iff_forall_shannonSlice]
    intro p hp
    exact hslice p (isDisconnectedAtom_of_mem_condPartImage G U hp)

/-- Slice characterization of $P$-Markov chains (`cor:Markov_Chain_Charac_proba`):
`IsPMarkovChain P x` iff `shannonSlice x P {p} = 0` for all non-interval atoms `p`. -/
theorem isPMarkovChain_iff_non_interval_shannonSlice {Ω : Type*} [Countable Ω] {n : ℕ}
    (P : PMF Ω) (x : Fin n → RVClass Ω) :
    IsPMarkovChain P x ↔
      ∀ p : Atom n, ¬ IsIntervalFinset p.supp → shannonSlice x P {p} = 0 := by
  rw [isPMarkovChain_iff_isPMRF, isPMRF_iff_forall_shannonSlice]
  exact forall_congr' fun p ↦ by rw [isDisconnectedAtom_pathGraph_iff]

/-- Nonnegativity of degree-2 conditional interaction information
`0 ≤ condInteractionInfo z ![x, y] P`. -/
theorem condInteractionInfo_two_nonneg {Ω : Type*} [Countable Ω]
    (P : PMF Ω) (x y z : RVClass Ω) :
    0 ≤ condInteractionInfo z ![x, y] P := by
  let _ : MeasurableSpace Ω := ⊤
  let _ := x.fintypeQuot; let _ := y.fintypeQuot; let _ := z.fintypeQuot
  let _ : MeasurableSpace (Quotient x.rel) := ⊤
  let _ : MeasurableSpace (Quotient y.rel) := ⊤
  let _ : MeasurableSpace (Quotient z.rel) := ⊤
  have _ : MeasurableSingletonClass (Quotient x.rel) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Quotient y.rel) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Quotient z.rel) := ⟨fun _ ↦ trivial⟩
  have hx : Measurable x.proj := fun _ _ ↦ trivial
  have hy : Measurable y.proj := fun _ _ ↦ trivial
  have hz : Measurable z.proj := fun _ _ ↦ trivial
  have hci : condInteractionInfo z ![x, y] P =
      InformationTheory.condMutualInfoRVReal x.proj y.proj z.proj P.toMeasure := by
    conv_lhs => rw [← RVClass.ofFun_proj x, ← RVClass.ofFun_proj y, ← RVClass.ofFun_proj z]
    exact condInteractionInfo_two_eq_condMutualInfoRVReal hx hy hz P
  rw [hci]
  exact InformationTheory.condMutualInfoRVReal_nonneg hx.aemeasurable hy.aemeasurable
    hz.aemeasurable

/-- **Data processing inequality** (`cor:data_processing_in`): if `x₁ → x₂ → x₃` is a
$P$-Markov chain, then `interactionInfo ![x₁, x₃] P ≤ interactionInfo ![x₁, x₂] P`. -/
theorem data_processing_inequality {Ω : Type*} [Countable Ω] (P : PMF Ω)
    {x₁ x₂ x₃ : RVClass Ω} (hMC : IsPMarkovChain P ![x₁, x₂, x₃]) :
    interactionInfo ![x₁, x₃] P ≤ interactionInfo ![x₁, x₂] P := by
  let x : Fin 3 → RVClass Ω := ![x₁, x₂, x₃]
  have h12 : interactionInfo ![x₁, x₂] P = shannonSlice x P (disk 0 ∩ disk 1) := by
    have h := shannonSlice_eq_iterCR x P ∅ ![{0}, {1}]
    have hinter : (⋂ k : Fin 2, unionDisk (![{0}, {1}] k)) \ unionDisk (∅ : Finset (Fin 3)) =
        disk 0 ∩ disk 1 := by
      ext p; simp [Fin.forall_fin_two]
    have hvec : (fun k : Fin 2 ↦ finsetProd x (![{0}, {1}] k)) = ![x₁, x₂] := by
      funext k; fin_cases k <;> simp [x]
    rw [hinter, finsetProd_empty, hvec, condInteractionInfo_def, one_smul] at h
    exact h.symm
  have h13 : interactionInfo ![x₁, x₃] P = shannonSlice x P (disk 0 ∩ disk 2) := by
    have h := shannonSlice_eq_iterCR x P ∅ ![{0}, {2}]
    have hinter : (⋂ k : Fin 2, unionDisk (![{0}, {2}] k)) \ unionDisk (∅ : Finset (Fin 3)) =
        disk 0 ∩ disk 2 := by
      ext p; simp [Fin.forall_fin_two]
    have hvec : (fun k : Fin 2 ↦ finsetProd x (![{0}, {2}] k)) = ![x₁, x₃] := by
      funext k; fin_cases k <;> simp [x]
    rw [hinter, finsetProd_empty, hvec, condInteractionInfo_def, one_smul] at h
    exact h.symm
  have h12_3 : condInteractionInfo x₃ ![x₁, x₂] P =
      shannonSlice x P ((disk 0 ∩ disk 1) \ disk 2) := by
    have h := shannonSlice_eq_iterCR x P {2} ![{0}, {1}]
    have hinter : (⋂ k : Fin 2, unionDisk (![{0}, {1}] k)) \ unionDisk ({2} : Finset (Fin 3)) =
        (disk 0 ∩ disk 1) \ disk 2 := by
      ext p; simp [Fin.forall_fin_two]
    have hvec : (fun k : Fin 2 ↦ finsetProd x (![{0}, {1}] k)) = ![x₁, x₂] := by
      funext k; fin_cases k <;> simp [x]
    rw [hinter, finsetProd_singleton, hvec] at h
    exact h.symm
  let p02 : Atom 3 := ⟨{0, 2}, Finset.insert_nonempty 0 {2}⟩
  have hp02_non : ¬ IsIntervalFinset p02.supp := by
    intro hint
    have h1 : (1 : Fin 3) ∈ p02.supp := hint 0 1 2 (by simp [p02]) (by simp [p02])
      (by decide) (by decide)
    simp [p02] at h1
  have hp02_zero : shannonSlice x P {p02} = 0 :=
    (isPMarkovChain_iff_non_interval_shannonSlice P x).mp hMC p02 hp02_non
  let D123 : Set (Atom 3) := (disk 0 ∩ disk 1) ∩ disk 2
  have hunion13 : D123 ∪ {p02} = disk 0 ∩ disk 2 := by
    ext p
    simp only [D123, p02, Set.mem_union, Set.mem_inter_iff, mem_disk_iff, Set.mem_singleton_iff,
      Atom.ext_iff]
    constructor
    · rintro (⟨⟨h0, _⟩, h2⟩ | h)
      · exact ⟨h0, h2⟩
      · rw [h]; exact ⟨by decide, by decide⟩
    · rintro ⟨h0, h2⟩
      by_cases h1 : (1 : Fin 3) ∈ p.supp
      · exact Or.inl ⟨⟨h0, h1⟩, h2⟩
      · right
        ext k
        fin_cases k <;> simp [h0, h1, h2]
  have hdisj13 : Disjoint D123 {p02} := by
    rw [Set.disjoint_right]
    rintro p rfl hmem
    exact (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))) hmem.1.2
  have hslice13 : shannonSlice x P (disk 0 ∩ disk 2) = shannonSlice x P D123 := by
    rw [← hunion13, (shannonSlice_isGroupValuedMeasure x P) hdisj13, hp02_zero, add_zero]
  have hunion12 : D123 ∪ ((disk 0 ∩ disk 1) \ disk 2) = disk 0 ∩ disk 1 := by
    ext p; simp only [D123, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj12 : Disjoint D123 ((disk 0 ∩ disk 1) \ disk 2) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hp2.2 hp1.2
  have hdecomp : interactionInfo ![x₁, x₂] P =
      interactionInfo ![x₁, x₃] P + condInteractionInfo x₃ ![x₁, x₂] P := by
    rw [h12, ← hunion12, (shannonSlice_isGroupValuedMeasure x P) hdisj12, ← hslice13, ← h13,
      ← h12_3]
  linarith [condInteractionInfo_two_nonneg P x₁ x₂ x₃]

/-- Representative-level **Data Processing Inequality** (`cor:data_processing_in`) for finite-valued
measurable random variables `X₁, X₂, X₃` forming a $P$-Markov chain:
`mutualInfoRV X₁ X₃ P.toMeasure ≤ mutualInfoRV X₁ X₂ P.toMeasure`. -/
theorem data_processing_inequality_ofFun {Ω E₁ E₂ E₃ : Type*} [Countable Ω] [MeasurableSpace Ω]
    [Finite E₁] [Finite E₂] [Finite E₃]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace E₃]
    [MeasurableSingletonClass E₁] [MeasurableSingletonClass E₂] [MeasurableSingletonClass E₃]
    (P : PMF Ω) {X₁ : Ω → E₁} {X₂ : Ω → E₂} {X₃ : Ω → E₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃)
    (hMC : IsPMarkovChain P ![RVClass.ofFun X₁, RVClass.ofFun X₂, RVClass.ofFun X₃]) :
    InformationTheory.mutualInfoRV X₁ X₃ P.toMeasure ≤
      InformationTheory.mutualInfoRV X₁ X₂ P.toMeasure := by
  have hle : (InformationTheory.mutualInfoRV X₁ X₃ P.toMeasure).toReal ≤
      (InformationTheory.mutualInfoRV X₁ X₂ P.toMeasure).toReal := by
    rw [← interactionInfo_two_eq_mutualInfoRV hX₁ hX₃ P,
      ← interactionInfo_two_eq_mutualInfoRV hX₁ hX₂ P]
    exact data_processing_inequality P hMC
  exact (ENNReal.toReal_le_toReal
    (InformationTheory.mutualInfoRV_ne_top_of_fintype X₁ X₃ P.toMeasure)
    (InformationTheory.mutualInfoRV_ne_top_of_fintype X₁ X₂ P.toMeasure)).mp hle

end SlicesAndDataProcessing

end Papers.arxiv_2407_02134
