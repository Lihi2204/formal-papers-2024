module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Zijian Deng, "A simple proof of
   the existence of complete bipartite graph immersion in graphs with independence number two",
   arXiv:2412.04522, https://arxiv.org/abs/2412.04522. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphImmersion.Basic
public import PaperLib.Combinatorics.GraphImmersion.Biclique
public import PaperLib.Combinatorics.GraphImmersion.Clique

/-!
# Section 2 (Part I): Minimal Counterexamples, $\alpha$-Criticality, and Partition Bounds

Formalizes the first half of Section 2 of Rong Chen and Zijian Deng, *"A simple proof of the
existence of complete bipartite graph immersion in graphs with independence number two"*
(`arXiv:2412.04522`):

1. **$\alpha$-critical graphs**: `IsAlphaCritical`, `_def`/`_iff`, spanning $\alpha$-critical
   reduction (`exists_spanning_isAlphaCritical_le`), anti-complete third-vertex witness
   (`IsAlphaCritical.exists_antiComplete_of_adj`), and positive/negative witnesses on
   `cycleGraph 5` and `pathGraph 3`.
2. **Minimal biclique-immersion counterexamples**: `IsBicliqueCounterexample`,
   `IsMinBicliqueCounterexample`, spanning $\alpha$-critical minimal counterexample extraction
   (`exists_isMinBicliqueCounterexample_isAlphaCritical`), smaller-graph immersion transfer
   (`IsMinBicliqueCounterexample.hasImmersion_completeBipartiteGraph_of_card_lt`), and **Claim 2.1**
   (`odd_order_of_isMinBicliqueCounterexample`: $n \ge 4\ell - 1$ is odd).
3. **Common-neighbor bound (Claim 2.2)**: `two_le_ell_of_isMinBicliqueCounterexample` and
   `ncard_commonNeighbor_le_of_not_adj` proving $2 \le \ell$ and
   $|N(u) \cap N(v)| \le \ell - 2$ for every non-adjacent pair $\{u, v\}$.
4. **Non-adjacent pair partition and Claims 2.3–2.4**: `pairCommonNeighbors`, `pairLeftPart`,
   `pairRightPart`, `completeSubset`, `nonCompleteSubset`, partition/clique/completeness lemmas,
   **Claim 2.3** (`nonNeighbors_nonempty_of_mem_commonNeighbors`), and **Claim 2.4**
   (`ncard_neighborPartition_bounds`).

## Main declarations

* `Papers.arxiv_2412_04522.IsAlphaCritical`,
  `Papers.arxiv_2412_04522.exists_spanning_isAlphaCritical_le`,
  `Papers.arxiv_2412_04522.IsAlphaCritical.exists_antiComplete_of_adj`.
* `Papers.arxiv_2412_04522.IsBicliqueCounterexample`,
  `Papers.arxiv_2412_04522.IsMinBicliqueCounterexample`,
  `Papers.arxiv_2412_04522.exists_isMinBicliqueCounterexample_isAlphaCritical`,
  `Papers.arxiv_2412_04522.odd_order_of_isMinBicliqueCounterexample`.
* `Papers.arxiv_2412_04522.two_le_ell_of_isMinBicliqueCounterexample`,
  `Papers.arxiv_2412_04522.ncard_commonNeighbor_le_of_not_adj`.
* `Papers.arxiv_2412_04522.pairCommonNeighbors`, `Papers.arxiv_2412_04522.pairLeftPart`,
  `Papers.arxiv_2412_04522.pairRightPart`, `Papers.arxiv_2412_04522.completeSubset`,
  `Papers.arxiv_2412_04522.nonCompleteSubset`,
  `Papers.arxiv_2412_04522.nonNeighbors_nonempty_of_mem_commonNeighbors`,
  `Papers.arxiv_2412_04522.ncard_neighborPartition_bounds`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
* Line 206 (`minimal counterexample`) — `IsBicliqueCounterexample`,
  `IsMinBicliqueCounterexample`.
* Lines 210–218 (`Claim \ref{claim0}`) — `odd_order_of_isMinBicliqueCounterexample`.
* Lines 221–232 (`Claim \ref{claim1}`) — `two_le_ell_of_isMinBicliqueCounterexample`,
  `ncard_commonNeighbor_le_of_not_adj`.
* Line 240 (`$\alpha$-critical` assumption) — `IsAlphaCritical`,
  `exists_spanning_isAlphaCritical_le`, `IsAlphaCritical.exists_antiComplete_of_adj`.
* Lines 243–246 (`pair partition`) — `pairCommonNeighbors`, `pairLeftPart`, `pairRightPart`,
  `completeSubset`, `nonCompleteSubset`.
* Lines 248–254 (`Claim \ref{claim2}`) — `nonNeighbors_nonempty_of_mem_commonNeighbors`.
* Lines 256–266 (`Claim \ref{claim3}`) — `ncard_neighborPartition_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04522

open SimpleGraph

/-! ### 1. $\alpha$-Critical Graphs and Anti-Complete Witnesses -/

section AlphaCritical

variable {V : Type*}

/-- A simple graph `G` is **$\alpha$-critical** if deleting any single edge `e ∈ G.edgeSet`
strictly increases its independence number: `G.indepNum < (G.deleteEdges {e}).indepNum`. -/
def IsAlphaCritical (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, G.indepNum < (G.deleteEdges {e}).indepNum

lemma isAlphaCritical_def (G : SimpleGraph V) :
    IsAlphaCritical G = (∀ e ∈ G.edgeSet, G.indepNum < (G.deleteEdges {e}).indepNum) := rfl

@[simp, grind =]
lemma isAlphaCritical_iff (G : SimpleGraph V) :
    IsAlphaCritical G ↔ ∀ e ∈ G.edgeSet, G.indepNum < (G.deleteEdges {e}).indepNum := Iff.rfl

private lemma indepNum_anti [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₂.indepNum ≤ G₁.indepNum := by
  obtain ⟨s, hs⟩ := G₂.exists_isNIndepSet_indepNum
  have hind : G₁.IsIndepSet (s : Set V) := fun a ha b hb hab hadj ↦
    hs.isIndepSet ha hb hab (hle hadj)
  simpa [hs.card_eq] using hind.card_le_indepNum

private lemma eq_top_of_indepNum_le_one_ac [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 1) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hna
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have h2 : 2 ≤ G.indepNum := by
    simpa [Finset.card_pair hne] using hind.card_le_indepNum
  omega

private lemma deleteEdges_singleton_adj {V : Type*} (G : SimpleGraph V) (u v a b : V) :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  rw [deleteEdges_adj, Set.mem_singleton_iff]

/-- Every finite simple graph `G` admits a spanning $\alpha$-critical subgraph `H ≤ G` with
`H.indepNum = G.indepNum`. -/
theorem exists_spanning_isAlphaCritical_le [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.indepNum = G.indepNum ∧ IsAlphaCritical H := by
  classical
  have hind : ∀ m : ℕ, ∀ H : SimpleGraph V,
      H.edgeSet.ncard = m → H ≤ G → H.indepNum = G.indepNum →
      ∃ H' : SimpleGraph V, H' ≤ G ∧ H'.indepNum = G.indepNum ∧ IsAlphaCritical H' := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H hm hle hα
      by_cases hcrit : IsAlphaCritical H
      · exact ⟨H, hle, hα, hcrit⟩
      simp only [isAlphaCritical_iff, not_forall, not_lt] at hcrit
      rcases hcrit with ⟨e, he, hle_ind⟩
      let H₁ := H.deleteEdges {e}
      have hH₁_le : H₁ ≤ H := deleteEdges_le {e}
      have hα_ge : H.indepNum ≤ H₁.indepNum := indepNum_anti hH₁_le
      have hα₁ : H₁.indepNum = G.indepNum := by
        have hle' : H₁.indepNum ≤ H.indepNum := hle_ind
        omega
      have hss : H₁.edgeSet ⊂ H.edgeSet := by
        refine ⟨edgeSet_mono hH₁_le, fun hsub ↦ ?_⟩
        have he₁ : e ∈ H₁.edgeSet := hsub he
        rcases e with ⟨x, y⟩
        rw [mem_edgeSet, deleteEdges_singleton_adj] at he₁
        exact he₁.2 rfl
      have hlt : H₁.edgeSet.ncard < m :=
        hm ▸ Set.ncard_lt_ncard hss (Set.toFinite H.edgeSet)
      exact ih H₁.edgeSet.ncard hlt H₁ rfl (hH₁_le.trans hle) hα₁
  exact hind G.edgeSet.ncard G rfl le_rfl rfl

/-- In a finite $\alpha$-critical graph `G` with `G.indepNum = 2`, every edge `G.Adj u v` admits a
vertex `z ∉ {u, v}` anti-complete to `{u, v}`. -/
theorem IsAlphaCritical.exists_antiComplete_of_adj [Finite V] {G : SimpleGraph V}
    (hcrit : IsAlphaCritical G) (hα : G.indepNum = 2) {u v : V} (hadj : G.Adj u v) :
    ∃ z : V, z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z := by
  classical
  have hlt : 2 < (G.deleteEdges {s(u, v)}).indepNum := hα ▸ hcrit s(u, v) hadj
  obtain ⟨I, hI⟩ := (G.deleteEdges {s(u, v)}).exists_isNIndepSet_indepNum
  have hcard : 3 ≤ I.card := by rw [hI.card_eq]; omega
  have hu_mem : u ∈ I := by
    by_contra hu
    have hind : G.IsIndepSet (I : Set V) := fun a ha b hb hab hadj_ab ↦ by
      refine hI.isIndepSet ha hb hab ((deleteEdges_singleton_adj G u v a b).mpr ⟨hadj_ab, ?_⟩)
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu ha
      · exact hu hb
    have := hind.card_le_indepNum
    omega
  have hv_mem : v ∈ I := by
    by_contra hv
    have hind : G.IsIndepSet (I : Set V) := fun a ha b hb hab hadj_ab ↦ by
      refine hI.isIndepSet ha hb hab ((deleteEdges_singleton_adj G u v a b).mpr ⟨hadj_ab, ?_⟩)
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hv hb
      · exact hv ha
    have := hind.card_le_indepNum
    omega
  have hne : (I \ {u, v}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : I ⊆ {u, v} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle2 : ({u, v} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have := (Finset.card_le_card hsub).trans hle2
    omega
  obtain ⟨z, hz⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  refine ⟨z, hz.2.1, hz.2.2, fun huz ↦ ?_, fun hvz ↦ ?_⟩
  · refine hI.isIndepSet hu_mem hz.1 (Ne.symm hz.2.1)
      ((deleteEdges_singleton_adj G u v u z).mpr ⟨huz, ?_⟩)
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, hzu⟩
    · exact hz.2.2 rfl
    · exact hz.2.1 hzu
  · refine hI.isIndepSet hv_mem hz.1 (Ne.symm hz.2.2)
      ((deleteEdges_singleton_adj G u v v z).mpr ⟨hvz, ?_⟩)
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, hzv⟩
    · exact hz.2.2 rfl
    · exact hz.2.1 hzv

/-- Positive benchmark: `cycleGraph 5` is $\alpha$-critical. -/
theorem isAlphaCritical_cycleGraph_five : IsAlphaCritical (cycleGraph 5) := by
  have hα : (cycleGraph 5).indepNum = 2 := indepNum_cycleGraph_five
  have hwit : ∀ u v : Fin 5, (cycleGraph 5).Adj u v →
      ∃ w : Fin 5, w ≠ u ∧ w ≠ v ∧ ¬ (cycleGraph 5).Adj u w ∧ ¬ (cycleGraph 5).Adj v w := by
    decide
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at he
  obtain ⟨w, hwu, hwv, hnuw, hnvw⟩ := hwit u v he
  have hne : u ≠ v := he.ne
  have hind : ((cycleGraph 5).deleteEdges {s(u, v)}).IsIndepSet
      (({u, v, w} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rw [deleteEdges_singleton_adj] at hadj
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · exact hadj.2 rfl
    · exact hnuw hadj.1
    · exact hadj.2 Sym2.eq_swap
    · exact hab rfl
    · exact hnvw hadj.1
    · exact hnuw hadj.1.symm
    · exact hnvw hadj.1.symm
    · exact hab rfl
  have hcard : ({u, v, w} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hwu]), Finset.card_pair (Ne.symm hwv)]
  have h3 : 3 ≤ ((cycleGraph 5).deleteEdges {s(u, v)}).indepNum :=
    hcard ▸ hind.card_le_indepNum
  omega

/-- Negative benchmark: `pathGraph 3` is not $\alpha$-critical (`indepNum = 2`, and deleting edge
`{0, 1}` still leaves edge `{1, 2}`, keeping `indepNum = 2`). -/
theorem not_isAlphaCritical_pathGraph_three : ¬ IsAlphaCritical (pathGraph 3) := by
  intro hcrit
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have hind2 : (pathGraph 3).IsIndepSet (({(0 : Fin 3), 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact absurd hadj (by decide)
    · exact absurd hadj.symm (by decide)
    · exact hab rfl
  have hα_ge : 2 ≤ (pathGraph 3).indepNum := by
    simpa [Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)] using hind2.card_le_indepNum
  have hlt : 2 < ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}).indepNum :=
    lt_of_le_of_lt hα_ge (hcrit s(0, 1) h01)
  obtain ⟨I, hI⟩ := ((pathGraph 3).deleteEdges {s((0 : Fin 3), 1)}).exists_isNIndepSet_indepNum
  have hcard : I.card = 3 := by
    have hle : I.card ≤ 3 := by simpa using I.card_le_univ
    rw [hI.card_eq] at hle ⊢
    omega
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
  have h1 : (1 : Fin 3) ∈ I := hIuniv ▸ Finset.mem_univ 1
  have h2 : (2 : Fin 3) ∈ I := hIuniv ▸ Finset.mem_univ 2
  refine hI.isIndepSet h1 h2 (by decide) ((deleteEdges_singleton_adj _ _ _ _ _).mpr ⟨h12, ?_⟩)
  decide

end AlphaCritical

/-! ### 2. Minimal Counterexamples and Claim 2.1 (`odd_order_of_isMinBicliqueCounterexample`) -/

section MinimalCounterexample

/-- A pair `(G, ℓ)` on a finite vertex type `V` is a **biclique-immersion counterexample** to the
complete bipartite immersion bound if `G.indepNum = 2`, `1 ≤ ℓ`, `2 * ℓ ≤ (Fintype.card V + 1) / 2`,
and `G` contains no immersion of
`completeBipartiteGraph (Fin ℓ) (Fin ((Fintype.card V + 1) / 2 - ℓ))`. -/
def IsBicliqueCounterexample {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  G.indepNum = 2 ∧ 1 ≤ ℓ ∧ 2 * ℓ ≤ (Fintype.card V + 1) / 2 ∧
    ¬ G.HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin ((Fintype.card V + 1) / 2 - ℓ)))

lemma isBicliqueCounterexample_def {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    IsBicliqueCounterexample G ℓ =
      (G.indepNum = 2 ∧ 1 ≤ ℓ ∧ 2 * ℓ ≤ (Fintype.card V + 1) / 2 ∧
        ¬ G.HasImmersion
          (completeBipartiteGraph (Fin ℓ) (Fin ((Fintype.card V + 1) / 2 - ℓ)))) := rfl

@[simp, grind =]
lemma isBicliqueCounterexample_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    IsBicliqueCounterexample G ℓ ↔
      G.indepNum = 2 ∧ 1 ≤ ℓ ∧ 2 * ℓ ≤ (Fintype.card V + 1) / 2 ∧
        ¬ G.HasImmersion
          (completeBipartiteGraph (Fin ℓ) (Fin ((Fintype.card V + 1) / 2 - ℓ))) := Iff.rfl

/-- A biclique-immersion counterexample `(G, ℓ)` on `V` is **vertex-minimal** if no graph `G'` on
strictly fewer vertices `n' < Fintype.card V` forms a counterexample. -/
def IsMinBicliqueCounterexample {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  IsBicliqueCounterexample G ℓ ∧
    ∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) (ℓ' : ℕ),
      n' < Fintype.card V → ¬ IsBicliqueCounterexample G' ℓ'

lemma isMinBicliqueCounterexample_def {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    IsMinBicliqueCounterexample G ℓ =
      (IsBicliqueCounterexample G ℓ ∧
        ∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) (ℓ' : ℕ),
          n' < Fintype.card V → ¬ IsBicliqueCounterexample G' ℓ') := rfl

@[simp, grind =]
lemma isMinBicliqueCounterexample_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    IsMinBicliqueCounterexample G ℓ ↔
      IsBicliqueCounterexample G ℓ ∧
        ∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) (ℓ' : ℕ),
          n' < Fintype.card V → ¬ IsBicliqueCounterexample G' ℓ' := Iff.rfl

/-- Passing to a spanning subgraph with the same independence number preserves
`IsBicliqueCounterexample`. -/
theorem IsBicliqueCounterexample.of_le {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} {ℓ : ℕ}
    (hle : G₁ ≤ G₂) (hα : G₁.indepNum = G₂.indepNum) (hcex : IsBicliqueCounterexample G₂ ℓ) :
    IsBicliqueCounterexample G₁ ℓ :=
  ⟨hα.trans hcex.1, hcex.2.1, hcex.2.2.1, fun himm ↦ hcex.2.2.2 (himm.mono hle)⟩

/-- If any biclique-immersion counterexample exists, there exists a vertex-minimal counterexample
`(G, ℓ)` on `Fin n` that is also $\alpha$-critical. -/
theorem exists_isMinBicliqueCounterexample_isAlphaCritical
    (hcex : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ), IsBicliqueCounterexample G ℓ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
      IsMinBicliqueCounterexample G ℓ ∧ IsAlphaCritical G := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (G : SimpleGraph (Fin n)) (ℓ : ℕ), IsBicliqueCounterexample G ℓ
  have hP : ∃ n, P n := hcex
  let n := Nat.find hP
  obtain ⟨G₀, ℓ, hG₀⟩ := Nat.find_spec hP
  obtain ⟨G, hG_le, hG_α, hG_crit⟩ := exists_spanning_isAlphaCritical_le G₀
  have hG_cex : IsBicliqueCounterexample G ℓ := hG₀.of_le hG_le hG_α
  refine ⟨n, G, ℓ, ⟨hG_cex, fun n' G' ℓ' hn' h' ↦ ?_⟩, hG_crit⟩
  rw [Fintype.card_fin] at hn'
  exact Nat.find_min hP hn' ⟨G', ℓ', h'⟩

/-- In a vertex-minimal counterexample `(G, ℓ)` on `V`, any graph `H` on strictly fewer vertices
(`Fintype.card W < Fintype.card V`) cannot be a biclique-immersion counterexample. -/
theorem IsMinBicliqueCounterexample.not_counterexample_of_card_lt {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {ℓ : ℕ}
    (hmin : IsMinBicliqueCounterexample G ℓ) (H : SimpleGraph W) (ℓ' : ℕ)
    (hlt : Fintype.card W < Fintype.card V) : ¬ IsBicliqueCounterexample H ℓ' := by
  intro hH
  let e := Fintype.equivFin W
  let iso : H.comap e.symm ≃g H := Iso.comap e.symm H
  have hα : (H.comap e.symm).indepNum = 2 := (indepNum_congr iso).trans hH.1
  have hcard : (Fintype.card (Fin (Fintype.card W)) + 1) / 2 = (Fintype.card W + 1) / 2 := by
    rw [Fintype.card_fin]
  have himm : ¬ (H.comap e.symm).HasImmersion
      (completeBipartiteGraph (Fin ℓ')
        (Fin ((Fintype.card (Fin (Fintype.card W)) + 1) / 2 - ℓ'))) := by
    rw [hcard]
    exact fun hc ↦ hH.2.2.2 (iso.hasImmersion_iff.mp hc)
  exact hmin.2 (Fintype.card W) (H.comap e.symm) ℓ' hlt ⟨hα, hH.2.1, hcard ▸ hH.2.2.1, himm⟩

private lemma absurd_of_indep_triple {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) (h3 : ¬ G.Adj b c) : False := by
  classical
  have hind : G.IsIndepSet (({a, b, c} : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy rfl
    · exact h1 hadj
    · exact h2 hadj
    · exact h1 hadj.symm
    · exact hxy rfl
    · exact h3 hadj
    · exact h2 hadj.symm
    · exact h3 hadj.symm
    · exact hxy rfl
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hle : 3 ≤ G.indepNum := hcard ▸ hind.card_le_indepNum
  omega

private lemma hasImmersion_completeBipartiteGraph_zero_left {V : Type*} [Fintype V]
    (H : SimpleGraph V) {b : ℕ} (hb : b ≤ Fintype.card V) :
    H.HasImmersion (completeBipartiteGraph (Fin 0) (Fin b)) := by
  have hle : Fintype.card (Fin 0 ⊕ Fin b) ≤ Fintype.card V := by
    simpa [Fintype.card_sum, Fintype.card_fin] using hb
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨f, IsImmersion.of_unsymmetrized f.injective
    (fun u v hadj ↦ ?_) (fun u v hadj ↦ ?_) (fun u₁ v₁ _ _ hadj₁ _ _ _ _ ↦ ?_)⟩
  · cases u with
    | inl i => exact Fin.elim0 i
    | inr _ =>
      cases v with
      | inl j => exact Fin.elim0 j
      | inr _ => exact False.elim (by simp at hadj)
  · cases u with
    | inl i => exact Fin.elim0 i
    | inr _ =>
      cases v with
      | inl j => exact Fin.elim0 j
      | inr _ => exact False.elim (by simp at hadj)
  · cases u₁ with
    | inl i => exact Fin.elim0 i
    | inr _ =>
      cases v₁ with
      | inl j => exact Fin.elim0 j
      | inr _ => exact False.elim (by simp at hadj₁)

private lemma hasImmersion_completeBipartiteGraph_zero_right {V : Type*} [Fintype V]
    (H : SimpleGraph V) {a : ℕ} (ha : a ≤ Fintype.card V) :
    H.HasImmersion (completeBipartiteGraph (Fin a) (Fin 0)) :=
  (hasImmersion_completeBipartiteGraph_zero_left H ha).completeBipartiteGraph_symm

/-- Every graph `H` on strictly fewer vertices than a minimal counterexample `(G, ℓ)` with
`H.indepNum ≤ 2` immerses `K_{a, b}` whenever `a + b ≤ ⌈|W| / 2⌉` (covering `α ≤ 1`, `α = 2`,
empty parts, and symmetric parameter ranges `b < a`). -/
theorem IsMinBicliqueCounterexample.hasImmersion_completeBipartiteGraph_of_card_lt
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {ℓ : ℕ}
    (hmin : IsMinBicliqueCounterexample G ℓ) {H : SimpleGraph W}
    (hlt : Fintype.card W < Fintype.card V) (hα : H.indepNum ≤ 2)
    {a b : ℕ} (hab : a + b ≤ (Fintype.card W + 1) / 2) :
    H.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)) := by
  have hhalf_le : (Fintype.card W + 1) / 2 ≤ Fintype.card W := by omega
  by_cases ha0 : a = 0
  · subst ha0; exact hasImmersion_completeBipartiteGraph_zero_left H (by omega)
  by_cases hb0 : b = 0
  · subst hb0; exact hasImmersion_completeBipartiteGraph_zero_right H (by omega)
  by_cases hα2 : H.indepNum = 2
  · by_cases hle : a ≤ b
    · have hnot := hmin.not_counterexample_of_card_lt H a hlt
      have himm : H.HasImmersion
          (completeBipartiteGraph (Fin a) (Fin ((Fintype.card W + 1) / 2 - a))) := by
        by_contra hno
        exact hnot ⟨hα2, by omega, by omega, hno⟩
      exact himm.completeBipartiteGraph_anti_le le_rfl (by omega)
    · have hnot := hmin.not_counterexample_of_card_lt H b hlt
      have himm : H.HasImmersion
          (completeBipartiteGraph (Fin b) (Fin ((Fintype.card W + 1) / 2 - b))) := by
        by_contra hno
        exact hnot ⟨hα2, by omega, by omega, hno⟩
      exact (himm.completeBipartiteGraph_anti_le le_rfl (by omega)).completeBipartiteGraph_symm
  · have htop : H = ⊤ := eq_top_of_indepNum_le_one_ac (by omega)
    subst htop
    have hk : a + b ≤ (⊤ : SimpleGraph W).cliqueNum := by
      rw [cliqueNum_top, Nat.card_eq_fintype_card]; omega
    exact (HasCliqueImmersion.of_le_cliqueNum hk).hasImmersion_completeBipartiteGraph le_rfl

/-- Any vertex-minimal counterexample `(G, ℓ)` has odd order `|V| ≥ 4 * ℓ - 1`. -/
theorem odd_order_of_isMinBicliqueCounterexample {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ) :
    Odd (Fintype.card V) ∧ 4 * ℓ - 1 ≤ Fintype.card V := by
  classical
  have h1 := hmin.1.2.1
  have h2 := hmin.1.2.2.1
  have hcard3 : 3 ≤ Fintype.card V := by omega
  have hodd : Odd (Fintype.card V) := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let W := ({v₀}ᶜ : Set V)
    have hcardW : Fintype.card W = Fintype.card V - 1 := by
      rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
        Finset.card_singleton]
    have hltW : Fintype.card W < Fintype.card V := by omega
    have hαW : (G.induce W).indepNum ≤ 2 := by
      obtain ⟨s, hs⟩ := (G.induce W).exists_isNIndepSet_indepNum
      have hGs : G.IsIndepSet ((s.image Subtype.val : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
        rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
        exact hs.isIndepSet ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj
      have hcard_s : (s.image Subtype.val).card = (G.induce W).indepNum := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card_eq]
      rw [← hcard_s]
      exact hGs.card_le_indepNum.trans hmin.1.1.le
    have hhalfW : (Fintype.card W + 1) / 2 = (Fintype.card V + 1) / 2 := by
      rcases heven with ⟨k, hk⟩
      omega
    have himmW : (G.induce W).HasImmersion
        (completeBipartiteGraph (Fin ℓ) (Fin ((Fintype.card V + 1) / 2 - ℓ))) :=
      hmin.hasImmersion_completeBipartiteGraph_of_card_lt hltW hαW (by omega)
    let incW : G.induce W ↪g G := Embedding.induce W
    exact hmin.1.2.2.2 (himmW.mapHom incW.toHom incW.injective)
  refine ⟨hodd, ?_⟩
  rcases hodd with ⟨m, hm⟩
  omega

end MinimalCounterexample

/-! ### 3. Common-Neighbor Bound and $\ell \ge 2$ (`Claim 2.2`) -/

section CommonNeighborBound

private lemma indepNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨s, hs⟩ := (G.induce S).exists_isNIndepSet_indepNum
  have hGs : G.IsIndepSet ((s.image Subtype.val : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
    exact hs.isIndepSet ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj
  have hcard_s : (s.image Subtype.val).card = (G.induce S).indepNum := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card_eq]
  rw [← hcard_s]
  exact hGs.card_le_indepNum

private lemma extend_biclique_immersion_right {V : Type*} {G : SimpleGraph V}
    {W : Set V} {w : V} (hw : w ∉ W) {ℓ r : ℕ}
    (f' : Fin ℓ ⊕ Fin r → W) (hf' : Function.Injective f')
    (P' : ∀ ⦃a b : Fin ℓ ⊕ Fin r⦄,
      (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj a b → (G.induce W).Walk (f' a) (f' b))
    (hP'_path : ∀ ⦃a b : Fin ℓ ⊕ Fin r⦄
      (h : (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj a b), (P' h).IsPath)
    (hP'_disj : ∀ ⦃a₁ b₁ a₂ b₂ : Fin ℓ ⊕ Fin r⦄
      (h₁ : (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj a₁ b₁)
      (h₂ : (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj a₂ b₂),
      s(a₁, b₁) ≠ s(a₂, b₂) → ∀ e, e ∈ (P' h₁).edges → e ∉ (P' h₂).edges)
    (Q : ∀ i : Fin ℓ, G.Walk (f' (.inl i)).1 w)
    (hQ_path : ∀ i, (Q i).IsPath)
    (hQ_disj : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → ∀ e, e ∈ (Q i₁).edges → e ∉ (Q i₂).edges)
    (hQ_outside : ∀ i : Fin ℓ, ∀ e ∈ (Q i).edges, ∃ z ∈ e, z ∉ W) :
    G.HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin (r + 1))) := by
  let f : Fin ℓ ⊕ (Fin r ⊕ Fin 1) → V
    | .inl i => (f' (.inl i)).1
    | .inr (.inl j) => (f' (.inr j)).1
    | .inr (.inr _) => w
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with i | (j | j) <;> rcases b with i' | (j' | j') <;> dsimp only [f] at hab
    · exact congrArg Sum.inl (Sum.inl.inj (hf' (Subtype.ext hab)))
    · exact False.elim (by cases hf' (Subtype.ext hab))
    · exact False.elim (hw (hab ▸ (f' (.inl i)).2))
    · exact False.elim (by cases hf' (Subtype.ext hab))
    · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (hf' (Subtype.ext hab)))
    · exact False.elim (hw (hab ▸ (f' (.inr j)).2))
    · exact False.elim (hw (hab.symm ▸ (f' (.inl i')).2))
    · exact False.elim (hw (hab.symm ▸ (f' (.inr j')).2))
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim j j')
  let inc : G.induce W →g G := (Embedding.induce W).toHom
  have hadj_lr (i : Fin ℓ) (j : Fin r) :
      (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj (.inl i) (.inr j) := by simp
  have hadj_rl (j : Fin r) (i : Fin ℓ) :
      (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj (.inr j) (.inl i) := by simp
  let P : ∀ ⦃a b : Fin ℓ ⊕ (Fin r ⊕ Fin 1)⦄,
      (completeBipartiteGraph (Fin ℓ) (Fin r ⊕ Fin 1)).Adj a b → G.Walk (f a) (f b)
    | .inl i, .inr (.inl j), _ => (P' (hadj_lr i j)).map inc
    | .inr (.inl j), .inl i, _ => (P' (hadj_rl j i)).map inc
    | .inl i, .inr (.inr _), _ => Q i
    | .inr (.inr _), .inl i, _ => (Q i).reverse
    | .inl _, .inl _, h => False.elim (by simp at h)
    | .inr _, .inr _, h => False.elim (by simp at h)
  have hP_path : ∀ ⦃a b : Fin ℓ ⊕ (Fin r ⊕ Fin 1)⦄
      (h : (completeBipartiteGraph (Fin ℓ) (Fin r ⊕ Fin 1)).Adj a b), (P h).IsPath := by
    intro a b h
    rcases a with i | (j | j) <;> rcases b with i' | (j' | j')
    · exact False.elim (by simp at h)
    · exact (hP'_path (hadj_lr i j')).map Subtype.val_injective
    · exact hQ_path i
    · exact (hP'_path (hadj_rl j i')).map Subtype.val_injective
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact (hQ_path i').reverse
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
  have hP_edge : ∀ {a b : Fin ℓ ⊕ (Fin r ⊕ Fin 1)}
      (h : (completeBipartiteGraph (Fin ℓ) (Fin r ⊕ Fin 1)).Adj a b) {e : Sym2 V},
      e ∈ (P h).edges →
        (∃ (a' b' : Fin ℓ ⊕ Fin r)
          (h' : (completeBipartiteGraph (Fin ℓ) (Fin r)).Adj a' b') (e' : Sym2 W),
          a = Sum.map id Sum.inl a' ∧ b = Sum.map id Sum.inl b' ∧
          e = Sym2.map Subtype.val e' ∧ e' ∈ (P' h').edges) ∨
        (∃ i : Fin ℓ, s(a, b) = s(.inl i, .inr (.inr 0)) ∧ e ∈ (Q i).edges) := by
    intro a b h e he
    rcases a with i | (j | j) <;> rcases b with i' | (j' | j')
    · exact False.elim (by simp at h)
    · change e ∈ ((P' (hadj_lr i j')).map inc).edges at he
      rw [Walk.edges_map, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact Or.inl ⟨.inl i, .inr j', hadj_lr i j', e', rfl, rfl, rfl, he'⟩
    · have hj' : j' = 0 := Subsingleton.elim j' 0
      subst hj'
      exact Or.inr ⟨i, rfl, he⟩
    · change e ∈ ((P' (hadj_rl j i')).map inc).edges at he
      rw [Walk.edges_map, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact Or.inl ⟨.inr j, .inl i', hadj_rl j i', e', rfl, rfl, rfl, he'⟩
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      dsimp only [P] at he
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact Or.inr ⟨i', Sym2.eq_swap, he⟩
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
  have hP_disj : ∀ ⦃a₁ b₁ a₂ b₂ : Fin ℓ ⊕ (Fin r ⊕ Fin 1)⦄
      (h₁ : (completeBipartiteGraph (Fin ℓ) (Fin r ⊕ Fin 1)).Adj a₁ b₁)
      (h₂ : (completeBipartiteGraph (Fin ℓ) (Fin r ⊕ Fin 1)).Adj a₂ b₂),
      s(a₁, b₁) ≠ s(a₂, b₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne e he₁ he₂
    rcases hP_edge h₁ he₁ with
      ⟨u₁, v₁, h₁', e₁', rfl, rfl, rfl, he₁'⟩ | ⟨i₁, hs₁, he₁'⟩ <;>
      rcases hP_edge h₂ he₂ with
      ⟨u₂, v₂, h₂', e₂', ha₂, hb₂, heq, he₂'⟩ | ⟨i₂, hs₂, he₂'⟩
    · subst ha₂; subst hb₂
      have he' : e₁' = e₂' := Sym2.map.injective Subtype.val_injective heq
      have hne' : s(u₁, v₁) ≠ s(u₂, v₂) := fun hs ↦ hne (by
        rw [Sym2.eq_iff] at hs ⊢
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩)
      exact hP'_disj h₁' h₂' hne' e₁' he₁' (he' ▸ he₂')
    · obtain ⟨z, hz_mem, hz_not⟩ := hQ_outside i₂ _ he₂'
      obtain ⟨z', _, rfl⟩ := Sym2.mem_map.mp hz_mem
      exact hz_not z'.2
    · obtain ⟨z, hz_mem, hz_not⟩ := hQ_outside i₁ e he₁'
      rw [heq] at hz_mem
      obtain ⟨z', _, rfl⟩ := Sym2.mem_map.mp hz_mem
      exact hz_not z'.2
    · have hne_i : i₁ ≠ i₂ := fun hEq ↦
        hne (hs₁.trans (hs₂ ▸ hEq ▸ rfl))
      exact hQ_disj i₁ i₂ hne_i e he₁' he₂'
  have hsum : G.HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin r ⊕ Fin 1)) :=
    ⟨f, IsImmersion.of_unsymmetrized hf_inj P hP_path hP_disj⟩
  exact (Iso.hasImmersion_iff_right (G := G)
    (completeBipartiteGraphCongr (Equiv.refl (Fin ℓ)) finSumFinEquiv)).mp hsum

private noncomputable def commonNeighborExtendWalk {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} (u v : V) (L_idx : Fin ℓ → V)
    (hL_adj_or : ∀ i : Fin ℓ, G.Adj u (L_idx i) ∨ G.Adj v (L_idx i))
    (D : Finset V) (C : Finset (Fin ℓ))
    (hC_mem : ∀ i : Fin ℓ, ¬ G.Adj u (L_idx i) → G.Adj v (L_idx i) → i ∈ C)
    (hD_mem : ∀ d ∈ D, G.Adj u d ∧ G.Adj v d)
    (φ : C ↪ D) (i : Fin ℓ) : G.Walk (L_idx i) u := by
  classical
  exact if hu : G.Adj u (L_idx i) then hu.symm.toWalk
  else
    have hiC : i ∈ C := hC_mem i hu ((hL_adj_or i).resolve_left hu)
    let d : V := (φ ⟨i, hiC⟩).1
    have hd_uv : G.Adj u d ∧ G.Adj v d := hD_mem d (φ ⟨i, hiC⟩).2
    Walk.cons ((hL_adj_or i).resolve_left hu).symm
      (Walk.cons hd_uv.2 (Walk.cons hd_uv.1.symm .nil))

private lemma commonNeighborExtendWalk_isPath {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} {u v : V} (huv : u ≠ v) (L_idx : Fin ℓ → V)
    (hL_not_u : ∀ i, L_idx i ≠ u) (hL_not_v : ∀ i, L_idx i ≠ v)
    (hL_adj_or : ∀ i : Fin ℓ, G.Adj u (L_idx i) ∨ G.Adj v (L_idx i))
    (D : Finset V) (C : Finset (Fin ℓ))
    (hC_mem : ∀ i : Fin ℓ, ¬ G.Adj u (L_idx i) → G.Adj v (L_idx i) → i ∈ C)
    (hD_mem : ∀ d ∈ D, G.Adj u d ∧ G.Adj v d)
    (φ : C ↪ D) (i : Fin ℓ) :
    (commonNeighborExtendWalk u v L_idx hL_adj_or D C hC_mem hD_mem φ i).IsPath := by
  classical
  dsimp only [commonNeighborExtendWalk]
  split_ifs with hu
  · exact Walk.IsPath.of_adj _
  · have hiC : i ∈ C := hC_mem i hu ((hL_adj_or i).resolve_left hu)
    let d : V := (φ ⟨i, hiC⟩).1
    have hd_uv : G.Adj u d ∧ G.Adj v d := hD_mem d (φ ⟨i, hiC⟩).2
    have hdu : d ≠ u := fun h ↦ G.irrefl (h ▸ hd_uv.1)
    have hdv : d ≠ v := fun h ↦ G.irrefl (h ▸ hd_uv.2)
    have hLd : L_idx i ≠ d := fun h ↦ hu (h ▸ hd_uv.1.symm).symm
    rw [Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_, hdu⟩
    · rintro (h | h | h)
      · exact hL_not_v i h
      · exact hLd h
      · exact hL_not_u i h
    · rintro (h | h)
      · exact hdv.symm h
      · exact huv.symm h

private lemma commonNeighborExtendWalk_class {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} {u v : V} (L_idx : Fin ℓ → V)
    (hL_adj_or : ∀ i : Fin ℓ, G.Adj u (L_idx i) ∨ G.Adj v (L_idx i))
    (D : Finset V) (C : Finset (Fin ℓ))
    (hC_mem : ∀ i : Fin ℓ, ¬ G.Adj u (L_idx i) → G.Adj v (L_idx i) → i ∈ C)
    (hD_mem : ∀ d ∈ D, G.Adj u d ∧ G.Adj v d)
    (φ : C ↪ D) (i : Fin ℓ) {e : Sym2 V}
    (he : e ∈ (commonNeighborExtendWalk u v L_idx hL_adj_or D C hC_mem hD_mem φ i).edges) :
    (G.Adj u (L_idx i) ∧ e = s(L_idx i, u)) ∨
    (∃ (hiC : i ∈ C),
      e = s(L_idx i, v) ∨ e = s(v, (φ ⟨i, hiC⟩).1) ∨ e = s((φ ⟨i, hiC⟩).1, u)) := by
  classical
  dsimp only [commonNeighborExtendWalk] at he
  split_ifs at he with hu
  · simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    exact Or.inl ⟨hu, he⟩
  · have hiC : i ∈ C := hC_mem i hu ((hL_adj_or i).resolve_left hu)
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    exact Or.inr ⟨hiC, he⟩

private lemma commonNeighborExtendWalk_disj {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} {u v : V} (huv : u ≠ v) (L_idx : Fin ℓ → V)
    (hL_inj : Function.Injective L_idx)
    (hL_not_u : ∀ i, L_idx i ≠ u) (hL_not_v : ∀ i, L_idx i ≠ v)
    (hL_adj_or : ∀ i : Fin ℓ, G.Adj u (L_idx i) ∨ G.Adj v (L_idx i))
    (D : Finset V) (C : Finset (Fin ℓ))
    (hC_mem : ∀ i : Fin ℓ, ¬ G.Adj u (L_idx i) → G.Adj v (L_idx i) → i ∈ C)
    (hC_not_u : ∀ i ∈ C, ¬ G.Adj u (L_idx i))
    (hD_mem : ∀ d ∈ D, G.Adj u d ∧ G.Adj v d)
    (hD_not_B : ∀ d ∈ D, ∀ i : Fin ℓ, G.Adj u (L_idx i) → d ≠ L_idx i)
    (φ : C ↪ D) {i₁ i₂ : Fin ℓ} (hne : i₁ ≠ i₂) (e : Sym2 V)
    (he₁ : e ∈ (commonNeighborExtendWalk u v L_idx hL_adj_or D C hC_mem hD_mem φ i₁).edges)
    (he₂ : e ∈ (commonNeighborExtendWalk u v L_idx hL_adj_or D C hC_mem hD_mem φ i₂).edges) :
    False := by
  have hD_not_u : ∀ d ∈ D, d ≠ u := fun d hd hdu ↦ G.irrefl (hdu ▸ (hD_mem d hd).1)
  have hD_not_v : ∀ d ∈ D, d ≠ v := fun d hd hdv ↦ G.irrefl (hdv ▸ (hD_mem d hd).2)
  rcases commonNeighborExtendWalk_class L_idx hL_adj_or D C hC_mem hD_mem φ i₁ he₁
    with ⟨hu₁, rfl⟩ | ⟨hiC₁, hcase₁⟩ <;>
    rcases commonNeighborExtendWalk_class L_idx hL_adj_or D C hC_mem hD_mem φ i₂ he₂
      with ⟨hu₂, heq⟩ | ⟨hiC₂, hcase₂⟩
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hL, _⟩ | ⟨hLu, _⟩
    · exact hne (hL_inj hL)
    · exact hL_not_u i₁ hLu
  · rcases hcase₂ with heq | heq | heq <;> rw [Sym2.eq_iff] at heq
    · rcases heq with ⟨_, huv'⟩ | ⟨hLv, _⟩
      · exact huv huv'
      · exact hL_not_v i₁ hLv
    · rcases heq with ⟨hLv, _⟩ | ⟨_, huv'⟩
      · exact hL_not_v i₁ hLv
      · exact huv huv'
    · rcases heq with ⟨hLd, _⟩ | ⟨hLu, _⟩
      · exact hD_not_B _ (φ ⟨i₂, hiC₂⟩).2 i₁ hu₁ hLd.symm
      · exact hL_not_u i₁ hLu
  · rcases hcase₁ with rfl | rfl | rfl <;> rw [Sym2.eq_iff] at heq
    · rcases heq with ⟨_, huv'⟩ | ⟨hLv, _⟩
      · exact huv huv'.symm
      · exact hL_not_u i₁ hLv
    · rcases heq with ⟨hLv, hdu⟩ | ⟨hvu, _⟩
      · exact hD_not_u _ (φ ⟨i₁, hiC₁⟩).2 hdu
      · exact huv hvu.symm
    · rcases heq with ⟨hLd, _⟩ | ⟨_, hLu⟩
      · exact hD_not_B _ (φ ⟨i₁, hiC₁⟩).2 i₂ hu₂ hLd
      · exact hL_not_u i₂ hLu.symm
  · have hno₁ : ¬ G.Adj u (L_idx i₁) := hC_not_u i₁ hiC₁
    have hno₂ : ¬ G.Adj u (L_idx i₂) := hC_not_u i₂ hiC₂
    have hd₁_adj : G.Adj u (φ ⟨i₁, hiC₁⟩).1 := (hD_mem _ (φ ⟨i₁, hiC₁⟩).2).1
    have hd₂_adj : G.Adj u (φ ⟨i₂, hiC₂⟩).1 := (hD_mem _ (φ ⟨i₂, hiC₂⟩).2).1
    have hφ_eq : (φ ⟨i₁, hiC₁⟩).1 = (φ ⟨i₂, hiC₂⟩).1 → False := fun hEq ↦ by
      have : (⟨i₁, hiC₁⟩ : C) = ⟨i₂, hiC₂⟩ := φ.injective (Subtype.ext hEq)
      exact hne (congrArg Subtype.val this)
    rcases hcase₁ with rfl | rfl | rfl <;> rcases hcase₂ with heq | heq | heq <;>
      rw [Sym2.eq_iff] at heq
    · rcases heq with ⟨hL, _⟩ | ⟨hLv, _⟩
      · exact hne (hL_inj hL)
      · exact hL_not_v i₁ hLv
    · rcases heq with ⟨hLv, _⟩ | ⟨hLd, _⟩
      · exact hL_not_v i₁ hLv
      · exact hno₁ (hLd ▸ hd₂_adj)
    · rcases heq with ⟨_, hvu⟩ | ⟨hLu, _⟩
      · exact huv hvu.symm
      · exact hL_not_u i₁ hLu
    · rcases heq with ⟨hLv, _⟩ | ⟨_, hLd⟩
      · exact hL_not_v i₂ hLv.symm
      · exact hno₂ (hLd.symm ▸ hd₁_adj)
    · rcases heq with ⟨_, hd⟩ | ⟨hdv, _⟩
      · exact hφ_eq hd
      · exact hD_not_v _ (φ ⟨i₂, hiC₂⟩).2 hdv.symm
    · rcases heq with ⟨hvd, _⟩ | ⟨hvu, _⟩
      · exact hD_not_v _ (φ ⟨i₂, hiC₂⟩).2 hvd.symm
      · exact huv hvu.symm
    · rcases heq with ⟨_, hvu⟩ | ⟨hLu, _⟩
      · exact huv hvu
      · exact hD_not_v _ (φ ⟨i₁, hiC₁⟩).2 hLu
    · rcases heq with ⟨hvd, _⟩ | ⟨hvu, _⟩
      · exact hD_not_v _ (φ ⟨i₁, hiC₁⟩).2 hvd
      · exact hφ_eq hvu
    · rcases heq with ⟨hd, _⟩ | ⟨hdu, _⟩
      · exact hφ_eq hd
      · exact hD_not_u _ (φ ⟨i₁, hiC₁⟩).2 hdu

private lemma not_ell_sub_one_le_ncard_commonNeighbor_finish {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ m : ℕ} {u v : V} (huv : u ≠ v)
    (hmin : IsMinBicliqueCounterexample G ℓ)
    (hℓm : m - ℓ + 1 = (Fintype.card V + 1) / 2 - ℓ)
    {W : Set V} (hu_notW : u ∉ W) (hv_notW : v ∉ W)
    (f' : Fin ℓ ⊕ Fin (m - ℓ) → W) (hf' : Function.Injective f')
    (P' : ∀ ⦃a b : Fin ℓ ⊕ Fin (m - ℓ)⦄,
      (completeBipartiteGraph (Fin ℓ) (Fin (m - ℓ))).Adj a b → (G.induce W).Walk (f' a) (f' b))
    (hP'_path : ∀ ⦃a b⦄ (h : (completeBipartiteGraph (Fin ℓ) (Fin (m - ℓ))).Adj a b),
      (P' h).IsPath)
    (hP'_disj : ∀ ⦃a₁ b₁ a₂ b₂⦄
      (h₁ : (completeBipartiteGraph (Fin ℓ) (Fin (m - ℓ))).Adj a₁ b₁)
      (h₂ : (completeBipartiteGraph (Fin ℓ) (Fin (m - ℓ))).Adj a₂ b₂),
      s(a₁, b₁) ≠ s(a₂, b₂) → ∀ e, e ∈ (P' h₁).edges → e ∉ (P' h₂).edges)
    (hW_adj_uv : ∀ x ∈ W, G.Adj u x ∨ G.Adj v x)
    (C : Finset (Fin ℓ)) (D : Finset V)
    (hC_mem : ∀ i : Fin ℓ, ¬ G.Adj u (f' (.inl i)).1 → G.Adj v (f' (.inl i)).1 → i ∈ C)
    (hC_not_u : ∀ i ∈ C, ¬ G.Adj u (f' (.inl i)).1)
    (hD_mem : ∀ d ∈ D, G.Adj u d ∧ G.Adj v d)
    (hD_not_B : ∀ d ∈ D, ∀ i : Fin ℓ, G.Adj u (f' (.inl i)).1 → d ≠ (f' (.inl i)).1)
    (φ : C ↪ D) : False := by
  let L_idx : Fin ℓ → V := fun i ↦ (f' (.inl i)).1
  have hL_inj : Function.Injective L_idx := fun i j hij ↦ Sum.inl.inj (hf' (Subtype.ext hij))
  have hL_not_u : ∀ i : Fin ℓ, L_idx i ≠ u := fun i h ↦ hu_notW (h ▸ (f' (.inl i)).2)
  have hL_not_v : ∀ i : Fin ℓ, L_idx i ≠ v := fun i h ↦ hv_notW (h ▸ (f' (.inl i)).2)
  have hL_adj_or : ∀ i : Fin ℓ, G.Adj u (L_idx i) ∨ G.Adj v (L_idx i) := fun i ↦
    hW_adj_uv (L_idx i) (f' (.inl i)).2
  let Q := commonNeighborExtendWalk u v L_idx hL_adj_or D C hC_mem hD_mem φ
  have hQ_outside : ∀ i : Fin ℓ, ∀ e ∈ (Q i).edges, ∃ z ∈ e, z ∉ W := by
    intro i e he
    rcases commonNeighborExtendWalk_class L_idx hL_adj_or D C hC_mem hD_mem φ i he
      with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩
    · exact ⟨u, Sym2.mem_mk_right _ _, hu_notW⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, hv_notW⟩
    · exact ⟨v, Sym2.mem_mk_left _ _, hv_notW⟩
    · exact ⟨u, Sym2.mem_mk_right _ _, hu_notW⟩
  have hG := extend_biclique_immersion_right hu_notW f' hf' P' hP'_path hP'_disj Q
    (commonNeighborExtendWalk_isPath huv L_idx hL_not_u hL_not_v hL_adj_or D C
      hC_mem hD_mem φ)
    (fun i₁ i₂ hne e he₁ he₂ ↦
      commonNeighborExtendWalk_disj huv L_idx hL_inj hL_not_u hL_not_v hL_adj_or D C
        hC_mem hC_not_u hD_mem hD_not_B φ hne e he₁ he₂)
    hQ_outside
  rw [hℓm] at hG
  exact hmin.1.2.2.2 hG

private lemma not_ell_sub_one_le_ncard_commonNeighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ)
    {u v : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    ¬ (ℓ - 1 ≤ (G.neighborSet u ∩ G.neighborSet v).ncard) := by
  classical
  intro hcommon
  obtain ⟨hodd, h4l⟩ := odd_order_of_isMinBicliqueCounterexample hmin
  let m := (Fintype.card V - 1) / 2
  have hn : Fintype.card V = 2 * m + 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hhalf : (Fintype.card V + 1) / 2 = m + 1 := by omega
  have h1 : 1 ≤ ℓ := hmin.1.2.1
  have h2l : 2 * ℓ ≤ m + 1 := by have := hmin.1.2.2.1; omega
  have hl_le_m : ℓ ≤ m := by omega
  let W := ({u, v}ᶜ : Set V)
  have hcardW : Fintype.card W = 2 * m - 1 := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl]
    have hpair : ({u, v} : Set V).toFinset = {u, v} := by ext z; simp
    rw [hpair, Finset.card_pair huv]
    omega
  have himmW : (G.induce W).HasImmersion (completeBipartiteGraph (Fin ℓ) (Fin (m - ℓ))) :=
    hmin.hasImmersion_completeBipartiteGraph_of_card_lt (by omega)
      ((indepNum_induce_le G W).trans hmin.1.1.le) (by omega)
  rcases himmW with ⟨f', hf', P', _, hP'_path, hP'_disj⟩
  let L_idx : Fin ℓ → V := fun i ↦ (f' (.inl i)).1
  have hL_inj : Function.Injective L_idx := fun i j hij ↦
    Sum.inl.inj (hf' (Subtype.ext hij))
  have hW_adj_uv : ∀ x ∈ W, G.Adj u x ∨ G.Adj v x := by
    intro x hx
    by_contra hboth
    push Not at hboth
    simp only [W, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact absurd_of_indep_triple hmin.1.1.le huv (Ne.symm hx.1) (Ne.symm hx.2)
      hna hboth.1 hboth.2
  have hnot_complete : ∀ w : V, w ∉ W → ¬ (∀ i : Fin ℓ, G.Adj w (L_idx i)) := by
    intro w hw hcomp
    have hG := extend_biclique_immersion_right hw f' hf' P' hP'_path hP'_disj
      (fun i ↦ (hcomp i).symm.toWalk)
      (fun i ↦ Walk.IsPath.of_adj _)
      (fun i₁ i₂ hne e he₁ he₂ ↦ by
        simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₁ he₂
        have heq := he₁.symm.trans he₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hL, _⟩ | ⟨hLw, _⟩
        · exact hne (hL_inj hL)
        · exact hw (hLw ▸ (f' (.inl i₁)).2))
      (fun i e he ↦ by
        simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        exact ⟨w, he ▸ Sym2.mem_mk_right _ _, hw⟩)
    rw [show (m - ℓ + 1) = ((Fintype.card V + 1) / 2 - ℓ) by omega] at hG
    exact hmin.1.2.2.2 hG
  have hu_notW : u ∉ W := by simp [W]
  have hv_notW : v ∉ W := by simp [W]
  obtain ⟨_, hi_no_u⟩ : ∃ i, ¬ G.Adj u (L_idx i) := by
    by_contra hall; push Not at hall; exact hnot_complete u hu_notW hall
  obtain ⟨i_no_v, hi_no_v⟩ : ∃ i, ¬ G.Adj v (L_idx i) := by
    by_contra hall; push Not at hall; exact hnot_complete v hv_notW hall
  let B : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ G.Adj u (L_idx i) ∧ G.Adj v (L_idx i)
  let C : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ ¬ G.Adj u (L_idx i) ∧ G.Adj v (L_idx i)
  have hABC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro i hB hC
    simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hB hC
    exact hC.1 hB.1
  have hBC_not_mem : i_no_v ∉ B ∪ C := by
    simp only [Finset.mem_union, B, C, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hi_no_v hv
  have hBC_card : B.card + C.card ≤ ℓ - 1 := by
    rw [← Finset.card_union_of_disjoint hABC_disj]
    have hss : B ∪ C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦
      hBC_not_mem (hEq.symm ▸ Finset.mem_univ i_no_v)
    have hlt := Finset.card_lt_card hss
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  let Nuv : Finset V := (G.neighborSet u ∩ G.neighborSet v).toFinset
  let D : Finset V := Nuv \ B.image L_idx
  have hBL_sub : B.image L_idx ⊆ Nuv := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨i, hi, rfl⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Nuv, Set.mem_toFinset, Set.mem_inter_iff, mem_neighborSet]
    exact hi
  have hNuv_card : B.card + D.card = (G.neighborSet u ∩ G.neighborSet v).ncard := by
    have h1' : (B.image L_idx).card + D.card = Nuv.card := by
      rw [Finset.card_sdiff_of_subset hBL_sub]
      have := Finset.card_le_card hBL_sub
      omega
    rw [Finset.card_image_of_injective _ hL_inj] at h1'
    have h2' : Nuv.card = (G.neighborSet u ∩ G.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset Nuv]
      congr 1
      ext z
      simp [Nuv]
    omega
  have hCD : C.card ≤ D.card := by omega
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hCD : Fintype.card C ≤ Fintype.card D)
  have hC_mem : ∀ i : Fin ℓ, ¬ G.Adj u (L_idx i) → G.Adj v (L_idx i) → i ∈ C := fun i h1 h2 ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩
  have hC_not_u : ∀ i ∈ C, ¬ G.Adj u (L_idx i) := fun i hi ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1
  have hD_mem : ∀ d ∈ D, G.Adj u d ∧ G.Adj v d := fun d hd ↦ by
    have hN := (Finset.mem_sdiff.mp hd).1
    simpa [Nuv, mem_neighborSet] using hN
  have hD_not_B : ∀ d ∈ D, ∀ i : Fin ℓ, G.Adj u (L_idx i) → d ≠ L_idx i := by
    intro d hd i hui hd_eq; subst hd_eq
    apply (Finset.mem_sdiff.mp hd).2
    refine Finset.mem_image_of_mem L_idx ?_
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hD_mem _ hd
  exact not_ell_sub_one_le_ncard_commonNeighbor_finish huv hmin (by omega) hu_notW hv_notW
    f' hf' P' hP'_path hP'_disj hW_adj_uv C D hC_mem hC_not_u hD_mem hD_not_B φ

/-- In any vertex-minimal counterexample `(G, ℓ)`, the parameter satisfies `2 ≤ ℓ` (the `ℓ = 1`
case contradicts `|N(u) ∩ N(v)| ≤ ℓ - 2` on any non-adjacent pair). -/
theorem two_le_ell_of_isMinBicliqueCounterexample {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ) : 2 ≤ ℓ := by
  classical
  have h1 : 1 ≤ ℓ := hmin.1.2.1
  by_contra hlt
  have hℓ1 : ℓ = 1 := by omega
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hcard : s.card = 2 := by rw [hs.card_eq, hmin.1.1]
  obtain ⟨u, v, huv, hs_eq⟩ := Finset.card_eq_two.mp hcard
  rw [hs_eq] at hs
  have hna : ¬ G.Adj u v := fun hadj ↦ hs.isIndepSet (by simp) (by simp) huv hadj
  have hnot := not_ell_sub_one_le_ncard_commonNeighbor hmin huv hna
  rw [hℓ1] at hnot
  exact hnot (Nat.zero_le _)

/-- For every pair of distinct non-adjacent vertices `u ≠ v` in a vertex-minimal counterexample
`(G, ℓ)`, we have `2 ≤ ℓ` and `|N(u) ∩ N(v)| ≤ ℓ - 2`. -/
theorem ncard_commonNeighbor_le_of_not_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hmin : IsMinBicliqueCounterexample G ℓ)
    {u v : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    2 ≤ ℓ ∧ (G.neighborSet u ∩ G.neighborSet v).ncard ≤ ℓ - 2 := by
  have h2 : 2 ≤ ℓ := two_le_ell_of_isMinBicliqueCounterexample hmin
  have hnot := not_ell_sub_one_le_ncard_commonNeighbor hmin huv hna
  exact ⟨h2, by omega⟩

end CommonNeighborBound

/-! ### 4. Pair Partition and Claims 2.3–2.4 -/

section PairPartition

variable {V : Type*}

/-- The common neighborhood $C := N(x) \cap N(y)$ of two vertices `x, y` in `G`. -/
def pairCommonNeighbors (G : SimpleGraph V) (x y : V) : Set V :=
  G.neighborSet x ∩ G.neighborSet y

lemma pairCommonNeighbors_def (G : SimpleGraph V) (x y : V) :
    pairCommonNeighbors G x y = G.neighborSet x ∩ G.neighborSet y := rfl

@[simp, grind =]
lemma mem_pairCommonNeighbors (G : SimpleGraph V) (x y z : V) :
    z ∈ pairCommonNeighbors G x y ↔ G.Adj x z ∧ G.Adj y z := Iff.rfl

/-- The left non-neighbor block $X := V(G) \setminus N[y]$ relative to `y`. -/
def pairLeftPart (G : SimpleGraph V) (y : V) : Set V := (G.closedNeighborSet y)ᶜ

lemma pairLeftPart_def (G : SimpleGraph V) (y : V) :
    pairLeftPart G y = (G.closedNeighborSet y)ᶜ := rfl

@[simp, grind =]
lemma mem_pairLeftPart (G : SimpleGraph V) (y z : V) :
    z ∈ pairLeftPart G y ↔ z ≠ y ∧ ¬ G.Adj y z := by
  simp [pairLeftPart, not_or]

/-- The right non-neighbor block $Y := V(G) \setminus N[x]$ relative to `x`. -/
def pairRightPart (G : SimpleGraph V) (x : V) : Set V := (G.closedNeighborSet x)ᶜ

lemma pairRightPart_def (G : SimpleGraph V) (x : V) :
    pairRightPart G x = (G.closedNeighborSet x)ᶜ := rfl

@[simp, grind =]
lemma mem_pairRightPart (G : SimpleGraph V) (x z : V) :
    z ∈ pairRightPart G x ↔ z ≠ x ∧ ¬ G.Adj x z := by
  simp [pairRightPart, not_or]

/-- The subset `S'_T` of vertices in `S` that are adjacent to every vertex in `T`. -/
def completeSubset (G : SimpleGraph V) (S T : Set V) : Set V :=
  { v ∈ S | ∀ t ∈ T, G.Adj v t }

lemma completeSubset_def (G : SimpleGraph V) (S T : Set V) :
    completeSubset G S T = { v ∈ S | ∀ t ∈ T, G.Adj v t } := rfl

@[simp, grind =]
lemma mem_completeSubset (G : SimpleGraph V) (S T : Set V) (v : V) :
    v ∈ completeSubset G S T ↔ v ∈ S ∧ ∀ t ∈ T, G.Adj v t := Iff.rfl

lemma completeSubset_singleton (G : SimpleGraph V) (S : Set V) (a : V) :
    completeSubset G S {a} = { v ∈ S | G.Adj v a } := by
  ext v; simp

/-- The complement subset `S''_T := S \ S'_T` of vertices in `S` non-adjacent to at least one
vertex in `T`. -/
def nonCompleteSubset (G : SimpleGraph V) (S T : Set V) : Set V :=
  S \ completeSubset G S T

lemma nonCompleteSubset_def (G : SimpleGraph V) (S T : Set V) :
    nonCompleteSubset G S T = S \ completeSubset G S T := rfl

@[simp, grind =]
lemma mem_nonCompleteSubset (G : SimpleGraph V) (S T : Set V) (v : V) :
    v ∈ nonCompleteSubset G S T ↔ v ∈ S ∧ ∃ t ∈ T, ¬ G.Adj v t := by
  simp only [nonCompleteSubset, Set.mem_sdiff, mem_completeSubset, not_and, not_forall]
  refine ⟨fun ⟨hv, h⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, t, ht, hnt⟩ ↦ ⟨hv, fun _ ↦ ⟨t, ht, hnt⟩⟩⟩
  obtain ⟨t, ht⟩ := h hv
  exact ⟨t, by simpa using ht⟩

lemma nonCompleteSubset_singleton (G : SimpleGraph V) (S : Set V) (a : V) :
    nonCompleteSubset G S {a} = { v ∈ S | ¬ G.Adj v a } := by
  ext v; simp

lemma completeSubset_union_nonCompleteSubset (G : SimpleGraph V) (S T : Set V) :
    completeSubset G S T ∪ nonCompleteSubset G S T = S := by
  ext v
  simp only [Set.mem_union, mem_completeSubset, mem_nonCompleteSubset]
  refine ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1), fun hv ↦ ?_⟩
  by_cases h : ∀ t ∈ T, G.Adj v t
  · exact Or.inl ⟨hv, h⟩
  · push Not at h; exact Or.inr ⟨hv, h⟩

lemma disjoint_completeSubset_nonCompleteSubset (G : SimpleGraph V) (S T : Set V) :
    Disjoint (completeSubset G S T) (nonCompleteSubset G S T) := by
  rw [Set.disjoint_left]
  intro v hv1 hv2
  exact hv2.2 hv1

lemma completeSubset_anti {G : SimpleGraph V} {S T₁ T₂ : Set V} (hT : T₁ ⊆ T₂) :
    completeSubset G S T₂ ⊆ completeSubset G S T₁ :=
  fun _ ⟨hv, h⟩ ↦ ⟨hv, fun _ ht ↦ h _ (hT ht)⟩

lemma mem_pairLeftPart_self {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    x ∈ pairLeftPart G y :=
  (mem_pairLeftPart G y x).mpr ⟨hxy, fun h ↦ hna h.symm⟩

lemma mem_pairRightPart_self {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    y ∈ pairRightPart G x :=
  (mem_pairRightPart G x y).mpr ⟨hxy.symm, hna⟩

lemma mem_completeSubset_pairLeftPart_self {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    x ∈ completeSubset G (pairLeftPart G y) (pairCommonNeighbors G x y) :=
  ⟨mem_pairLeftPart_self hxy hna, fun _ ht ↦ ht.1⟩

lemma mem_completeSubset_pairRightPart_self {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    y ∈ completeSubset G (pairRightPart G x) (pairCommonNeighbors G x y) :=
  ⟨mem_pairRightPart_self hxy hna, fun _ ht ↦ ht.2⟩

lemma isClique_pairLeftPart [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) (y : V) :
    G.IsClique (pairLeftPart G y) := by
  intro u hu v hv huv
  by_contra hna
  simp only [mem_pairLeftPart] at hu hv
  exact absurd_of_indep_triple hα hu.1.symm hv.1.symm huv hu.2 hv.2 hna

lemma isClique_pairRightPart [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) (x : V) :
    G.IsClique (pairRightPart G x) :=
  isClique_pairLeftPart hα x

lemma disjoint_pairCommonNeighbors_pairLeftPart (G : SimpleGraph V) (x y : V) :
    Disjoint (pairCommonNeighbors G x y) (pairLeftPart G y) := by
  rw [Set.disjoint_left]
  intro z hzC hzX
  simp only [mem_pairCommonNeighbors] at hzC
  simp only [mem_pairLeftPart] at hzX
  exact hzX.2 hzC.2

lemma disjoint_pairCommonNeighbors_pairRightPart (G : SimpleGraph V) (x y : V) :
    Disjoint (pairCommonNeighbors G x y) (pairRightPart G x) := by
  rw [Set.disjoint_left]
  intro z hzC hzY
  simp only [mem_pairCommonNeighbors] at hzC
  simp only [mem_pairRightPart] at hzY
  exact hzY.2 hzC.1

lemma disjoint_pairLeftPart_pairRightPart [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {x y : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    Disjoint (pairLeftPart G y) (pairRightPart G x) := by
  rw [Set.disjoint_left]
  intro z hzX hzY
  simp only [mem_pairLeftPart] at hzX
  simp only [mem_pairRightPart] at hzY
  exact absurd_of_indep_triple hα hxy hzY.1.symm hzX.1.symm hna hzY.2 hzX.2

lemma pairCommonNeighbors_union_left_right_eq_univ (G : SimpleGraph V)
    {x y : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    pairCommonNeighbors G x y ∪ pairLeftPart G y ∪ pairRightPart G x = Set.univ := by
  ext z
  simp only [Set.mem_union, mem_pairCommonNeighbors, mem_pairLeftPart, mem_pairRightPart,
    Set.mem_univ, iff_true]
  by_cases hX : z ≠ y ∧ ¬ G.Adj y z
  · exact Or.inl (Or.inr hX)
  · by_cases hY : z ≠ x ∧ ¬ G.Adj x z
    · exact Or.inr hY
    · left; left
      push Not at hX hY
      by_cases hzx : z = x
      · subst hzx; exact absurd (hX hxy) (fun h ↦ hna h.symm)
      · by_cases hzy : z = y
        · subst hzy; exact absurd (hY hxy.symm) hna
        · exact ⟨hY hzx, hX hzy⟩

lemma ncard_pairCommonNeighbors_add_left_add_right [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {x y : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    (pairCommonNeighbors G x y).ncard + (pairLeftPart G y).ncard + (pairRightPart G x).ncard =
      Fintype.card V := by
  have hd1 := disjoint_pairCommonNeighbors_pairLeftPart G x y
  have hd2 := Disjoint.union_left (disjoint_pairCommonNeighbors_pairRightPart G x y)
    (disjoint_pairLeftPart_pairRightPart hα hxy hna)
  rw [← Set.ncard_union_eq hd1, ← Set.ncard_union_eq hd2,
    pairCommonNeighbors_union_left_right_eq_univ G hxy hna, Set.ncard_univ,
    Nat.card_eq_fintype_card]

lemma ncard_completeSubset_add_nonCompleteSubset [Finite V] (G : SimpleGraph V) (S T : Set V) :
    (completeSubset G S T).ncard + (nonCompleteSubset G S T).ncard = S.ncard := by
  rw [← Set.ncard_union_eq (disjoint_completeSubset_nonCompleteSubset G S T)
    (Set.toFinite _) (Set.toFinite _), completeSubset_union_nonCompleteSubset]

lemma ncard_completeSubset_anti [Finite V] {G : SimpleGraph V} {S T₁ T₂ : Set V}
    (hT : T₁ ⊆ T₂) :
    (completeSubset G S T₂).ncard ≤ (completeSubset G S T₁).ncard :=
  Set.ncard_le_ncard (completeSubset_anti hT) (Set.toFinite _)

/-- In a graph with `α(G) ≤ 2`, for any non-adjacent pair `(x, y)` and any `a ∈ N(x) ∩ N(y)`, the
non-neighbor subsets `X''_a ⊆ X` and `Y''_a ⊆ Y` are complete to each other. -/
lemma isCompleteBetween_nonCompleteSubset_singleton [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {x y a : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (ha : a ∈ pairCommonNeighbors G x y) :
    G.IsCompleteBetween (nonCompleteSubset G (pairLeftPart G y) {a})
      (nonCompleteSubset G (pairRightPart G x) {a}) := by
  intro u hu v hv
  rw [nonCompleteSubset_singleton] at hu hv
  rcases hu with ⟨huX, huna⟩
  rcases hv with ⟨hvY, hvna⟩
  have huv_ne : u ≠ v := fun h ↦
    Set.disjoint_left.mp (disjoint_pairLeftPart_pairRightPart hα hxy hna) huX (h ▸ hvY)
  have hua_ne : u ≠ a := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairLeftPart G x y) ha (h ▸ huX)
  have hva_ne : v ≠ a := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairRightPart G x y) ha (h ▸ hvY)
  by_contra hna_uv
  exact absurd_of_indep_triple hα huv_ne hua_ne hva_ne hna_uv huna hvna

/-- For non-adjacent vertices `u ≠ v` in `C = N(x) ∩ N(y)`, `X''_u` and `X''_v` are disjoint. -/
lemma disjoint_nonCompleteSubset_left_of_not_adj [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {x y u v : V}
    (hu : u ∈ pairCommonNeighbors G x y) (hv : v ∈ pairCommonNeighbors G x y)
    (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    Disjoint (nonCompleteSubset G (pairLeftPart G y) {u})
      (nonCompleteSubset G (pairLeftPart G y) {v}) := by
  rw [Set.disjoint_left]
  intro z hzu hzv
  rw [nonCompleteSubset_singleton] at hzu hzv
  have hzu_ne : z ≠ u := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairLeftPart G x y) hu (h ▸ hzu.1)
  have hzv_ne : z ≠ v := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairLeftPart G x y) hv (h ▸ hzv.1)
  exact absurd_of_indep_triple hα huv hzu_ne.symm hzv_ne.symm hna
    (fun h ↦ hzu.2 h.symm) (fun h ↦ hzv.2 h.symm)

/-- For non-adjacent vertices `u ≠ v` in `C = N(x) ∩ N(y)`, `Y''_u` and `Y''_v` are disjoint. -/
lemma disjoint_nonCompleteSubset_right_of_not_adj [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {x y u v : V}
    (hu : u ∈ pairCommonNeighbors G x y) (hv : v ∈ pairCommonNeighbors G x y)
    (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    Disjoint (nonCompleteSubset G (pairRightPart G x) {u})
      (nonCompleteSubset G (pairRightPart G x) {v}) := by
  rw [Set.disjoint_left]
  intro z hzu hzv
  rw [nonCompleteSubset_singleton] at hzu hzv
  have hzu_ne : z ≠ u := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairRightPart G x y) hu (h ▸ hzu.1)
  have hzv_ne : z ≠ v := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairRightPart G x y) hv (h ▸ hzv.1)
  exact absurd_of_indep_triple hα huv hzu_ne.symm hzv_ne.symm hna
    (fun h ↦ hzu.2 h.symm) (fun h ↦ hzv.2 h.symm)

/-- In an $\alpha$-critical graph `G` with `α(G) = 2`, for every common neighbor
`a ∈ N(x) ∩ N(y)`, both non-neighbor subsets `X''_a ⊆ X` and `Y''_a ⊆ Y` are nonempty. -/
theorem nonNeighbors_nonempty_of_mem_commonNeighbors [Finite V] {G : SimpleGraph V}
    (hcrit : IsAlphaCritical G) (hα : G.indepNum = 2) {x y a : V}
    (ha : a ∈ pairCommonNeighbors G x y) :
    (nonCompleteSubset G (pairLeftPart G y) {a}).Nonempty ∧
      (nonCompleteSubset G (pairRightPart G x) {a}).Nonempty := by
  rw [mem_pairCommonNeighbors] at ha
  obtain ⟨w, hwy, _, hnw_y, hnw_a⟩ := hcrit.exists_antiComplete_of_adj hα ha.2
  obtain ⟨z, hzx, _, hnz_x, hnz_a⟩ := hcrit.exists_antiComplete_of_adj hα ha.1
  refine ⟨⟨w, ?_⟩, ⟨z, ?_⟩⟩
  · rw [nonCompleteSubset_singleton]
    exact ⟨(mem_pairLeftPart G y w).mpr ⟨hwy, hnw_y⟩, fun h ↦ hnw_a h.symm⟩
  · rw [nonCompleteSubset_singleton]
    exact ⟨(mem_pairRightPart G x z).mpr ⟨hzx, hnz_x⟩, fun h ↦ hnz_a h.symm⟩

/-- Common-neighbor partition bounds in an $\alpha$-critical vertex-minimal counterexample
`(G, ℓ)` for any non-adjacent pair `x ≠ y` and `a ∈ C = N(x) ∩ N(y)`:
* `|X'_C| ≤ |X'_a| ≤ ℓ - 2` and `|Y'_C| ≤ |Y'_a| ≤ ℓ - 2`;
* `m + 4 ≤ |X''_a| + |Y|` and `m + 4 ≤ |Y''_a| + |X|`, where `m = (|V| - 1) / 2`. -/
theorem ncard_neighborPartition_bounds [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hmin : IsMinBicliqueCounterexample G ℓ) (hcrit : IsAlphaCritical G)
    {x y a : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) (ha : a ∈ pairCommonNeighbors G x y) :
    (completeSubset G (pairLeftPart G y) (pairCommonNeighbors G x y)).ncard ≤
        (completeSubset G (pairLeftPart G y) {a}).ncard ∧
      (completeSubset G (pairLeftPart G y) {a}).ncard ≤ ℓ - 2 ∧
    (completeSubset G (pairRightPart G x) (pairCommonNeighbors G x y)).ncard ≤
        (completeSubset G (pairRightPart G x) {a}).ncard ∧
      (completeSubset G (pairRightPart G x) {a}).ncard ≤ ℓ - 2 ∧
    (Fintype.card V - 1) / 2 + 4 ≤
        (nonCompleteSubset G (pairLeftPart G y) {a}).ncard + (pairRightPart G x).ncard ∧
    (Fintype.card V - 1) / 2 + 4 ≤
        (nonCompleteSubset G (pairRightPart G x) {a}).ncard + (pairLeftPart G y).ncard := by
  have hα : G.indepNum = 2 := hmin.1.1
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := nonNeighbors_nonempty_of_mem_commonNeighbors hcrit hα ha
  rw [nonCompleteSubset_singleton] at ha₁ ha₂
  have hX'_mono : (completeSubset G (pairLeftPart G y) (pairCommonNeighbors G x y)).ncard ≤
      (completeSubset G (pairLeftPart G y) {a}).ncard :=
    ncard_completeSubset_anti (Set.singleton_subset_iff.mpr ha)
  have hY'_mono : (completeSubset G (pairRightPart G x) (pairCommonNeighbors G x y)).ncard ≤
      (completeSubset G (pairRightPart G x) {a}).ncard :=
    ncard_completeSubset_anti (Set.singleton_subset_iff.mpr ha)
  have ha_a₁_ne : a ≠ a₁ := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairLeftPart G x y) ha (h ▸ ha₁.1)
  have ha_a₂_ne : a ≠ a₂ := fun h ↦
    Set.disjoint_left.mp (disjoint_pairCommonNeighbors_pairRightPart G x y) ha (h ▸ ha₂.1)
  have hX'_sub : completeSubset G (pairLeftPart G y) {a} ⊆
      G.neighborSet a ∩ G.neighborSet a₁ := by
    intro z hz
    rw [completeSubset_singleton] at hz
    have hza₁ : z ≠ a₁ := fun h ↦ ha₁.2 (h ▸ hz.2)
    have hadj₁ : G.Adj a₁ z := isClique_pairLeftPart hα.le y ha₁.1 hz.1 hza₁.symm
    exact ⟨hz.2.symm, hadj₁⟩
  have hY'_sub : completeSubset G (pairRightPart G x) {a} ⊆
      G.neighborSet a ∩ G.neighborSet a₂ := by
    intro z hz
    rw [completeSubset_singleton] at hz
    have hza₂ : z ≠ a₂ := fun h ↦ ha₂.2 (h ▸ hz.2)
    have hadj₂ : G.Adj a₂ z := isClique_pairRightPart hα.le x ha₂.1 hz.1 hza₂.symm
    exact ⟨hz.2.symm, hadj₂⟩
  have hX'_le : (completeSubset G (pairLeftPart G y) {a}).ncard ≤ ℓ - 2 :=
    (Set.ncard_le_ncard hX'_sub (Set.toFinite _)).trans
      (ncard_commonNeighbor_le_of_not_adj hmin ha_a₁_ne (fun h ↦ ha₁.2 h.symm)).2
  have hY'_le : (completeSubset G (pairRightPart G x) {a}).ncard ≤ ℓ - 2 :=
    (Set.ncard_le_ncard hY'_sub (Set.toFinite _)).trans
      (ncard_commonNeighbor_le_of_not_adj hmin ha_a₂_ne (fun h ↦ ha₂.2 h.symm)).2
  obtain ⟨hodd, h4l⟩ := odd_order_of_isMinBicliqueCounterexample hmin
  have hC_le : (pairCommonNeighbors G x y).ncard ≤ ℓ - 2 :=
    (ncard_commonNeighbor_le_of_not_adj hmin hxy hna).2
  have h2l : 2 ≤ ℓ := (ncard_commonNeighbor_le_of_not_adj hmin hxy hna).1
  have hsum := ncard_pairCommonNeighbors_add_left_add_right hα.le hxy hna
  have hpartX := ncard_completeSubset_add_nonCompleteSubset G (pairLeftPart G y) {a}
  have hpartY := ncard_completeSubset_add_nonCompleteSubset G (pairRightPart G x) {a}
  have hn : Fintype.card V = 2 * ((Fintype.card V - 1) / 2) + 1 := by
    rcases hodd with ⟨m, hm⟩
    omega
  refine ⟨hX'_mono, hX'_le, hY'_mono, hY'_le, ?_, ?_⟩ <;> omega

/-- Subtraction-form partition bounds for an $\alpha$-critical vertex-minimal counterexample
`(G, ℓ)`: `m + 4 - |Y| ≤ |X''_a|` and `m + 4 - |X| ≤ |Y''_a|`, where `m = (|V| - 1) / 2`. -/
theorem ncard_nonNeighbors_sub_bounds [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hmin : IsMinBicliqueCounterexample G ℓ) (hcrit : IsAlphaCritical G)
    {x y a : V} (hxy : x ≠ y) (hna : ¬ G.Adj x y) (ha : a ∈ pairCommonNeighbors G x y) :
    (Fintype.card V - 1) / 2 + 4 - (pairRightPart G x).ncard ≤
        (nonCompleteSubset G (pairLeftPart G y) {a}).ncard ∧
      (Fintype.card V - 1) / 2 + 4 - (pairLeftPart G y).ncard ≤
        (nonCompleteSubset G (pairRightPart G x) {a}).ncard := by
  have hb := ncard_neighborPartition_bounds hmin hcrit hxy hna ha
  exact ⟨by omega, by omega⟩

end PairPartition

end Papers.arxiv_2412_04522
