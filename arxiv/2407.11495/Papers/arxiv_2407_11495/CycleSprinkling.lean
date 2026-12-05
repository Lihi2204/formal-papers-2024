module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurício Collares, Sahar Diskin, Joshua
   Erde, Michael Krivelevich, "Long Cycles in Percolated Expanders", arXiv:2407.11495,
   https://arxiv.org/abs/2407.11495, DOI: https://doi.org/10.37236/13219. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.ThinningSprinkling
public import Papers.arxiv_2407_11495.Defs

/-!
# Path-Blocking, Double-Counting, and Two-Round Cycle Sprinkling

Deterministic path-blocking decomposition, good-vertex double-counting, successful-vertex cycle
closure, round-2 sprinkling lower bound, and two-round exposure reduction for Section 4 of *Long
Cycles in Percolated Expanders* (`arXiv:2407.11495`).

## Main declarations

- `Papers.arxiv_2407_11495.pathBlock`, `Papers.arxiv_2407_11495.pathBlockUnion`,
  `Papers.arxiv_2407_11495.exists_cycle_of_two_block_neighbors`:
  consecutive vertex-disjoint `k`-element blocks along a simple path `P` and cycle closure.
- `Papers.arxiv_2407_11495.adjBlocks`, `Papers.arxiv_2407_11495.goodVertices`,
  `Papers.arxiv_2407_11495.card_goodVertices_ge`:
  adjacent block indices, good vertices, and the expander double-counting inequality.
- `Papers.arxiv_2407_11495.bondOpenGraph_or`,
  `Papers.arxiv_2407_11495.roundTwo_exists_cycle_prob_ge`:
  round-2 probability lower bound from independent successful good vertices.
- `Papers.arxiv_2407_11495.twoRound_bondMeasure_real_ge`,
  `Papers.arxiv_2407_11495.twoRound_bondHasCycleEvent_real_ge`:
  two-round exposure reduction from `G_{p_1}` and `G_{p_2}` to `G_p`.

## Source correspondence

Corresponds to `Long_cyles_in_expanders.tex` (`arXiv:2407.11495`),
Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11495

open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped Finset ProbabilityTheory

section PathBlocks

variable {V : Type*}

private theorem getVert_injective_of_isPath {H : SimpleGraph V} {u₀ u₁ : V}
    {P : H.Walk u₀ u₁} (hP : P.IsPath) {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
    (hEq : P.getVert a = P.getVert b) : a = b := by
  have ha' : a < P.support.length := by rw [Walk.length_support]; omega
  have hb' : b < P.support.length := by rw [Walk.length_support]; omega
  rw [P.getVert_eq_support_getElem ha, P.getVert_eq_support_getElem hb] at hEq
  exact (List.Nodup.getElem_inj_iff hP.support_nodup).mp hEq

private theorem blockIndex_le_length {r k L : ℕ} (hrk : r * k ≤ L + 1) (i : Fin r) {j : ℕ}
    (hj : j < k) : i.1 * k + j ≤ L := by
  have h1 : (i.1 + 1) * k ≤ r * k := Nat.mul_le_mul_right k i.2
  have h2 : i.1 * k + j < (i.1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private def walkSlice {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) :
    ∀ (a m : ℕ), a + m ≤ P.length → H.Walk (P.getVert a) (P.getVert (a + m))
  | a, 0, _ => Walk.nil
  | a, m + 1, h =>
      (Walk.cons (P.adj_getVert_succ (by omega))
        (walkSlice P (a + 1) m (by omega))).copy rfl (by ring_nf)

private theorem walkSlice_length {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) :
    ∀ (a m : ℕ) (h : a + m ≤ P.length), (walkSlice P a m h).length = m
  | _, 0, _ => rfl
  | a, m + 1, h => by simp [walkSlice, walkSlice_length P (a + 1) m (by omega)]

private theorem walkSlice_support {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) :
    ∀ (a m : ℕ) (h : a + m ≤ P.length),
      (walkSlice P a m h).support = (List.range (m + 1)).map (fun t ↦ P.getVert (a + t))
  | a, 0, _ => by simp [walkSlice]
  | a, m + 1, h => by
      simp only [walkSlice, Walk.support_copy, Walk.support_cons,
        walkSlice_support P (a + 1) m (by omega), List.range_succ_eq_map, List.map_cons,
        List.map_map, Function.comp_def, Nat.add_zero]
      exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
        (List.map_congr_left fun t _ ↦ congrArg P.getVert (by omega)))

private theorem walkSlice_isPath {H : SimpleGraph V} {u₀ u₁ : V} {P : H.Walk u₀ u₁}
    (hP : P.IsPath) {a m : ℕ} (h : a + m ≤ P.length) : (walkSlice P a m h).IsPath := by
  rw [Walk.isPath_def, walkSlice_support, List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ hEq
  rw [List.mem_range] at ht₁ ht₂
  have := getVert_injective_of_isPath hP (by omega) (by omega) hEq
  omega

variable [DecidableEq V]

/-- The `i`-th consecutive block of `k` vertices along a walk `P`. -/
def pathBlock {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) {r : ℕ} (k : ℕ) (i : Fin r) :
    Finset V :=
  (Finset.range k).image fun j ↦ P.getVert (i.1 * k + j)

/-- Definitional expansion of `pathBlock`. -/
theorem pathBlock_def {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) {r : ℕ} (k : ℕ)
    (i : Fin r) :
    pathBlock P k i = (Finset.range k).image fun j ↦ P.getVert (i.1 * k + j) := by rfl

/-- Membership characterization for `pathBlock`. -/
@[simp]
theorem mem_pathBlock_iff {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) {r : ℕ} (k : ℕ)
    (i : Fin r) (v : V) :
    v ∈ pathBlock P k i ↔ ∃ j < k, P.getVert (i.1 * k + j) = v := by simp [pathBlock_def]

/-- The union of the first `r` consecutive `k`-vertex blocks along a walk `P`. -/
def pathBlockUnion {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) (r k : ℕ) : Finset V :=
  Finset.univ.biUnion (pathBlock (r := r) P k)

/-- Definitional expansion of `pathBlockUnion`. -/
theorem pathBlockUnion_def {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) (r k : ℕ) :
    pathBlockUnion P r k = Finset.univ.biUnion (pathBlock (r := r) P k) := by rfl

/-- Membership characterization for `pathBlockUnion`. -/
@[simp]
theorem mem_pathBlockUnion_iff {H : SimpleGraph V} {u₀ u₁ : V} (P : H.Walk u₀ u₁) (r k : ℕ)
    (v : V) :
    v ∈ pathBlockUnion P r k ↔ ∃ (i : Fin r) (j : ℕ), j < k ∧ P.getVert (i.1 * k + j) = v := by
  simp [pathBlockUnion_def]

/-- Each block along a simple path of length at least `r * k - 1` has cardinality `k`. -/
theorem card_pathBlock {H : SimpleGraph V} {u₀ u₁ : V} {P : H.Walk u₀ u₁}
    (hP : P.IsPath) {r k : ℕ} (hrk : r * k ≤ P.length + 1) (i : Fin r) :
    (pathBlock P k i).card = k := by
  rw [pathBlock_def, Finset.card_image_of_injOn]
  · simp
  · intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have := getVert_injective_of_isPath hP (blockIndex_le_length hrk i hj₁)
      (blockIndex_le_length hrk i hj₂) hEq
    omega

/-- Distinct blocks along a simple path of length at least `r * k - 1` are pairwise disjoint. -/
theorem pairwiseDisjoint_pathBlock {H : SimpleGraph V} {u₀ u₁ : V} {P : H.Walk u₀ u₁}
    (hP : P.IsPath) {r k : ℕ} (hrk : r * k ≤ P.length + 1) :
    (Set.univ : Set (Fin r)).PairwiseDisjoint (pathBlock P k) := by
  intro i₁ _ i₂ _ hne
  change Disjoint (pathBlock P k i₁) (pathBlock P k i₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_pathBlock_iff] at hv₁ hv₂
  rcases hv₁ with ⟨j₁, hj₁, rfl⟩; rcases hv₂ with ⟨j₂, hj₂, hEq⟩
  have hidx := getVert_injective_of_isPath hP (blockIndex_le_length hrk i₂ hj₂)
    (blockIndex_le_length hrk i₁ hj₁) hEq
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hj₁
  have hdiv : (i₂.1 * k + j₂) / k = (i₁.1 * k + j₁) / k := congrArg (· / k) hidx
  rw [Nat.mul_comm i₂.1 k, Nat.mul_comm i₁.1 k, Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
    Nat.div_eq_of_lt hj₂, Nat.div_eq_of_lt hj₁, Nat.add_zero, Nat.add_zero] at hdiv
  exact hne (Fin.ext hdiv.symm)

/-- The union of `r` consecutive `k`-blocks along a simple path has cardinality `r * k`. -/
theorem card_pathBlockUnion {H : SimpleGraph V} {u₀ u₁ : V} {P : H.Walk u₀ u₁}
    (hP : P.IsPath) {r k : ℕ} (hrk : r * k ≤ P.length + 1) :
    (pathBlockUnion P r k).card = r * k := by
  rw [pathBlockUnion_def, Finset.card_biUnion]
  · simp [card_pathBlock hP hrk]
  · intro i₁ _ i₂ _ hne
    exact pairwiseDisjoint_pathBlock hP hrk (Set.mem_univ _) (Set.mem_univ _) hne

/-- Every vertex in `pathBlockUnion P r k` lies in `P.support`. -/
theorem mem_support_of_mem_pathBlockUnion {H : SimpleGraph V} {u₀ u₁ : V} {P : H.Walk u₀ u₁}
    {r k : ℕ} {v : V} (hv : v ∈ pathBlockUnion P r k) : v ∈ P.support := by
  rw [mem_pathBlockUnion_iff] at hv
  rcases hv with ⟨i, j, _, rfl⟩
  exact P.getVert_mem_support (i.1 * k + j)

/-- **Cycle closure from two separated blocks**: if `v ∉ pathBlockUnion P r k` has edges in `H'`
to blocks `i` and `j` with `i.1 + gap + 1 ≤ j.1`, then `H ⊔ H'` has a cycle of length
`≥ gap * k + 2`. -/
theorem exists_cycle_of_two_block_neighbors {H H' : SimpleGraph V} {u₀ u₁ : V}
    {P : H.Walk u₀ u₁} (hP : P.IsPath) {r k gap : ℕ} (hrk : r * k ≤ P.length + 1)
    {v v_f v_l : V} (hv : v ∉ pathBlockUnion P r k) {i j : Fin r}
    (hij : i.1 + gap + 1 ≤ j.1)
    (hvf_mem : v_f ∈ pathBlock P k i) (hvl_mem : v_l ∈ pathBlock P k j)
    (hvf : H'.Adj v v_f) (hvl : H'.Adj v v_l) :
    HasCycleOfLength (H ⊔ H') (gap * k + 2) := by
  rw [mem_pathBlock_iff] at hvf_mem hvl_mem
  rcases hvf_mem with ⟨j₁, hj₁, rfl⟩; rcases hvl_mem with ⟨j₂, hj₂, rfl⟩
  set a : ℕ := i.1 * k + j₁
  set b : ℕ := j.1 * k + j₂
  have ha_lt_b : a + gap * k + 1 ≤ b := by
    have h1 : (i.1 + 1) * k + gap * k ≤ j.1 * k := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k (by omega)
    have h2 : a + 1 ≤ (i.1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hb_lt_rk : b < r * k := by
    have h1 : (j.1 + 1) * k ≤ r * k := Nat.mul_le_mul_right k j.2
    have h2 : b < (j.1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
  have ham_le : a + m ≤ P.length := by omega
  let Q₀ : H.Walk (P.getVert a) (P.getVert (a + m)) := walkSlice P a m ham_le
  let Q : (H ⊔ H').Walk (P.getVert a) (P.getVert (a + m)) :=
    Q₀.map (SimpleGraph.Hom.ofLE (le_sup_left : H ≤ H ⊔ H'))
  have hQ_path : Q.IsPath := (walkSlice_isPath hP ham_le).map Function.injective_id
  have hv_not_Q : v ∉ Q.support := by
    intro hvQ
    simp only [Q, Q₀, Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id, walkSlice_support,
      List.mem_map, List.mem_range] at hvQ
    rcases hvQ with ⟨t, ht, hvt⟩
    have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hj₁
    apply hv; rw [mem_pathBlockUnion_iff]
    refine ⟨⟨(a + t) / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
      (a + t) % k, Nat.mod_lt _ hkpos, ?_⟩
    rw [Nat.mul_comm, Nat.div_add_mod, hvt]
  let c : (H ⊔ H').Walk v v := Walk.cons (Or.inr hvf) (Q.concat (Or.inr (hm ▸ hvl.symm)))
  rw [hasCycleOfLength_iff]
  refine ⟨v, c, ?_, ?_⟩
  · have hv_not_edge : ∀ e ∈ Q.edges, v ∉ e := fun e he hve ↦
      hv_not_Q (Q.mem_support_of_mem_edges he hve)
    have hne_edge : s(v, P.getVert a) ≠ s(P.getVert (a + m), v) := by
      intro hEq; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hva, _⟩ | ⟨_, haeq⟩
      · exact hv_not_Q (hva ▸ Q.end_mem_support)
      · have := getVert_injective_of_isPath hP (by omega) ham_le haeq; omega
    have hc_edges : c.edges.Nodup := by
      simp only [c, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
      rw [List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
      refine ⟨?_, hQ_path.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
      · rintro (hQ | hEq)
        · exact hv_not_edge _ hQ (Sym2.mem_mk_left _ _)
        · exact hne_edge hEq
      · intro e he e' he' hEq
        rw [List.mem_singleton] at he'; subst he'; subst hEq
        exact hv_not_edge _ he (Sym2.mem_mk_right _ _)
    have hc_tail : c.support.tail.Nodup := by
      simp only [c, Walk.support_cons, Walk.support_concat, List.tail_cons, List.nodup_append]
      refine ⟨hQ_path.support_nodup, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton] at hy; exact hv_not_Q (hy ▸ hxy ▸ hx)
    exact Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk hc_edges) (by simp [c])) hc_tail
  · simp only [c, Q, Q₀, Walk.length_cons, Walk.length_concat, Walk.length_map, walkSlice_length]
    omega

end PathBlocks

section GoodVertices

variable {V : Type*}

/-- Block indices `i : Fin r` for which `v` has a neighbor in `blocks i` in `G`. -/
noncomputable def adjBlocks (G : SimpleGraph V) {r : ℕ} (blocks : Fin r → Finset V) (v : V) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ u ∈ blocks i, G.Adj v u

/-- Definitional expansion of `adjBlocks`. -/
theorem adjBlocks_def (G : SimpleGraph V) {r : ℕ} (blocks : Fin r → Finset V) (v : V)
    [DecidablePred fun i : Fin r ↦ ∃ u ∈ blocks i, G.Adj v u] :
    adjBlocks G blocks v = Finset.univ.filter fun i ↦ ∃ u ∈ blocks i, G.Adj v u := by
  classical
  unfold adjBlocks; ext i; simp

/-- Membership characterization for `adjBlocks`. -/
@[simp]
theorem mem_adjBlocks_iff (G : SimpleGraph V) {r : ℕ} (blocks : Fin r → Finset V) (v : V)
    (i : Fin r) : i ∈ adjBlocks G blocks v ↔ ∃ u ∈ blocks i, G.Adj v u := by
  classical
  simp [adjBlocks_def]

variable [Fintype V] [DecidableEq V]

/-- Vertices outside `⋃ i, blocks i` adjacent to at least `θ` distinct blocks in `G`. -/
noncomputable def goodVertices (G : SimpleGraph V) {r : ℕ} (blocks : Fin r → Finset V) (θ : ℕ) :
    Finset V := by
  classical
  exact (Finset.univ \ Finset.univ.biUnion blocks).filter fun v ↦ θ ≤ (adjBlocks G blocks v).card

/-- Definitional expansion of `goodVertices`. -/
theorem goodVertices_def (G : SimpleGraph V) {r : ℕ} (blocks : Fin r → Finset V) (θ : ℕ) :
    goodVertices G blocks θ =
      (Finset.univ \ Finset.univ.biUnion blocks).filter fun v ↦
        θ ≤ (adjBlocks G blocks v).card := by
  classical
  unfold goodVertices; ext v; simp

/-- Membership characterization for `goodVertices`. -/
@[simp]
theorem mem_goodVertices_iff (G : SimpleGraph V) {r : ℕ} (blocks : Fin r → Finset V) (θ : ℕ)
    (v : V) :
    v ∈ goodVertices G blocks θ ↔
      v ∉ Finset.univ.biUnion blocks ∧ θ ≤ (adjBlocks G blocks v).card := by
  simp [goodVertices_def]

/-- **Good-vertex double-counting inequality**: in a `(k, d)`-expander `G`, if each of `r` blocks
has cardinality `k`, then `r * (k * d - r * k) ≤ |goodVertices G blocks θ| * r + |V| * θ`. -/
theorem card_goodVertices_ge (G : SimpleGraph V) {k d r : ℕ} {blocks : Fin r → Finset V}
    (hexp : IsKDExpander G k d) (hcard : ∀ i : Fin r, (blocks i).card = k) (θ : ℕ) :
    (r : ℝ) * ((k * d : ℝ) - (r * k : ℝ)) ≤
      ((goodVertices G blocks θ).card : ℝ) * (r : ℝ) + (Fintype.card V : ℝ) * (θ : ℝ) := by
  classical
  set P_set : Finset V := Finset.univ.biUnion blocks
  set rest : Finset V := Finset.univ \ P_set
  have hP_card : P_set.card ≤ r * k := Finset.card_biUnion_le.trans (by simp [hcard])
  have hblock_low : ∀ i : Fin r,
      (k * d : ℝ) - (r * k : ℝ) ≤
        (((G.externalNeighborFinset (blocks i) \ P_set).card : ℕ) : ℝ) := by
    intro i
    have hN := (isKDExpander_iff G k d).mp hexp (blocks i) (hcard i)
    have hsub : G.externalNeighborFinset (blocks i) ⊆
        (G.externalNeighborFinset (blocks i) \ P_set) ∪ P_set := fun v hv ↦ by
      by_cases hvp : v ∈ P_set
      · exact Finset.mem_union_right _ hvp
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvp⟩)
    have hnat : k * d ≤ (G.externalNeighborFinset (blocks i) \ P_set).card + r * k :=
      hN.trans ((Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hP_card _)))
    have hreal : ((k * d : ℕ) : ℝ) ≤
        ((G.externalNeighborFinset (blocks i) \ P_set).card : ℝ) + ((r * k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal; linarith
  have hdouble :
      ∑ v ∈ rest, (adjBlocks G blocks v).card =
        ∑ i : Fin r, (G.externalNeighborFinset (blocks i) \ P_set).card := by
    have h1 : ∀ v ∈ rest,
        (adjBlocks G blocks v).card = ∑ i : Fin r, if i ∈ adjBlocks G blocks v then 1 else 0 :=
      fun v _ ↦ by rw [← Finset.card_filter]; congr 1; ext i; simp
    have h2 : ∀ i : Fin r,
        (G.externalNeighborFinset (blocks i) \ P_set).card =
          ∑ v ∈ rest, if i ∈ adjBlocks G blocks v then 1 else 0 := fun i ↦ by
      rw [← Finset.card_filter]; congr 1; ext v
      simp only [rest, P_set, Finset.mem_sdiff, Finset.mem_univ, true_and,
        SimpleGraph.mem_externalNeighborFinset_iff, Finset.mem_filter, mem_adjBlocks_iff,
        Finset.mem_biUnion]
      exact ⟨fun ⟨⟨_, u, hu, hadj⟩, hnot⟩ ↦ ⟨hnot, u, hu, hadj.symm⟩,
        fun ⟨hnot, u, hu, hadj⟩ ↦ ⟨⟨fun hmem ↦ hnot ⟨i, hmem⟩, u, hu, hadj.symm⟩, hnot⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (h2 i).symm
  have hupper_nat :
      ∑ v ∈ rest, (adjBlocks G blocks v).card ≤
        (goodVertices G blocks θ).card * r + Fintype.card V * θ := by
    have hsub : goodVertices G blocks θ ⊆ rest := fun v hv ↦ by
      simp only [rest, P_set, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ((mem_goodVertices_iff G blocks θ v).mp hv).1
    rw [← Finset.union_sdiff_of_subset hsub, Finset.sum_union Finset.disjoint_sdiff]
    refine Nat.add_le_add ?_ ?_
    · exact (Finset.sum_le_sum fun v _ ↦ by
        simpa using Finset.card_le_univ (adjBlocks G blocks v)).trans_eq (by simp)
    · refine (Finset.sum_le_sum fun v hv ↦ ?_).trans
        ((by simp : (∑ _v ∈ rest \ goodVertices G blocks θ, θ) =
          (rest \ goodVertices G blocks θ).card * θ).trans_le
          (Nat.mul_le_mul_right θ (Finset.card_le_univ _)))
      rw [Finset.mem_sdiff] at hv
      have : ¬ (θ ≤ (adjBlocks G blocks v).card) := fun hge ↦
        hv.2 ((mem_goodVertices_iff G blocks θ v).mpr ⟨(Finset.mem_sdiff.mp hv.1).2, hge⟩)
      omega
  have hlower_real :
      (r : ℝ) * ((k * d : ℝ) - (r * k : ℝ)) ≤
        ((∑ v ∈ rest, (adjBlocks G blocks v).card : ℕ) : ℝ) := by
    rw [hdouble, Nat.cast_sum]
    exact (by simp; ring : (r : ℝ) * ((k * d : ℝ) - (r * k : ℝ)) =
      ∑ _i : Fin r, ((k * d : ℝ) - (r * k : ℝ))).trans_le
      (Finset.sum_le_sum fun i _ ↦ hblock_low i)
  exact hlower_real.trans (by exact_mod_cast hupper_nat)

end GoodVertices

section Sprinkling

/-- Pointwise Boolean OR of two bond configurations corresponds to the graph join (edge union)
of their open subgraphs. -/
theorem bondOpenGraph_or {V : Type*} (G : SimpleGraph V) (ω₁ ω₂ : G.edgeSet → Bool) :
    G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e) = G.bondOpenGraph ω₁ ⊔ G.bondOpenGraph ω₂ := by
  ext u v
  simp only [SimpleGraph.bondOpenGraph_adj, SimpleGraph.sup_adj, Bool.or_eq_true]
  exact ⟨fun ⟨h, h'⟩ ↦ h'.elim (fun h₁ ↦ Or.inl ⟨h, h₁⟩) (fun h₂ ↦ Or.inr ⟨h, h₂⟩),
    fun h' ↦ h'.elim (fun ⟨h, h₁⟩ ↦ ⟨h, Or.inl h₁⟩) (fun ⟨h, h₂⟩ ↦ ⟨h, Or.inr h₂⟩)⟩

private theorem bernoulliHomMeasure_real_inter_of_disjoint
    {ι : Type*} [Finite ι] (p : unitInterval) (S : Set ι) {A B : Set (ι → Bool)}
    (hA : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hB : ∀ ω₁ ω₂, (∀ i ∉ S, ω₁ i = ω₂ i) → (ω₁ ∈ B ↔ ω₂ ∈ B)) :
    (bernoulliHomMeasure ι p).real (A ∩ B) =
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B := by
  set e := splitSetMeasurableEquiv S
  set μ := bernoulliHomMeasure ι p
  set μ₁ := bernoulliProdMeasure (fun _ : S ↦ p)
  set μ₂ := bernoulliProdMeasure (fun _ : (Sᶜ : Set ι) ↦ p)
  have hmp : MeasurePreserving e μ (μ₁.prod μ₂) := by
    simpa [μ, μ₁, μ₂, bernoulliHomMeasure_def] using
      measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) S
  set E₁ : Set (S → Bool) := {τ | e.symm (τ, fun _ ↦ false) ∈ A}
  set E₂ : Set ((Sᶜ : Set ι) → Bool) := {τ' | e.symm (fun _ ↦ false, τ') ∈ B}
  have hA_eq : A = e ⁻¹' (E₁ ×ˢ Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, E₁, Set.mem_ofPred_eq, e,
      splitSetMeasurableEquiv_apply]
    exact hA ω _ fun i hi ↦ by rw [splitSetMeasurableEquiv_symm_apply_of_mem S _ hi]; rfl
  have hB_eq : B = e ⁻¹' (Set.univ ×ˢ E₂) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, E₂, Set.mem_ofPred_eq, e,
      splitSetMeasurableEquiv_apply]
    exact hB ω _ fun i hi ↦ by rw [splitSetMeasurableEquiv_symm_apply_of_notMem S _ hi]; rfl
  have hAB_eq : A ∩ B = e ⁻¹' (E₁ ×ˢ E₂) := by
    rw [hA_eq, hB_eq, ← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  have hE₁ : MeasurableSet E₁ := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hE₂ : MeasurableSet E₂ := by rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [Measure.real_def, Measure.real_def, Measure.real_def, hAB_eq, hA_eq, hB_eq,
    hmp.measure_preimage (hE₁.prod hE₂).nullMeasurableSet,
    hmp.measure_preimage (hE₁.prod MeasurableSet.univ).nullMeasurableSet,
    hmp.measure_preimage (MeasurableSet.univ.prod hE₂).nullMeasurableSet,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul, ENNReal.toReal_mul]

private theorem bernoulliHomMeasure_real_iInter_of_pairwiseDisjoint
    {ι α : Type*} [Finite ι] (p : unitInterval) (s : Finset α)
    (F : α → Finset ι) (hdisj : (s : Set α).PairwiseDisjoint F)
    (E : α → Set (ι → Bool))
    (hdep : ∀ a ∈ s, ∀ ω₁ ω₂ : ι → Bool,
      (∀ i ∈ F a, ω₁ i = ω₂ i) → (ω₁ ∈ E a ↔ ω₂ ∈ E a)) :
    (bernoulliHomMeasure ι p).real (⋂ a ∈ s, E a) =
      ∏ a ∈ s, (bernoulliHomMeasure ι p).real (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hdisj_s := hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hdep_s : ∀ b ∈ s, ∀ ω₁ ω₂, (∀ i ∈ F b, ω₁ i = ω₂ i) → (ω₁ ∈ E b ↔ ω₂ ∈ E b) :=
        fun b hb ↦ hdep b (Finset.mem_insert_of_mem hb)
      have hbi : (⋂ b ∈ insert a s, E b) = E a ∩ ⋂ b ∈ s, E b := by ext ω; simp
      rw [hbi, bernoulliHomMeasure_real_inter_of_disjoint p (F a : Set ι)
        (hdep a (Finset.mem_insert_self a s))
        (fun ω₁ ω₂ hEq ↦ by
          simp only [Set.mem_iInter]
          refine forall₂_congr fun b hb ↦ hdep_s b hb ω₁ ω₂ fun i hi ↦ ?_
          have hdisj_ab : Disjoint (F a) (F b) :=
            hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
          exact hEq i (Finset.disjoint_right.mp hdisj_ab hi)),
        Finset.prod_insert ha, ih hdisj_s hdep_s]

private theorem bernoulliHomMeasure_real_exists_true {ι : Type*} [Finite ι]
    (p : unitInterval) (F : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω | ∃ i ∈ F, ω i = true} = 1 - (1 - (p : ℝ)) ^ F.card := by
  have hcomp : {ω : ι → Bool | ∃ i ∈ F, ω i = true} =
      {ω : ι → Bool | ∀ i ∈ F, ω i = false}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, Bool.not_eq_false, exists_prop]
  have hm : MeasurableSet {ω : ι → Bool | ∀ i ∈ F, ω i = false} := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [hcomp, probReal_compl_eq_one_sub hm, bernoulliHomMeasure_real_forall_false]

private theorem orderEmb_add_le {n m : ℕ} (f : Fin n ↪o Fin m) :
    ∀ (d : ℕ) (x y : Fin n), x.1 + d ≤ y.1 → (f x).1 + d ≤ (f y).1
  | 0, x, y, h => by simpa using f.monotone (show x ≤ y from h)
  | d + 1, x, y, h => by
      let z : Fin n := ⟨x.1 + d, by omega⟩
      have hxz : (f x).1 + d ≤ (f z).1 := orderEmb_add_le f d x z (le_refl _)
      have hzy : (f z).1 < (f y).1 := f.strictMono (show z < y by exact Nat.lt_of_succ_le h)
      omega

/-- **Round-2 cycle probability lower bound**: for `ω₁` whose open graph contains a simple path
`P` with `r * k ≤ P.length + 1` and `3 * q ≤ θ`, under `G.bondMeasure p₂`, the probability that
`ω₁ || ω₂` has a cycle of length `≥ q * k + 2` is at least
`1 - (1 - (1 - (1 - p₂)^q)^2)^g`, where `g = |goodVertices G (pathBlock P k) θ|`. -/
theorem roundTwo_exists_cycle_prob_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ω₁ : G.edgeSet → Bool)
    {u₀ u₁ : V} (P : (G.bondOpenGraph ω₁).Walk u₀ u₁) (hP : P.IsPath)
    {r k θ q : ℕ} (hrk : r * k ≤ P.length + 1) (hθ : 3 * q ≤ θ) (p₂ : unitInterval) :
    1 - (1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2) ^
        (goodVertices G (pathBlock (r := r) P k) θ).card ≤
      (G.bondMeasure p₂).real
        {ω₂ | HasCycleOfLength (G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)) (q * k + 2)} := by
  classical
  have : Finite G.edgeSet := Subtype.finite
  set blocks : Fin r → Finset V := pathBlock (r := r) P k
  set P_set : Finset V := pathBlockUnion P r k
  set good : Finset V := goodVertices G blocks θ
  have hdisj_blocks := pairwiseDisjoint_pathBlock hP hrk
  have hex_vert : ∀ v i, i ∈ adjBlocks G blocks v → ∃ u ∈ blocks i, G.Adj v u :=
    fun v i hi ↦ (mem_adjBlocks_iff G blocks v i).mp hi
  let wVert (v : V) (i : Fin r) (hi : i ∈ adjBlocks G blocks v) : V :=
    Classical.choose (hex_vert v i hi)
  have hwv_mem : ∀ v i hi, wVert v i hi ∈ blocks i :=
    fun v i hi ↦ (Classical.choose_spec (hex_vert v i hi)).1
  have hwv_adj : ∀ v i hi, G.Adj v (wVert v i hi) :=
    fun v i hi ↦ (Classical.choose_spec (hex_vert v i hi)).2
  let wEdge (v : V) (i : Fin r) (hi : i ∈ adjBlocks G blocks v) : G.edgeSet :=
    ⟨s(v, wVert v i hi), G.mem_edgeSet.mpr (hwv_adj v i hi)⟩
  have hwe_inj : ∀ {v} (_ : v ∈ good) {i₁ i₂} (hi₁ : i₁ ∈ adjBlocks G blocks v)
      (hi₂ : i₂ ∈ adjBlocks G blocks v), wEdge v i₁ hi₁ = wEdge v i₂ hi₂ → i₁ = i₂ := by
    intro v hv i₁ i₂ hi₁ hi₂ hEq
    have hsym : s(v, wVert v i₁ hi₁) = s(v, wVert v i₂ hi₂) := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, huEq⟩ | ⟨hvu, _⟩
    · by_contra hne
      exact Finset.disjoint_left.mp (hdisj_blocks (Set.mem_univ i₁) (Set.mem_univ i₂) hne)
        (hwv_mem v i₁ hi₁) (huEq ▸ hwv_mem v i₂ hi₂)
    · exact False.elim (((mem_goodVertices_iff G blocks θ v).mp hv).1
        (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, hvu ▸ hwv_mem v i₂ hi₂⟩))
  let emb (v : V) : Fin (adjBlocks G blocks v).card ↪o Fin r :=
    (adjBlocks G blocks v).orderEmbOfFin rfl
  let firstBlk (v : {x // x ∈ good}) (t : Fin q) : Fin r :=
    emb v.1 ⟨t.1, by have := ((mem_goodVertices_iff G blocks θ v.1).mp v.2).2; omega⟩
  let lastBlk (v : {x // x ∈ good}) (t : Fin q) : Fin r :=
    emb v.1 ⟨(adjBlocks G blocks v.1).card - q + t.1, by
      have := ((mem_goodVertices_iff G blocks θ v.1).mp v.2).2; omega⟩
  have hfirst_mem : ∀ v t, firstBlk v t ∈ adjBlocks G blocks v.1 := fun v _ ↦
    Finset.orderEmbOfFin_mem (adjBlocks G blocks v.1) rfl _
  have hlast_mem : ∀ v t, lastBlk v t ∈ adjBlocks G blocks v.1 := fun v _ ↦
    Finset.orderEmbOfFin_mem (adjBlocks G blocks v.1) rfl _
  have hgap : ∀ v (t₁ t₂ : Fin q), (firstBlk v t₁).1 + q + 1 ≤ (lastBlk v t₂).1 := fun v t₁ t₂ ↦ by
    have hge := ((mem_goodVertices_iff G blocks θ v.1).mp v.2).2
    simpa [firstBlk, lastBlk, Nat.add_assoc] using orderEmb_add_le (emb v.1) (q + 1)
      ⟨t₁.1, by omega⟩ ⟨(adjBlocks G blocks v.1).card - q + t₂.1, by omega⟩ (by dsimp only; omega)
  let E_first (v : {x // x ∈ good}) : Finset G.edgeSet :=
    Finset.univ.image fun t : Fin q ↦ wEdge v.1 (firstBlk v t) (hfirst_mem v t)
  let E_last (v : {x // x ∈ good}) : Finset G.edgeSet :=
    Finset.univ.image fun t : Fin q ↦ wEdge v.1 (lastBlk v t) (hlast_mem v t)
  have hEf_card : ∀ v, (E_first v).card = q := fun v ↦ by
    refine (Finset.card_image_of_injective _ ?_).trans (by simp)
    intro t₁ t₂ hEq
    have hblk := hwe_inj v.2 (hfirst_mem v t₁) (hfirst_mem v t₂) hEq
    have hval := congrArg Fin.val ((emb v.1).injective hblk)
    exact Fin.ext hval
  have hEl_card : ∀ v, (E_last v).card = q := fun v ↦ by
    refine (Finset.card_image_of_injective _ ?_).trans (by simp)
    intro t₁ t₂ hEq
    have hblk := hwe_inj v.2 (hlast_mem v t₁) (hlast_mem v t₂) hEq
    have hval := congrArg Fin.val ((emb v.1).injective hblk)
    exact Fin.ext (Nat.add_left_cancel hval)
  have hEf_El_disj : ∀ v, Disjoint (E_first v) (E_last v) := fun v ↦ by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases Finset.mem_image.mp he₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨t₂, _, hEq⟩
    have hblk : (lastBlk v t₂).1 = (firstBlk v t₁).1 :=
      congrArg Fin.val (hwe_inj v.2 (hlast_mem v t₂) (hfirst_mem v t₁) hEq)
    have hle := hgap v t₁ t₂
    omega
  have hF_disj :
      (good.attach : Set {x // x ∈ good}).PairwiseDisjoint (fun v ↦ E_first v ∪ E_last v) := by
    intro v _ w _ hvw
    refine Finset.disjoint_left.mpr fun e hev hew ↦ ?_
    have hex_end : ∀ x, e ∈ E_first x ∪ E_last x → ∃ u ∈ P_set, e.1 = s(x.1, u) := fun x hex ↦ by
      rcases Finset.mem_union.mp hex with hf | hl
      · rcases Finset.mem_image.mp hf with ⟨t, _, rfl⟩
        exact ⟨wVert x.1 (firstBlk x t) (hfirst_mem x t),
          Finset.mem_biUnion.mpr
            ⟨firstBlk x t, Finset.mem_univ _, hwv_mem x.1 (firstBlk x t) (hfirst_mem x t)⟩,
          rfl⟩
      · rcases Finset.mem_image.mp hl with ⟨t, _, rfl⟩
        exact ⟨wVert x.1 (lastBlk x t) (hlast_mem x t),
          Finset.mem_biUnion.mpr
            ⟨lastBlk x t, Finset.mem_univ _, hwv_mem x.1 (lastBlk x t) (hlast_mem x t)⟩,
          rfl⟩
    rcases hex_end v hev with ⟨u₁, _, he₁⟩; rcases hex_end w hew with ⟨u₂, hu₂, he₂⟩
    rw [he₁, Sym2.eq_iff] at he₂
    rcases he₂ with ⟨hEq, _⟩ | ⟨hvu₂, _⟩
    · exact hvw (Subtype.ext hEq)
    · exact ((mem_goodVertices_iff G blocks θ v.1).mp v.2).1 (hvu₂ ▸ hu₂)
  let S_ev (v : {x // x ∈ good}) : Set (G.edgeSet → Bool) :=
    {ω₂ | (∃ e ∈ E_first v, ω₂ e = true) ∧ (∃ e ∈ E_last v, ω₂ e = true)}
  have hS_prob : ∀ v, (G.bondMeasure p₂).real (S_ev v) = (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2 := fun v ↦ by
    rw [SimpleGraph.bondMeasure_def]
    change (bernoulliHomMeasure G.edgeSet p₂).real
      ({ω₂ | ∃ e ∈ E_first v, ω₂ e = true} ∩ {ω₂ | ∃ e ∈ E_last v, ω₂ e = true}) = _
    rw [bernoulliHomMeasure_real_inter_of_disjoint p₂ (E_first v : Set G.edgeSet)
      (fun _ _ h ↦ exists_congr fun e ↦ and_congr_right fun he ↦ by rw [h e he])
      (fun _ _ h ↦ exists_congr fun e ↦ and_congr_right fun he ↦ by
        rw [h e (Finset.disjoint_right.mp (hEf_El_disj v) he)]),
      bernoulliHomMeasure_real_exists_true, bernoulliHomMeasure_real_exists_true,
      hEf_card v, hEl_card v, pow_two]
  have hInter_prob :
      (G.bondMeasure p₂).real (⋂ v ∈ good.attach, (S_ev v)ᶜ) =
        (1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2) ^ good.card := by
    rw [SimpleGraph.bondMeasure_def, bernoulliHomMeasure_real_iInter_of_pairwiseDisjoint p₂
      good.attach (fun v ↦ E_first v ∪ E_last v) hF_disj (fun v ↦ (S_ev v)ᶜ)
      (fun _ _ _ _ hEq ↦ not_congr (and_congr
        (exists_congr fun e ↦ and_congr_right fun he ↦ by rw [hEq e (Finset.mem_union_left _ he)])
        (exists_congr fun e ↦ and_congr_right fun he ↦ by
          rw [hEq e (Finset.mem_union_right _ he)])))]
    have hprod : ∀ v ∈ good.attach, (bernoulliHomMeasure G.edgeSet p₂).real (S_ev v)ᶜ =
        1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2 := fun v _ ↦ by
      rw [← SimpleGraph.bondMeasure_def,
        probReal_compl_eq_one_sub (measurableSet_bondEvent_of_finite G _), hS_prob v]
    rw [Finset.prod_congr rfl hprod]; simp
  have hUnion_sub : (⋃ v ∈ good.attach, S_ev v) ⊆
      {ω₂ | HasCycleOfLength (G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)) (q * k + 2)} := by
    intro ω₂ hω₂
    simp only [Set.mem_iUnion] at hω₂
    rcases hω₂ with ⟨v, _, ⟨e₁, he₁, hopen₁⟩, ⟨e₂, he₂, hopen₂⟩⟩
    rcases Finset.mem_image.mp he₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨t₂, _, rfl⟩
    rw [Set.mem_ofPred_eq, bondOpenGraph_or]
    exact exists_cycle_of_two_block_neighbors hP hrk
      ((mem_goodVertices_iff G blocks θ v.1).mp v.2).1 (hgap v t₁ t₂)
      (hwv_mem v.1 (firstBlk v t₁) (hfirst_mem v t₁))
      (hwv_mem v.1 (lastBlk v t₂) (hlast_mem v t₂))
      ((SimpleGraph.bondOpenGraph_adj G ω₂ _ _).mpr
        ⟨hwv_adj v.1 (firstBlk v t₁) (hfirst_mem v t₁), hopen₁⟩)
      ((SimpleGraph.bondOpenGraph_adj G ω₂ _ _).mpr
        ⟨hwv_adj v.1 (lastBlk v t₂) (hlast_mem v t₂), hopen₂⟩)
  have hUnion_eq : (⋃ v ∈ good.attach, S_ev v) = (⋂ v ∈ good.attach, (S_ev v)ᶜ)ᶜ := by ext ω₂; simp
  rw [← hInter_prob, ← probReal_compl_eq_one_sub (measurableSet_bondEvent_of_finite G _),
    ← hUnion_eq]
  exact measureReal_mono hUnion_sub

/-- **Two-round exposure reduction**: if `p₁ ≤ p` with `p₁ < 1` and `p₂ = sprinklingProb p₁ p`,
and every `ω₁ ∈ A` achieves round-2 probability at least `β ≥ 0` for `ω₁ || ω₂ ∈ B`, then
`(G.bondMeasure p).real B ≥ (G.bondMeasure p₁).real A * β`. -/
theorem twoRound_bondMeasure_real_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    {p₁ p : unitInterval} (hp₁p : p₁ ≤ p) (hp₁ : (p₁ : ℝ) < 1)
    (A B : Set (G.edgeSet → Bool)) {β : ℝ} (hβ : 0 ≤ β)
    (hstep : ∀ ω₁ ∈ A,
      β ≤ (G.bondMeasure (sprinklingProb p₁ p)).real {ω₂ | (fun e ↦ ω₁ e || ω₂ e) ∈ B}) :
    (G.bondMeasure p₁).real A * β ≤ (G.bondMeasure p).real B := by
  set p₂ : unitInterval := sprinklingProb p₁ p
  set f : (G.edgeSet → Bool) × (G.edgeSet → Bool) → (G.edgeSet → Bool) :=
    fun z e ↦ z.1 e || z.2 e
  have hf : Measurable f := measurable_snd.comp measurable_sprinklingMap
  have hmap : ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).map f = G.bondMeasure p := by
    simp only [SimpleGraph.bondMeasure_def, bernoulliHomMeasure_def]
    exact map_snd_sprinklingMap_bernoulliProdMeasure fun _ ↦
      add_one_sub_mul_sprinklingProb hp₁p hp₁
  have hB : MeasurableSet B := measurableSet_bondEvent_of_finite G B
  have hA : MeasurableSet A := measurableSet_bondEvent_of_finite G A
  have henn : G.bondMeasure p₁ A * ENNReal.ofReal β ≤ G.bondMeasure p B := by
    rw [mul_comm, ← hmap, Measure.map_apply hf hB, Measure.prod_apply (hf hB),
      ← lintegral_indicator_const hA]
    refine lintegral_mono fun ω₁ ↦ ?_
    by_cases hω₁ : ω₁ ∈ A
    · rw [Set.indicator_of_mem hω₁]
      refine (ENNReal.ofReal_le_ofReal (hstep ω₁ hω₁)).trans_eq ?_
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
    · rw [Set.indicator_of_notMem hω₁]; exact bot_le
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ, ← Measure.real_def, ← Measure.real_def]
    at hreal

/-- Combined two-round path-to-cycle probability bound for a `(k, d)`-expander `G`. -/
theorem twoRound_bondHasCycleEvent_real_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k d r θ q g₀ L : ℕ} {p₁ p : unitInterval}
    (hexp : IsKDExpander G k d) (hr : 0 < r) (hrk : r * k ≤ L + 1) (hθ : 3 * q ≤ θ)
    (hg₀ : (g₀ : ℝ) * (r : ℝ) ≤
      (r : ℝ) * ((k * d : ℝ) - (r * k : ℝ)) - (Fintype.card V : ℝ) * (θ : ℝ))
    (hp₁p : p₁ ≤ p) (hp₁ : (p₁ : ℝ) < 1) :
    (G.bondMeasure p₁).real (bondHasPathEvent G L) *
        (1 - (1 - (1 - (1 - (sprinklingProb p₁ p : ℝ)) ^ q) ^ 2) ^ g₀) ≤
      (G.bondMeasure p).real (bondHasCycleEvent G (q * k + 2)) := by
  classical
  set p₂ : unitInterval := sprinklingProb p₁ p
  set s : ℝ := 1 - (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2
  have hs_nonneg : 0 ≤ s := by
    have h1 : 0 ≤ (1 - (p₂ : ℝ)) ^ q := pow_nonneg (sub_nonneg.mpr p₂.2.2) q
    have h2 : (1 - (p₂ : ℝ)) ^ q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr p₂.2.2) (by linarith [p₂.2.1])
    have h3 : (1 - (1 - (p₂ : ℝ)) ^ q) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hs_le_one : s ≤ 1 := by linarith [sq_nonneg (1 - (1 - (p₂ : ℝ)) ^ q)]
  have hβ : 0 ≤ 1 - s ^ g₀ := by linarith [pow_le_one₀ hs_nonneg hs_le_one (n := g₀)]
  refine twoRound_bondMeasure_real_ge G hp₁p hp₁ (bondHasPathEvent G L)
    (bondHasCycleEvent G (q * k + 2)) hβ fun ω₁ hω₁ ↦ ?_
  rw [mem_bondHasPathEvent_iff, hasPathOfLength_iff] at hω₁
  rcases hω₁ with ⟨u₀, u₁, P, hP, hlen⟩
  have hrkP : r * k ≤ P.length + 1 := by omega
  have hdc := card_goodVertices_ge G hexp (card_pathBlock hP hrkP) θ
  have hg_le : g₀ ≤ (goodVertices G (pathBlock (r := r) P k) θ).card := by
    exact_mod_cast le_of_mul_le_mul_right (by linarith :
      (g₀ : ℝ) * (r : ℝ) ≤ ((goodVertices G (pathBlock (r := r) P k) θ).card : ℝ) * (r : ℝ))
      (Nat.cast_pos.mpr hr)
  have hpow_le := pow_le_pow_of_le_one hs_nonneg hs_le_one hg_le
  simp only [mem_bondHasCycleEvent_iff]
  exact (by linarith : 1 - s ^ g₀ ≤ 1 - s ^ (goodVertices G (pathBlock (r := r) P k) θ).card).trans
    (roundTwo_exists_cycle_prob_ge G ω₁ P hP hrkP hθ p₂)

end Sprinkling

end Papers.arxiv_2407_11495
