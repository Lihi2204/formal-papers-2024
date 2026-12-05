module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.Constructible

/-!
# Acyclic Greechie Chains and Probability State Existence

Formalizes the structural chain model `IsChainBlocks` / `chainHypergraph`, leaf-peeling cycle
exclusion (`exists_two_other_edges_of_mem_edges_isCycle`), acyclicity, linear Greechie OML status,
and unique MLE existence on `(m + 1)`-block acyclic chains (Section 10, lines 830–831, with
corrected `i + 2 ≤ j` disjointness) of `arXiv:2401.11253v1`.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section ChainHypergraphs
variable {α : Type*}
/-- Interior outcomes of block `i` in a chain `A : Fin (m + 1) → Set α` (in no other `A j`). -/
def chainInterior {m : ℕ} (A : Fin (m + 1) → Set α) (i : Fin (m + 1)) : Set α :=
  A i \ ⋃ j ∈ Finset.univ.erase i, A j
@[simp, grind =] theorem mem_chainInterior_iff {m : ℕ} {A : Fin (m + 1) → Set α} {i : Fin (m + 1)}
    {x : α} : x ∈ chainInterior A i ↔ x ∈ A i ∧ ∀ j : Fin (m + 1), j ≠ i → x ∉ A j := by
  simp [chainInterior]
theorem chainInterior_subset {m : ℕ} (A : Fin (m + 1) → Set α) (i : Fin (m + 1)) :
    chainInterior A i ⊆ A i := Set.sdiff_subset
/-- Distinct chain interiors `chainInterior A i` are pairwise disjoint. -/
theorem pairwiseDisjoint_chainInterior {m : ℕ} (A : Fin (m + 1) → Set α) :
    (Set.univ : Set (Fin (m + 1))).PairwiseDisjoint (chainInterior A) := fun _ _ j _ hij ↦
  Set.disjoint_left.mpr fun _ hxi hxj ↦
    (mem_chainInterior_iff.mp hxi).2 j (Ne.symm hij) (chainInterior_subset A j hxj)
/-- Structural condition for a finite `(m + 1)`-block acyclic linear chain (Sec. 10, lines 830–831,
with corrected `i + 2 ≤ j` non-adjacent disjointness and non-empty block interiors). -/
def IsChainBlocks {m : ℕ} (A : Fin (m + 1) → Set α) (y : Fin m → α) : Prop :=
  (∀ i : Fin (m + 1), (A i).Finite) ∧ (∀ i : Fin m, A i.castSucc ∩ A i.succ = {y i}) ∧
  Function.Injective y ∧ (∀ i j : Fin (m + 1), i.1 + 2 ≤ j.1 → Disjoint (A i) (A j)) ∧
  (∀ i : Fin (m + 1), (chainInterior A i).Nonempty)
/-- Characterization of `IsChainBlocks A y`. -/
@[simp, grind =] theorem isChainBlocks_iff {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α} :
    IsChainBlocks A y ↔
      (∀ i : Fin (m + 1), (A i).Finite) ∧ (∀ i : Fin m, A i.castSucc ∩ A i.succ = {y i}) ∧
      Function.Injective y ∧ (∀ i j : Fin (m + 1), i.1 + 2 ≤ j.1 → Disjoint (A i) (A j)) ∧
      (∀ i : Fin (m + 1), (chainInterior A i).Nonempty) := by rfl
/-- Hypergraph formed by an `(m + 1)`-tuple of blocks `A : Fin (m + 1) → Set α`. -/
def chainHypergraph {m : ℕ} (A : Fin (m + 1) → Set α) : Hypergraph α where
  vertexSet := ⋃ i, A i
  edgeSet := Set.range A
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨i, rfl⟩; exact Set.subset_iUnion A i
@[simp, grind =] theorem chainHypergraph_vertexSet {m : ℕ} (A : Fin (m + 1) → Set α) :
    V(chainHypergraph A) = ⋃ i, A i := by rfl
@[simp, grind =] theorem chainHypergraph_edgeSet {m : ℕ} (A : Fin (m + 1) → Set α) :
    E(chainHypergraph A) = Set.range A := by rfl

namespace IsChainBlocks
variable {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
theorem finite (h : IsChainBlocks A y) (i : Fin (m + 1)) : (A i).Finite := h.1 i
theorem inter_succ (h : IsChainBlocks A y) (i : Fin m) : A i.castSucc ∩ A i.succ = {y i} := h.2.1 i
theorem y_injective (h : IsChainBlocks A y) : Function.Injective y := h.2.2.1
theorem disjoint_of_add_two_le (h : IsChainBlocks A y) {i j : Fin (m + 1)} (hij : i.1 + 2 ≤ j.1) :
    Disjoint (A i) (A j) := h.2.2.2.1 i j hij
theorem nonempty_chainInterior (h : IsChainBlocks A y) (i : Fin (m + 1)) :
    (chainInterior A i).Nonempty := h.2.2.2.2 i
theorem nonempty_block (h : IsChainBlocks A y) (i : Fin (m + 1)) : (A i).Nonempty :=
  (h.nonempty_chainInterior i).mono (chainInterior_subset A i)
theorem finite_chainInterior (h : IsChainBlocks A y) (i : Fin (m + 1)) :
    (chainInterior A i).Finite := (h.finite i).subset (chainInterior_subset A i)
theorem y_mem_castSucc (h : IsChainBlocks A y) (j : Fin m) : y j ∈ A j.castSucc :=
  ((h.inter_succ j).symm.subset (Set.mem_singleton (y j))).1
theorem y_mem_succ (h : IsChainBlocks A y) (j : Fin m) : y j ∈ A j.succ :=
  ((h.inter_succ j).symm.subset (Set.mem_singleton (y j))).2
theorem mem_of_y_mem (h : IsChainBlocks A y) {j : Fin m} {i : Fin (m + 1)} (hi : y j ∈ A i) :
    i = j.castSucc ∨ i = j.succ := by
  by_contra hnot; push Not at hnot
  rcases Nat.lt_or_gt_of_ne (fun e ↦ hnot.1 (Fin.ext e) : i.1 ≠ j.1) with _ | _
  · exact Set.disjoint_left.mp (h.disjoint_of_add_two_le (by simp; omega)) hi (h.y_mem_succ j)
  · have : i.1 ≠ j.1 + 1 := fun e ↦ hnot.2 (Fin.ext e)
    exact Set.disjoint_left.mp (h.disjoint_of_add_two_le (by simp; omega)) (h.y_mem_castSucc j) hi
theorem y_mem_iff (h : IsChainBlocks A y) {j : Fin m} {i : Fin (m + 1)} :
    y j ∈ A i ↔ i = j.castSucc ∨ i = j.succ :=
  ⟨h.mem_of_y_mem, fun hi ↦ hi.elim (· ▸ h.y_mem_castSucc j) (· ▸ h.y_mem_succ j)⟩
theorem y_notMem_chainInterior (h : IsChainBlocks A y) (j : Fin m) (i : Fin (m + 1)) :
    y j ∉ chainInterior A i := fun hm ↦ by
  by_cases hi : i = j.castSucc
  · exact (mem_chainInterior_iff.mp hm).2 j.succ (by simp [hi, Fin.ext_iff]) (h.y_mem_succ j)
  · exact (mem_chainInterior_iff.mp hm).2 j.castSucc (Ne.symm hi) (h.y_mem_castSucc j)
private lemma inter_eq_of_lt (h : IsChainBlocks A y) {i j : Fin (m + 1)} (hlt : i.1 < j.1) :
    (∃ k : Fin m, A i ∩ A j = {y k}) ∨ A i ∩ A j = ∅ := by
  by_cases h1 : i.1 + 1 = j.1
  · let k : Fin m := ⟨i.1, by omega⟩; have hs := h.inter_succ k
    rw [show k.castSucc = i from Fin.ext rfl, show k.succ = j from Fin.ext h1] at hs
    exact Or.inl ⟨k, hs⟩
  · exact Or.inr (h.disjoint_of_add_two_le (by omega)).inter_eq
theorem mem_chainInterior_iff_of_mem (h : IsChainBlocks A y) {i : Fin (m + 1)} {x : α} :
    x ∈ chainInterior A i ↔ x ∈ A i ∧ ∀ j : Fin m, x ≠ y j := by
  refine ⟨fun hx ↦ ⟨chainInterior_subset A i hx, fun j e ↦ h.y_notMem_chainInterior j i (e ▸ hx)⟩,
    fun ⟨hx, hne⟩ ↦ mem_chainInterior_iff.mpr ⟨hx, fun j hij hxj ↦ ?_⟩⟩
  have hm : ∀ {p q : Fin (m + 1)}, p.1 < q.1 → x ∈ A p → x ∈ A q → False := fun hlt hp hq ↦ by
    rcases h.inter_eq_of_lt hlt with ⟨k, hk⟩ | hemp
    exacts [hne k (Set.mem_singleton_iff.mp (hk ▸ ⟨hp, hq⟩)),
      (Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hp, hq⟩).elim]
  exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij.symm)).elim (hm · hx hxj) (hm · hxj hx)
theorem mem_vertexSet_cases (h : IsChainBlocks A y) {x : α} (hx : x ∈ V(chainHypergraph A)) :
    (∃ i : Fin (m + 1), x ∈ chainInterior A i) ∨ ∃ j : Fin m, x = y j := by
  by_cases hy : ∃ j : Fin m, x = y j; · exact Or.inr hy
  push Not at hy; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  exact Or.inl ⟨i, h.mem_chainInterior_iff_of_mem.mpr ⟨hxi, hy⟩⟩
theorem isLinear (h : IsChainBlocks A y) : (chainHypergraph A).IsLinear := by
  rw [Hypergraph.isLinear_def]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hsub : ∀ {p q : Fin (m + 1)}, p.1 < q.1 → (A p ∩ A q).Subsingleton := fun hlt ↦
    (h.inter_eq_of_lt hlt).elim (fun ⟨_, hk⟩ ↦ hk ▸ Set.subsingleton_singleton)
      (· ▸ Set.subsingleton_empty)
  exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne fun e ↦ hne (congrArg A e))).elim hsub
    fun hgt ↦ Set.inter_comm _ _ ▸ hsub hgt
theorem isConnected (h : IsChainBlocks A y) : (chainHypergraph A).IsConnected := by
  rw [Hypergraph.isConnected_def]
  refine ⟨⟨_, Set.mem_iUnion.mpr ⟨0, (h.nonempty_block 0).some_mem⟩⟩, fun u hu v hv ↦ ?_⟩
  have hadj : ∀ (k : ℕ) (hk : k < m + 1), ∀ x ∈ A ⟨k, hk⟩,
      (chainHypergraph A).VertReachable x (h.nonempty_block 0).some := by
    intro k; induction k with
    | zero =>
      intro _ x hx
      exact Hypergraph.VertReachable.of_mem_edgeSet (Set.mem_range_self 0) hx
        (h.nonempty_block 0).some_mem
    | succ k ih =>
      intro hk x hx; let kf : Fin m := ⟨k, by omega⟩
      exact (Hypergraph.VertReachable.of_mem_edgeSet (Set.mem_range_self kf.succ) hx
        (h.y_mem_succ kf)).trans (ih (by omega) (y kf) (h.y_mem_castSucc kf))
  obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu; obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp hv
  exact (hadj i.1 i.2 u hui).trans (hadj j.1 j.2 v hvj).symm
/-- Block sum identity: sum over `A i` splits into `chainInterior A i`, `y (i - 1)`, and `y i`. -/
lemma sum_block_eq_chainInterior_add (h : IsChainBlocks A y) (f : α → ℝ) (i : Fin (m + 1)) :
    ∑ x ∈ (h.finite i).toFinset, f x =
      (∑ x ∈ (h.finite_chainInterior i).toFinset, f x) +
        Fin.cases 0 (fun j ↦ f (y j)) i + Fin.lastCases 0 (fun j ↦ f (y j)) i := by
  classical
  let YL : Finset α := Fin.cases ∅ (fun j ↦ {y j}) i
  let YR : Finset α := Fin.lastCases ∅ (fun j ↦ {y j}) i
  have hL : ∀ x, x ∈ YL ↔ ∃ j : Fin m, i = j.succ ∧ x = y j := fun _ ↦ by
    induction i using Fin.cases with | zero => simp [YL, Fin.ext_iff] | succ j => simp [YL]
  have hR : ∀ x, x ∈ YR ↔ ∃ j : Fin m, i = j.castSucc ∧ x = y j := fun _ ↦ by
    induction i using Fin.lastCases with
    | last =>
      simp only [YR, Fin.lastCases_last, Finset.notMem_empty, false_iff, not_exists]
      intro j ⟨hj, _⟩
      have hval := Fin.ext_iff.mp hj
      simp only [Fin.val_last, Fin.val_castSucc] at hval
      omega
    | cast j => simp [YR]
  have hLR : Disjoint YL YR := Finset.disjoint_left.mpr fun _ hxL hxR ↦ by
    obtain ⟨j₁, h1, rfl⟩ := (hL _).mp hxL; obtain ⟨j₂, h2, hy⟩ := (hR _).mp hxR
    have hv := congrArg Fin.val (h1.symm.trans h2); have := congrArg Fin.val (h.y_injective hy)
    simp at hv; omega
  have hBLR : Disjoint (h.finite_chainInterior i).toFinset (YL ∪ YR) :=
    Finset.disjoint_left.mpr fun _ hxB hxY ↦ by
      have hxBi := (h.finite_chainInterior i).mem_toFinset.mp hxB
      rcases Finset.mem_union.mp hxY with hxL | hxR
      · obtain ⟨j, _, rfl⟩ := (hL _).mp hxL; exact h.y_notMem_chainInterior j i hxBi
      · obtain ⟨j, _, rfl⟩ := (hR _).mp hxR; exact h.y_notMem_chainInterior j i hxBi
  have hPart : (h.finite i).toFinset = (h.finite_chainInterior i).toFinset ∪ (YL ∪ YR) := by
    ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_union, hL, hR]
    refine ⟨fun hxA ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hy : ∃ j : Fin m, x = y j
      · obtain ⟨j, rfl⟩ := hy; exact (h.mem_of_y_mem hxA).elim
          (fun e ↦ Or.inr (Or.inr ⟨j, e, rfl⟩)) (fun e ↦ Or.inr (Or.inl ⟨j, e, rfl⟩))
      · push Not at hy; exact Or.inl (h.mem_chainInterior_iff_of_mem.mpr ⟨hxA, hy⟩)
    · rcases hx with hB | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      exacts [chainInterior_subset A i hB, h.y_mem_succ j, h.y_mem_castSucc j]
  rw [hPart, Finset.sum_union hBLR, Finset.sum_union hLR, add_assoc,
    show ∑ x ∈ YL, f x = Fin.cases 0 (fun j ↦ f (y j)) i by
      induction i using Fin.cases <;> simp [YL],
    show ∑ x ∈ YR, f x = Fin.lastCases 0 (fun j ↦ f (y j)) i by
      induction i using Fin.lastCases <;> simp [YR]]
/-- Vertex sum identity: sum over `V(chainHypergraph A)` splits into interiors and `y j`. -/
lemma sum_vertexSet_eq_sum_chainInterior_add_y (h : IsChainBlocks A y)
    (hVfin : V(chainHypergraph A).Finite) (g : α → ℝ) :
    ∑ x ∈ hVfin.toFinset, g x =
      (∑ i : Fin (m + 1), ∑ x ∈ (h.finite_chainInterior i).toFinset, g x) +
        ∑ j : Fin m, g (y j) := by
  classical
  let Bset : Finset α := Finset.univ.biUnion fun i ↦ (h.finite_chainInterior i).toFinset
  have hdisj_B : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint (h.finite_chainInterior i).toFinset (h.finite_chainInterior j).toFinset :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_chainInterior A (Set.mem_univ _) (Set.mem_univ _) hij)
      ((h.finite_chainInterior i).mem_toFinset.mp hxi)
      ((h.finite_chainInterior j).mem_toFinset.mp hxj)
  have hdisj_BY : Disjoint Bset (Finset.univ.image y) := Finset.disjoint_left.mpr fun _ hxB hxY ↦ by
    simp only [Bset, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      Finset.mem_image] at hxB hxY
    obtain ⟨i, hxi⟩ := hxB; obtain ⟨j, rfl⟩ := hxY; exact h.y_notMem_chainInterior j i hxi
  have hPart : hVfin.toFinset = Bset ∪ Finset.univ.image y := by
    ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_union, Bset, Finset.mem_biUnion,
      Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨fun hxV ↦ (h.mem_vertexSet_cases hxV).imp id fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩,
      fun hx ↦ hx.elim (fun ⟨i, hxi⟩ ↦ Set.mem_iUnion.mpr ⟨i, chainInterior_subset A i hxi⟩)
        (fun ⟨j, e⟩ ↦ e ▸ Set.mem_iUnion.mpr ⟨j.castSucc, h.y_mem_castSucc j⟩)⟩
  rw [hPart, Finset.sum_union hdisj_BY, Finset.sum_biUnion hdisj_B,
    Finset.sum_image (fun _ _ _ _ e ↦ h.y_injective e)]
end IsChainBlocks
/-- Any chain satisfying `IsChainBlocks A y` is a finite non-empty outcome hypergraph. -/
theorem isOutcomeHypergraph_chainHypergraph {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) : IsOutcomeHypergraph (chainHypergraph A) :=
  isOutcomeHypergraph_iff.mpr ⟨Set.finite_iUnion h.finite,
    ⟨_, Set.mem_iUnion.mpr ⟨0, (h.nonempty_block 0).some_mem⟩⟩,
    by rintro _ ⟨i, rfl⟩; exact h.nonempty_block i,
    by rw [chainHypergraph_edgeSet, chainHypergraph_vertexSet, Set.sUnion_range]⟩
/-- A strictly positive evaluation summing to `1` on every chain block satisfies `IsProb`. -/
lemma isProb_chainHypergraph_of_pos_sum {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) {q : α → ℝ} (hq_pos : ∀ x ∈ V(chainHypergraph A), 0 < q x)
    (hq_sum : ∀ i : Fin (m + 1), ∑ x ∈ (h.finite i).toFinset, q x = 1) :
    IsProb (chainHypergraph A) q := by
  have hVfin := (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite
  rw [isProb_iff_sum_toFinset hVfin]; refine ⟨fun x hx ↦ ⟨(hq_pos x hx).le, ?_⟩, ?_⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; rw [← hq_sum i]
    exact Finset.single_le_sum (fun w hw ↦ (hq_pos w (Set.mem_iUnion.mpr
      ⟨i, (h.finite i).mem_toFinset.mp hw⟩)).le) ((h.finite i).mem_toFinset.mpr hxi)
  · rintro _ ⟨i, rfl⟩
    have hfin := (chainHypergraph A).finite_of_mem_edgeSet hVfin (Set.mem_range_self i)
    rw [show hfin.toFinset = (h.finite i).toFinset by ext w; simp]; exact hq_sum i
private lemma walk_head_last {H : Hypergraph α} {a b : α} (w : H.Walk a b)
    (hw : 0 < w.edges.length) : a ∈ w.edges[0] ∧ b ∈ w.edges[w.edges.length - 1] := by
  induction w with | nil _ => simp at hw | @cons _ _ _ _ _ ha hv _ p ih =>
    cases p with | nil _ => simp [ha, hv] | cons _ _ _ _ _ _ => exact ⟨ha, (ih (by simp)).2⟩
private lemma walk_adj_inter {H : Hypergraph α} {a b : α} (w : H.Walk a b) :
    ∀ (i : ℕ) (hi : i + 1 < w.edges.length), (w.edges[i] ∩ w.edges[i + 1]).Nonempty := by
  induction w with | nil _ => intro _ hi; simp at hi | @cons _ _ _ _ _ _ hv _ p ih =>
    intro i hi; cases i with
    | zero => cases p with | nil _ => simp at hi | cons _ _ hv₁ _ _ _ => exact ⟨_, hv, hv₁⟩
    | succ i => exact ih i (by simpa using hi)
/-- **Leaf-peeling cycle lemma**: in any Berge cycle `w` of length `≥ 3`, every hyperedge
`e ∈ w.edges` intersects at least two other distinct hyperedges `e₁, e₂ ∈ w.edges`. -/
theorem exists_two_other_edges_of_mem_edges_isCycle {H : Hypergraph α} {a : α}
    (w : H.Walk a a) (hw : w.IsCycle) (h3 : 3 ≤ w.length) {e : Set α} (he : e ∈ w.edges) :
    ∃ e₁ ∈ w.edges, ∃ e₂ ∈ w.edges,
      e₁ ≠ e ∧ e₂ ≠ e ∧ e₁ ≠ e₂ ∧ (e ∩ e₁).Nonempty ∧ (e ∩ e₂).Nonempty := by
  have hL : 3 ≤ w.edges.length := by simpa [w.length_edges] using h3
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  let j₁ := if i + 1 < w.edges.length then i + 1 else 0
  let j₂ := if 0 < i then i - 1 else w.edges.length - 1
  have hj₁ : j₁ < w.edges.length := by dsimp [j₁]; split_ifs <;> omega
  have hj₂ : j₂ < w.edges.length := by dsimp [j₂]; split_ifs <;> omega
  have hne : ∀ {p q : ℕ} (hp : p < w.edges.length) (hq : q < w.edges.length),
      p ≠ q → w.edges[p] ≠ w.edges[q] := fun hp hq hpq e ↦ hpq ((hw.2.2.getElem_inj_iff).mp e)
  refine ⟨w.edges[j₁], List.getElem_mem hj₁, w.edges[j₂], List.getElem_mem hj₂,
    hne hj₁ hi (by dsimp [j₁]; split_ifs <;> omega),
    hne hj₂ hi (by dsimp [j₂]; split_ifs <;> omega),
    hne hj₁ hj₂ (by dsimp [j₁, j₂]; split_ifs <;> omega), ?_, ?_⟩
  · dsimp only [j₁]; split_ifs with h1; · exact walk_adj_inter w i h1
    exact ⟨a, (show i = w.edges.length - 1 by omega) ▸ (walk_head_last w (by omega)).2,
      (walk_head_last w (by omega)).1⟩
  · dsimp only [j₂]; split_ifs with h0
    · rw [Set.inter_comm]; convert walk_adj_inter w (i - 1) (by omega) using 3; omega
    · exact ⟨a, (show i = 0 by omega) ▸ (walk_head_last w (by omega)).1,
        (walk_head_last w (by omega)).2⟩
/-- Every `(m + 1)`-block chain satisfying `IsChainBlocks A y` is Berge acyclic. -/
theorem isAcyclic_chainHypergraph {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) : (chainHypergraph A).IsAcyclic := by
  classical
  rw [Hypergraph.isAcyclic_def]; intro u w hw
  have h3 : 3 ≤ w.length := Hypergraph.le_egirth.mp
    (Hypergraph.three_le_egirth_iff_isLinear.mpr h.isLinear) u w hw
  have hpeel : ∀ k : ℕ, (∀ i : Fin (m + 1), A i ∈ w.edges → i.1 ≤ k) → False := fun k ↦ by
    induction k with
    | zero =>
      intro hle
      have hcard := Finset.card_le_card (show w.edges.toFinset ⊆ ({A 0} : Finset (Set α)) from
        fun e he ↦ by
          obtain ⟨i, rfl⟩ := chainHypergraph_edgeSet A ▸
            w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp he)
          simp [show i = 0 from Fin.ext (Nat.le_zero.mp (hle i (List.mem_toFinset.mp he)))])
      rw [List.toFinset_card_of_nodup hw.2.2, w.length_edges] at hcard; simp at hcard; omega
    | succ k ih =>
      intro hle; refine ih fun i hi ↦ ?_; by_contra hnot
      have hik : i.1 = k + 1 := by have := hle i hi; omega
      obtain ⟨e₁, he₁, e₂, he₂, h1i, h2i, h12, hi₁, hi₂⟩ :=
        exists_two_other_edges_of_mem_edges_isCycle w hw h3 hi
      obtain ⟨j₁, rfl⟩ := chainHypergraph_edgeSet A ▸ w.mem_edgeSet_of_mem_edges he₁
      obtain ⟨j₂, rfl⟩ := chainHypergraph_edgeSet A ▸ w.mem_edgeSet_of_mem_edges he₂
      have hjeq : ∀ {j : Fin (m + 1)}, A j ∈ w.edges → A j ≠ A i → (A i ∩ A j).Nonempty →
          j.1 = k := fun {j} hj hji hinter ↦ by
        have := hle j hj; have := Fin.val_ne_of_ne (fun e ↦ hji (congrArg A e))
        by_contra hne; exact (Set.not_disjoint_iff_nonempty_inter.mpr hinter)
          (h.disjoint_of_add_two_le (j := i) (by omega)).symm
      exact h12 (congrArg A (Fin.ext ((hjeq he₁ h1i hi₁).trans (hjeq he₂ h2i hi₂).symm)))
  exact hpeel m fun i _ ↦ Nat.lt_succ_iff.mp i.2
/-- When the two end blocks have interiors of cardinality at least `2`, `chainHypergraph A`
satisfies `IsLinearGreechieOML`. -/
theorem isLinearGreechieOML_chainHypergraph {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) (h0 : 2 ≤ (chainInterior A 0).ncard)
    (hlast : 2 ≤ (chainInterior A (Fin.last m)).ncard) :
    IsLinearGreechieOML (chainHypergraph A) := by
  rw [isLinearGreechieOML_iff]
  refine ⟨isOutcomeHypergraph_chainHypergraph h, h.isLinear, ?_,
    Hypergraph.egirth_eq_top_iff_isAcyclic.mpr (isAcyclic_chainHypergraph h) ▸ le_top⟩
  rw [hasBlockDiffTwo_iff]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hsub : chainInterior A i ⊆ A i \ A j := fun x hx ↦ ⟨chainInterior_subset A i hx,
    (mem_chainInterior_iff.mp hx).2 j fun e ↦ hne (congrArg A e.symm)⟩
  have hfin := (h.finite i).sdiff (t := A j)
  by_cases hi0 : i = 0; · subst hi0; exact h0.trans (Set.ncard_le_ncard hsub hfin)
  by_cases hil : i = Fin.last m; · subst hil; exact hlast.trans (Set.ncard_le_ncard hsub hfin)
  have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun hz ↦ hi0 (Fin.ext hz)
  have hi_lt : i.1 < m := by have : i.1 ≠ m := fun e ↦ hil (Fin.ext e); omega
  let k₁ : Fin m := ⟨i.1 - 1, by omega⟩; let k₂ : Fin m := ⟨i.1, hi_lt⟩
  have hk₁ : y k₁ ∈ A i := h.y_mem_iff.mpr (Or.inr (Fin.ext (by simp [k₁]; omega)))
  have hk₂ : y k₂ ∈ A i := h.y_mem_iff.mpr (Or.inl (Fin.ext rfl))
  have hy_ne : y k₁ ≠ y k₂ := fun e ↦ by
    have hk := congrArg Fin.val (h.y_injective e); simp [k₁, k₂] at hk; omega
  obtain ⟨z, hz⟩ := h.nonempty_chainInterior i
  have hpair : ∀ k : Fin m, y k ∈ A i → y k ∉ A j → 2 ≤ (A i \ A j).ncard :=
    fun k hki hkj ↦ (Set.ncard_pair (fun e : z = y k ↦
      h.y_notMem_chainInterior k i (e ▸ hz))).symm.trans_le (Set.ncard_le_ncard
        (by rintro w (rfl | rfl); exacts [hsub hz, ⟨hki, hkj⟩]) hfin)
  by_cases hy₁ : y k₁ ∈ A j
  · exact hpair k₂ hk₂ fun hy₂ ↦ hy_ne (h.isLinear.inter_subsingleton
      (Set.mem_range_self i) (Set.mem_range_self j) hne ⟨hk₁, hy₁⟩ ⟨hk₂, hy₂⟩)
  · exact hpair k₁ hk₁ hy₁
/-- Every `(m + 1)`-block chain admits a strictly positive probability assignment. -/
theorem exists_pos_isProb_chainHypergraph {m : ℕ} {A : Fin (m + 1) → Set α} {y : Fin m → α}
    (h : IsChainBlocks A y) :
    ∃ p : α → ℝ, IsProb (chainHypergraph A) p ∧ ∀ x ∈ V(chainHypergraph A), 0 < p x := by
  classical
  let sc : Fin (m + 1) → ℕ := fun i ↦ Fin.cases 0 (fun _ ↦ 1) i + Fin.lastCases 0 (fun _ ↦ 1) i
  let rem : Fin (m + 1) → ℝ := fun i ↦ 1 - (sc i : ℝ) / 3
  have hrem_pos : ∀ i, 0 < rem i := fun i ↦ by
    have : Fin.cases 0 (fun _ ↦ 1) i ≤ 1 := by induction i using Fin.cases <;> simp
    have : Fin.lastCases 0 (fun _ ↦ 1) i ≤ 1 := by induction i using Fin.lastCases <;> simp
    have : (sc i : ℝ) ≤ 2 := by exact_mod_cast (show sc i ≤ 2 by dsimp [sc]; omega)
    dsimp [rem]; linarith
  let kCard : Fin (m + 1) → ℝ := fun i ↦ ((chainInterior A i).ncard : ℝ)
  have hkCard_pos : ∀ i, 0 < kCard i := fun i ↦ by
    dsimp [kCard]
    exact_mod_cast (Set.ncard_pos (h.finite_chainInterior i)).mpr (h.nonempty_chainInterior i)
  let p : α → ℝ := fun x ↦
    if hx : ∃ i : Fin (m + 1), x ∈ chainInterior A i then rem hx.choose / kCard hx.choose
    else (1 : ℝ) / 3
  have hp_int : ∀ (i : Fin (m + 1)) {x : α}, x ∈ chainInterior A i → p x = rem i / kCard i :=
    fun i x hx ↦ by
      have hex : ∃ j, x ∈ chainInterior A j := ⟨i, hx⟩
      have heq : hex.choose = i := by_contra fun hne ↦ Set.disjoint_left.mp
        (pairwiseDisjoint_chainInterior A (Set.mem_univ _) (Set.mem_univ _) hne)
        hex.choose_spec hx
      simp only [p, hex, ↓reduceDIte, heq]
  have hp_y : ∀ j : Fin m, p (y j) = (1 : ℝ) / 3 := fun j ↦
    dite_eq_right_iff.mpr fun ⟨i, hi⟩ ↦ (h.y_notMem_chainInterior j i hi).elim
  have hp_pos : ∀ x ∈ V(chainHypergraph A), 0 < p x := fun x hx ↦ by
    rcases h.mem_vertexSet_cases hx with ⟨i, hxi⟩ | ⟨j, rfl⟩
    exacts [hp_int i hxi ▸ div_pos (hrem_pos i) (hkCard_pos i), hp_y j ▸ by norm_num]
  refine ⟨p, isProb_chainHypergraph_of_pos_sum h hp_pos fun i ↦ ?_, hp_pos⟩
  rw [h.sum_block_eq_chainInterior_add p i,
    Finset.sum_congr rfl fun x hx ↦ hp_int i ((h.finite_chainInterior i).mem_toFinset.mp hx),
    Finset.sum_const, nsmul_eq_mul,
    show ((h.finite_chainInterior i).toFinset.card : ℝ) = kCard i by
      dsimp [kCard]; rw [← Set.ncard_eq_toFinset_card _ (h.finite_chainInterior i)],
    mul_div_cancel₀ _ (hkCard_pos i).ne',
    show Fin.cases 0 (fun j ↦ p (y j)) i = ((Fin.cases 0 (fun _ ↦ 1) i : ℕ) : ℝ) / 3 by
      induction i using Fin.cases <;> simp [hp_y],
    show Fin.lastCases 0 (fun j ↦ p (y j)) i = ((Fin.lastCases 0 (fun _ ↦ 1) i : ℕ) : ℝ) / 3 by
      induction i using Fin.lastCases <;> simp [hp_y]]
  dsimp [rem, sc]; push_cast; ring
/-- **Existence and uniqueness of MLE on any acyclic chain** under strictly positive frequencies. -/
theorem existsUnique_probState_isMLE_chainHypergraph {m : ℕ} {A : Fin (m + 1) → Set α}
    {y : Fin m → α} (h : IsChainBlocks A y) {n : α → ℕ}
    (hn : ∀ x ∈ V(chainHypergraph A), 0 < n x) :
    ∃! s : ProbState (chainHypergraph A), s.IsMLE n :=
  existsUnique_probState_isMLE_of_forall_pos
    (isOutcomeHypergraph_chainHypergraph h).vertexSet_finite hn
    (exists_pos_isProb_chainHypergraph h)
end ChainHypergraphs

end Papers.arxiv_2401_11253
